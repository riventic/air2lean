#!/usr/bin/env python3
"""Offline guard tests: stdlib Python children only, no compiler probes/builds."""

import contextlib
import fcntl
import hashlib
import importlib.util
import io
import json
import math
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[3]
GUARD = ROOT / "scripts/build-guard.py"
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("build_guard", GUARD)
guard = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)

# 13 slots: one elastic base of up to 2 slots leaves the 11 of one PROCESS_MIB sub-admission.
ELASTIC_BUDGET = ("--mem-budget-mib", "13312")

# The memory limit of an elastic guard in these tests: well above what its own interpreter and a
# starting sub-admission's guard (about 60 MiB together) occupy before the sub-admission publishes
# its pid (`outside_leaves`), which a loaded host stretches, and below the 320 MiB blocks the
# sub-admissions hold.
ELASTIC_BASE_MIB = "160"

# Longer than the coordinator's 12-second timeout and bounded PID waits. Tests
# assert removal before this deadline; expiry only protects a broken harness.
FIXTURE_LIFETIME = 30


class GuardTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="air2lean-guard-test-")
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name).resolve()
        self.counter = 0
        self.fixture_counter = 0
        # A coordinator running these under its merge lane must not move the guards under test.
        environment = mock.patch.dict(os.environ)
        environment.start()
        self.addCleanup(environment.stop)
        os.environ.pop("AIR2LEAN_GUARD_PRIORITY", None)
        os.environ.pop("AIR2LEAN_GUARD_IDLE_MINUTES", None)
        os.environ.pop("AIR2LEAN_LOCK_WAIT", None)  # the tests' guards that wait say so

    def fixture_source(self, source, lifetime=FIXTURE_LIFETIME):
        self.fixture_counter += 1
        token = str(self.root / f"owned-fixture-{self.fixture_counter}")
        self.addCleanup(self.cleanup_fixture, token)
        support = f'''import time
fixture_token = {token!r}
fixture_deadline = time.monotonic() + {lifetime!r}
def fixture_pause():
    while True:
        remaining = fixture_deadline - time.monotonic()
        if remaining <= 0:
            return
        time.sleep(remaining)
'''
        # Keep ps's command field on one line, including after fork/setsid.
        return f"exec({(support + source)!r})"

    def cleanup_fixture(self, token):
        # Independent of every guard observer/cleanup function under test. A
        # fresh, unique command token identifies even reparented/detached forks;
        # never signal the test runner's own process group.
        for _ in range(3):
            rows = subprocess.run(["ps", "-axo", "pid=,pgid=,stat=,command="],
                                  capture_output=True, text=True, check=True,
                                  timeout=guard.PS_TIMEOUT, env={**os.environ, "LC_ALL": "C"})
            groups = set()
            for line in rows.stdout.splitlines():
                fields = line.split(None, 3)
                if len(fields) == 4 and token in fields[3] and not fields[2].startswith("Z"):
                    group = int(fields[1])
                    if group > 0 and group != os.getpgrp():
                        groups.add(group)
            if not groups:
                return
            for group in groups:
                try:
                    os.killpg(group, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            time.sleep(0.01)
        self.fail("test-owned fixture survived independent cleanup")

    def cleanup_process(self, child):
        if child.poll() is None:
            child.kill()
        child.communicate(timeout=2)

    def command(self, source, *options, cwd=None):
        self.counter += 1
        report = self.root / f"report{self.counter}.json"
        log = self.root / f"log{self.counter}"
        if "fixture_pause()" in source:
            source = self.fixture_source(source)
        args = [sys.executable, str(GUARD), "--cwd", str(cwd or self.root),
                "--lock", str(self.root / "shared.lock"), "--report", str(report),
                "--log", str(log), "--rss-mib", "32", "--timeout", "5",
                "--interval", "0.02", "--grace", "0.1", *options,
                "--", sys.executable, "-c", source]
        return args, report, log

    def run_guard(self, source, *options, deadline=12):
        args, report, log = self.command(source, *options)
        result = subprocess.run(args, capture_output=True, text=True, timeout=deadline)
        self.assertTrue(report.is_file(), result.stderr)
        return result, json.loads(report.read_text()), log

    def wait_for(self, condition, message=None):
        deadline = time.monotonic() + 8
        while not condition() and time.monotonic() < deadline:
            time.sleep(0.01)
        self.assertTrue(condition(), message)

    def wait_file(self, path):
        self.wait_for(path.exists, str(path))

    def live(self, pid):
        return pid in guard.processes()  # zombie descendants have already stopped

    def test_missing_waitid_rejects_before_admission(self):
        with mock.patch.object(os, "waitid", None, create=True), mock.patch.object(guard, "run") as run:
            with self.assertRaisesRegex(SystemExit, "waitid.*No workload started"):
                guard.guarded(None)
            run.assert_not_called()

    def test_success_evidence_and_bounded_output(self):
        source = 'import os; print(os.environ["LEAN_NUM_THREADS"]); print("x" * 100000)'
        result, report, log = self.run_guard(source, "--log-bytes", "256", "--profile", "mock")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(report["outcome"], "success")
        self.assertTrue(report["log_truncated"])
        self.assertEqual(log.stat().st_size, 256)
        self.assertEqual(report["log_sha256"], guard.digest(log))
        self.assertTrue(log.read_bytes().startswith(b"1\n"))
        self.assertEqual(report["command"], [sys.executable, "-c", source])
        self.assertEqual(report["guard"]["sha256"], guard.digest(GUARD))
        self.assertIn("sha256", report["tools"][0])
        self.assertEqual(report["profile"], "mock")
        self.assertLess(len(json.dumps(report)), 128 * 1024)
        self.assertEqual(report["environment_overrides"]["AIR2LEAN_JOBS"], "1")

    def test_jobs_and_lean_threads_are_explicit_and_recorded(self):
        source = ('import os; print(os.environ["LEAN_NUM_THREADS"], os.environ["AIR2LEAN_JOBS"], '
                  'os.environ["AIR2LEAN_MEM_MIB"])')
        result, report, log = self.run_guard(source, "--jobs", "3", "--lean-threads", "2")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(log.read_text(), "2 3 32\n")
        self.assertEqual((report["budget"]["jobs"], report["budget"]["lean_threads"]), (3, 2))
        self.assertEqual(report["environment_overrides"]["LEAN_NUM_THREADS"], "2")
        for bad in (("--jobs", "0"), ("--lean-threads", "0"), ("--jobs", "257")):
            with self.assertRaises(SystemExit):
                guard.parse_args([*bad, "--report", "r.json", "--log", "l.log", "--", "true"])

    def test_child_failure_and_spawn_failure(self):
        result, report, _ = self.run_guard("raise SystemExit(9)")
        self.assertEqual((result.returncode, report["outcome"], report["child_status"]),
                         (9, "child_failed", 9))
        args, path, _ = self.command("pass")
        args[-3:] = ["/does/not/exist"]
        result = subprocess.run(args, capture_output=True, timeout=12)
        self.assertEqual(result.returncode, 127)
        self.assertEqual(json.loads(path.read_text())["outcome"], "spawn_error")

    def test_timeout_kills_ignoring_child_and_grandchild(self):
        pids = self.root / "pids"
        source = f'''
import os, signal, time
signal.signal(signal.SIGTERM, signal.SIG_IGN)
pid = os.fork()
if pid == 0:
    fixture_pause()
    os._exit(0)
open({str(pids)!r}, 'w').write(str(os.getpid()) + ' ' + str(pid))
fixture_pause()
'''
        started = time.monotonic()
        result, report, _ = self.run_guard(source, "--timeout", "0.3")
        self.assertEqual((result.returncode, report["outcome"]), (124, "timeout"), result.stderr)
        self.assertTrue(all(not self.live(int(pid)) for pid in pids.read_text().split()))
        self.assertLess(time.monotonic() - started, FIXTURE_LIFETIME)
        result, _, _ = self.run_guard("pass")
        self.assertEqual(result.returncode, 0)

    def test_fixture_self_expiry_is_inherited_by_forks(self):
        pids = self.root / "expiry-pids"
        source = self.fixture_source(f'''
import os, signal
signal.signal(signal.SIGTERM, signal.SIG_IGN)
pid = os.fork()
if pid == 0:
    fixture_pause()
    os._exit(0)
open({str(pids)!r}, 'w').write(str(os.getpid()) + ' ' + str(pid))
fixture_pause()
''', lifetime=0.15)
        child = subprocess.Popen([sys.executable, "-c", source], start_new_session=True)
        self.addCleanup(self.cleanup_process, child)
        self.wait_file(pids)
        child.wait(timeout=2)
        deadline = time.monotonic() + 2
        while any(self.live(int(pid)) for pid in pids.read_text().split()) and time.monotonic() < deadline:
            time.sleep(0.01)
        self.assertTrue(all(not self.live(int(pid)) for pid in pids.read_text().split()))

    def test_independent_fixture_cleanup_survives_coordinator_crash(self):
        pids = self.root / "crash-pids"
        args, _, _ = self.command(f'''
import os, signal
signal.signal(signal.SIGTERM, signal.SIG_IGN)
pid = os.fork()
if pid == 0:
    os.setsid()
    fixture_pause()
    os._exit(0)
open({str(pids)!r}, 'w').write(str(os.getpid()) + ' ' + str(pid))
fixture_pause()
''')
        token = str(self.root / f"owned-fixture-{self.fixture_counter}")
        started = time.monotonic()
        coordinator = subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.addCleanup(self.cleanup_process, coordinator)
        self.wait_file(pids)
        coordinator.kill()
        coordinator.communicate(timeout=2)
        self.assertTrue(all(self.live(int(pid)) for pid in pids.read_text().split()))
        with mock.patch.object(guard, "stop_tree", side_effect=AssertionError("cleanup under test")), \
                mock.patch.object(guard, "processes", side_effect=AssertionError("observer under test")):
            self.cleanup_fixture(token)
        self.assertTrue(all(not self.live(int(pid)) for pid in pids.read_text().split()))
        self.assertLess(time.monotonic() - started, FIXTURE_LIFETIME)

    def test_idle_limit_stops_a_workload_without_cpu_progress(self):
        started = time.monotonic()
        result, report, _ = self.run_guard("fixture_pause()", "--idle-minutes", "0.02")
        self.assertEqual((result.returncode, report["outcome"]), (123, "hung"), result.stderr)
        self.assertEqual(report["budget"]["idle_minutes"], 0.02)
        self.assertLess(time.monotonic() - started, FIXTURE_LIFETIME)

    def test_exit_during_idle_sample_keeps_child_status(self):
        # A slow first sample can return after the idle deadline with only a
        # zombie leader. Wait without reaping, exactly as the guard does.
        sample = guard.Sampler.sample

        def after_exit(sampler):
            pid = tree.call_args.args[0]
            os.waitid(os.P_PID, pid, os.WEXITED | os.WNOWAIT)
            return sample(sampler)

        for code, outcome in ((0, "success"), (7, "child_failed")):
            with self.subTest(code=code), mock.patch.object(guard, "Tree", wraps=guard.Tree) as tree, \
                    mock.patch.object(guard.Sampler, "sample", after_exit):
                args, _, _ = self.command(f"raise SystemExit({code})", "--idle-minutes", "0.000001")
                report = guard.guarded(guard.parse_args(args[2:]))
                self.assertEqual((report["exit_code"], report["outcome"]), (code, outcome))

    def test_idle_limit_spares_a_workload_that_computes(self):
        # A 3 s limit has a 1 s step (Linux ps counts whole seconds): a real spinner needs a third
        # of a core in every window, which a loaded host does not give (2026-12-08, load 17-30).
        # So the workload only sleeps, and `ps` reports it one CPU second per wall second, as a
        # spinner on a free core would: the test depends on the guard's rule, not on the host.
        origin = time.monotonic()
        args, report_path, _ = self.command("import time; time.sleep(5)", "--idle-minutes", "0.05",
                                            "--timeout", "10")
        with mock.patch.object(guard, "cpu_seconds", lambda _text: time.monotonic() - origin):
            report = guard.guarded(guard.parse_args(args[2:]))
        self.assertEqual((report["exit_code"], report["outcome"]), (0, "success"), report.get("error"))
        self.assertEqual(json.loads(report_path.read_text())["outcome"], "success")

    def test_the_lock_wait_comes_from_the_option_the_environment_or_is_none(self):
        args = ["--cwd", str(self.root), "--report", "r", "--log", "l", "--", "true"]
        self.assertEqual(guard.parse_args(args).lock_wait, 0)
        os.environ["AIR2LEAN_LOCK_WAIT"] = "21600"
        self.assertEqual(guard.parse_args(args).lock_wait, 21600)
        self.assertEqual(guard.parse_args(["--lock-wait", "5", *args]).lock_wait, 5)
        os.environ["AIR2LEAN_LOCK_WAIT"] = "soon"
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            guard.parse_args(args)

    def test_idle_limit_comes_from_the_environment_or_is_off(self):
        os.environ["AIR2LEAN_GUARD_IDLE_MINUTES"] = "0.02"
        result, report, _ = self.run_guard("fixture_pause()")
        self.assertEqual((result.returncode, report["outcome"]), (123, "hung"), result.stderr)
        os.environ["AIR2LEAN_GUARD_IDLE_MINUTES"] = "soon"
        result = subprocess.run(self.command("pass")[0], capture_output=True, text=True, timeout=12)
        self.assertEqual(result.returncode, 2)
        del os.environ["AIR2LEAN_GUARD_IDLE_MINUTES"]
        result, report, _ = self.run_guard("import time; time.sleep(1.5)")
        self.assertEqual((result.returncode, report["budget"]["idle_minutes"]), (0, 0))

    def test_progress_is_a_started_process_output_or_cpu_time(self):
        rows = {1: {"start": "a", "cpu_s": 5.0}, 2: {"start": "a", "cpu_s": 0.0}}
        progress = guard.Progress(60, 0)
        self.assertFalse(progress.hung(rows, {1, 2}, 0, 1))  # both started: progress
        self.assertEqual(progress.since, 1)
        rows[1]["cpu_s"] = 5.5
        self.assertFalse(progress.hung(rows, {1, 2}, 0, 30))  # 0.5 s of CPU: under the 1 s step
        self.assertEqual(progress.since, 1)
        del rows[1]  # an ended process takes nothing back
        rows[2]["cpu_s"] = 0.6
        self.assertFalse(progress.hung(rows, {2}, 0, 40))  # 0.5 + 0.6 s reach the step
        self.assertEqual(progress.since, 40)
        self.assertFalse(progress.hung(rows, {2}, 7, 90))  # output
        self.assertEqual(progress.since, 90)
        rows[2] = {"start": "b", "cpu_s": 0.0}  # PID reuse: a started process
        self.assertFalse(progress.hung(rows, {2}, 7, 149))
        self.assertEqual(progress.since, 149)
        self.assertTrue(progress.hung(rows, {2}, 7, 209))
        self.assertEqual([guard.cpu_seconds(text) for text in ("0:01.50", "01:02:03", "2-00:00:01")],
                         [1.5, 3723.0, 172801.0])

    def test_a_group_of_zombies_is_not_a_guard_error(self):
        # macOS answers EPERM to killpg for a group that only zombies are left in: the workload
        # ended between the sample and the signal (guard_error in 4 of 25 loaded runs, 2026-12-08).
        for error in (ProcessLookupError, PermissionError):
            with mock.patch.object(guard.os, "killpg", side_effect=error):
                guard.signal_groups({os.getpgrp() + 1}, signal.SIGTERM)

    def test_the_ancestors_are_read_through_a_failed_ps(self):
        # One failed ps must not refuse a sub-admission ("the enclosing guard could not be
        # confirmed", seen under load): it is retried like the monitoring loop's samples.
        rows = {os.getpid(): {"parent": 4242}, 4242: {"parent": 1}}
        for failure in (subprocess.CalledProcessError(1, "ps"), RuntimeError("unrecognized ps process row")):
            with mock.patch.object(guard, "processes", side_effect=[failure, rows]) as ps:
                self.assertEqual(guard.ancestors(), {os.getpid(), 4242, 1})
            self.assertEqual(ps.call_count, 2)

    def test_sampled_memory_limit_without_large_allocations(self):
        result, report, _ = self.run_guard("import time; time.sleep(2)", "--rss-mib", "1")
        self.assertEqual((result.returncode, report["outcome"]), (125, "rss_limit"))
        self.assertGreater(report["peak_sampled_rss_kib"], 1024)

    def wait_holder(self, holder):
        # Cancellation may need a fresh process table before and after the
        # signal. Don't expire the test before the guard's observation deadline.
        holder.communicate(timeout=2 * guard.PS_TIMEOUT)

    def start_holder(self, *options, cwd=None):
        """A guarded workload that holds its admission until cancelled."""
        ready = self.root / f"ready{self.counter + 1}"
        source = f'import pathlib; pathlib.Path({str(ready)!r}).touch(); fixture_pause()'
        args, report, _ = self.command(source, *options, cwd=cwd)
        holder = subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.addCleanup(self.cleanup_process, holder)
        self.wait_file(ready)
        return holder, report

    def attempt(self, *options, cwd=None):
        """Exit code and report of a guarded `pass` that may not wait for admission."""
        args, report, _ = self.command("pass", *options, cwd=cwd)
        result = subprocess.run(args, capture_output=True, timeout=12)
        return result.returncode, json.loads(report.read_text())

    def worktree(self, name):
        path = self.root / name
        path.mkdir(exist_ok=True)
        return path

    def test_global_lock_across_working_directories_and_cancellation(self):
        # One slot (budget 1 GiB, weight 1): the second worktree waits for the first.
        first, report = self.start_holder("--mem-budget-mib", "1024")
        code, evidence = self.attempt("--mem-budget-mib", "1024", cwd=self.worktree("other-worktree"))
        self.assertEqual(code, 75)
        self.assertEqual(evidence["outcome"], "lock_busy")
        for key in ("command", "guard", "revision", "inputs", "tools", "pins", "environment_overrides"):
            self.assertNotIn(key, evidence)
        first.send_signal(signal.SIGTERM)
        first.communicate(timeout=12)
        self.assertEqual(first.returncode, 143)
        self.assertEqual(json.loads(report.read_text())["outcome"], "cancelled")
        result, _, _ = self.run_guard("pass")
        self.assertEqual(result.returncode, 0)

    def test_memory_slots_admit_worktrees_while_the_budget_allows(self):
        # Budget 3 GiB; weights 1 (rss 32 MiB) and 2 (rss 1025 MiB).
        budget = ("--mem-budget-mib", "3072")
        self.start_holder(*budget)
        code, evidence = self.attempt(*budget, "--rss-mib", "1025", cwd=self.worktree("b"))
        self.assertEqual((code, evidence["outcome"]), (0, "success"))
        self.assertEqual((evidence["admission"]["capacity"], evidence["admission"]["weight"]), (3, 2))
        self.start_holder(*budget, "--rss-mib", "1025", cwd=self.worktree("c"))
        code, evidence = self.attempt(*budget, cwd=self.worktree("d"))
        self.assertEqual((code, evidence["outcome"]), (75, "lock_busy"))  # all 3 slots held

    def test_one_build_per_workspace_unless_shared(self):
        budget = ("--mem-budget-mib", "8192")
        self.start_holder(*budget)
        code, evidence = self.attempt(*budget)
        self.assertEqual((code, evidence["outcome"]), (75, "lock_busy"))
        self.assertEqual(evidence["admission"]["workspace"], str(self.root))
        code, _ = self.attempt(*budget, "--shared-workspace")
        self.assertEqual(code, 75)  # an exclusive workload of the workspace is running
        other = self.worktree("other")
        self.start_holder(*budget, "--shared-workspace", cwd=other)
        code, _ = self.attempt(*budget, "--shared-workspace", cwd=other)
        self.assertEqual(code, 0)
        code, _ = self.attempt(*budget, cwd=other)
        self.assertEqual(code, 75)

    def test_workspace_is_the_git_top_level(self):
        repo = self.worktree("repo")
        subprocess.run(["git", "init", "-q", str(repo)], check=True)
        (repo / "tests" / "diff").mkdir(parents=True)
        self.assertEqual(guard.workspace(repo / "tests" / "diff"), repo.resolve())
        self.assertEqual(guard.workspace(self.root), self.root)

    def test_exclusive_runs_alone(self):
        budget = ("--mem-budget-mib", "8192")
        holder, _ = self.start_holder(*budget)
        code, _ = self.attempt(*budget, "--exclusive", cwd=self.worktree("x"))
        self.assertEqual(code, 75)
        holder.send_signal(signal.SIGTERM)
        self.wait_holder(holder)
        self.start_holder(*budget, "--exclusive", cwd=self.worktree("y"))
        code, _ = self.attempt(*budget, cwd=self.worktree("z"))
        self.assertEqual(code, 75)

    def test_every_lake_of_a_workload_runs_in_one_cache_mode(self):
        # The regression of 2026-10-20 (main, alloc-fba): a plain `lake` beside `cas.py run` rebuilt
        # root modules inside a compiler-owned audit binding.
        source = 'import os; print(os.environ.get("LAKE_ARTIFACT_CACHE"), os.environ.get("LAKE_CACHE_DIR"))'
        os.environ.pop("AIR2LEAN_CAS_DIR", None)
        for key in ("LAKE_ARTIFACT_CACHE", "LAKE_CACHE_DIR", "LAKE_RESTORE_ARTIFACTS"):
            os.environ.pop(key, None)
        result, report, log = self.run_guard(source)
        self.assertEqual(log.read_text(), "None None\n", result.stderr)
        self.assertNotIn("LAKE_ARTIFACT_CACHE", report["environment_overrides"])
        os.environ["AIR2LEAN_CAS_DIR"] = str(self.root / "cas")
        result, report, log = self.run_guard(source)
        self.assertEqual(log.read_text(), "true %s\n" % (self.root / "cas" / "lake"), result.stderr)
        self.assertEqual(report["environment_overrides"]["LAKE_ARTIFACT_CACHE"], "true")

    def test_guard_mode_is_exported_and_recorded(self):
        for options, mode in (((), "shared"), (("--exclusive",), "exclusive")):
            result, report, log = self.run_guard('import os; print(os.environ["AIR2LEAN_GUARD_MODE"])', *options)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(log.read_text(), mode + "\n")
            self.assertEqual(report["environment_overrides"]["AIR2LEAN_GUARD_MODE"], mode)
            self.assertEqual(report["admission"]["exclusive"], bool(options))

    def nested(self, outer, inner):
        """A guard (options `outer`) whose workload runs a guard (options `inner`) of the same
        lock and workspace; returns (outer exit, outer report, inner report)."""
        inner_args, inner_report, _ = self.command("pass", *inner)
        source = "import subprocess, sys; sys.exit(subprocess.run(%r).returncode)" % inner_args
        result, report, _ = self.run_guard(source, *outer)
        return result.returncode, report, json.loads(inner_report.read_text())

    def test_a_nested_guard_inherits_the_enclosing_admission(self):
        # One slot: without inheritance the inner guard waits for the slot and the workspace
        # its ancestor holds (lock_busy at --lock-wait 0).
        code, report, inner = self.nested(("--mem-budget-mib", "1024", "--rss-mib", "512"), ("--mem-budget-mib", "1024"))
        self.assertEqual(code, 0)
        self.assertEqual(inner["outcome"], "success")
        self.assertEqual(inner["admission"]["inherited_from"]["pid"], json.loads(
            report["environment_overrides"][guard.INHERIT])["pid"])
        self.assertNotIn("inherited_from", report["admission"])

    def test_a_nested_guard_that_cannot_inherit_fails_instead_of_waiting(self):
        for inner, reason in ((("--rss-mib", "1024"), "exceeds"), (("--exclusive",), "--exclusive")):
            code, _, report = self.nested(("--rss-mib", "512"), inner)
            self.assertEqual(code, 75)
            self.assertEqual(report["outcome"], "inheritance_refused")
            self.assertIn(reason, report["error"])
        # Another workspace (another checkout) is admitted on its own, as before.
        inner_args, inner_report, _ = self.command("pass", cwd=self.worktree("other"))
        source = "import subprocess, sys; sys.exit(subprocess.run(%r).returncode)" % inner_args
        result, _, _ = self.run_guard(source, "--rss-mib", "512")
        self.assertEqual(result.returncode, 0)
        self.assertNotIn("inherited_from", json.loads(inner_report.read_text())["admission"])

    def test_free_mib_counts_the_slots_nobody_holds(self):
        lock = self.root / "shared.lock"
        self.assertEqual(guard.free_mib(lock, 4096), 4096)  # a lock no guard has used yet
        holder, _ = self.start_holder("--mem-budget-mib", "4096", "--rss-mib", "2048")
        self.assertEqual(guard.free_mib(lock, 4096), 2048)
        snapshot = guard.capacity_snapshot(lock, 4096)
        self.assertEqual(snapshot["unreserved_mib"], 2048)
        self.assertEqual(snapshot["budget_mib"], 4096)
        holder.send_signal(signal.SIGTERM)
        self.wait_holder(holder)
        self.assertEqual(guard.free_mib(lock, 4096), 4096)

    def test_a_stale_grant_is_not_an_admission(self):
        os.environ[guard.INHERIT] = json.dumps({"pid": 999999, "lock": str(self.root / "shared.lock"),
                                                "workspace": str(self.root), "rss_mib": 1e9,
                                                "exclusive": True, "shared_workspace": False})
        code, report = self.attempt()
        self.assertEqual(code, 0)
        self.assertNotIn("inherited_from", report["admission"])

    def test_an_older_guard_holding_the_lock_still_runs_alone(self):
        with (self.root / "shared.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)  # what a guard of an older checkout takes
            code, _ = self.attempt(cwd=self.worktree("new"))
            self.assertEqual(code, 75)
        code, _ = self.attempt(cwd=self.worktree("new"))
        self.assertEqual(code, 0)

    def test_a_waiting_queue_holder_is_admitted_before_later_acquirers(self):
        directory = Path(str(self.root / "shared.lock") + ".d")
        directory.mkdir()
        with (directory / "queue").open("a") as queue:
            fcntl.flock(queue, fcntl.LOCK_EX)  # an acquirer still collecting its slots
            code, _ = self.attempt(cwd=self.worktree("late"))
            self.assertEqual(code, 75)
        code, _ = self.attempt(cwd=self.worktree("late"))
        self.assertEqual(code, 0)

    def wait_text(self, path, text):
        self.wait_for(lambda: text in path.read_text(), f"no {text!r} in {path}")

    def start_waiter(self, name, order, *options, cwd=None):
        """A guard (in its own worktree unless cwd is given) that records `name` in `order` once
        admitted. Returns when it waits for admission, with its stderr file (the waiting line
        shows its priority)."""
        source = f'open({str(order)!r}, "a").write({name!r} + "\\n")'
        args, _, _ = self.command(source, "--lock-wait", "20", *options, cwd=cwd or self.worktree(name))
        err = self.root / f"{name}.err"
        with err.open("wb") as stderr:
            waiter = subprocess.Popen(args, stdout=subprocess.PIPE, stderr=stderr)
        self.addCleanup(self.cleanup_process, waiter)
        self.wait_text(err, "waiting for admission")
        return waiter, err

    def finish(self, *guards):
        for process in guards:
            process.communicate(timeout=12)
            self.assertEqual(process.returncode, 0)

    @property
    def tickets(self):
        return Path(str(self.root / "shared.lock") + ".d") / "merge"

    def test_a_merge_guard_is_admitted_ahead_of_queued_normal_guards(self):
        order, budget = self.root / "order", ("--mem-budget-mib", "1024")
        holder, _ = self.start_holder(*budget)
        first, _ = self.start_waiter("normal-1", order, *budget)  # collects first, as the queue head
        second, _ = self.start_waiter("normal-2", order, *budget)
        merge, err = self.start_waiter("merge", order, *budget, "--priority", "merge")
        self.assertIn("merge priority", err.read_text())
        self.assertIn("normal priority", (self.root / "normal-1.err").read_text())
        self.assertIsNone(holder.poll())  # the running workload is not preempted
        holder.send_signal(signal.SIGTERM)
        self.wait_holder(holder)
        self.finish(merge, first, second)
        self.assertEqual(order.read_text().split()[0], "merge")
        self.assertEqual(sorted(order.read_text().split()), ["merge", "normal-1", "normal-2"])
        self.assertIn("admitted after", err.read_text())
        self.assertEqual(os.listdir(self.tickets), [])

    def test_merge_guards_are_served_in_arrival_order(self):
        order, budget = self.root / "order", ("--mem-budget-mib", "1024")
        holder, _ = self.start_holder(*budget)
        normal, _ = self.start_waiter("normal", order, *budget)
        merges = [self.start_waiter(f"merge-{i}", order, *budget, "--priority", "merge")[0] for i in (1, 2, 3)]
        holder.send_signal(signal.SIGTERM)
        self.wait_holder(holder)
        self.finish(*merges, normal)
        self.assertEqual(order.read_text().split(), ["merge-1", "merge-2", "merge-3", "normal"])

    def test_a_normal_guard_collecting_slots_gives_them_to_a_merge_guard(self):
        # Budget 2 GiB: the holder takes one slot and the big normal guard (weight 2) collects the
        # other and waits for the holder. The merge guard (weight 1) needs only that slot.
        order, budget = self.root / "order", ("--mem-budget-mib", "2048")
        holder, _ = self.start_holder(*budget)
        big, _ = self.start_waiter("big", order, *budget, "--rss-mib", "1025")
        code, evidence = self.attempt(*budget, "--priority", "merge", "--lock-wait", "5", cwd=self.worktree("merge"))
        self.assertEqual((code, evidence["outcome"]), (0, "success"))
        self.assertEqual(evidence["admission"]["priority"], "merge")
        self.assertIsNone(holder.poll())
        self.assertIsNone(big.poll())
        holder.send_signal(signal.SIGTERM)
        self.wait_holder(holder)
        self.finish(big)  # nothing was lost: it is admitted once the holder ends
        self.assertEqual(order.read_text().split(), ["big"])

    def test_without_a_merge_guard_nothing_changes(self):
        order, budget = self.root / "order", ("--mem-budget-mib", "1024")
        holder, _ = self.start_holder(*budget)
        waiters = [self.start_waiter(f"normal-{i}", order, *budget)[0] for i in (1, 2, 3)]
        holder.send_signal(signal.SIGTERM)
        self.wait_holder(holder)
        self.finish(*waiters)
        self.assertEqual(sorted(order.read_text().split()), ["normal-1", "normal-2", "normal-3"])
        self.assertFalse(self.tickets.exists())  # no merge guard, no queue state
        code, evidence = self.attempt(cwd=self.worktree("later"))
        self.assertEqual((code, evidence["admission"]["priority"]), (0, "normal"))

    def test_a_small_guard_backfills_beside_a_waiting_head(self):
        # Budget 3 GiB: the holder takes one slot; the big head (weight 3) waits and, early in its
        # ramp, keeps one slot. The small guard runs in the third; the head follows the holder.
        order, budget = self.root / "order", ("--mem-budget-mib", "3072")
        holder, _ = self.start_holder(*budget)
        big, _ = self.start_waiter("big", order, *budget, "--rss-mib", "3000", "--backfill-ramp", "600")
        code, evidence = self.attempt(*budget, "--lock-wait", "5", cwd=self.worktree("small"))
        self.assertEqual((code, evidence["outcome"]), (0, "success"))
        self.assertTrue(evidence["admission"]["backfilled"])
        self.assertIsNone(big.poll())
        holder.send_signal(signal.SIGTERM)
        self.wait_holder(holder)
        self.finish(big)
        self.assertEqual(order.read_text().split(), ["big"])
        self.assertEqual(os.listdir(Path(str(self.root / "shared.lock") + ".d") / "heads"), [])

    def test_a_head_past_its_ramp_keeps_every_free_slot(self):
        budget = ("--mem-budget-mib", "3072")
        holder, _ = self.start_holder(*budget)
        big, _ = self.start_waiter("big", self.root / "order", *budget, "--rss-mib", "3000",
                                   "--backfill-ramp", "0")
        code, evidence = self.attempt(*budget, "--lock-wait", "2", cwd=self.worktree("small"))
        self.assertEqual((code, evidence["outcome"]), (75, "lock_busy"))
        self.assertFalse(evidence["admission"]["backfilled"])
        holder.send_signal(signal.SIGTERM)
        self.wait_holder(holder)
        self.finish(big)

    def stand_in_head(self, content, enter=None):
        """A queue head (stand-in): it holds the queue and publishes `content` in `heads/`, until
        the test ends (or what `enter` belongs to closes)."""
        enter = enter or self.enterContext
        directory = Path(str(self.root / "shared.lock") + ".d")
        directory.mkdir(parents=True, exist_ok=True)
        queue = enter((directory / "queue").open("a"))
        fcntl.flock(queue, fcntl.LOCK_EX)
        enter(guard.publish_entry(directory / "heads", "1-1", content, lambda path: path.open("a")))

    def test_backfill_leaves_the_heads_unmet_reservation_free(self):
        self.stand_in_head({"pid": os.getpid(), "unmet": 1, "need": 3})
        code, _ = self.attempt("--mem-budget-mib", "1024", "--lock-wait", "2", cwd=self.worktree("a"))
        self.assertEqual(code, 75)  # one free slot: the head's
        code, evidence = self.attempt("--mem-budget-mib", "2048", "--lock-wait", "2", cwd=self.worktree("b"))
        self.assertEqual(code, 0)  # two: one for the head, one for the backfill
        self.assertTrue(evidence["admission"]["backfilled"])
        self.assertEqual(guard.free_mib(self.root / "shared.lock", 2048), 1024)  # the head's reserved slot

    def test_free_slots_that_admit_the_head_go_to_it(self):
        self.stand_in_head({"pid": os.getpid(), "unmet": 0, "need": 2})
        code, evidence = self.attempt("--mem-budget-mib", "2048", "--lock-wait", "2", cwd=self.worktree("a"))
        self.assertEqual(code, 75)
        self.assertFalse(evidence["admission"]["backfilled"])
        code, _ = self.attempt("--mem-budget-mib", "3072", "--lock-wait", "2", cwd=self.worktree("b"))
        self.assertEqual(code, 75)  # three free still admit the head (2) first

    def test_a_larger_budget_backfills_beyond_the_heads_capacity(self):
        # The head (2 slots, past its ramp) lacks 2 and would take every free slot below its
        # capacity; a guard started with a larger budget runs in the slots beyond it, never below.
        self.stand_in_head({"pid": os.getpid(), "unmet": 2, "need": 2, "capacity": 2})
        code, evidence = self.attempt("--mem-budget-mib", "3072", "--lock-wait", "2", cwd=self.worktree("a"))
        self.assertEqual((code, evidence["admission"]["backfilled"]), (0, True))
        code, _ = self.attempt("--mem-budget-mib", "3072", "--rss-mib", "2048", "--lock-wait", "1.5",
                               cwd=self.worktree("b"))
        self.assertEqual(code, 75)  # one slot beyond the head's capacity: too few for two
        code, _ = self.attempt("--mem-budget-mib", "2048", "--lock-wait", "1.5", cwd=self.worktree("c"))
        self.assertEqual(code, 75)  # the head's own budget: nothing beyond it
        with contextlib.ExitStack() as stack:  # a second head without a capacity: fail closed
            enter = stack.enter_context
            directory = Path(str(self.root / "shared.lock") + ".d")
            enter(guard.publish_entry(directory / "heads", "1-2", {"pid": os.getpid(), "unmet": 0, "need": 2},
                                      lambda path: path.open("a")))
            code, _ = self.attempt("--mem-budget-mib", "3072", "--lock-wait", "1.5", cwd=self.worktree("d"))
            self.assertEqual(code, 75)

    def test_a_head_entry_of_another_shape_gets_no_backfill(self):
        for content in ({"unmet": "x", "need": 3}, {"unmet": 1}, {"unmet": 2, "need": 1}, {"unmet": None, "need": 3}):
            with self.subTest(content=content), contextlib.ExitStack() as stack:
                self.stand_in_head(content, stack.enter_context)
                code, evidence = self.attempt("--mem-budget-mib", "4096", "--lock-wait", "1.5",
                                              cwd=self.worktree("a"))
                self.assertEqual((code, evidence["outcome"]), (75, "lock_busy"))

    def test_backfill_counts_the_wait_behind_the_previous_head(self):
        queued = self.admission("--backfill-ramp", "100", "--lock-wait", "200", rss="8192")
        take = queued.takes_queue
        now = 1000.0

        def delayed(queue):
            nonlocal now
            if now == 1000.0:
                now += 80
                return False
            self.assertTrue(take(queue))
            return True

        with mock.patch.object(guard.time, "monotonic", lambda: now), \
                mock.patch.object(queued, "announce"), \
                mock.patch.object(queued, "takes_queue", delayed):
            self.assertIsNone(queued.acquire([False]))
            self.assertEqual(queued.reservation(now - queued.ramp_start), 7)

    def test_the_backfill_ramp(self):
        for value in ("-1", "inf", "nan"):
            with self.subTest(value=value), self.assertRaises(SystemExit), \
                    contextlib.redirect_stderr(io.StringIO()):
                guard.parse_args(["--report", "r", "--log", "l", "--backfill-ramp", value, "--", "true"])
        a = guard.parse_args(["--report", "r", "--log", "l", "--rss-mib", "4096", "--backfill-ramp", "100",
                              "--mem-budget-mib", "8192", "--lock", str(self.root / "shared.lock"), "--", "true"])
        self.assertEqual(a.backfill_ramp, 100)
        admission = guard.Admission(a)
        self.assertEqual([admission.reservation(w) for w in (0, 1, 25, 50, 99, 100, 1000)], [0, 1, 1, 2, 4, 4, 4])
        a.backfill_ramp = 0
        self.assertEqual(admission.reservation(0), 4)

    def test_no_backfill_behind_a_merge_ticket(self):
        order, budget = self.root / "order", ("--mem-budget-mib", "3072")
        holder, _ = self.start_holder(*budget)
        merge, _ = self.start_waiter("merge", order, *budget, "--rss-mib", "3000", "--priority", "merge")
        code, evidence = self.attempt(*budget, "--lock-wait", "2", cwd=self.worktree("small"))
        self.assertEqual((code, evidence["outcome"]), (75, "lock_busy"))
        holder.send_signal(signal.SIGTERM)
        self.wait_holder(holder)
        self.finish(merge)

    def test_normal_guards_wait_for_a_live_merge_ticket_and_ignore_a_dead_one(self):
        self.tickets.mkdir(parents=True)
        ticket = self.tickets / "00000000000000000001-1"
        with ticket.open("a") as owner:
            fcntl.flock(owner, fcntl.LOCK_EX)  # a merge guard waiting for admission
            code, _ = self.attempt(cwd=self.worktree("normal"))
            self.assertEqual(code, 75)
        self.assertTrue(ticket.exists())  # its guard has died: nothing holds the ticket
        code, _ = self.attempt(cwd=self.worktree("normal"))
        self.assertEqual(code, 0)
        self.assertFalse(ticket.exists())

    def test_merge_priority_keeps_one_build_per_workspace(self):
        budget = ("--mem-budget-mib", "8192")
        self.start_holder(*budget)
        code, evidence = self.attempt(*budget, "--priority", "merge")  # the holder's workspace
        self.assertEqual((code, evidence["outcome"]), (75, "lock_busy"))
        waiter, err = self.start_waiter("same-workspace", self.root / "order", *budget, "--priority", "merge",
                                        cwd=self.root)
        self.assertIn("merge priority", err.read_text())
        # Waiting for its workspace it holds no place in the queue: others are admitted meanwhile.
        code, _ = self.attempt(*budget, "--lock-wait", "2", cwd=self.worktree("other"))
        self.assertEqual(code, 0)
        self.assertIsNone(waiter.poll())
        self.assertFalse(self.tickets.exists() and os.listdir(self.tickets))

    def test_a_queued_exclusive_guard_drains_running_workloads_then_runs_alone(self):
        # The budget admits every guard here at once: only the drain makes them wait.
        order, budget = self.root / "order", ("--mem-budget-mib", "8192")
        holder, _ = self.start_holder(*budget)
        exclusive, err = self.start_waiter("exclusive", order, *budget, "--exclusive", "--priority", "merge")
        self.assertIn("exclusive priority", err.read_text())
        code, evidence = self.attempt(*budget, "--lock-wait", "1", cwd=self.worktree("late"))
        self.assertEqual((code, evidence["outcome"]), (75, "lock_busy"))  # no new admission meanwhile
        normal, err = self.start_waiter("normal", order, *budget)
        self.assertIn("0 merge, 1 exclusive and 0 lifeline guard(s) queued", err.read_text())
        self.assertIsNone(holder.poll())  # the running workload is not preempted
        self.assertIsNone(exclusive.poll())
        holder.send_signal(signal.SIGTERM)
        self.wait_holder(holder)
        self.finish(exclusive, normal)
        self.assertEqual(order.read_text().split(), ["exclusive", "normal"])
        self.assertEqual(os.listdir(self.tickets), [])

    def test_merge_and_exclusive_guards_are_served_in_arrival_order(self):
        # One slot: every guard waits for the holder, then the tickets go first come, first served.
        order, budget = self.root / "order", ("--mem-budget-mib", "1024")
        holder, _ = self.start_holder(*budget)
        guards = [self.start_waiter("merge-1", order, *budget, "--priority", "merge")[0],
                  self.start_waiter("exclusive-1", order, *budget, "--exclusive")[0],
                  self.start_waiter("merge-2", order, *budget, "--priority", "merge")[0],
                  self.start_waiter("normal", order, *budget)[0],
                  self.start_waiter("exclusive-2", order, *budget, "--exclusive")[0]]
        holder.send_signal(signal.SIGTERM)
        self.wait_holder(holder)
        self.finish(*guards)
        self.assertEqual(order.read_text().split(), ["merge-1", "exclusive-1", "merge-2", "exclusive-2", "normal"])

    def test_the_ticket_of_a_dead_exclusive_guard_expires(self):
        budget = ("--mem-budget-mib", "8192")
        holder, _ = self.start_holder(*budget)
        exclusive, _ = self.start_waiter("exclusive", self.root / "order", *budget, "--exclusive")
        code, _ = self.attempt(*budget, cwd=self.worktree("normal"))
        self.assertEqual(code, 75)
        exclusive.kill()  # no cleanup runs: the ticket file stays, but nothing holds it
        exclusive.communicate(timeout=12)
        self.assertEqual(len(os.listdir(self.tickets)), 1)
        code, _ = self.attempt(*budget, cwd=self.worktree("normal"))
        self.assertEqual(code, 0)
        self.assertEqual(os.listdir(self.tickets), [])
        self.assertIsNone(holder.poll())

    def test_a_normal_guard_arriving_later_is_admitted_before_a_background_one(self):
        order, budget = self.root / "order", ("--mem-budget-mib", "1024")
        holder, _ = self.start_holder(*budget)
        background, err = self.start_waiter("background", order, *budget, "--priority", "background")
        self.assertIn("background priority", err.read_text())
        normal, _ = self.start_waiter("normal", order, *budget)
        holder.send_signal(signal.SIGTERM)
        self.wait_holder(holder)
        self.finish(normal, background)
        self.assertEqual(order.read_text().split(), ["normal", "background"])
        self.assertFalse(self.tickets.exists() and os.listdir(self.tickets))

    def test_a_waiting_background_guard_holds_no_slot(self):
        # Budget 2 GiB: the holder takes one slot, the background guard (weight 2) waits for both.
        # A normal guard of weight 1 is admitted at once, as the queue head (no backfill): the
        # background guard keeps neither the queue nor a slot while it waits.
        order, budget = self.root / "order", ("--mem-budget-mib", "2048")
        holder, _ = self.start_holder(*budget)
        background, _ = self.start_waiter("background", order, *budget, "--rss-mib", "2000",
                                          "--priority", "background")
        code, evidence = self.attempt(*budget, "--lock-wait", "2", cwd=self.worktree("normal"))
        self.assertEqual((code, evidence["admission"]["backfilled"]), (0, False))
        self.assertIsNone(background.poll())
        holder.send_signal(signal.SIGTERM)
        self.wait_holder(holder)
        self.finish(background)
        self.assertEqual(order.read_text().split(), ["background"])

    def test_a_background_guard_waits_for_a_head_a_ticket_and_a_waiting_guard(self):
        budget = ("--mem-budget-mib", "4096", "--priority", "background", "--lock-wait", "2")
        directory = Path(str(self.root / "shared.lock") + ".d")
        with contextlib.ExitStack() as stack:
            self.stand_in_head({"pid": os.getpid(), "unmet": 0, "need": 1}, stack.enter_context)
            code, evidence = self.attempt(*budget, cwd=self.worktree("behind-head"))
            self.assertEqual((code, evidence["outcome"]), (75, "lock_busy"))  # free slots, but a head
        for registry in ("merge", "waiting"):  # a merge guard; a normal guard between two heads
            with self.subTest(registry=registry), \
                    guard.publish_entry(directory / registry, "00000000000000000001-1", {}, lambda p: p.open("a")):
                code, _ = self.attempt(*budget, cwd=self.worktree("behind-" + registry))
                self.assertEqual(code, 75)
        code, evidence = self.attempt(*budget, cwd=self.worktree("alone"))
        self.assertEqual((code, evidence["admission"]["priority"]), (0, "background"))
        self.assertEqual(os.listdir(directory / "waiting"), [])  # the dead entry went too

    def test_a_waiting_background_guard_holds_no_workspace(self):
        budget = ("--mem-budget-mib", "1024")
        holder, _ = self.start_holder(*budget)  # takes the only slot
        background, _ = self.start_waiter("background", self.root / "order", *budget, "--priority", "background",
                                          cwd=self.worktree("shared"))
        # Had the background guard taken the workspace, the normal one would wait for it.
        normal, _ = self.start_waiter("normal", self.root / "order", *budget, cwd=self.worktree("shared"))
        holder.send_signal(signal.SIGTERM)
        self.wait_holder(holder)
        self.finish(normal, background)
        self.assertEqual((self.root / "order").read_text().split(), ["normal", "background"])

    def test_priority_comes_from_the_environment_or_the_option(self):
        def priority(*options):
            return guard.parse_args(["--report", "r.json", "--log", "l.log", *options, "--", "true"]).priority
        with mock.patch.dict(os.environ, {"AIR2LEAN_GUARD_PRIORITY": "merge"}):
            self.assertEqual(priority(), "merge")
            self.assertEqual(priority("--priority", "normal"), "normal")
            part = ("--sub-admission", "--charge-mib", "1024")
            self.assertEqual(priority(*part), "normal")
            self.assertEqual(priority(*part, "--priority", "merge"), "merge")
        with mock.patch.dict(os.environ, {"AIR2LEAN_GUARD_PRIORITY": "background"}):
            self.assertEqual(priority(*part), "background")
        with mock.patch.dict(os.environ, {"AIR2LEAN_GUARD_PRIORITY": "merge"}):
            result, report, _ = self.run_guard("pass")  # the guard process inherits the variable
            self.assertEqual((result.returncode, report["admission"]["priority"]), (0, "merge"))
        with mock.patch.dict(os.environ, {"AIR2LEAN_GUARD_PRIORITY": ""}):
            self.assertEqual(priority(), "normal")
        with mock.patch.dict(os.environ, {"AIR2LEAN_GUARD_PRIORITY": "urgent"}), \
                mock.patch("sys.stderr"), self.assertRaises(SystemExit):
            priority()

    def test_budget_comes_from_the_environment(self):
        with mock.patch.dict(os.environ, {"AIR2LEAN_BUILD_MEM_MIB": "2048"}):
            a = guard.parse_args(["--report", "r.json", "--log", "l.log", "--", "true"])
        self.assertEqual(a.mem_budget_mib, 2048)
        with mock.patch.dict(os.environ, {"AIR2LEAN_BUILD_MEM_MIB": "-1"}), self.assertRaises(SystemExit):
            guard.parse_args(["--report", "r.json", "--log", "l.log", "--", "true"])

    # Usage-aware charge (build-guard.py's docstring). /proc/meminfo and the cgroup limit are
    # mocked: the policy is the same on every host, only its MemAvailable source is Linux's.
    def admission(self, *options, budget="8192", rss="6000"):
        cgroup = mock.patch.object(guard, "cgroup_limited", return_value=False)
        cgroup.start()
        self.addCleanup(cgroup.stop)
        a = guard.parse_args(["--cwd", str(self.root), "--lock", str(self.root / "shared.lock"),
                              "--report", "r.json", "--log", "l.log", "--mem-budget-mib", budget,
                              "--rss-mib", rss, "--lock-wait", "1", *options, "--", "lake", "build"])
        admission = guard.Admission(a)
        admission.directory.mkdir(parents=True, exist_ok=True)
        self.addCleanup(admission.release)
        return admission

    def history(self, admission, *runs):
        admission.history.parent.mkdir(exist_ok=True)
        admission.history.write_text(json.dumps([{"outcome": outcome, "peak_mib": peak} for outcome, peak in runs]))

    def test_overcommit_charges_the_measured_need_after_two_successes(self):
        self.assertEqual(guard.history_charge([{"outcome": "success", "peak_mib": 2000}], 6000),
                         (6000, "fewer than 2 recent successes"))
        runs = [{"outcome": "success", "peak_mib": 1000}, {"outcome": "child_failed", "peak_mib": 5000},
                {"outcome": "success", "peak_mib": 2000}]
        self.assertEqual(guard.history_charge(runs, 6000), (2600, None))  # 1.3 x the largest success
        self.assertEqual(guard.history_charge(runs, 2048), (2048, None))  # never above --rss-mib
        tiny = [{"outcome": "success", "peak_mib": 10}] * 2
        self.assertEqual(guard.history_charge(tiny, 6000), (guard.SLOT_MIB, None))  # at least one slot
        admission = self.admission()
        self.history(admission, ("success", 1000), ("success", 2000))
        with mock.patch.object(guard, "mem_available_mib", return_value=6000):
            admission.plan()
        self.assertEqual((admission.declared, admission.weight), (6, 3))
        self.assertEqual(admission.evidence()["charge_mib"], 2600)

    def test_overcommit_falls_back_to_the_declared_limit_after_a_limit_hit(self):
        oom = {"outcome": "child_failed", "exit_code": guard.KILLED, "peak_mib": 900}
        for unsafe in [{"outcome": outcome, "peak_mib": 6100} for outcome in guard.UNSAFE_OUTCOMES] + [oom]:
            admission = self.admission()
            ok = {"outcome": "success", "peak_mib": 1000}
            admission.history.parent.mkdir(exist_ok=True)
            admission.history.write_text(json.dumps([ok, unsafe, ok, ok]))
            with mock.patch.object(guard, "mem_available_mib", return_value=6000):
                admission.plan()
            self.assertEqual(admission.weight, admission.declared)
            self.assertIn("hit its limit", admission.evidence()["why_declared"])
        # It ages out: after HISTORY_RUNS later runs the command is charged its need again.
        self.history(admission, ("rss_limit", 6100), *[("success", 1000)] * guard.HISTORY_RUNS)
        with mock.patch.object(guard, "mem_available_mib", return_value=6000):
            admission.plan()
        self.assertEqual(admission.weight, 2)
        # Entries that are not runs (a damaged file) are skipped, not fatal.
        admission.history.write_text(json.dumps([1, None, "x", {"outcome": "success", "peak_mib": 1000}]))
        self.assertEqual(guard.history_charge(admission.runs(), 6000), (6000, "fewer than 2 recent successes"))

    def test_recorded_runs_feed_the_next_charge(self):
        admission = self.admission()
        for peak in (900, 1500):
            admission.record({"started_utc": "t", "outcome": "success", "exit_code": 0, "samples": 3,
                              "peak_sampled_rss_kib": peak * 1024})
        admission.record({"started_utc": "t", "outcome": "cancelled", "exit_code": 143, "samples": 0,
                          "peak_sampled_rss_kib": 0})
        self.assertEqual([(run["outcome"], run["peak_mib"]) for run in admission.runs()],
                         [("success", 900), ("success", 1500), ("cancelled", None)])
        # One key for every checkout of the command, another for another directory in the checkout.
        one, two, sub = (self.admission("--cwd", str(self.root / path)).a for path in ("w1", "w2", "w1/tests"))
        self.assertEqual(guard.command_key(one, one.cwd), guard.command_key(two, two.cwd))
        self.assertNotEqual(guard.command_key(one, one.cwd), guard.command_key(sub, one.cwd))
        other = self.admission()  # the same command in the same workspace shares the history
        with mock.patch.object(guard, "mem_available_mib", return_value=6000):
            other.plan()
        self.assertEqual(other.weight, 2)  # ceil(1.3 x 1500) = 1950 MiB

    def test_macos_and_opted_out_guards_are_never_overcommitted(self):
        cases = (((), None, False, "not Linux"), (("--no-overcommit",), 6000, False, "--no-overcommit"),
                 (("--exclusive",), 6000, False, "--exclusive"), (("--lock-wait", "0"), 6000, False, "--lock-wait 0"),
                 ((), 6000, True, "cgroup"))
        for options, available, limited, why in cases:
            admission = self.admission(*options)
            self.history(admission, ("success", 1000), ("success", 1000))
            with mock.patch.object(guard, "mem_available_mib", return_value=available), \
                    mock.patch.object(guard, "cgroup_limited", return_value=limited):
                admission.plan()
            self.assertEqual(admission.weight, admission.declared)
            self.assertIn(why, admission.evidence()["why_declared"])
            self.assertFalse(admission.evidence()["overcommit"])

    def test_declared_limits_stay_within_the_bound(self):
        # 8 slots: the registered excess may reach 4 (declared limits <= 1.5 x budget, as held
        # slots never exceed the budget), whatever runs at its declared charge besides.
        admission = self.admission(rss="4096")
        admission.weight = 1
        self.assertTrue(admission.within_bound())  # excess 3 <= 4
        other = self.admission()
        guard.publish_entry(other.running, "00000000000000000001-1", {"excess_slots": 3}, other.open)
        self.assertFalse(admission.within_bound())  # 3 + 3 > 4
        other.release()  # its guard ended: the entry no longer counts
        self.assertTrue(admission.within_bound())

    @unittest.skipIf(guard.mem_available_mib() is None or guard.cgroup_limited(), "never overcommitted here")
    def test_a_repeated_command_is_admitted_at_its_measured_need(self):
        options = ("--mem-budget-mib", "8192", "--rss-mib", "4096", "--lock-wait", "5")
        reports = [self.run_guard("import time; time.sleep(0.1)", *options)[1] for _ in range(3)]
        self.assertEqual([report["admission"]["weight"] for report in reports], [4, 4, 1])
        self.assertEqual([report["admission"]["overcommit"] for report in reports], [False, False, True])
        self.assertEqual(reports[2]["budget"]["rss_mib"], 4096)  # the limit stays the declared one
        self.assertEqual(os.listdir(self.root / "shared.lock.d/running"), [])  # gone with its guard

    def test_the_backstop_preempts_only_the_youngest_overcommitted_workload(self):
        older, younger, declared = self.admission(), self.admission(), self.admission()
        for admission in (older, younger):
            admission.weight = 2
            admission.register()
        low, high = guard.backstop_mib() - 1, guard.backstop_mib()

        def preempt(admission):
            admission.next_backstop_check = 0.0  # MemAvailable is read at most once a second
            return admission.preempt()
        with mock.patch.object(guard, "mem_available_mib", return_value=high):
            self.assertFalse(preempt(younger))
        with mock.patch.object(guard, "mem_available_mib", return_value=low):
            self.assertFalse(preempt(declared))  # it holds its declared slots
            self.assertFalse(preempt(older))
            self.assertTrue(preempt(younger))
            self.assertEqual(len(os.listdir(younger.running)), 1)  # it left the registry at once
            self.assertFalse(preempt(older))  # now the youngest, but within the hold-off
            (older.directory / "preempted").write_text("0")
            self.assertTrue(preempt(older))

    def test_waiting_for_lock_can_be_cancelled_without_spawning(self):
        with (self.root / "shared.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            marker = self.root / "must-not-run"
            args, path, _ = self.command(f'open({str(marker)!r}, "w").close()', "--lock-wait", "20")
            a = guard.parse_args(args[2:])
            with mock.patch.object(guard.time, "sleep", side_effect=lambda _: os.kill(os.getpid(), signal.SIGINT)):
                report = guard.run(a)
            self.assertEqual(report["exit_code"], 130)
            self.assertFalse(marker.exists())
            self.assertEqual(json.loads(path.read_text())["outcome"], "cancelled")

    def test_orphaned_group_is_stopped(self):
        pidfile = self.root / "orphan"
        source = f'''
import os, time
pid = os.fork()
if pid == 0:
    fixture_pause()
else:
    open({str(pidfile)!r}, 'w').write(str(pid))
'''
        result, report, _ = self.run_guard(source)
        self.assertEqual((result.returncode, report["outcome"]), (71, "orphaned_children"))
        self.assertFalse(self.live(int(pidfile.read_text())))

    def test_observed_detached_descendant_is_stopped(self):
        pidfile = self.root / "detached"
        source = f'''
import os, time
pid = os.fork()
if pid == 0:
    os.setsid()
    fixture_pause()
else:
    open({str(pidfile)!r}, 'w').write(str(pid))
    fixture_pause()
'''
        result, report, _ = self.run_guard(source, "--timeout", "0.4")
        self.assertEqual((result.returncode, report["outcome"]), (124, "timeout"))
        self.assertFalse(self.live(int(pidfile.read_text())))

    def test_observer_failure_cleans_group(self):
        args, _, _ = self.command("fixture_pause()", "--grace", "0.02")
        a = guard.parse_args(args[2:])
        with mock.patch.object(guard, "processes", side_effect=RuntimeError("ps failed")):
            report = guard.run(a)
        self.assertEqual(report["exit_code"], 70)
        self.assertEqual(report["outcome"], "cleanup_failed")
        self.assertTrue(report["drain_incomplete"])
        self.assertTrue(report["log_truncated"])

    def run_with_hung_ps(self, source, *options):
        bin_dir = self.root / "fakebin"
        bin_dir.mkdir(exist_ok=True)
        script = bin_dir / "ps"
        script.write_text(f"#!{sys.executable}\nimport time\ntime.sleep(30)\n")
        script.chmod(0o755)
        args, report, log = self.command(source, *options)
        env = {**os.environ, "PATH": f"{bin_dir}{os.pathsep}{os.environ['PATH']}"}
        subprocess.run(args, capture_output=True, text=True, timeout=25, env=env)
        return json.loads(report.read_text())

    def test_one_slow_ps_sample_does_not_abort_the_build(self):
        # Inject exactly one timeout. Subsequent samples run real ps with
        # the guard's normal deadline, even when other builds saturate the host.
        released = self.root / "sampled"
        args, _, _ = self.command(
            f"import os, time\nwhile not os.path.exists({str(released)!r}): time.sleep(0.02)",
            "--timeout", "30")
        real = guard.processes
        first = True

        def sample(timeout):
            nonlocal first
            if first:
                first = False
                raise subprocess.TimeoutExpired("ps", timeout)
            rows = real(timeout)
            released.touch()
            return rows

        with mock.patch.object(guard, "processes", side_effect=sample):
            report = guard.run(guard.parse_args(args[2:]))
        self.assertEqual((report["exit_code"], report["outcome"]), (0, "success"))
        self.assertEqual(report["failed_samples"], 1)
        self.assertGreater(report["samples"], 0)

    def test_ps_that_keeps_timing_out_aborts_after_the_stale_window(self):
        started = time.monotonic()
        report = self.run_with_hung_ps("fixture_pause()",
                                      "--ps-timeout", "0.2", "--sample-stale", "1", "--timeout", "20")
        self.assertEqual(report["samples"], 0)
        self.assertGreater(report["failed_samples"], 1)
        self.assertEqual(report["exit_code"], 70)
        self.assertIn("no process sample", report["error"])
        self.assertLess(time.monotonic() - started, 20)

    def test_sampler_keeps_failing_inside_window_then_raises(self):
        sampler = guard.Sampler(0.1, 0.3)
        timeout = subprocess.TimeoutExpired("ps", 0.1)
        with mock.patch.object(guard, "processes", side_effect=timeout):
            self.assertIsNone(sampler.sample())
            time.sleep(0.35)
            with self.assertRaises(RuntimeError):
                sampler.sample()

    def test_sequential_zig_flags_and_invocation_count(self):
        names = {"zig"}
        self.assertEqual(guard.sequential_command(["zig", "build", "test"], names),
                         ["zig", "build", "-j1", "test"])
        for command in (["zig", "build", "-j2"], ["zig", "build", "-j", "2"],
                        ["zig", "build", "-j"], ["zig", "build", "@options"]):
            with self.assertRaises(ValueError):
                guard.sequential_command(command, names)
        # `zig build` (1) runs its compilers (2, 3, 4) below its build runner (10).
        rows = {1: {"parent": 0, "name": "zig"}, 10: {"parent": 1, "name": "build"},
                2: {"parent": 10, "name": "zig"}}
        self.assertFalse(guard.parallel_zig(rows, {1, 10, 2}, names))
        rows[3] = {"parent": 10, "name": "zig"}
        self.assertTrue(guard.parallel_zig(rows, {1, 10, 2, 3}, names))
        self.assertFalse(guard.parallel_zig(rows, {1, 10, 2, 3}, names, jobs=2))
        rows[4] = {"parent": 10, "name": "zig"}
        self.assertTrue(guard.parallel_zig(rows, {1, 10, 2, 3, 4}, names, jobs=2))
        self.assertFalse(guard.parallel_zig(rows, {1, 10, 2, 3, 4}, names, jobs=3))
        # A cold libc build under it: compiler 2's `zig clang` children are part of compiler 2.
        for pid in (20, 21, 22, 23):
            rows[pid] = {"parent": 2, "name": "zig"}
        tree = {1, 10, 2, 3, 4, 20, 21, 22, 23}
        self.assertFalse(guard.parallel_zig(rows, tree, names, jobs=3))
        self.assertTrue(guard.parallel_zig(rows, tree, names, jobs=2))
        # A non-Zig process below a clang child that runs a compiler (40): compiler 2 supervises
        # it, so 40 counts instead of 2.
        rows[41] = {"parent": 20, "name": "sh"}
        rows[40] = {"parent": 41, "name": "zig"}
        self.assertFalse(guard.parallel_zig(rows, tree | {40, 41}, names, jobs=3))  # 3, 4 and 40
        rows[5] = {"parent": 10, "name": "zig"}
        self.assertTrue(guard.parallel_zig(rows, tree | {40, 41, 5}, names, jobs=3))

        def tree_of(edges, name="zig"):  # {pid: parent pid} of Zig processes, others as given
            return {pid: {"parent": parent, "name": name} for pid, parent in edges.items()}

        # One `zig build-exe ... -lc` (30) with its clang children: one invocation. So is a Zig
        # process with direct Zig children (Zig starts several compilers only through a runner).
        single = tree_of({30: 0, 31: 30, 32: 30, 33: 30})
        self.assertFalse(guard.parallel_zig(single, set(single), names))
        # 0.17: `zig build` execs into its runner `maker`; its compilers (with clang children) each count.
        maker = {50: {"parent": 0, "name": "maker"}, **tree_of({51: 50, 52: 50, 53: 51, 54: 51})}
        self.assertTrue(guard.parallel_zig(maker, set(maker), names))
        self.assertFalse(guard.parallel_zig(maker, set(maker), names, jobs=2))
        # Truncated comm: aliases sharing the 15-byte prefix count as the configured name.
        alias = "zig-very-long-configured-alias"
        aliased = {60: {"parent": 0, "name": "driver"}, **tree_of({61: 60, 62: 60}, alias[:15])}
        self.assertTrue(guard.parallel_zig(aliased, set(aliased), {alias}))
        self.assertEqual(guard.sequential_command(["zig", "build", "--prefix", "-j1"], names),
                         ["zig", "build", "-j1", "--prefix", "-j1"])
        self.assertEqual(guard.sequential_command(["zig", "build", "run", "--", "-j1", "-j2"], names),
                         ["zig", "build", "-j1", "run", "--", "-j1", "-j2"])
        with self.assertRaises(ValueError):
            guard.sequential_command(["zig", "build", "--prefix", "-j1", "-j2"], names)

    def test_observed_pid_reuse_is_not_owned(self):
        tree = guard.Tree(10)
        first = {10: {"parent": 1, "group": 10, "start": "old"},
                 11: {"parent": 10, "group": 11, "start": "old"}}
        self.assertEqual(tree.owned(first), {10, 11})
        reused = {11: {"parent": 1, "group": 11, "start": "new"}}
        self.assertEqual(tree.owned(reused), set())

    def test_relative_tool_provenance_uses_workload_directory(self):
        tool = self.root / "bin" / "tool"
        tool.parent.mkdir()
        tool.write_text("unused mock file")
        tool.chmod(0o755)
        self.assertEqual(guard.executable("bin/tool", self.root), str(tool))

    def test_input_and_output_hashes(self):
        source = self.root / "input"
        source.write_text("small fixture")
        result, report, _ = self.run_guard('open("output", "w").write("generated fixture")',
                                            "--input", "input", "--output", "output", "--cache", "warm",
                                            "--phase", "emit")
        self.assertEqual(result.returncode, 0)
        self.assertEqual(report["inputs"][0]["sha256"], guard.digest(source))
        self.assertEqual(report["outputs"][0]["bytes"], len("generated fixture"))
        self.assertEqual(report["cache_label"], "warm")
        self.assertEqual(report["phase"], "emit")

    def test_invalid_evidence_alias_and_nonfinite_limits(self):
        lock = self.root / "lock"
        lock.touch()
        alias = self.root / "alias"
        os.link(lock, alias)
        base = ["--lock", str(lock), "--log", str(alias), "--report", str(self.root / "report"), "--", "mock"]
        with mock.patch("sys.stderr"):
            with self.assertRaises(SystemExit) as error:
                guard.parse_args(base)
            self.assertEqual(error.exception.code, 2)
            for limit in ("nan", "inf", "0", "-1"):
                with self.assertRaises(SystemExit):
                    guard.parse_args(["--timeout", limit, *base])

    def test_special_files_cannot_block_evidence_or_lock_setup(self):
        fifo = self.root / "fifo"
        os.mkfifo(fifo)
        self.assertEqual(guard.file_evidence(fifo)["unavailable"], "not a regular file")
        with mock.patch("sys.stderr"):
            with self.assertRaises(SystemExit):
                guard.parse_args(["--lock", str(fifo), "--log", str(self.root / "log"),
                                  "--report", str(self.root / "report"), "--", "mock"])

    def test_fingerprints_are_collected_after_the_waiting_lock_is_acquired(self):
        fixture = self.root / "input"
        fixture.write_text("before")
        args, _, _ = self.command("pass", "--input", "input", "--lock-wait", "2")
        a = guard.parse_args(args[2:])
        original_flock = fcntl.flock
        original_evidence = guard.file_evidence
        with a.lock.open("a") as owner:
            original_flock(owner, fcntl.LOCK_EX)
            acquired = [False]
            def finish_previous(_duration):
                fixture.write_text("after")
                original_flock(owner, fcntl.LOCK_UN)
                acquired[0] = True
            def evidence(*args, **kwargs):
                self.assertTrue(acquired[0])
                return original_evidence(*args, **kwargs)
            with mock.patch.object(guard.time, "sleep", side_effect=finish_previous), \
                    mock.patch.object(guard, "file_evidence", side_effect=evidence), \
                    mock.patch.object(guard, "revision", side_effect=lambda _: {"head": "after"} if acquired[0] else self.fail("early revision")):
                report = guard.run(a)
        self.assertEqual(report["exit_code"], 0)
        self.assertEqual(report["inputs"][0]["sha256"], guard.digest(fixture))
        self.assertEqual(report["revision"]["head"], "after")

    def test_fingerprint_cache_keeps_duplicate_entries_and_fresh_outputs(self):
        fixture = self.root / "input"
        fixture.write_text("before")
        alias = self.root / "alias"
        os.link(fixture, alias)
        args, _, _ = self.command('open("input", "w").write("after")', "--input", "input",
                                  "--input", "alias", "--output", "input", "--tool", sys.executable)
        with mock.patch.object(guard, "digest", wraps=guard.digest) as digests:
            report = guard.run(guard.parse_args(args[2:]))
        self.assertEqual(report["exit_code"], 0)
        fixture_calls = [call for call in digests.call_args_list if Path(call.args[0]).resolve() in (fixture, alias)]
        python_calls = [call for call in digests.call_args_list if Path(call.args[0]).resolve() == Path(sys.executable).resolve()]
        self.assertEqual(len(fixture_calls), 2)  # initial inode once, post-execution output once
        self.assertEqual(len(python_calls), 1)
        self.assertEqual([item["path"] for item in report["inputs"]], [str(fixture), str(alias)])
        self.assertEqual(report["inputs"][0]["sha256"], report["inputs"][1]["sha256"])
        self.assertNotEqual(report["inputs"][0]["sha256"], report["outputs"][0]["sha256"])

    def test_cleanup_fallback_signals_after_leader_exit_without_reaping(self):
        pidfile = self.root / "survivor"
        source = f'''
import os, signal, time
signal.signal(signal.SIGTERM, signal.SIG_IGN)
pid = os.fork()
if pid == 0:
    fixture_pause()
    os._exit(0)
open({str(pidfile)!r}, 'w').write(str(pid))
os._exit(0)
'''
        source = self.fixture_source(source)
        started = time.monotonic()
        child = subprocess.Popen([sys.executable, "-c", source], start_new_session=True)
        tree = guard.Tree(child.pid)
        self.addCleanup(self.cleanup_process, child)
        self.wait_file(pidfile)
        deadline = time.monotonic() + 5
        while guard.peek_status(child) is None and time.monotonic() < deadline:
            time.sleep(0.01)
        self.assertEqual(guard.peek_status(child), 0)
        with mock.patch.object(guard, "processes", side_effect=RuntimeError("ps failed")), \
                mock.patch.object(guard.os, "killpg", wraps=os.killpg) as signals:
            self.assertFalse(guard.stop_tree(child, tree, 0.03))
        self.assertEqual([call.args for call in signals.call_args_list],
                         [(child.pid, signal.SIGTERM), (child.pid, signal.SIGKILL)])
        self.assertIsNone(child.returncode)  # retain the PID anchor until final cleanup
        child.wait(timeout=5)
        deadline = time.monotonic() + 5
        while self.live(int(pidfile.read_text())) and time.monotonic() < deadline:
            time.sleep(0.01)
        self.assertFalse(self.live(int(pidfile.read_text())))
        self.assertLess(time.monotonic() - started, FIXTURE_LIFETIME)

    def test_final_cleanup_only_skips_a_confirmed_empty_tree(self):
        args, _, _ = self.command("pass")
        with mock.patch.object(guard, "stop_tree", wraps=guard.stop_tree) as stops:
            self.assertEqual(guard.run(guard.parse_args(args[2:]))["exit_code"], 0)
            self.assertEqual(stops.call_count, 0)
        args, _, _ = self.command("fixture_pause()", "--timeout", "0.1")
        with mock.patch.object(guard, "stop_tree", wraps=guard.stop_tree) as stops:
            self.assertEqual(guard.run(guard.parse_args(args[2:]))["exit_code"], 124)
            self.assertEqual(stops.call_count, 1)
        args, _, _ = self.command("fixture_pause()", "--timeout", "0.1")
        original_stop = guard.stop_tree
        results = []
        def uncertain_once(*args):
            result = original_stop(*args)
            results.append(result)
            return False if len(results) == 1 else result
        with mock.patch.object(guard, "stop_tree", side_effect=uncertain_once) as stops:
            report = guard.run(guard.parse_args(args[2:]))
            self.assertEqual(report["exit_code"], 124)
            self.assertEqual(stops.call_count, 2)
            self.assertEqual(results, [True, True])

    def test_truncated_alias_compilers_trigger_workload_termination(self):
        alias = "zig-long-configured-compiler"
        args, _, _ = self.command("fixture_pause()", "--zig-name", alias)
        original_processes = guard.processes
        def sampled_compilers(*args):
            rows = original_processes(*args)
            leaders = [pid for pid, row in rows.items()
                       if row["parent"] == os.getpid() and row["group"] == pid]
            if leaders:
                leader = leaders[0]
                rows[leader]["name"] = "driver"
                for pid in (-1, -2):
                    rows[pid] = {"parent": leader, "group": leader, "start": "mock",
                                 "name": alias[:15], "rss_kib": 0}
            return rows
        with mock.patch.object(guard, "processes", side_effect=sampled_compilers):
            report = guard.run(guard.parse_args(args[2:]))
        self.assertEqual((report["exit_code"], report["outcome"]), (126, "parallel_zig"))
        self.assertLess(report["child_status"], 0)

    def test_chunk_limits_cover_zero_exact_and_discarded_output(self):
        import io
        for limit in (0, 3, 4):
            output = io.BytesIO()
            report = {"output_bytes": 0}
            guard.write_chunk(output, report, limit, b"abc")
            guard.write_chunk(output, report, limit, b"d")
            self.assertEqual(output.getvalue(), b"abcd"[:limit])
            self.assertEqual(report["output_bytes"], 4)

    def test_final_drain_is_bounded_with_an_infinite_read_provider(self):
        import io
        report = {"output_bytes": 0}
        output = io.BytesIO()
        with mock.patch.object(guard.os, "read", return_value=b"abc") as reads, \
                mock.patch.object(guard.time, "monotonic", return_value=0):
            self.assertTrue(guard.drain_pipe(99, output, report, 3, lambda: False, 1))
        self.assertEqual(reads.call_count, 16)
        self.assertEqual(report["output_bytes"], 48)
        self.assertEqual(output.getvalue(), b"abc")
        for cancelled, deadline in ((True, 1), (False, 0)):
            with mock.patch.object(guard.os, "read", return_value=b"abc") as reads, \
                    mock.patch.object(guard.time, "monotonic", return_value=0):
                self.assertTrue(guard.drain_pipe(99, output, report, 3, lambda: cancelled, deadline))
                self.assertEqual(reads.call_count, 0)
        with mock.patch.object(guard.os, "read", return_value=b""):
            self.assertFalse(guard.drain_pipe(99, output, report, 3, lambda: False, time.monotonic() + 1))

    def test_incomplete_final_drain_still_reports_and_releases_the_lock(self):
        args, path, log = self.command("pass", "--log-bytes", "64")
        original_drain = guard.drain_pipe
        def replenished_pipe(*args):
            with mock.patch.object(guard.os, "read", return_value=b"x" * 65536), \
                    mock.patch.object(guard.time, "monotonic", return_value=0):
                return original_drain(*args)
        with mock.patch.object(guard, "drain_pipe", side_effect=replenished_pipe):
            report = guard.run(guard.parse_args(args[2:]))
        self.assertEqual(report["exit_code"], 0)
        self.assertTrue(report["drain_incomplete"])
        self.assertTrue(report["log_truncated"])
        self.assertEqual(report["output_bytes"], 16 * 65536)
        self.assertEqual(log.stat().st_size, 64)
        self.assertEqual(json.loads(path.read_text())["output_bytes"], report["output_bytes"])
        result, _, _ = self.run_guard("pass")
        self.assertEqual(result.returncode, 0)

    def test_pinned_frontend_stage_contracts(self):
        # Operand-consuming branches in each official pinned cmdBuild. This
        # models the external frontend, not build_runner's later argument pass.
        common = {"--build-file", "--zig-lib-dir", "--build-runner", "--cache-dir",
                  "--global-cache-dir", "--system", "--debug-log", "--debug-target",
                  "--color", "--seed"}
        versions = {"0.14.1": common, "0.15.2": common | {"--debug-libc"},
                    "0.16.0": common | {"--debug-libc"}}
        self.assertEqual(guard.FRONTEND_VALUES, set.intersection(*versions.values()))
        self.assertEqual(set(guard.FRONTEND_STAGES), {frozenset(values) for values in versions.values()})
        def frontend_jobs(arguments, operands):
            jobs = None
            i = 0
            while i < len(arguments):
                arg = arguments[i]
                if arg in operands:
                    i += 2
                    continue
                if arg == "--":
                    break
                if arg.startswith("-j"):
                    jobs = int(arg[2:])
                i += 1
            return jobs
        dangerous = (["--prefix", "-j2"], ["--sysroot", "-j2"],
                     ["--prefix", "--", "-j2"], ["--prefix", "@flags"],
                     ["--build-file", "@flags"], ["--debug-libc", "-j2"],
                     ["--debug-libc", "--", "-j2"])
        for suffix in dangerous:
            with self.subTest(suffix=suffix):
                with self.assertRaises(ValueError):
                    guard.sequential_command(["zig", "build", *suffix], {"zig"})
        accepted = (["--prefix", "-j1"], ["--sysroot", "root"],
                    ["--build-file", "-j2"], ["run", "--", "-j2", "@application"],
                    ["--build-file", "--", "run", "--", "-j2"])
        for version, operands in versions.items():
            for suffix in accepted:
                with self.subTest(version=version, suffix=suffix):
                    command = guard.sequential_command(["zig", "build", *suffix], {"zig"})
                    self.assertEqual(command[2], "-j1")
                    self.assertEqual(command[3:], list(suffix))
                    self.assertEqual(frontend_jobs(command[2:], operands), 1)

    # Elastic workloads and their sub-admissions (build-guard.py module docstring).

    def sub_args(self, source, *options, report=None, cwd=None):
        """A sub-admission guard of `source` (its stdout passes through); its report if given."""
        args = [sys.executable, str(GUARD), "--cwd", str(cwd or self.root), "--lock", str(self.root / "shared.lock"),
                "--sub-admission", "--timeout", "5", "--interval", "0.02", "--grace", "0.1", *options]
        return args + (["--report", str(report)] if report else []) + ["--", sys.executable, "-c", source]

    def in_elastic(self, inner, *outer, deadline=12):
        """Run `inner` (a guard's argv) in an elastic guard's workload: (outer result, report, log)."""
        source = "import subprocess, sys; sys.exit(subprocess.run(%r).returncode)" % inner
        return self.run_guard(source, "--elastic", *ELASTIC_BUDGET, *outer, deadline=deadline)

    def test_a_sub_admission_that_ends_between_the_process_table_and_the_leaf_roots_is_not_charged_to_the_enclosing_guard(self):
        # The enclosing guard reads the process table, then the leaf roots (`run`, `outside_leaves`).
        # A part that stops its Lean at its charge and unregisters (`release`) in between leaves the
        # table showing its 320 MiB process and `leaves/` without its guard: before covers the
        # enclosing guard (limit ELASTIC_BASE_MIB) counted them as its own and stopped with
        # rss_limit (125), killing the build. Its cover still holds it (`leaf_roots`). Injected: the
        # entry goes right after the first table that shows the block.
        leaves = self.root / "shared.lock.d" / "leaves"
        unregistered = []
        real = guard.processes
        def processes_then_unregister(*args, **kwargs):
            rows = real(*args, **kwargs)
            # Only once the part is registered (other processes of the host may be large too).
            if not unregistered and leaves.is_dir() and any(row["rss_kib"] > 300 * 1024 for row in rows.values()):
                unregistered.extend(entry.unlink() or entry.name for entry in leaves.iterdir())
            return rows
        source = ("import os, time; block = os.urandom(1 << 20) * 320; time.sleep(3)")
        inner = self.sub_args(source, "--charge-mib", "2048", "--rss-mib", "11000")
        args, _, _ = self.command("import subprocess, sys; sys.exit(subprocess.run(%r).returncode)" % inner,
                                  "--elastic", *ELASTIC_BUDGET, "--rss-mib", ELASTIC_BASE_MIB, "--timeout", "20")
        with mock.patch.object(guard, "processes", processes_then_unregister):
            outer = guard.run(guard.parse_args(args[2:]))
        self.assertTrue(unregistered, "the injection never ran: no table showed the block")
        self.assertEqual((outer["outcome"], outer["exit_code"]), ("success", 0), json.dumps(outer["budget"]))

    @staticmethod
    def covers(lock_directory):
        return sorted(path for path in (lock_directory / "leaf-covers").iterdir() if not path.name.startswith("."))

    @staticmethod
    def let_go(path):
        """Whether no guard holds this cover any more."""
        with path.open("rb") as handle:
            return guard.try_flock(handle, fcntl.LOCK_EX)

    def test_a_sub_admission_that_is_done_between_the_process_table_and_the_leaf_roots_is_not_charged_to_the_enclosing_guard(self):
        # The window a leaf entry alone leaves even when read consistently: the part's guard is
        # done altogether (its cover no longer held) between the enclosing guard's table and its
        # read of the roots, while that table still shows the part's 320 MiB process. The read
        # that finds the cover free stamps it, and it stays LEAF_GRACE more (`leaf_roots`), so the
        # process is still left out. Injected: after the first table that shows the block, wait
        # until the part's guard has let its cover go.
        directory = self.root / "shared.lock.d"
        released = []
        real = guard.processes
        def under(rows, pid, root):
            while pid in rows and pid not in (root, 1):
                pid = rows[pid]["parent"]
            return pid == root
        def processes_then_wait(*args, **kwargs):
            rows = real(*args, **kwargs)
            covers = self.covers(directory) if (directory / "leaf-covers").is_dir() else []
            parts = {json.loads(path.read_text())["pid"] for path in covers}
            # The block in the part's tree (other processes of the host may be large too).
            if not released and any(row["rss_kib"] > 300 * 1024 and under(rows, pid, part)
                                    for pid, row in rows.items() for part in parts):
                self.wait_for(lambda: all(self.let_go(path) for path in covers), "the part kept its cover")
                released.extend(covers)
            return rows
        source = "import os, time; block = os.urandom(1 << 20) * 320; time.sleep(1)"
        inner = self.sub_args(source, "--charge-mib", "2048", "--rss-mib", "11000")
        args, _, _ = self.command("import subprocess, sys; sys.exit(subprocess.run(%r).returncode)" % inner,
                                  "--elastic", *ELASTIC_BUDGET, "--rss-mib", ELASTIC_BASE_MIB, "--timeout", "20")
        with mock.patch.object(guard, "processes", processes_then_wait):
            outer = guard.run(guard.parse_args(args[2:]))
        self.assertTrue(released, "the injection never ran: no table showed the block")
        self.assertEqual((outer["outcome"], outer["exit_code"]), ("success", 0), json.dumps(outer["budget"]))
        self.assertIsInstance(json.loads(released[0].read_text())["ended"], float)  # stamped, still there

    def test_a_cover_stays_a_leaf_root_for_the_grace_after_it_is_let_go(self):
        directory = self.root / "shared.lock.d"
        directory.mkdir()
        cover = [guard.publish_cover(directory)]
        [path] = self.covers(directory)
        self.assertEqual(guard.leaf_roots(directory), {os.getpid()})
        self.assertIsNone(json.loads(path.read_text())["ended"])  # held: never stamped
        guard.close_cover(cover)
        # The clock reads a whole number of seconds, so the ages below are exact. At the host's own
        # reading `(ended + LEAF_GRACE) - ended` can round to just above LEAF_GRACE (about 2.5 % of the
        # readings at 5 to 10 minutes of uptime, a fresh CI runner's), and the cover is gone.
        ended = 1000.0
        with mock.patch.object(guard.time, "monotonic", return_value=ended):
            self.assertEqual(guard.leaf_roots(directory), {os.getpid()})  # the first read that finds it free stamps it
        self.assertEqual(json.loads(path.read_text())["ended"], ended)
        with mock.patch.object(guard.time, "monotonic", return_value=ended + guard.LEAF_GRACE):
            self.assertEqual(guard.leaf_roots(directory), {os.getpid()})
        self.assertEqual(json.loads(path.read_text())["ended"], ended)  # stamped once
        with mock.patch.object(guard.time, "monotonic", return_value=ended + guard.LEAF_GRACE + 1):
            self.assertEqual(guard.leaf_roots(directory), set())
        self.assertFalse(path.exists())
        # A stamp more than LEAF_GRACE ahead of the clock is from before a reboot; a malformed
        # cover nobody holds covers nothing.
        (directory / "leaf-covers" / "old").write_text(json.dumps({"pid": 1, "ended": ended + 2 * guard.LEAF_GRACE}))
        (directory / "leaf-covers" / "bad").write_text("[]")
        (directory / "leaf-covers" / "bad-end").write_text(json.dumps({"pid": 1, "ended": "never"}))
        with mock.patch.object(guard.time, "monotonic", return_value=ended):
            self.assertEqual(guard.leaf_roots(directory), set())
        self.assertEqual(self.covers(directory), [])

    def test_an_enclosing_guard_decides_on_no_table_whose_sample_outlasted_the_grace(self):
        # A cover let go before the sample may be removed LEAF_GRACE after: a sample that took
        # longer could miss it, so its table is not decided on. With no grace every sample takes
        # longer: the elastic guard's own 320 MiB, over its limit, is never charged.
        source = "import os, time; block = os.urandom(1 << 20) * 320; time.sleep(0.5)"
        args, _, _ = self.command(source, "--elastic", *ELASTIC_BUDGET, "--rss-mib", ELASTIC_BASE_MIB)
        with mock.patch.object(guard, "LEAF_GRACE", -1):
            outer = guard.run(guard.parse_args(args[2:]))
        self.assertEqual((outer["outcome"], outer["samples"]), ("success", 0))
        self.assertGreater(outer["slow_samples"], 0)
        outer = guard.run(guard.parse_args(args[2:]))
        self.assertEqual(outer["outcome"], "rss_limit")

    def test_a_sub_admission_run_again_keeps_its_guard_covered_between_the_runs(self):
        # A part stopped at its charge releases its admission (its `leaves/` entry goes) and waits
        # for one at its declared bound. Its guard process stays covered meanwhile: an enclosing
        # guard reading the roots then leaves it out. Injected: the roots read as the run again starts.
        lock = self.root / "shared.lock"
        directory = self.root / "shared.lock.d"
        os.environ[guard.INHERIT] = json.dumps({"pid": os.getpid(), "lock": str(lock), "workspace": str(self.root),
                                                "budget_mib": 13312, "elastic": {"id": "elastic-1"}})
        seen = []
        real = guard.run
        def run(a, retry_of=None, cover=None):
            if retry_of:
                seen.append((guard.leaf_roots(directory), guard.held_entries(directory / "leaves"),
                             [handle.closed for handle in cover]))
            result = real(a, retry_of, cover)
            self.assertEqual(result["environment_overrides"]["AIR2LEAN_MEM_MIB"], "800" if retry_of else "40")
            return result
        args = self.over_charge_args()
        with mock.patch.object(guard, "run", run):
            report = guard.guarded(guard.parse_args(args[2:]))
        self.assertEqual((report["outcome"], "stopped_run" in report), ("success", True), json.dumps(report))
        self.assertEqual(seen, [({os.getpid()}, {}, [False])])
        # Done, it lets the cover go: it stays a root LEAF_GRACE more.
        [path] = self.covers(directory)
        self.assertTrue(self.let_go(path))
        self.assertEqual(guard.leaf_roots(directory), {os.getpid()})

    def test_a_sub_admission_holds_its_own_slots_outside_the_enclosing_sum(self):
        # It allocates 320 MiB inside an elastic guard limited to ELASTIC_BASE_MIB: the enclosing
        # guard leaves it out of its sum, and the free slots show the base (1) and the charge (2) held.
        source = ("import importlib.util, sys; spec = importlib.util.spec_from_file_location('g', %r); "
                  "g = importlib.util.module_from_spec(spec); spec.loader.exec_module(g); "
                  "block = bytearray(320 << 20); import time; time.sleep(0.5); "
                  "print('free', g.free_mib(g.Path(%r), 13312)); print('hello')") % (str(GUARD), str(self.root / "shared.lock"))
        # Its declared bound is far above its charge: it is no overcommitted workload (no excess).
        inner = self.sub_args(source, "--charge-mib", "2048", "--rss-mib", "11000")
        result, report, log = self.in_elastic(inner, "--rss-mib", ELASTIC_BASE_MIB)
        self.assertEqual((result.returncode, report["outcome"]), (0, "success"), log.read_text())
        self.assertIn("free 10240\nhello\n", log.read_text())  # base 1 + charge 2 of 13 slots
        self.assertLess(report["peak_sampled_rss_kib"], int(ELASTIC_BASE_MIB) * 1024)
        self.assertTrue(json.loads(report["environment_overrides"][guard.INHERIT])["elastic"]["id"])

    def test_a_sub_admissions_compilers_count_against_its_own_jobs(self):
        # Two "compilers" (sleep, via --zig-name) at once in a part with --jobs 2, inside an
        # elastic guard with --jobs 1: the part's own bound, not the enclosing one, applies.
        source = ("import subprocess; ps = [subprocess.Popen(['sleep', '1.5']) for _ in range(2)]; "
                  "[p.wait() for p in ps]")
        inner = self.sub_args(source, "--charge-mib", "64", "--rss-mib", "64", "--jobs", "2",
                              "--zig-name", "sleep")
        result, report, log = self.in_elastic(inner, "--rss-mib", ELASTIC_BASE_MIB, "--zig-name", "sleep")
        self.assertEqual((result.returncode, report["outcome"]), (0, "success"), log.read_text())

    def over_charge_args(self, report=None):
        count = self.root / "count"
        # The guard must stop the first run. Keep its allocation live until
        # that happens. The second run's kernel high-water mark needs no sleep.
        source = (f"import pathlib, time; p = pathlib.Path({str(count)!r}); n = len(p.read_text()) + 1 "
                  f"if p.exists() else 1; p.write_text('x' * n); print('run', n); "
                  "block = bytearray(320 << 20); time.sleep(30 if n == 1 else 0)")
        return self.sub_args(source, "--charge-mib", "40", "--rss-mib", "800", report=report)

    def test_a_sub_admission_over_its_charge_runs_again_at_its_declared_bound(self):
        report = self.root / "inner.json"
        inner = self.over_charge_args(report)
        # The enclosing workload includes two five-second attempts plus the
        # first attempt's teardown. Keep the inner limits and retry assertions.
        result, outer, log = self.in_elastic(inner, "--rss-mib", ELASTIC_BASE_MIB, "--timeout", "15", deadline=22)
        self.assertEqual(result.returncode, 0, log.read_text() + json.dumps(outer))
        evidence = json.loads(report.read_text())
        self.assertEqual((evidence["outcome"], evidence.get("error")), ("success", None))
        self.assertEqual(evidence["budget"]["limit_mib"], 800)
        self.assertEqual(evidence["stopped_run"]["admission"]["weight"], 1)
        self.assertEqual(evidence["admission"]["weight"], 1)
        self.assertGreater(evidence["peak_process_rss_kib"], 320 * 1024)  # the kernel's mark
        self.assertIn("over its charge of 40 MiB", log.read_text())
        # The stopped run's stdout is dropped: the workload's output is that of its last run.
        self.assertNotIn("run 1", log.read_text())
        self.assertIn("run 2", log.read_text())

    def test_a_sub_admission_needs_an_enclosing_elastic_admission(self):
        report = self.root / "inner.json"
        inner = self.sub_args("print('ran')", "--charge-mib", "64", "--rss-mib", "64", report=report)
        result = subprocess.run(inner, capture_output=True, text=True, timeout=12)
        self.assertEqual(result.returncode, 75)
        self.assertEqual(json.loads(report.read_text())["outcome"], "inheritance_refused")
        self.assertNotIn("ran", result.stdout)
        result, _, _ = self.run_guard("import subprocess, sys; sys.exit(subprocess.run(%r).returncode)" % inner,
                                      *ELASTIC_BUDGET, "--rss-mib", "64")  # not elastic
        self.assertEqual(result.returncode, 75)
        self.assertIn("no enclosing --elastic admission", json.loads(report.read_text())["error"])

    def test_the_elastic_bases_leave_room_for_one_sub_admission(self):
        holder, _ = self.start_holder("--elastic", *ELASTIC_BUDGET, "--rss-mib", "2048")
        # A second elastic base would leave less than 11 slots: it waits, outside the queue ...
        code, evidence = self.attempt("--elastic", *ELASTIC_BUDGET, "--rss-mib", "1024", "--lock-wait", "0.5",
                                      cwd=self.worktree("second"))
        self.assertEqual((code, evidence["outcome"]), (75, "lock_busy"))
        # ... so a normal guard behind it is admitted at once.
        code, _ = self.attempt(*ELASTIC_BUDGET, "--rss-mib", "1024", cwd=self.worktree("normal"))
        self.assertEqual(code, 0)
        holder.send_signal(signal.SIGTERM)
        self.wait_holder(holder)
        code, evidence = self.attempt("--elastic", *ELASTIC_BUDGET, "--rss-mib", "1024", cwd=self.worktree("second"))
        self.assertEqual(code, 0)
        code, evidence = self.attempt("--elastic", *ELASTIC_BUDGET, "--rss-mib", "3072", cwd=self.worktree("big"))
        self.assertEqual((code, evidence["outcome"]), (75, "elastic_too_large"))

    def test_merge_that_needs_an_elastic_base_to_finish_cannot_block_its_lifeline(self):
        holder, _ = self.start_holder("--elastic", *ELASTIC_BUDGET, "--rss-mib", "2048")
        # 12 requested slots cannot fit beside a two-slot base in a budget of 13.
        merge, _ = self.start_waiter("big-merge", self.root / "order", *ELASTIC_BUDGET,
                                     "--rss-mib", "12288", "--priority", "merge")
        leaf = self.part()
        self.assertTrue(self.take(leaf))
        self.assertTrue(leaf.my_turn())
        leaf.release()
        holder.send_signal(signal.SIGTERM)
        self.wait_holder(holder)
        self.finish(merge)

    def lock_admission(self, *options, rss="1024"):
        """An Admission (not acquired) on the test's lock, in the elastic budget (13 slots)."""
        return self.admission(*options, budget=ELASTIC_BUDGET[1], rss=rss)

    def part(self, workload="elastic-1"):
        part = self.lock_admission("--sub-admission", "--charge-mib", "1024")
        part.enclosing = {"elastic": {"id": workload}}
        return part

    @staticmethod
    def take(part):
        """Take the lifeline now, not after the part's next attempt time (ATTEMPT_EVERY)."""
        part.next_lifeline = 0
        return part.take_lifeline()

    def test_the_lifeline_goes_ahead_of_every_exclusive_ticket(self):
        admission, take = self.lock_admission, self.take
        merge = admission("--priority", "merge")
        merge.join_queue()
        exclusive = admission("--exclusive")
        exclusive.join_queue()
        first, second, running = (self.part() for _ in range(3))
        running.publish_leaf()  # while a part of the workload runs, nobody needs the lifeline
        self.assertFalse(take(first))
        running.release()
        self.assertTrue(take(first))
        self.assertFalse(take(second))  # one lifeline per elastic workload
        self.assertEqual(second.priority, "normal")
        # Behind a merge guard (which needs no running workload to end), ahead of an exclusive one
        # (which waits for the elastic workload, so for its lifeline).
        self.assertTrue(first.ticket.endswith("-" + guard.LEAF))
        self.assertEqual(merge.queued_tickets(), [merge.ticket, first.ticket, exclusive.ticket])
        self.assertIsNone(first.mirror)  # not its turn: older guards drain behind the merge ticket anyway
        merge.leave_queue()
        self.assertTrue(first.my_turn() and not exclusive.my_turn())
        # Its turn, and no head that knows lifelines: a guard of an older checkout may keep the
        # queue from it. It mirrors its ticket first in `merge/`, where those guards drain behind
        # every entry; new guards leave the mirror out.
        first.mirror_lifeline()
        self.assertEqual(sorted(os.listdir(self.tickets)), [first.mirror[0], exclusive.ticket])
        self.assertTrue(first.mirror[0].startswith("%020d-" % 0))
        self.assertEqual(exclusive.drain_tickets(), [exclusive.ticket])
        heads = first.heads
        for content, mirrored in (({"pid": 1, "unmet": 0, "need": 2, "lifeline_aware": True}, False),
                                  ({"pid": 1, "unmet": 0, "need": 2}, True)):  # a new head, an older one
            with self.subTest(content=content), guard.publish_entry(heads, guard.entry_name(), content,
                                                                     lambda path: path.open("a")):
                first.mirror_lifeline()
                self.assertEqual(first.mirror is not None, mirrored)
        first.hold_queue(True)  # its head: the mirror goes, older guards backfill beside it
        self.assertEqual(os.listdir(self.tickets), [exclusive.ticket])
        first.release()
        self.assertTrue(take(second))

    def test_a_normal_head_leads_ahead_of_later_lifelines_only_if_it_fits_beside_the_bases(self):
        early, large, late = (self.lock_admission(rss=mib) for mib in ("2048", "13312", "1024"))
        for guard_ in (early, large):
            guard_.publish_waiting()
        lifeline = self.part()
        self.assertTrue(self.take(lifeline))
        late.publish_waiting()
        # 13 slots, no elastic base: the early guard (2) and the large one (13) fit; they waited
        # before the lifeline, the late one after it.
        self.assertEqual([g.my_turn() for g in (early, large, late)], [True, True, False])
        self.assertTrue(lifeline.my_turn())
        # A base of 2 slots: the large guard could only be admitted once that workload ends, which
        # may need its lifeline, so the lifeline leads ahead of it.
        guard.publish_entry(early.elastic, guard.entry_name(), {"pid": os.getpid(), "slots": 2}, early.open)
        self.assertEqual([g.my_turn() for g in (early, large, late)], [True, False, False])
        # An elastic entry of another shape: no normal guard leads ahead of a lifeline (fail closed).
        guard.publish_entry(early.elastic, guard.entry_name(), {"slots": "x"}, early.open)
        self.assertFalse(early.my_turn())
        # A drain ticket: no normal guard leads, none backfills.
        lifeline.release()
        merge = self.lock_admission("--priority", "merge")
        merge.join_queue()
        self.assertFalse(early.my_turn())
        self.assertEqual(early.drain_tickets(), [merge.ticket])

    def test_waiting_batch_yields_to_an_idle_workload_except_its_head(self):
        batch = [self.part("batch") for _ in range(18)]
        for part in batch:
            part.publish_waiting()
            part.line_up(True)
        head = batch[0]
        head.ramp_start = time.monotonic()
        names = [part.in_line[0] for part in batch]
        idle = self.part("idle")
        self.assertTrue(self.take(idle))
        self.assertEqual([p for p in batch if p.my_turn()], [head])
        for part in batch:
            part.line_up(part.my_turn())
        self.assertTrue(idle.my_turn())
        idle.release()
        self.assertTrue(all(p.my_turn() for p in batch))
        self.assertEqual([p.in_line[0] for p in batch], names)

    def test_queue_scan_stops_at_first_fresh_predecessor(self):
        first, second, last = (self.lock_admission() for _ in range(3))
        for admission in (first, second, last):
            admission.line_up(True)
        with mock.patch.object(guard.json, "loads", wraps=guard.json.loads) as decode:
            self.assertFalse(last.first_in_line())
            self.assertEqual(decode.call_count, 1)
            os.utime(first.lined_up / first.in_line[0], (1, 1))
            decode.reset_mock()
            self.assertFalse(last.first_in_line())
            self.assertEqual(decode.call_count, 2)
        second.leave_line()
        self.assertTrue(last.first_in_line())

    def test_normal_guards_take_the_queue_in_arrival_order(self):
        # A lane job waits in the queue loop; the part of an elastic workload comes after it.
        # However often the part polls, the queue is the lane job's first. A guard waiting for
        # its workspace (not in the queue loop) holds up nobody, nor does one in line that stopped
        # refreshing its place (not in its turn, or stopped while alive).
        lane, part, outside = self.lock_admission(rss="6000"), self.part(), self.lock_admission()
        queue = lambda admission: admission.open("queue")  # closed on release
        outside.publish_waiting()  # waiting for its workspace, before both
        lane.line_up(True)
        self.assertFalse(part.takes_queue(queue(part)))
        lane_queue = queue(lane)
        self.assertTrue(lane.takes_queue(lane_queue))
        fcntl.flock(lane_queue, fcntl.LOCK_UN)
        name, part_queue = lane.in_line[0], queue(part)
        lane.line_up(False)  # out of its turn (no drain ticket): passed over
        self.assertTrue(part.takes_queue(part_queue))
        fcntl.flock(part_queue, fcntl.LOCK_UN)
        (lane.lined_up / name).unlink()  # removed under it: published again, in its turn, in its place
        lane.line_up(True)
        self.assertEqual(lane.in_line[0], name)
        self.assertFalse(part.takes_queue(part_queue))
        lane.leave_line()  # admitted
        part.leave_line()
        early = self.lock_admission()
        early.line_up(False)  # new but out of its turn: holds up nobody either
        self.assertTrue(part.takes_queue(part_queue))

    def test_a_waiting_lifeline_reserves_and_normal_guards_backfill_beside_it(self):
        # The remote host, 2026-11-05: an unmeasured part (11 slots) took its workload's lifeline
        # while running workloads held 20 of 28 slots; as a drain ticket it kept every normal guard
        # waiting (8 to 19 minutes, 4.7 of 24 GB in use).
        budget, order = ("--mem-budget-mib", "28672"), self.root / "order"
        holder, _ = self.start_holder(*budget, "--rss-mib", "20480", "--timeout", "20", cwd=self.worktree("holder"))
        part = self.sub_args(f'open({str(order)!r}, "a").write("lifeline\\n")',
                             "--charge-mib", "11000", "--rss-mib", "11000", "--lock-wait", "20")
        args, _, log = self.command("import subprocess, sys; sys.exit(subprocess.run(%r).returncode)" % part,
                                    "--elastic", *budget, "--rss-mib", "1024", "--timeout", "20", "--lock-wait", "5")
        elastic = subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.addCleanup(self.cleanup_process, elastic)
        lifelines, heads = self.tickets.parent / "lifeline-tickets", self.tickets.parent / "heads"
        deadline = time.monotonic() + 5
        while not (guard.held_entries(lifelines) and guard.held_entries(heads)) and time.monotonic() < deadline:
            time.sleep(0.01)
        self.assertTrue(guard.held_entries(heads), "the lifeline never became the queue head")
        self.assertFalse(guard.held_entries(self.tickets))  # no drain ticket
        # A 1-slot normal guard runs beside the lifeline's unmet reservation (7 free, 11 needed).
        code, evidence = self.attempt(*budget, "--rss-mib", "1024", "--lock-wait", "3", cwd=self.worktree("small"))
        self.assertEqual(code, 0)
        self.assertTrue(evidence["admission"]["backfilled"])
        # A later normal guard (17 slots) waits; once the holder ends, the lifeline goes first.
        late, _ = self.start_waiter("late", order, *budget, "--rss-mib", "17408")
        holder.send_signal(signal.SIGTERM)
        self.wait_holder(holder)
        elastic.communicate(timeout=12)
        self.assertEqual(elastic.returncode, 0, log.read_text())
        self.finish(late)
        self.assertEqual(order.read_text().split(), ["lifeline", "late"])

    def test_a_head_that_running_workloads_keep_out_gives_its_slots_to_the_lifelines(self):
        # The dev Mac, 2026-12-04, 35 slots: a running workload (9) and two elastic bases (9 each)
        # left 8; a normal head (9) past its ramp held those 8 and waited for the ninth, which only
        # the running workload's end could free, while both elastic workloads' parts waited for
        # slots with their lifelines queued behind it: nothing ran for 15 minutes beside 74% of
        # the memory free.
        budget, order, go = ("--mem-budget-mib", "35840"), self.root / "order", self.root / "go"
        running, _ = self.start_holder(*budget, "--rss-mib", "9216", "--timeout", "25", cwd=self.worktree("running"))
        builds = []
        for name in ("build-1", "build-2"):
            part = self.sub_args(f'open({str(order)!r}, "a").write({name!r} + "\\n")',
                                 "--charge-mib", "2048", "--rss-mib", "2048", "--lock-wait", "20",
                                 cwd=self.worktree(name))
            source = ("import pathlib, subprocess, sys, time\n"
                      f"while not pathlib.Path({str(go)!r}).exists(): time.sleep(0.01)\n"
                      f"sys.exit(subprocess.run({part!r}).returncode)")
            args, _, log = self.command(source, "--elastic", *budget, "--rss-mib", "9216", "--timeout", "25",
                                        "--lock-wait", "5", cwd=self.worktree(name))
            build = subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            self.addCleanup(self.cleanup_process, build)
            builds.append((build, log))
        directory = self.tickets.parent
        self.wait_for(lambda: len(guard.held_entries(directory / "elastic")) == 2)
        # The head reserves all its slots at once (past its ramp): it holds the 8 free ones.
        head, _ = self.start_waiter("head", order, *budget, "--rss-mib", "9216", "--backfill-ramp", "0")
        self.wait_for(lambda: [entry.get("need") for entry in guard.held_entries(directory / "heads").values()] == [1])
        go.touch()
        # Both workloads' parts run in the slots the head cannot use, while it still waits.
        self.wait_for(lambda: order.exists() and sorted(order.read_text().split()) == ["build-1", "build-2"])
        self.assertIsNone(running.poll())
        self.assertIsNone(head.poll())
        for build, log in builds:
            build.communicate(timeout=12)
            self.assertEqual(build.returncode, 0, log.read_text())
        running.send_signal(signal.SIGTERM)
        running.communicate(timeout=12)
        self.finish(head)
        self.assertEqual(order.read_text().split()[-1], "head")

    def test_a_normal_guard_leads_ahead_of_lifelines_only_beside_what_stays_held(self):
        # 13 slots, a running workload holds 8: a guard of 6 that waited before the lifeline is
        # not admitted before that workload ends, so the lifeline leads ...
        self.start_holder(*ELASTIC_BUDGET, "--rss-mib", "8192", cwd=self.worktree("running"))
        large, small = self.lock_admission(rss="6144"), self.lock_admission(rss="1024")
        for guard_ in (large, small):
            guard_.publish_waiting()
        lifeline = self.part()
        self.assertTrue(self.take(lifeline))
        self.assertEqual((large.pinned(), large.my_turn(), small.my_turn()), (8, False, True))
        # ... and the guard keeps its place in line: only lifelines pass it, no later normal guard.
        large.line_up(large.my_turn())
        self.assertFalse(small.takes_queue(small.open("queue")))
        # Having been the head (past its ramp), it keeps its reservation published without the
        # queue: no normal guard backfills in the slots it gave back to the lifeline.
        large.ramp_start = time.monotonic() - guard.BACKFILL_RAMP
        self.assertFalse(large.takes_queue(large.open("queue")))
        self.assertEqual(guard.head_reservations(large.heads), [(6, 6)])
        self.assertEqual(guard.head_reservations(large.heads, but=large.head[0]), [])
        self.assertFalse(any(entry["lifeline_aware"] for entry in guard.held_entries(large.heads).values()))
        # Slots that running parts of elastic workloads hold come free while every elastic
        # workload waits: 2 of the 8 are a part's, so the guard is admitted when it ends and leads.
        leaf = lambda content: guard.publish_entry(large.leaves, guard.entry_name(), content, lambda path: path.open("a"))
        with leaf({"pid": os.getpid(), "elastic": "elastic-2", "slots": 2}):
            large.next_probe = 0
            self.assertEqual((large.pinned(), large.my_turn()), (6, True))
        # While a part of an older checkout runs (it names no slots), the guard leads as it did
        # before this rule (beside the bases): it is not sent back for slots that may come free.
        with leaf({"pid": os.getpid(), "elastic": "elastic-2"}):
            large.next_probe = 0
            self.assertEqual((large.pinned(), large.my_turn()), (0, True))
        large.next_probe = 0
        self.assertFalse(large.my_turn())
        # Without a queued lifeline the order is the normal guards' alone.
        lifeline.release()
        self.assertTrue(large.my_turn())

    def test_the_elastic_plan_nests_and_falls_back_to_one_plain_admission(self):
        lock = self.root / "shared.lock"
        grant = lambda **fields: json.dumps({"lock": str(lock.resolve()), **fields})
        for inherit, budget, expected in (
                (None, 64000, ("elastic", 4096)),
                (None, 13312, ("elastic", 2048)),       # 13 slots: 2 beside one 11000 MiB process
                (None, 11264, ("plain", 11000)),        # no room: one admission, as before
                (None, 8000, ("plain", 8000)),
                (grant(rss_mib=2048, elastic={"id": "e"}), 64000, ("elastic", 2048)),
                (grant(rss_mib=16000), 64000, ("plain", 16000)),  # a plain enclosing admission
                (grant(rss_mib=True), 64000, ("elastic", 4096)),  # malformed: none
                ("not json", 64000, ("elastic", 4096))):
            with self.subTest(inherit=inherit, budget=budget), \
                 mock.patch.dict(os.environ, {guard.INHERIT: inherit or ""}):
                self.assertEqual(guard.elastic_plan(4096, lock, budget), expected)

    def fake_toolchain(self):
        toolchain = self.root / "toolchain"
        (toolchain / "bin").mkdir(parents=True)
        (toolchain / "lib").mkdir()
        lean = toolchain / "bin" / "lean"
        lean.write_text('#!/bin/sh\necho "real $*"\n')
        lean.chmod(0o755)
        (toolchain / "bin" / "lake").write_text("")
        return toolchain

    def test_lean_processes_run_each_elaboration_through_the_guard(self):
        toolchain = self.fake_toolchain()
        env = guard.lean_processes_env(toolchain, self.root / "shared.lock")
        sysroot = Path(env["LEAN_SYSROOT"])
        self.assertEqual((env["LAKE_OVERRIDE_LEAN"], env["LEAN"]), ("true", str(sysroot / "bin" / "lean")))
        self.assertTrue(env["PATH"].startswith(str(sysroot / "bin") + os.pathsep))
        self.assertEqual((sysroot / "lib").resolve(), toolchain / "lib")
        self.assertEqual((sysroot / "bin" / "lake").resolve(), toolchain / "bin" / "lake")
        self.assertEqual(guard.lean_processes_env(toolchain, self.root / "shared.lock"), env)  # reused
        os.environ.pop(guard.INHERIT, None)
        for args in (["--githash"], ["Foo.lean", "-o", "x"]):  # outside an elastic admission: the real lean
            done = subprocess.run([env["LEAN"], *args], capture_output=True, text=True, timeout=12)
            self.assertEqual(done.stdout, "real %s\n" % " ".join(args))
        # In one, each elaboration is a sub-admission, and its peak is measured.
        (self.root / "Foo.lean").write_text("def x := 1\n")
        source = "import os, subprocess, sys; sys.exit(subprocess.run([os.environ['LEAN'], 'Foo.lean']).returncode)"
        result, report, log = self.run_guard(source, "--elastic", *ELASTIC_BUDGET, "--rss-mib", ELASTIC_BASE_MIB,
                                             "--lean-processes", str(toolchain))
        self.assertEqual(result.returncode, 0, log.read_text())
        self.assertEqual(log.read_text(), "real Foo.lean\n")
        self.assertEqual(report["environment_overrides"]["LEAN"], env["LEAN"])
        store = json.loads((Path(str(self.root / "shared.lock") + ".d") / "lean-peaks.json").read_text())
        self.assertEqual(store["Foo.lean"]["sha256"], guard.digest(self.root / "Foo.lean"))
        self.assertGreater(store["Foo.lean"]["peaks_kib"][0], 0)
        # Its source changes: the next elaboration is charged by the earlier peak, not PROCESS_MIB.
        (self.root / "Foo.lean").write_text("def x := 2\n")
        reports = self.root / "lean-reports"
        reports.mkdir()
        os.environ["AIR2LEAN_LEAN_REPORTS"] = str(reports)
        result, _, log = self.run_guard(source, "--elastic", *ELASTIC_BUDGET, "--rss-mib", ELASTIC_BASE_MIB,
                                        "--lean-processes", str(toolchain))
        self.assertEqual(result.returncode, 0, log.read_text())
        [part] = [json.loads(path.read_text()) for path in reports.iterdir()]
        self.assertEqual(part["admission"]["charge_mib"], guard.SLOT_MIB)  # 1.3 x a few MiB, one slot
        # --lean-processes needs an elastic admission.
        result, report, _ = self.run_guard("pass", "--lean-processes", str(toolchain))
        self.assertEqual((result.returncode, report["outcome"]), (75, "inheritance_refused"))

    def test_a_module_never_measured_is_charged_the_tables_typical_peak(self):
        # The committed table's 95th-percentile peak (nearest rank) is 800 MiB: below its largest
        # row, above its median. Two modules without a row: one fits 1.3 x 800 MiB, one (1500 MiB
        # of incompressible pages) outgrows it and runs again at PROCESS_MIB. Its first run holds
        # its pages until the guard has seen them over the charge and stopped it (a marker file
        # tells the run again): no wall-clock hold that a slow `ps` sample on a loaded host could
        # miss, which would let it finish at its charge.
        toolchain = self.fake_toolchain()
        (toolchain / "bin" / "lean").write_text(
            f"#!{sys.executable}\nimport os, sys, time\n"
            "marker = sys.argv[1] + '.ran'; again = os.path.exists(marker); open(marker, 'w').close()\n"
            "block = os.urandom(1 << 20) * int(open(sys.argv[1]).read())\n"
            "time.sleep(0.5 if again else 30 if len(block) > 1 << 30 else 3)\n")
        rows = [100] * 18 + [800, 9000]
        (self.root / peaks.TABLE).parent.mkdir()
        (self.root / peaks.TABLE).write_text(json.dumps(
            {"modules": {f"M{i}.lean": {"peak_mib": mib, "sha256": "x"} for i, mib in enumerate(rows)}}))
        (self.root / "Small.lean").write_text("1")
        (self.root / "Big.lean").write_text("1500")
        reports = self.root / "lean-reports"
        reports.mkdir()
        os.environ["AIR2LEAN_LEAN_REPORTS"] = str(reports)
        source = ("import os, subprocess, sys; sys.exit(max(subprocess.run([os.environ['LEAN'], m]).returncode "
                  "for m in ('Small.lean', 'Big.lean')))")
        args, report_path, log = self.command(source, "--elastic", *ELASTIC_BUDGET, "--rss-mib", ELASTIC_BASE_MIB,
                                              "--timeout", "30", "--lean-processes", str(toolchain))
        result = subprocess.run(args, capture_output=True, text=True, timeout=40)
        parts = {path.name.split(".")[0]: json.loads(path.read_text()) for path in reports.iterdir()}
        outer = json.loads(report_path.read_text()) if report_path.is_file() else None
        # A failure shows what every guard saw (the outer's own outcome, each part's outcome and stopped run).
        self.assertEqual(result.returncode, 0, json.dumps(
            {"outer": outer and {key: outer.get(key) for key in ("outcome", "exit_code", "peak_sampled_rss_kib", "budget")},
             "parts": parts}, indent=1) + log.read_text() + result.stderr)
        charge = math.ceil(guard.CHARGE_MARGIN * 800)
        small, big = parts["Small"], parts["Big"]
        self.assertEqual((small["outcome"], small["admission"]["charge_mib"]), ("success", charge))
        self.assertNotIn("stopped_run", small)
        self.assertEqual((big["outcome"], big["admission"]["charge_mib"]), ("success", guard.PROCESS_MIB))
        self.assertEqual(big["stopped_run"]["admission"]["charge_mib"], charge)
        self.assertGreater(big["peak_process_rss_kib"], charge * 1024)


peaks_spec = importlib.util.spec_from_file_location("lean_peaks", ROOT / "scripts/lean-peaks.py")
peaks = importlib.util.module_from_spec(peaks_spec)
peaks_spec.loader.exec_module(peaks)


class LeanPeaksTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="air2lean-peaks-test-")
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.store = self.root / "lock.d" / "lean-peaks.json"
        subprocess.run(["git", "init", "-q", str(self.root / "ws")], check=True)
        self.ws = self.root / "ws"
        (self.ws / "A.lean").write_text("a")
        (self.ws / "B.lean").write_text("b")
        subprocess.run(["git", "add", "A.lean", "B.lean"], cwd=self.ws, check=True)

    def test_a_measurement_belongs_to_one_source(self):
        self.assertIsNone(peaks.charge_peak_kib(self.store, self.ws, "A.lean", "s1"))  # no table
        for kib in (100, 300, 200, 50):
            peaks.record(self.store, "A.lean", "s1", kib)
        self.assertEqual(peaks.charge_peak_kib(self.store, self.ws, "A.lean", "s1"), 300)  # the last 3
        peaks.record(self.store, "A.lean", "s1", 10)
        self.assertEqual(peaks.charge_peak_kib(self.store, self.ws, "A.lean", "s1"), 200)
        peaks.record(self.store, "A.lean", "s2", 70)
        self.assertEqual(peaks.read_store(self.store)["A.lean"]["peaks_kib"], [70])  # s1's are stale

    def test_the_table_is_regenerated_from_the_store_and_keeps_unchanged_rows(self):
        sha = lambda name: hashlib.sha256((self.ws / name).read_bytes()).hexdigest()
        (self.ws / "assurance").mkdir()
        old = {"modules": {"B.lean": {"peak_mib": 7, "sha256": sha("B.lean")},
                           "Gone.lean": {"peak_mib": 9, "sha256": "x"}}}
        (self.ws / peaks.TABLE).write_text(json.dumps(old))
        peaks.record(self.store, "A.lean", sha("A.lean"), 2049)
        table = peaks.table(self.store, self.ws)
        self.assertEqual(table["modules"], {"A.lean": {"peak_mib": 3, "sha256": sha("A.lean")},
                                            "B.lean": {"peak_mib": 7, "sha256": sha("B.lean")}})
        self.assertEqual(peaks.charge_peak_kib(self.store, self.ws, "B.lean", sha("B.lean")), 7 * 1024)
        # A changed source: not measured, but its earlier peak stays as the prior of its guess,
        # this machine's before the committed row's.
        (self.ws / "B.lean").write_text("changed")
        self.assertEqual(peaks.table(self.store, self.ws)["modules"]["B.lean"], old["modules"]["B.lean"])
        self.assertEqual(peaks.charge_peak_kib(self.store, self.ws, "B.lean", sha("B.lean")), 7 * 1024)
        peaks.record(self.store, "B.lean", "earlier", 5 * 1024)
        self.assertEqual(peaks.charge_peak_kib(self.store, self.ws, "B.lean", sha("B.lean")), 5 * 1024)
        self.assertEqual(peaks.table(self.store, self.ws)["modules"]["B.lean"], {"peak_mib": 5, "sha256": "earlier"})

    def test_a_module_never_measured_is_guessed_from_the_tables_95th_percentile(self):
        (self.ws / "assurance").mkdir()
        for count, rank in ((1, 0), (19, 18), (20, 18), (100, 94)):  # nearest rank, ceil(0.95 n)
            rows = {f"M{i}.lean": {"peak_mib": i + 1, "sha256": "x"} for i in range(count)}
            (self.ws / peaks.TABLE).write_text(json.dumps({"modules": rows}))
            self.assertEqual(peaks.charge_peak_kib(self.store, self.ws, "New.lean", "s"), (rank + 1) * 1024)


if __name__ == "__main__":
    unittest.main()
