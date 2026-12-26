#!/usr/bin/env python3
"""scripts/par.py: bounded workers, output in job order for any worker count, exit statuses,
log files, memory and CPU bounds, and cancellation. Offline: the jobs are small shell commands."""
import importlib.util
import io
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
PAR = ROOT / 'scripts/par.py'
spec = importlib.util.spec_from_file_location('par', PAR)
par = sys.modules["par"] = importlib.util.module_from_spec(spec)
spec.loader.exec_module(par)

# Each job writes interleaved stdout/stderr lines, sleeping so that later jobs finish first.
JOB = ('n={}; for i in 1 2 3; do echo "out $n.$i"; echo "err $n.$i" >&2; '
       'sleep 0.0$((7 - n)); done; [ "$n" != 3 ] || exit 7; [ "$n" != 5 ] || kill -TERM $$')


def run_par(*args, env=None):
    result = subprocess.run([sys.executable, '-B', str(PAR), *args], capture_output=True,
                            env=dict(os.environ, **(env or {})))
    return result.returncode, result.stdout.decode(), result.stderr.decode()


class Output(unittest.TestCase):
    def test_long_paths_are_distinct_without_log_files(self):
        prefix = "/tmp/" + "x" * 130
        items = [prefix + "/EnvA/", prefix + "/EnvB/"]
        command = ("--", "printf", "%s\\n", "{}", ":::")
        self.assertEqual(run_par(*command, *items), (0, "".join(s + "\n" for s in items), ""))
        self.assertEqual(run_par(*command, items[0], items[0])[0], 2)
        with tempfile.TemporaryDirectory() as logs:
            # With log files, a name collision must still fail before either job runs.
            self.assertEqual(run_par("--log-dir", logs, *command, *items)[0], 2)
            self.assertEqual(list(Path(logs).iterdir()), [])

    def test_unit_schedule_changes_only_start_order(self):
        spec = importlib.util.spec_from_file_location('units', ROOT / 'scripts/unit-tests.py')
        units = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(units)
        paths = ['short', 'long', 'new', 'tie']
        with tempfile.TemporaryDirectory() as tmp:
            schedule = Path(tmp) / 'times'
            self.assertEqual(units.start_order(paths, schedule), [0, 1, 2, 3])
            schedule.write_text('broken')
            self.assertEqual(units.start_order(paths, schedule), [0, 1, 2, 3])
            schedule.write_text('{"extra":99,"long":4,"short":1,"tie":1,"new":true}')
            order = units.start_order(paths, schedule)
            self.assertEqual(order, [2, 1, 0, 3])
            stats = []
            jobs = [par.Job(p, ['sh', '-c', f'exit {i}']) for i, p in enumerate(paths)]
            with mock.patch.object(par, '_Sampler', side_effect=AssertionError), io.BytesIO() as sink:
                status = par.run(jobs, 2, sink, sink, order=order, stats=stats, wall_only=True)
            self.assertEqual(status, [0, 1, 2, 3])
            self.assertEqual([s['status'] for s in stats], status)
            units.save_times(paths, stats, schedule)
            self.assertEqual(units.start_order(paths, schedule), [1, 2, 3, 0])

    def test_adaptive_dispatch_recovers_after_a_busy_start(self):
        progress = io.StringIO()
        samples = iter([0])
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(par, 'SAMPLE_SECONDS', 0.01), \
                mock.patch.object(par, 'idle_cores', side_effect=lambda: next(samples, 10)), \
                mock.patch.object(par, 'build_ceiling', return_value=18):
            jobs = self.recording_jobs(tmp, [1, 1, 1], together=[0, 1])
            statuses = par.run(jobs, 2, progress=progress, adaptive=True)
        self.assertEqual(statuses, [0, 0, 0])
        self.assertIn('0/3 done, 0 failed | start 1', progress.getvalue())
        self.assertNotIn('0/3 done, 0 failed | start 2', progress.getvalue())

    def test_progress_follows_dispatch_while_output_stays_ordered(self):
        jobs = [par.Job('last', ['echo', 'last']), par.Job('missing', ['/nonexistent/tool']),
                par.Job('first', ['bash', '-c', 'echo first; exit 7'])]
        progress, out = io.StringIO(), io.BytesIO()
        statuses = par.run(jobs, 1, out, io.BytesIO(), order=[2, 1, 0], progress=progress)
        self.assertEqual(statuses, [0, 127, 7])
        self.assertEqual(out.getvalue(), b'last\nfirst\n')
        self.assertEqual(progress.getvalue().splitlines(), [
            '0/3 done, 0 failed | start first', '1/3 done, 1 failed | FAILED exit=7 first',
            '1/3 done, 1 failed | start missing', '2/3 done, 2 failed | FAILED exit=127 missing',
            '2/3 done, 2 failed | start last', '3/3 done, 2 failed | ok last'])

    def test_same_streams_for_any_worker_count(self):
        items = [str(n) for n in range(1, 7)]
        runs = [run_par('--jobs', str(jobs), '--', 'bash', '-c', JOB, ':::', *items) for jobs in (1, 3, 6)]
        self.assertEqual(runs[0], runs[1])
        self.assertEqual(runs[0], runs[2])
        code, out, err = runs[0]
        self.assertEqual(out, ''.join(f'out {n}.{i}\n' for n in range(1, 7) for i in (1, 2, 3)))
        self.assertTrue(err.startswith(''.join(f'err {n}.{i}\n' for n in range(1, 7) for i in (1, 2, 3))))
        # The first failure in job order gives the status; a signal is 128 + its number.
        self.assertEqual(code, 7)
        self.assertIn('par: 2 of 6 jobs failed: 3 (exit 7), 5 (exit 143)', err)

    def test_stream_interleaving_within_a_job_is_kept(self):
        out, err = io.BytesIO(), io.BytesIO()
        merged = []

        class Tee:
            def __init__(self, name, sink):
                self.name, self.sink = name, sink

            def write(self, data):
                merged.append((self.name, data))
                self.sink.write(data)

            def flush(self):
                pass

        jobs = [par.Job(str(n), ['bash', '-c', f'echo a{n}; sleep 0.05; echo b{n} >&2; sleep 0.05; echo c{n}'])
                for n in range(3)]
        self.assertEqual(par.run(jobs, 3, Tee('out', out), Tee('err', err)), [0, 0, 0])
        text = [(name, data.decode()) for name, data in merged]
        self.assertEqual(text, [(stream, f'{line}{n}\n') for n in range(3)
                                for stream, line in (('out', 'a'), ('err', 'b'), ('out', 'c'))])

    def test_item_substitution_and_log_dir(self):
        with tempfile.TemporaryDirectory() as tmp:
            code, out, _ = run_par('--jobs', '2', '--log-dir', tmp, '--', 'echo', 'x{}y', ':::', 'a', 'b c')
            self.assertEqual((code, out), (0, 'xay\nxb cy\n'))
            self.assertEqual(sorted(p.name for p in Path(tmp).iterdir()), ['a.log', 'b_c.log'])
            self.assertEqual((Path(tmp) / 'b_c.log').read_text(), 'xb cy\n')
            self.assertEqual(run_par('--', 'echo', ':::', 'a', 'b')[1], 'a\nb\n')  # appended
        self.assertEqual(run_par('--', 'echo', ':::')[0], 0)
        self.assertNotEqual(run_par('--', 'echo', ':::', 'a', 'a')[0], 0)
        self.assertNotEqual(run_par('--', 'echo')[0], 0)

    def test_missing_command(self):
        code, _, err = run_par('--', '/nonexistent/tool', ':::', 'x')
        self.assertEqual(code, 127)
        self.assertIn('cannot start', err)

    def test_jobs_run_concurrently_up_to_the_bound(self):
        with tempfile.TemporaryDirectory() as tmp:
            # Each job records how many jobs are running when it starts.
            job = (f'touch {tmp}/run.$$; ls {tmp} | grep -c run >> {tmp}/seen.{{}}; sleep 0.3; '
                   f'rm {tmp}/run.$$')
            started = time.monotonic()
            self.assertEqual(run_par('--jobs', '3', '--', 'bash', '-c', job, ':::', *'abcdef')[0], 0)
            elapsed = time.monotonic() - started
            seen = [int((Path(tmp) / f'seen.{c}').read_text()) for c in 'abcdef']
        self.assertLessEqual(max(seen), 3)
        self.assertLess(elapsed, 6 * 0.3)

    def test_jobs_see_a_single_worker(self):
        self.assertEqual(run_par('--jobs', '4', '--', 'bash', '-c', 'echo $AIR2LEAN_JOBS', ':::', 'x')[1], '1\n')

    @staticmethod
    def recording_jobs(tmp, requests, hold_for=(), record_after=(), together=()):
        """Jobs with these memory requests, each recording, when it starts, itself and the jobs
        running then (a line of TMP/seen). A job in `hold_for` (index -> indices) stays running
        until those jobs have finished, and a job in `record_after` (index -> indices) records only
        once those jobs have started or finished (each wait up to 30 s). The jobs in `together`
        each stay running until all of them have recorded: the overlap the test asserts depends
        neither on how long a loaded host takes between two spawns, nor on which of two jobs
        spawned together runs its first command first, nor on how long a job's fixed run time is
        against the slowest start among the jobs meant to overlap it."""
        holds, afters = dict(hold_for), dict(record_after)
        wait = 'for i in $(seq 300); do {} && break; sleep 0.1; done'
        job = (f'touch {tmp}/run.$JOB; '
               f'for w in $AFTER; do {wait.format(f"[ -e {tmp}/run.$w -o -e {tmp}/done.$w ]")}; done; '
               f'echo "$JOB $(ls {tmp} | grep run | tr \'\\n\' \' \')" >> {tmp}/seen; touch {tmp}/rec.$JOB; '
               f'for w in $TOGETHER; do {wait.format(f"[ -e {tmp}/rec.$w ]")}; done; '
               f'for w in $WAIT; do {wait.format(f"[ -e {tmp}/done.$w ]")}; done; '
               f'sleep 1; rm {tmp}/run.$JOB; touch {tmp}/done.$JOB')
        names = lambda indices: ' '.join(map(str, indices))
        return [par.Job(str(i), ['bash', '-c', job], mem_mib=m,
                        env=dict(os.environ, JOB=str(i), WAIT=names(holds.get(i, [])), AFTER=names(afters.get(i, [])),
                                 TOGETHER=names(together if i in together else [])))
                for i, m in enumerate(requests)]

    def test_order_and_memory_requests(self):
        with tempfile.TemporaryDirectory() as tmp:
            requests = [600, 600, 300, 300, 300]
            # Jobs 2-4 fill the budget: none ends before all three have recorded, so job 1 (600)
            # cannot be admitted, and so record, before the last of them has.
            jobs = self.recording_jobs(tmp, requests, together=[2, 3, 4])
            with open(os.devnull, 'wb') as null:
                self.assertEqual(par.run(jobs, 5, null, null, order=[4, 3, 2, 1, 0], mem_budget_mib=1000), [0] * 5)
            seen = [line.split() for line in (Path(tmp) / 'seen').read_text().splitlines()]
        self.assertEqual(sorted(s[0] for s in seen[:3]), ['2', '3', '4'])  # the order, within the budget
        self.assertEqual([s[0] for s in seen[3:]], ['1', '0'])
        for _started, *running in seen:  # the running jobs' requests never exceed the budget
            self.assertLessEqual(sum(requests[int(r.split('.')[1])] for r in running), 1000)
        with self.assertRaises(ValueError):
            par.run(jobs, 1, order=[0, 0, 1, 2, 3])

    def test_a_small_job_passes_a_waiting_large_one(self):
        with tempfile.TemporaryDirectory() as tmp:
            # 900 does not fit beside 800, 100 does: it starts at once instead of waiting behind 900.
            # 800 runs until 100 is done and 100 records once 800 has started, so 100 sees 800
            # exactly when it was admitted beside it; had it waited behind 900, 800 would be gone.
            jobs = self.recording_jobs(tmp, [800, 900, 100], hold_for={0: [2]}, record_after={2: [0]})
            with open(os.devnull, 'wb') as null:
                self.assertEqual(par.run(jobs, 3, null, null, mem_budget_mib=1000), [0] * 3)
            seen = {line.split()[0]: line.split()[1:] for line in (Path(tmp) / 'seen').read_text().splitlines()}
        self.assertEqual(sorted(seen['2']), ['run.0', 'run.2'])
        self.assertEqual(seen['1'], ['run.1'])

    def test_stats(self):
        # A child that holds 64 MiB for a few samples: its group's peak and its kind are recorded.
        hold = f'{sys.executable} -c "import os, time; x = os.urandom(1 << 20) * 64; time.sleep(3 * {par.SAMPLE_SECONDS})"'
        jobs = [par.Job('a', ['bash', '-c', hold]), par.Job('b', ['bash', '-c', 'exit 3'])]
        stats = []
        with open(os.devnull, 'wb') as null:
            self.assertEqual(par.run(jobs, 2, null, null, stats=stats), [0, 3])
        self.assertEqual([sorted(s) for s in stats], [['busy_s', 'elapsed_s', 'ended', 'peak_rss_kib', 'status']] * 2)
        self.assertEqual([s['status'] for s in stats], [0, 3])
        self.assertGreaterEqual(stats[0]['elapsed_s'], 3 * par.SAMPLE_SECONDS)
        self.assertGreater(stats[0]['peak_rss_kib'], 64 << 10)
        self.assertGreater(stats[0]['busy_s'].get('python', 0), 0)

    def test_stats_count_a_child_in_a_session_of_its_own(self):
        # A build-guard sub-admission runs its workload in a new session: its memory is the job's.
        # Release the child after a real sample, regardless of how long ps
        # takes. A missing sample still fails, with a bounded child lifetime.
        with tempfile.TemporaryDirectory() as tmp:
            sampled = Path(tmp) / 'sampled'
            child = ('import os, time\nx = os.urandom(1 << 20) * 64\n'
                     'end = time.monotonic() + 30\n'
                     f'while not os.path.exists({str(sampled)!r}) and time.monotonic() < end: time.sleep(0.05)')
            hold = (f'import subprocess, sys; subprocess.run([sys.executable, "-c", {child!r}], '
                    'start_new_session=True, check=True)')
            measure = par.group_usage

            def observe(text, groups):
                rss, kinds = measure(text, groups)
                if any(size > 64 << 10 for size in rss.values()):
                    sampled.touch()
                return rss, kinds

            stats = []
            with open(os.devnull, 'wb') as null, mock.patch.object(par, 'group_usage', observe):
                self.assertEqual(par.run([par.Job('a', [sys.executable, '-c', hold])], 1, null, null, stats=stats), [0])
        self.assertGreater(stats[0]['peak_rss_kib'], 64 << 10)

    def test_group_usage(self):
        ps = '\n'.join(['  10     1   10  1000 bash',
                        '  11    10   10  2000 python3',
                        '  12    11   12 50000 lean',      # a session of its own under the job
                        '  13    12   12   500 lake',
                        '  20     1   20  7000 bash',      # another job
                        '  21     1   10   300 orphan',    # reparented, still in the group
                        'garbage'])
        usage, kinds = par.group_usage(ps, {10, 20, 30})
        self.assertEqual(usage, {10: 53800, 20: 7000, 30: 0})
        self.assertEqual(kinds[10], {'other', 'python', 'lean', 'lake'})
        self.assertEqual(kinds[30], set())


class Workers(unittest.TestCase):
    def test_full_build_resamples_between_graphs_unless_pinned(self):
        # Exercise the inner driver without running Lean or touching build outputs.
        driver = r'''
        python3() {
          if [[ $2 = scripts/par.py ]]; then
            read -r count
            echo "$count"
          elif [[ $2 = scripts/cas.py ]]; then
            while [[ $1 != --lean-threads ]]; do shift || return 1; done
            echo "guard $2 $4"
          fi
        }
        lean() { echo /unused; }
        export -f python3 lean
        export AIR2LEAN_FULL_BUILD_INNER=elastic
        bash scripts/full-build.sh --no-fixtures --logs "$@"
        '''
        for args, expected, canon in [([], ['1', '12', '4', '9'], '4'),
                                      (['--lean-threads', '3'], ['3'] * 4, '3'),
                                      (['--rss-mib', '768'], ['1', '12', '4', '9'], '1')]:
            with tempfile.TemporaryDirectory() as logs:
                output = subprocess.check_output(
                    ['bash', '-c', driver, 'test', logs, *args], cwd=ROOT,
                    input='1\n12\n4\n9\n', text=True)
            guards = [line.split()[1:] for line in output.splitlines() if line.startswith('guard ')]
            self.assertEqual([threads for threads, _ in guards], expected)
            self.assertEqual([jobs for _, jobs in guards], ['1', '1', expected[2], canon])

    @mock.patch.object(par.sys, 'platform', 'darwin')
    @mock.patch.object(par, 'cpu_count', return_value=18)
    @mock.patch.object(par.subprocess, 'check_output')
    def test_build_workers(self, sample, cores):
        for output, expected in [('0.0', 18), ('200.0\n99.9', 15), ('1900', 1),
                                 ('invalid', 8), ('', 8)]:
            sample.return_value = output
            self.assertEqual(par.build_workers(), expected)
        sample.return_value = '1800'
        self.assertEqual(par.build_workers(4), 4)
        sample.return_value = '1500'
        self.assertEqual(par.build_workers(4), 7)
        sample.side_effect = subprocess.TimeoutExpired('ps', 3)
        self.assertEqual(par.build_workers(), 8)

    def test_bounds(self):
        with mock.patch.dict(os.environ, {'AIR2LEAN_JOBS': '6', 'AIR2LEAN_MEM_MIB': '4000'}):
            self.assertEqual(par.workers(), 6)
            self.assertEqual(par.workers(mem_mib=1000), 4)
            self.assertEqual(par.workers(mem_mib=8000), 1)
            self.assertEqual(par.workers(jobs=2, mem_mib=1000), 2)
            self.assertEqual(par.workers(count=3), 3)
            self.assertEqual(par.workers(count=0), 1)
        with mock.patch.dict(os.environ, {'AIR2LEAN_JOBS': 'two'}):
            with self.assertRaises(SystemExit):
                par.workers()

    def test_cgroup_limits(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(par, 'CGROUP', Path(tmp)), \
                mock.patch.dict(os.environ, {'AIR2LEAN_MEM_MIB': ''}):
            (Path(tmp) / 'cpu.max').write_text('400000 100000\n')
            (Path(tmp) / 'memory.max').write_text(str(10 << 30) + '\n')
            self.assertEqual(par.cpu_count(), min(4, par.cpu_count()))
            self.assertLessEqual(par.cpu_count(), 4)
            self.assertEqual(par.memory_budget_mib(), int((10 << 30) * par.MEM_FRACTION) >> 20)
            (Path(tmp) / 'cpu.max').write_text('max 100000\n')
            (Path(tmp) / 'memory.max').write_text('max\n')
            self.assertGreaterEqual(par.memory_budget_mib(), 1)
            self.assertGreaterEqual(par.cpu_count(), 1)

    def test_print_jobs(self):
        self.assertEqual(run_par('--print-jobs', '--jobs', '5', '--count', '2')[1], '2\n')
        self.assertEqual(run_par('--print-jobs', env={'AIR2LEAN_JOBS': '3'})[1], '3\n')


class Determinism(unittest.TestCase):
    """tests/roadmap/parallel/determinism.py accepts a par run and rejects a worker-count leak."""

    def determinism(self, script, tmp):
        out = Path(tmp) / 'out'
        return subprocess.run([sys.executable, '-B', str(ROOT / 'tests/roadmap/parallel/determinism.py'),
                               '--jobs', '3', '--output', str(out), '--', 'bash', '-c', script],
                              capture_output=True, text=True, cwd=tmp)

    def test_identical_and_differing_runs(self):
        with tempfile.TemporaryDirectory() as tmp:
            ok = self.determinism(f'mkdir out; python3 -B {PAR} -- bash -c "echo {{}} > out/{{}}; echo {{}}" '
                                  '::: a b c d; echo "[1/2] Built X (0.$RANDOM s)"', tmp)
            self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
            self.assertIn('identical', ok.stdout)
            leak = self.determinism('mkdir out; echo $AIR2LEAN_JOBS > out/jobs', tmp)
            self.assertEqual(leak.returncode, 1, leak.stdout + leak.stderr)
            self.assertIn('-1\n+3', leak.stderr)


class Cancel(unittest.TestCase):
    def test_signal_stops_every_job(self):
        with tempfile.TemporaryDirectory() as tmp:
            job = f'echo $$ > {tmp}/pid.{{}}; trap "" TERM; while :; do sleep 0.05; done'
            process = subprocess.Popen([sys.executable, '-B', str(PAR), '--jobs', '3', '--', 'bash', '-c', job,
                                        ':::', 'a', 'b', 'c'], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            deadline = time.monotonic() + 20
            while len(list(Path(tmp).glob('pid.*'))) < 3:
                self.assertLess(time.monotonic(), deadline)
                time.sleep(0.05)
            pids = [int(p.read_text()) for p in Path(tmp).glob('pid.*')]
            process.send_signal(signal.SIGTERM)
            process.communicate(timeout=60)
            self.assertEqual(process.returncode, 128 + signal.SIGTERM)
            for pid in pids:
                with self.assertRaises(ProcessLookupError):
                    os.kill(pid, 0)


class Timeout(unittest.TestCase):
    def run_jobs(self, jobs, workers=3):
        out, err = io.BytesIO(), io.BytesIO()
        started = time.monotonic()
        statuses = par.run(jobs, workers, out, err)
        return statuses, out.getvalue().decode(), err.getvalue().decode(), time.monotonic() - started

    def test_a_hung_job_fails_and_the_others_finish(self):
        with tempfile.TemporaryDirectory() as tmp:
            hang = f'echo $$ > {tmp}/pid; echo before; sleep 0.3 & while :; do sleep 0.05; done'
            jobs = [par.Job('ok', ['bash', '-c', 'echo first']),
                    par.Job('hung', ['bash', '-c', hang], timeout_s=2),
                    par.Job('slow', ['bash', '-c', 'sleep 3; echo last'], timeout_s=30),  # ends after `hung` is stopped
                    par.Job('fails', ['bash', '-c', 'exit 3'], timeout_s=30)]
            statuses, out, err, elapsed = self.run_jobs(jobs)
            self.assertEqual(statuses, [0, par.TIMEOUT_STATUS, 0, 3])
            self.assertEqual(out, 'first\nbefore\nlast\n')
            self.assertEqual(err, 'par: hung: timed out after 2 s\n')
            self.assertLess(elapsed, par.GRACE_SECONDS)
            with self.assertRaises(ProcessLookupError):
                os.kill(int(Path(tmp, 'pid').read_text()), 0)

    def test_a_job_that_ignores_term_is_killed_and_a_detached_child_does_not_hold_the_run(self):
        # The job ignores TERM; its child in a session of its own keeps both pipes open.
        hold = ('import os, subprocess, sys, signal, time\n'
                'signal.signal(signal.SIGTERM, signal.SIG_IGN)\n'
                'child = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(60)"], start_new_session=True)\n'
                'print(child.pid, flush=True)\n'
                'time.sleep(60)\n')
        with mock.patch.object(par, 'GRACE_SECONDS', 0.5):
            statuses, out, err, elapsed = self.run_jobs([par.Job('deaf', [sys.executable, '-c', hold], timeout_s=2)], 1)
        self.assertEqual(statuses, [par.TIMEOUT_STATUS])
        self.assertIn('timed out after 2 s', err)
        self.assertLess(elapsed, 30)
        os.kill(int(out), signal.SIGKILL)  # the detached child is not the run's to stop

    def test_command_line(self):
        code, out, err = run_par('--jobs', '2', '--timeout', '1', '--', 'bash', '-c', 'echo {}; [ {} = a ] || sleep 30',
                                 ':::', 'a', 'b')
        self.assertEqual((code, out), (par.TIMEOUT_STATUS, 'a\nb\n'))
        self.assertEqual(err, 'par: b: timed out after 1 s\npar: 1 of 2 jobs failed: b (exit 124)\n')

    def test_log_and_stats_of_a_timed_out_job(self):
        with tempfile.TemporaryDirectory() as tmp, open(os.devnull, 'wb') as null:
            stats = []
            jobs = [par.Job('hung', ['bash', '-c', 'echo before; sleep 30'], timeout_s=2)]
            self.assertEqual(par.run(jobs, 1, null, null, log_dir=Path(tmp), stats=stats), [par.TIMEOUT_STATUS])
            self.assertEqual(Path(tmp, 'hung.log').read_text(), 'before\npar: hung: timed out after 2 s\n')
            self.assertEqual(stats[0]['status'], par.TIMEOUT_STATUS)


if __name__ == '__main__':
    unittest.main(verbosity=2)
