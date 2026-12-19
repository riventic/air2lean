#!/usr/bin/env python3
"""Admit POSIX build workloads within a machine-wide memory budget and record reactive
resource-budget evidence.

Admission (the lock `--lock`, default AIR2LEAN_BUILD_LOCK or ~/.cache/air2lean/build.lock):
- Memory slots. The budget (`--mem-budget-mib`, default AIR2LEAN_BUILD_MEM_MIB, else 75% of
  physical memory) is split into slots of 1 GiB, files `<lock>.d/slot-NNN`. A workload holds
  ceil(--rss-mib / 1 GiB) of them (at most all), and --rss-mib is a hard limit (the guard stops
  a workload above it), so the guarded workloads together stay within the budget: several
  worktrees build at once while memory allows, and the rest wait.
- One build per Lake workspace. Lake has no build lock of its own, so two builds in one checkout
  must not overlap: a workload holds `<lock>.d/ws-<digest of the git top level of --cwd>`
  exclusively, or shared with `--shared-workspace` (a workload that writes nothing Lake owns,
  e.g. `lake env lean` of files into a private directory).
- `<lock>` itself: held shared by every workload, exclusively with `--exclusive` (timing
  measurements: nothing else guarded runs meanwhile). A guard of an older checkout takes it
  exclusively, so it still runs alone.
- Fairness: acquirers queue on `<lock>.d/queue`; the one holding it (the head) collects its slots
  while later ones wait behind it, so a large workload is not starved by small ones.
- Backfill: short of its slots, the head keeps only a reservation, ceil(weight x time in
  the queue / --backfill-ramp) slots (default 900 s; all of them from then on; a
  head that gave the queue to a ticket goes on from there), and publishes in
  `<lock>.d/heads/` (flock-held) the part of it that it does not hold yet and the slots it still
  lacks. A normal guard waiting behind it, with no drain ticket queued, may run ahead in what is
  left: it takes all its slots at once, only when the head's unmet reservation is free besides
  them and the free slots would not admit the head now (serialized by `<lock>.d/register`, taken
  without blocking). So the head's admission is never delayed by more than the ramp plus the
  backfilled workloads already running, each bounded by its --timeout. A queue holder that
  publishes nothing (a guard of an older checkout) gets no backfill. Guards may see different
  budgets (one raised while others wait): a head publishes its capacity, and a guard that numbers
  more slots may also run in slots beyond every head's capacity, which no head can take.
- Drain tickets: a merge guard (AIR2LEAN_GUARD_PRIORITY=merge or --priority merge, only for the
  coordinator's integration gate) and an `--exclusive` guard take a ticket
  `<lock>.d/merge/<ns>-<pid>-<lane>`, flock-held by its guard. While a ticket is queued no normal
  guard is admitted, and one still collecting slots gives them back (it runs nothing yet); running
  workloads are never touched. Tickets are served in arrival order, merge and exclusive alike: the
  head merge guard collects its slots, the head exclusive guard holds the queue until every
  running workload has ended and then runs alone. So an exclusive guard waits at most for the
  longest running workload plus the ticket holders ahead of it, a merge guard for the ones ahead
  of it; neither lane can starve the other (a strict priority either way would let a stream of
  one lane starve the other). Without a ticket the order is that of normal guards. A dead guard's
  ticket is not held, so the next guard to look removes it. The directory keeps its name from
  the merge lane: guards of checkouts since then treat every ticket as a merge ticket, so they
  wait behind an exclusive one too.
- Background lane (AIR2LEAN_GUARD_PRIORITY=background or --priority background: work no one
  waits on, such as a periodic health run). Every other guard that has to wait (for its
  workspace, the queue or slots) publishes a flock-held entry in `<lock>.d/waiting/` until its
  admission ends the wait, also between two queue heads. A background guard never
  queues: it holds no ticket and no workspace while it waits, never becomes the queue head and
  never backfills. Once a second, while no ticket and no waiting entry exist, it tries to take
  its workspace, the queue, `<lock>` and all its slots at once; short of any, it gives
  everything back. So it is admitted only while no other guard waits for admission, and it waits
  as long as others do, bounded by --lock-wait. Running workloads are never touched, a running
  background workload included. --exclusive takes the exclusive lane whatever the priority.
- Usage-aware charge (Linux only). --rss-mib stays the hard limit, but a workload whose command
  ran before is charged its measured need instead: the guard keeps the last 5 runs of each
  command (`<lock>.d/history/<key>.json`; the key is the command with its workspace path
  abstracted, its directory in the workspace, the phase, profile, jobs and Lean threads), and
  after 2 successes among them, with none stopped at its limit, preempted or SIGKILLed (exit 137,
  the OOM killer), it holds the slots of ceil(1.3 x the largest sampled peak of those successes)
  MiB instead of those of --rss-mib. The declared limits of the running workloads still add up to
  at most 1.5 x the budget: an overcommitted workload registers its excess (declared minus held
  slots) in `<lock>.d/running/`, flock-held, the registered excess stays within 0.5 x the budget,
  and a workload that would break that holds its declared slots instead. Backstop: when
  MemAvailable falls below max(2 GiB, 10% of RAM), the youngest overcommitted workload is stopped
  (outcome `preempted`, at most one per 5 s and lock) and the guard runs it again holding its
  declared slots, within what is left of --lock-wait and --timeout; the report keeps the stopped
  run in `preempted_run`, the log its output. Never overcommitted: macOS (no MemAvailable), a
  cgroup-limited process (a container's --memory: MemAvailable does not show it), --lock-wait 0
  (a preempted run could not wait), --exclusive and --no-overcommit.
- Elastic workloads (--elastic; scripts/full-build.sh, scripts/fixture-checks.sh). A long
  workload made of many parts (Lean processes, fixture units) holds only a small base
  (--rss-mib) for itself, and each part holds slots of its own while it runs: a guard started in
  it with --sub-admission, charged --charge-mib (its measured need), which is also its limit and
  takes no excess (its declared bound is the retry's). A part over its charge is stopped and run again at
  its declared --rss-mib (at most PROCESS_MIB, 11000: under the 12 GiB per-process watchdog), so a
  wrong measurement costs a retry, never the host. Enclosing guards leave a part's subtree out
  of their sums. Its guard publishes a cover, its pid in `<lock>.d/leaf-covers/`, flock-held from
  before its workload starts until the guard is done (across a run again, so its own process
  between the two runs too), and a cover stays LEAF_GRACE (300 s) after the first read that finds
  it no longer held (`leaf_roots`). An enclosing guard notes the time, reads the process table,
  then reads the covers (and the parts' entries in `<lock>.d/leaves/`, all a part of a checkout
  before covers publishes), and decides on that table only when all of this took at most
  LEAF_GRACE. The invariant: a process is charged to the enclosing guard only if no leaf entry
  covered it at any time between the two reads that bracket its table (the time before it, the
  covers after it). A pid reused within LEAF_GRACE can only leave a process out, never charge
  one. With --lean-processes SYSROOT every
  Lean elaboration of the workload is such a part, charged 1.3 x its module's measured peak
  (scripts/lean-peaks.py; a guess for a changed or new module), through a sysroot whose
  `bin/lean` runs it as `build-guard.py --lean-process` (`lean_processes_env`). Parts queue like any guard, so memory
  goes back between them and to other workloads. Bounds: the bases of the admitted elastic
  workloads (`<lock>.d/elastic/`, under `<lock>.d/register`) leave PROCESS_MIB of the budget free,
  and a part takes its workload's lifeline (`<lock>.d/lifeline/<workload>`) only while none of
  that workload's parts runs. The lifeline reserves, it does not drain: its ticket
  (`<lock>.d/lifeline-tickets/`, apart from the drain tickets) is served behind the merge
  tickets, which wait for no running workload, and ahead of every exclusive one, which waits for
  the elastic workload. Behind no drain ticket the first lifeline leads the normal lane as its
  queue head, except for the normal guards that began to wait before it and fit beside the
  slots that stay held while every elastic workload waits (`Admission.my_turn`, `pinned`: all
  that other guards hold but the running parts', so the bases and the other running workloads):
  for a sub-admission this exception requires that it already reached the queue head.
  Those guards are admitted once the running parts end, so each comes first once. A normal guard that
  the running workloads keep out gives the queue and every slot it collected to the lifelines
  and keeps its place among the normal guards (`leads`) and its reservation published
  (`lend`), so only lifelines pass it or run in what it gave back. The
  invariant: no waiting normal guard keeps a slot from a queued lifeline unless the end of
  running parts alone admits it. Normal guards backfill beside its reservation as beside any head. A
  lifeline whose turn it is mirrors its ticket in `merge/` while a guard of an older checkout
  may keep the queue from it (`Admission.mirror_lifeline`). So every elastic workload
  progresses: some part of it runs, or its lifeline comes up and finds PROCESS_MIB that no base
  holds once its ramp has passed and the running workloads, backfilled ones included, end (each
  bounded by its --timeout); an elastic guard with no room waits outside the queue and holds
  nothing. Where the budget has no such
  room, or inside a guard that is not elastic, `elastic_plan` (`--elastic-plan BASE`) tells the
  scripts to run one plain admission instead.
Never take a private lock lane (another AIR2LEAN_BUILD_LOCK) to get around a wait: the budget
is only a bound when every heavy workload of the machine goes through the same lock.
--lock-wait bounds the whole admission; exit 75 (lock_busy) when it is exceeded."""

import argparse
import contextlib
import datetime
import fcntl
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import platform
import selectors
import shlex
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time


def digest(path):
    h = hashlib.sha256()
    with open(path, "rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def file_evidence(path, cache=None):
    path = Path(path).resolve()
    try:
        info = path.stat()
        if not stat.S_ISREG(info.st_mode):
            return {"path": str(path), "unavailable": "not a regular file"}
        identity = (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns)
        if cache is None:
            fingerprint = {"sha256": digest(path), "bytes": info.st_size}
        else:
            if identity not in cache:
                cache[identity] = {"sha256": digest(path), "bytes": info.st_size}
            fingerprint = cache[identity]
        return {"path": str(path), **fingerprint}
    except OSError as error:
        return {"path": str(path), "unavailable": str(error)[:256]}


def revision(cwd):
    def git(*args):
        # Read repository state only; never invoke a compiler/version probe.
        result = subprocess.run(["git", "-C", str(cwd), *args],
                                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                timeout=5, check=True, text=True)
        return result.stdout.strip()
    try:
        return {"head": git("rev-parse", "HEAD"),
                "tracked_dirty": bool(git("status", "--porcelain", "--untracked-files=no"))}
    except (OSError, subprocess.SubprocessError):
        return {"unavailable": True}


def executable(tool, cwd):
    if os.path.dirname(tool):
        path = cwd / tool
        return str(path) if path.is_file() and os.access(path, os.X_OK) else None
    search = os.pathsep.join(str(cwd / directory) for directory in os.get_exec_path())
    return shutil.which(tool, path=search)


# One ps attempt gets PS_TIMEOUT seconds: on the shared dev Mac under heavy load ps took more
# than 5 s. The memory cap must not stay unenforced for long, so the sampling loop tolerates
# failed or slow samples only for SAMPLE_STALE seconds since the last good sample: four full
# attempts, so ps stalls of ~10-15 s (seen under load) are ridden out, while the cap is never
# blind for much longer than a minute, after that the guard stops the workload (guard_error).
PS_TIMEOUT = 15
SAMPLE_STALE = 60


def processes(timeout=PS_TIMEOUT):
    # Both macOS and Linux ps provide these columns. lstart distinguishes reused
    # PIDs when following observed descendants; it has one-second resolution.
    env = os.environ | {"LC_ALL": "C"}
    result = subprocess.run(["ps", "-axo", "pid=,ppid=,pgid=,rss=,time=,lstart=,stat=,comm="],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            timeout=timeout, check=True, text=True, env=env)
    rows = {}
    for line in result.stdout.splitlines():
        fields = line.split(None, 11)
        if len(fields) != 12:
            raise RuntimeError("unrecognized ps process row")
        pid, parent, group, rss = map(int, fields[:4])
        if fields[10].startswith("Z"):
            continue  # an orphaned zombie is already stopped and cannot be killed
        rows[pid] = {"parent": parent, "group": group, "rss_kib": rss, "cpu_s": cpu_seconds(fields[4]),
                     "start": " ".join(fields[5:10]), "name": Path(fields[11]).name}
    return rows


def cpu_seconds(text):
    """A ps `time` value in seconds: `[[dd-]hh:]mm:ss[.cc]` (Linux: whole seconds; macOS: cc)."""
    days, _, clock = text.rpartition("-")
    seconds = 0.0
    for field in clock.split(":"):
        seconds = seconds * 60 + float(field)
    return (int(days) if days else 0) * 86400 + seconds


class Tree:
    def __init__(self, root):
        self.root = root
        self.seen = {}
        self.original_group_gone = False

    def owned(self, rows):
        # The initial process group also catches children orphaned before our
        # first sample. Known descendants remain owned after reparenting/setsid.
        owned = {pid for pid, row in rows.items() if row["group"] == self.root}
        if not owned:
            self.original_group_gone = True
        owned.update(pid for pid, started in self.seen.items()
                     if pid in rows and rows[pid]["start"] == started)
        pending = list(owned)
        children = {}
        for pid, row in rows.items():
            children.setdefault(row["parent"], []).append(pid)
        while pending:
            for pid in children.get(pending.pop(), []):
                if pid not in owned:
                    owned.add(pid)
                    pending.append(pid)
        self.seen = {pid: rows[pid]["start"] for pid in owned}
        return owned


def parallel_zig(rows, owned, names, jobs=1):
    """More than `jobs` Zig compiler invocations (docs/build-budgets.md). Linux comm truncates to
    15 bytes. Prefix collisions are intentionally conservative: refusing ambiguous parallel work
    is safer than missing it."""
    observed_names = names | {name.encode()[:15].decode(errors="replace") for name in names}
    zig = {pid for pid in owned if rows[pid]["name"] in observed_names}
    # One invocation counts once: a Zig process whose parent is a Zig process is part of its
    # parent's invocation. Zig 0.14-0.17 start Zig children only for a compiler's own tools
    # (`zig clang`, `zig ld.lld`, `zig rc`), never several compilers.
    invocations = {pid for pid in zig if rows[pid]["parent"] not in zig}
    # An invocation that supervises others through non-Zig processes is not counted, they are:
    # the `zig build` driver of 0.14-0.16 above its build runner (0.17 execs into the runner).
    ancestors = set()
    for pid in invocations:
        parent = rows[pid]["parent"]
        while parent in owned and parent not in ancestors:
            ancestors.add(parent)
            parent = rows[parent]["parent"]
    return len(invocations - ancestors) > jobs


def signal_groups(groups, sig):
    for group in groups:
        if group <= 0 or group == os.getpgrp():
            raise RuntimeError("child unexpectedly joined coordinator process group")
        try:
            os.killpg(group, sig)
        except ProcessLookupError:
            pass
        except PermissionError:
            # macOS answers EPERM for a group that only zombies are left in (the workload ended
            # between the sample and the signal). Not a failure: `stop_tree` checks that no
            # process of the tree is left, and reports cleanup_failed if one is.
            pass


def signal_workload(child, tree, sig, ps_timeout=PS_TIMEOUT):
    try:
        rows = processes(ps_timeout)
        groups = {rows[pid]["group"] for pid in tree.owned(rows)}
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError):
        # The unreaped leader reserves its PID/PGID even after exit. Do not
        # condition this fallback on poll(): surviving children still need it.
        groups = set() if tree.original_group_gone else {child.pid}
    signal_groups(groups, sig)


def peek_status(child):
    # WNOWAIT retains the leader as a PID anchor until all cleanup attempts end.
    info = os.waitid(os.P_PID, child.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT)
    if info is None:
        return None
    return info.si_status if info.si_code == os.CLD_EXITED else -info.si_status


def stop_tree(child, tree, grace, ps_timeout=PS_TIMEOUT):
    # Keep the global lock until both the leader and observed descendants stop.
    # If ps fails, the original group can still be stopped without guessing PIDs.
    signal_workload(child, tree, signal.SIGTERM, ps_timeout)
    end = time.monotonic() + grace
    while time.monotonic() < end:
        try:
            rows = processes(ps_timeout)
            owned = tree.owned(rows)
            if not owned:
                return True
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError):
            pass
        time.sleep(min(0.05, max(0, end - time.monotonic())))
    signal_workload(child, tree, signal.SIGKILL, ps_timeout)
    end = time.monotonic() + 5
    while time.monotonic() < end:
        try:
            if not tree.owned(processes(ps_timeout)):
                return True
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError):
            return False
        time.sleep(0.01)
    return False


class Progress:
    """The idle limit (--idle-minutes). The workload progresses when its tree starts a process (a
    process is its PID and start time), writes output, or gains max(1 s, 1% of the limit) of CPU
    time in the processes seen before (`ps` shows a process's own time only: the time of an ended
    child is lost, so a stream of short tools counts by their starts). It is hung after `idle`
    seconds without progress. A working build always shows one of the three; a deadlocked one
    (Lake waiting on itself at 0% CPU) shows none."""

    def __init__(self, idle, now):
        self.idle = idle
        self.step = max(1.0, idle / 100)
        self.cpu = {}
        self.output = 0
        self.gained = 0.0
        self.since = now

    def hung(self, rows, owned, output_bytes, now):
        cpu = {(pid, rows[pid]["start"]): rows[pid]["cpu_s"] for pid in owned}
        self.gained += sum(max(0.0, seconds - self.cpu.get(key, seconds)) for key, seconds in cpu.items())
        if self.gained >= self.step or cpu.keys() - self.cpu.keys() or output_bytes != self.output:
            self.gained, self.since = 0.0, now
        self.cpu, self.output = cpu, output_bytes
        return now - self.since >= self.idle


class Sampler:
    """Process tables for the monitoring loop. A failed or slow ps is retried at the next
    sample and the last good table is not reused; only when no sample succeeded for `stale`
    seconds does it raise (the guard then aborts and stops the workload)."""

    def __init__(self, ps_timeout, stale):
        self.ps_timeout = ps_timeout
        self.stale = stale
        self.last_good = time.monotonic()
        self.failures = 0

    def sample(self):
        """The rows, or None for a failed sample inside the stale window."""
        try:
            rows = processes(self.ps_timeout)
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
            self.failures += 1
            if time.monotonic() - self.last_good >= self.stale:
                raise RuntimeError(f"no process sample for {self.stale} s, last error: "
                                   f"{type(error).__name__} {error}"[:256]) from error
            return None
        self.last_good = time.monotonic()
        return rows

    def require(self):
        """Rows of a decision that cannot be made without them (the workload has exited)."""
        while (rows := self.sample()) is None:
            time.sleep(0.05)
        return rows


def atomic_report(path, report):
    path.parent.mkdir(parents=True, exist_ok=True)
    data = json.dumps(report, sort_keys=True, indent=2) + "\n"
    if len(data.encode()) > 128 * 1024:
        raise RuntimeError("report exceeds 128 KiB limit")
    fd, temporary = tempfile.mkstemp(prefix=".build-guard-", dir=path.parent)
    try:
        with os.fdopen(fd, "w") as out:
            out.write(data)
        os.replace(temporary, path)
    finally:
        Path(temporary).unlink(missing_ok=True)


PRIORITIES = ("normal", "merge", "background")


def positive(value):
    value = float(value)
    if not 0 < value < float("inf"):
        raise argparse.ArgumentTypeError("must be a finite positive number")
    return value


def non_negative(value):
    value = float(value)
    if not 0 <= value < float("inf"):
        raise argparse.ArgumentTypeError("must be a finite non-negative number")
    return value


def parse_args(argv):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cwd", type=Path, default=Path.cwd())
    p.add_argument("--lock", type=Path, default=Path(os.environ.get(
        "AIR2LEAN_BUILD_LOCK", str(Path.home() / ".cache/air2lean/build.lock"))))
    p.add_argument("--report", type=Path, help="JSON report (required unless --sub-admission)")
    p.add_argument("--log", type=Path, help="the workload's output (required unless --sub-admission: "
                                            "its stdout passes through, its stderr is inherited)")
    p.add_argument("--timeout", type=positive, default=900)
    p.add_argument("--idle-minutes", type=non_negative, default=None,
                   help="stop the workload as hung after this many minutes without progress: no "
                        "process started, no output, under max(1 s, 1%% of the limit) of CPU time "
                        "(AIR2LEAN_GUARD_IDLE_MINUTES, else 0: no limit)")
    p.add_argument("--rss-mib", type=positive, default=8192)
    p.add_argument("--interval", type=positive, default=0.25)
    p.add_argument("--grace", type=positive, default=2)
    p.add_argument("--ps-timeout", type=positive, default=PS_TIMEOUT,
                   help="seconds one ps sample may take")
    p.add_argument("--sample-stale", type=positive, default=SAMPLE_STALE,
                   help="abort when no ps sample succeeded for this many seconds")
    p.add_argument("--jobs", type=int, default=1,
                   help="parallel jobs the workload may run (AIR2LEAN_JOBS, leaf Zig compilers)")
    p.add_argument("--lean-threads", type=int, default=1, help="LEAN_NUM_THREADS of the workload")
    p.add_argument("--lock-wait", type=non_negative, default=None,
                   help="seconds to wait for admission (AIR2LEAN_LOCK_WAIT, else 0: fail at once)")
    p.add_argument("--mem-budget-mib", type=positive, default=None,
                   help="memory budget of all guarded workloads (AIR2LEAN_BUILD_MEM_MIB, else 75%% of RAM)")
    p.add_argument("--exclusive", action="store_true",
                   help="run alone: no other guarded workload of this lock meanwhile (timing runs); "
                        "while it waits, no new workload is admitted")
    p.add_argument("--no-overcommit", action="store_true",
                   help="hold the slots of --rss-mib, whatever earlier runs of the command needed")
    p.add_argument("--backfill-ramp", type=non_negative, default=BACKFILL_RAMP,
                   help="seconds over which a waiting queue head's reservation grows to all its slots "
                        "(backfill: smaller workloads may run in the rest meanwhile; 0: reserve at once)")
    p.add_argument("--shared-workspace", action="store_true",
                   help="share the Lake workspace with other shared workloads (writes nothing Lake owns)")
    p.add_argument("--priority", choices=PRIORITIES, default=None,
                   help="admission lane (AIR2LEAN_GUARD_PRIORITY, else normal); merge is only for the "
                        "coordinator's integration gate; background waits until nothing else does")
    p.add_argument("--elastic", action="store_true",
                   help="its descendants may take sub-admissions of their own (--sub-admission, "
                        "--lean-processes); its own --rss-mib then bounds only the rest of the workload")
    p.add_argument("--sub-admission", action="store_true",
                   help="inside an --elastic workload: hold slots of its own for this part of it, "
                        "charged --charge-mib, declared --rss-mib (at most PROCESS_MIB)")
    p.add_argument("--charge-mib", type=positive, default=None,
                   help="with --sub-admission: the measured need, held and enforced; a run stopped at it "
                        "runs again at --rss-mib")
    p.add_argument("--lean-processes", metavar="SYSROOT", type=Path, default=None,
                   help="inside an --elastic workload: every Lean elaboration of the workload (Lake's, and "
                        "`$LEAN FILE` under `lake env`) takes a sub-admission charged by its module's "
                        "measured peak (scripts/lean-peaks.py); SYSROOT is the toolchain's "
                        "(`lean --print-prefix`)")
    p.add_argument("--log-bytes", type=int, default=1024 * 1024)
    p.add_argument("--profile", default="manual")
    p.add_argument("--phase", choices=("build", "parse", "normalize", "check", "emit", "proof"), default="build")
    p.add_argument("--cache", choices=("cold", "warm", "unspecified"), default="unspecified")
    p.add_argument("--input", type=Path, action="append", default=[])
    p.add_argument("--output", type=Path, action="append", default=[])
    p.add_argument("--tool", action="append", default=[])
    p.add_argument("--zig-name", action="append", default=[])
    p.add_argument("command", nargs=argparse.REMAINDER)
    a = p.parse_args(argv)
    if a.command[:1] == ["--"]:
        a.command = a.command[1:]
    if not a.command:
        p.error("a command is required after --")
    if not a.sub_admission and (a.report is None or a.log is None):
        p.error("--report and --log are required (unless --sub-admission)")
    if (a.charge_mib is not None) != a.sub_admission:
        p.error("--sub-admission and --charge-mib go together")
    if a.sub_admission and (a.elastic or a.exclusive or a.shared_workspace or a.lean_processes):
        p.error("--sub-admission takes no --elastic, --exclusive, --shared-workspace or --lean-processes: "
                "it is one part of an elastic workload")
    if a.sub_admission and a.rss_mib > PROCESS_MIB:  # the elastic bound leaves PROCESS_MIB free, no more
        p.error(f"a --sub-admission's --rss-mib is at most {PROCESS_MIB}")
    if a.log is None:  # the collected stdout is passed on whole (a Lean process's messages): the cap
        a.log_bytes = 16 * 1024 * 1024
    a.quiet = False  # `lean_process`: no guard chatter on a Lean process's stderr
    if not 1 <= a.jobs <= 256 or not 1 <= a.lean_threads <= 256:
        p.error("--jobs and --lean-threads must be between 1 and 256")
    if not 0 <= a.log_bytes <= 16 * 1024 * 1024:  # --lock-wait: non_negative
        p.error("invalid log size (maximum 16 MiB)")
    if len(json.dumps(a.command).encode()) > 32 * 1024 or len(a.profile) > 128:
        p.error("command/profile exceeds evidence limits")
    if len(a.input) > 32 or len(a.output) > 32 or len(a.tool) > 32 or len(a.zig_name) > 32:
        p.error("at most 32 inputs, outputs, tools or extra Zig names")
    if len(json.dumps([str(path) for path in [a.cwd, a.lock, a.report, a.log, *a.input, *a.output]]
                      + a.tool + a.zig_name).encode()) > 16 * 1024:
        p.error("metadata paths exceed evidence limits")
    if a.mem_budget_mib is None:
        try:
            a.mem_budget_mib = default_budget_mib()
        except argparse.ArgumentTypeError as error:
            p.error(f"AIR2LEAN_BUILD_MEM_MIB {error}")
    if a.priority is None:
        a.priority = os.environ.get("AIR2LEAN_GUARD_PRIORITY") or "normal"
        if a.priority not in PRIORITIES:
            p.error(f"AIR2LEAN_GUARD_PRIORITY must be one of {', '.join(PRIORITIES)}")
        # A merge ticket admits the enclosing graph. Giving every ready Lake
        # module its own drain ticket can starve unrelated incremental work for
        # the entire build. Parts already have the elastic lifeline for progress.
        if a.sub_admission and a.priority == "merge":
            a.priority = "normal"
    if a.idle_minutes is None:
        try:
            a.idle_minutes = non_negative(os.environ.get("AIR2LEAN_GUARD_IDLE_MINUTES") or 0)
        except (argparse.ArgumentTypeError, ValueError) as error:
            p.error(f"AIR2LEAN_GUARD_IDLE_MINUTES {error}")
    if a.lock_wait is None:
        try:
            a.lock_wait = non_negative(os.environ.get("AIR2LEAN_LOCK_WAIT") or 0)
        except (argparse.ArgumentTypeError, ValueError) as error:
            p.error(f"AIR2LEAN_LOCK_WAIT {error}")
    a.cwd = a.cwd.resolve()
    a.lock = a.lock.expanduser().resolve()
    a.report = a.report and a.report.resolve()
    a.log = a.log and a.log.resolve()
    if a.charge_mib is not None:
        a.charge_mib = min(a.charge_mib, a.rss_mib)
    paths = tuple(path for path in (a.lock, a.report, a.log) if path)
    if len(set(paths)) < len(paths):
        p.error("lock, report and log must be distinct files")
    for i, path in enumerate(paths):
        if path.exists() and not stat.S_ISREG(path.stat().st_mode):
            p.error("lock, report and log must be regular files")
        for other in paths[i + 1:]:
            if path.exists() and other.exists() and os.path.samefile(path, other):
                p.error("lock, report and log must not be hard links to the same file")
    return a


# Exact common operand-consuming branches of cmdBuild in pinned 0.14.1,
# 0.15.2 and 0.16.0 src/main.zig. Later build-runner options are not this parser.
FRONTEND_VALUES = frozenset({"--build-file", "--zig-lib-dir", "--build-runner",
                             "--cache-dir", "--global-cache-dir", "--system",
                             "--debug-log", "--debug-target", "--color", "--seed"})
FRONTEND_STAGES = (FRONTEND_VALUES, FRONTEND_VALUES | {"--debug-libc"})  # 14; 15/16
RUNNER_VALUES = FRONTEND_VALUES | {"-p", "--prefix", "--prefix-lib-dir", "--prefix-exe-dir",
                                  "--prefix-include-dir", "--sysroot", "--search-prefix", "--libc",
                                  "--summary", "--maxrss", "--debounce", "--port",
                                  "--libc-runtimes", "--glibc-runtimes", "--test-timeout",
                                  "--error-style", "--multiline-errors"}


def validate_build_tokens(arguments, values):
    i = 0
    while i < len(arguments):
        arg = arguments[i]
        if arg == "--":
            return  # only a boundary not already consumed as an option value
        if arg.startswith("@"):
            raise ValueError("zig build response files before -- are unsupported")
        if arg in values:
            if i + 1 == len(arguments):
                raise ValueError(f"missing zig build option value: {arg}")
            if arguments[i + 1].startswith("@"):
                raise ValueError("zig build response-like option values before -- are unsupported")
            i += 2
            continue
        if arg.startswith("-j") and arg != "-j1":
            raise ValueError("zig build must use -j1")
        i += 1


def sequential_command(command, zig_names):
    command = list(command)
    if Path(command[0]).name in zig_names and command[1:2] == ["build"]:
        # The frontend scans --prefix -j2 as a job override before the runner
        # consumes prefix's operand. Validate both stages before inserting -j1.
        for frontend in FRONTEND_STAGES:
            validate_build_tokens(command[2:], frontend)
            validate_build_tokens(command[2:], RUNNER_VALUES | frontend)
        command.insert(2, "-j1")
    return command


def write_chunk(output, report, limit, chunk):
    remaining = max(0, limit - report["output_bytes"])
    output.write(chunk[:remaining])
    report["output_bytes"] += len(chunk)


def drain_pipe(fd, output, report, limit, cancelled, deadline):
    # Cleanup may be unconfirmed: a surviving writer must never keep this
    # final phase running. Bound reads/bytes/time even if every read has data.
    for _ in range(16):
        if cancelled() or time.monotonic() >= deadline:
            return True
        try:
            chunk = os.read(fd, 65536)
        except BlockingIOError:
            return True
        if not chunk:
            return False
        write_chunk(output, report, limit, chunk)
    return True


SLOT_MIB = 1024


def physical_mib():
    try:
        return os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE") // (1024 * 1024)
    except (ValueError, OSError):
        return 16 * 1024


def default_budget_mib():
    value = os.environ.get("AIR2LEAN_BUILD_MEM_MIB")
    return positive(value) if value else physical_mib() * 3 // 4


def default_lock():
    return Path(os.environ.get("AIR2LEAN_BUILD_LOCK", str(Path.home() / ".cache/air2lean/build.lock")))


def free_mib(lock=None, budget_mib=None):
    """MiB of the budget no guarded workload holds or reserves right now: the slots nobody has
    locked, less a waiting queue head's unmet reservation (a snapshot, for sizing a workload
    before it asks for admission; admission itself still waits for the slots it requests)."""
    lock = (lock or default_lock()).expanduser()
    capacity = max(1, int((budget_mib or default_budget_mib()) // SLOT_MIB))
    directory = Path(str(lock) + ".d")
    free = -sum(unmet for unmet, _ in head_reservations(directory / "heads") or [])
    for i in range(capacity):
        try:
            with (directory / ("slot-%03d" % i)).open("a") as handle:
                fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
                free += 1  # closing the descriptor releases it
        except BlockingIOError:
            pass
        except FileNotFoundError:
            free += 1  # no guard has used this lock yet
    return max(0, free) * SLOT_MIB


def capacity_snapshot(lock=None, budget_mib=None):
    """Approximate spare capacity, including queue reservations. Never grants admission."""
    lock = (lock or default_lock()).expanduser().resolve()
    budget = budget_mib or default_budget_mib()
    directory = Path(str(lock) + ".d")
    tickets = [name for name in held_entries(directory / "merge") if not is_lifeline(name)]
    exclusive = sum(name.endswith("-exclusive") for name in tickets)
    return {"budget_mib": budget, "unreserved_mib": free_mib(lock, budget),
            "waiting": len(held_entries(directory / "waiting")),
            "normal_queue": len(held_entries(directory / "queued")),
            "merge_tickets": len(tickets) - exclusive, "exclusive_tickets": exclusive,
            "lifelines": len(held_entries(directory / "lifeline-tickets")),
            "heads": len(held_entries(directory / "heads"))}


def elastic_plan(base_mib, lock=None, budget_mib=None):
    """("elastic", base) or ("plain", limit): how a workload that wants an elastic base of
    base_mib runs here (scripts/full-build.sh, scripts/fixture-checks.sh). Inside an enclosing
    admission (INHERIT) it must nest: in an elastic one, elastic with its base within the grant;
    in a plain one, plain with the grant's whole limit. On its own, elastic with a base that
    leaves PROCESS_MIB of the budget beside it; on a budget too small for that, plain at
    min(PROCESS_MIB, budget): one admission, as before elastic workloads."""
    lock = (lock or default_lock()).expanduser().resolve()
    grant = read_grant()
    if grant is not None and grant.get("lock") == str(lock) \
            and isinstance(grant.get("rss_mib"), (int, float)) and not isinstance(grant["rss_mib"], bool) \
            and grant["rss_mib"] > 0:
        if grant.get("elastic"):
            return "elastic", int(min(base_mib, grant["rss_mib"]))
        return "plain", int(grant["rss_mib"])
    budget = budget_mib or default_budget_mib()
    room = int(budget // SLOT_MIB) - math.ceil(PROCESS_MIB / SLOT_MIB)
    if room < 1:
        return "plain", int(min(PROCESS_MIB, budget))
    return "elastic", int(min(base_mib, room * SLOT_MIB))


def lake_cache_env():
    """Lake's artifact cache settings of scripts/cas.py run when AIR2LEAN_CAS_DIR is set, else
    none, so every Lake of one guarded workload runs in the same mode. In one checkout Lake can
    judge a module up to date with the cache and stale without it. A workload that ran some Lake
    builds through `cas.py run` (scripts/fixtures.py) and others plain (the extractor's own build,
    scripts/assumptions.py) rebuilt root modules in place between a compiler-owned audit's
    binding and its check ("compiler-owned Unit imported inputs changed"), and under the units
    running beside it."""
    if not os.environ.get("AIR2LEAN_CAS_DIR"):
        return {}
    path = Path(__file__).with_name("cas.py")
    if not path.is_file():
        return {}
    return load_sibling("cas.py").lake_env()


def load_sibling(name):
    """The script `name` beside this one, as a module (a hyphenated name cannot be imported)."""
    path = Path(__file__).with_name(name)
    spec = importlib.util.spec_from_file_location("air2lean_" + path.stem.replace("-", "_"), path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def workspace(cwd):
    """The Lake workspace a workload in cwd may write: the git top level (a check tree under a
    checkout's .lake and a package that requires the checkout by path, like tests/diff, write
    into it too), else cwd itself."""
    try:
        top = subprocess.run(["git", "-C", str(cwd), "rev-parse", "--show-toplevel"],
                             stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=5,
                             check=True, text=True).stdout.strip()
        return Path(top).resolve() if top else cwd
    except (OSError, subprocess.SubprocessError):
        return cwd


# Usage-aware charge (module docstring).
HISTORY_RUNS = 5        # recent runs of a command kept and considered
CHARGE_MARGIN = 1.3     # charge = margin x the largest recent peak
DECLARED_BOUND = 1.5    # declared limits of the running workloads <= bound x budget
PREEMPT_HOLDOFF = 5     # seconds between two preemptions under one lock
BACKFILL_RAMP = 900     # seconds after which the queue head reserves all its slots (--backfill-ramp)
ATTEMPT_EVERY = 1.0    # seconds between two backfill (or background) attempts of one waiting guard
IN_LINE_FRESH = 3.0    # seconds an entry in line (`first_in_line`) counts after its guard's last refresh
UNSAFE_OUTCOMES = ("rss_limit", "preempted")
KILLED = 128 + signal.SIGKILL  # exit code of a workload SIGKILLed from outside (the OOM killer)
# Elastic workloads (module docstring). PROCESS_MIB is the declared bound of one sub-admitted
# part: one Lean process stays below the 12 GiB per-process watchdog with it.
PROCESS_MIB = 11000
LEAF = "leaf"  # the ticket lane of a sub-admission that holds its elastic workload's lifeline
PART_TIMEOUT = 28800  # a part's --timeout and --lock-wait: the full build's own --timeout
# Seconds a part's cover stays once it is no longer held (`leaf_roots`); an enclosing guard
# decides on a process table only when its sample took at most this long.
LEAF_GRACE = 300


def command_key(a, workspace):
    """The history key: the command (its workspace path abstracted, so every checkout of one
    command shares it), its directory in the workspace and what else shapes its memory."""
    command = [part.replace(str(workspace), "<workspace>") for part in a.command]
    text = json.dumps([command, os.path.relpath(a.cwd, workspace), a.phase, a.profile, a.jobs, a.lean_threads])
    return hashlib.sha256(text.encode()).hexdigest()[:32]


def history_charge(runs, declared_mib):
    """(MiB to hold, None) from a command's recent runs, or (declared_mib, why not less). Only
    successes measure the need; a run stopped at its limit, preempted or SIGKILLed (exit 137, the
    OOM killer) keeps the command at its declared charge while it is among the recent runs."""
    recent = [run for run in runs[-HISTORY_RUNS:] if isinstance(run, dict)]
    if any(run.get("outcome") in UNSAFE_OUTCOMES or run.get("exit_code") == KILLED for run in recent):
        return declared_mib, "a recent run hit its limit, was preempted or was killed"
    peaks = [run["peak_mib"] for run in recent
             if run.get("outcome") == "success" and isinstance(run.get("peak_mib"), (int, float))]
    if len(peaks) < 2:
        return declared_mib, "fewer than 2 recent successes"
    return margin_charge(max(peaks), declared_mib), None


def margin_charge(peak_mib, declared_mib):
    """CHARGE_MARGIN x a measured peak: at least one slot, at most the declared bound."""
    return min(declared_mib, max(SLOT_MIB, math.ceil(CHARGE_MARGIN * peak_mib)))


def read_runs(handle):
    """The run list of a history file (anything else reads as none)."""
    try:
        runs = json.loads(handle.read() or "[]")
    except ValueError:
        return []
    return runs if isinstance(runs, list) else []


def cgroup_limited():
    """Whether a cgroup limits this process's memory below the machine's (a container's
    --memory, a systemd slice): MemAvailable does not show the pressure of that limit."""
    try:
        lines = Path("/proc/self/cgroup").read_text().splitlines()
    except OSError:
        return False
    machine = physical_mib() * 1024 * 1024
    for line in lines:
        _, controllers, path = line.split(":", 2)
        if controllers == "":  # cgroup v2
            root, name = Path("/sys/fs/cgroup"), "memory.max"
        elif "memory" in controllers.split(","):
            root, name = Path("/sys/fs/cgroup/memory"), "memory.limit_in_bytes"
        else:
            continue
        group = Path(path)
        for directory in (group, *group.parents):  # the limit of any enclosing group applies
            try:
                value = (root / directory.relative_to("/") / name).read_text().strip()
            except (OSError, ValueError):
                continue
            if value != "max" and value.isdigit() and int(value) < machine:
                return True
    return False


def mem_available_mib():
    """MemAvailable of /proc/meminfo in MiB; None without one (macOS)."""
    try:
        with open("/proc/meminfo") as handle:
            for line in handle:
                if line.startswith("MemAvailable:"):
                    return int(line.split()[1]) // 1024
    except (OSError, ValueError, IndexError):
        pass
    return None


def backstop_mib():
    return max(2048, physical_mib() // 10)


def iter_held_entries(directory):
    """Yield (name, JSON content) for entries of a registry directory (tickets, queue heads, waiting,
    overcommitted, elastic and leaf workloads), oldest first by name. Their guards hold their
    flocks (also against their own later opens), so an entry nobody holds belongs to a dead guard:
    it is removed."""
    try:
        names = sorted(name for name in os.listdir(directory) if not name.startswith("."))
    except FileNotFoundError:
        return
    for name in names:
        try:
            with (directory / name).open("rb") as handle:
                try:
                    fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    entry = json.loads(handle.read() or "{}")
                else:
                    (directory / name).unlink(missing_ok=True)
                    continue
        except (FileNotFoundError, ValueError):
            continue
        yield name, entry if isinstance(entry, dict) else {}


def held_entries(directory):
    return dict(iter_held_entries(directory))


def publish_entry(directory, name, content, handle_of):
    """Create directory/name holding content, flock-held through handle_of(path): it is written
    and locked under a hidden name and renamed only then, so no reader takes it for a dead one."""
    directory.mkdir(exist_ok=True)
    handle = handle_of(directory / ("." + name))
    fcntl.flock(handle, fcntl.LOCK_EX)
    handle.write(json.dumps(content))
    handle.flush()
    os.rename(directory / ("." + name), directory / name)
    return handle


def entry_name(*suffix, at=None):
    """A registry entry's name: its arrival time (`held_entries`' order; `at` ns instead), its
    pid, then `suffix`."""
    return "-".join(("%020d" % (time.time_ns() if at is None else at), str(os.getpid()), *suffix))


def is_lifeline(name):
    """Whether a ticket's name is a lifeline's (or its mirror's in `merge/`)."""
    return name.endswith("-" + LEAF)


def try_flock(handle, mode):
    try:
        fcntl.flock(handle, mode | fcntl.LOCK_NB)
        return True
    except BlockingIOError:
        return False


def entry_slots(directory):
    """The sum of the slots the entries of a registry directory name (elastic bases, running
    parts); None when an entry names none or has another shape."""
    slots = [entry.get("slots") for entry in held_entries(directory).values()]
    return sum(slots) if all(type(n) is int and n >= 0 for n in slots) else None


def head_reservations(directory, but=None):
    """[(unmet, need)] of the published reservations (`Admission.publish_head`: the waiting
    queue heads' and those of guards that gave the queue to lifelines), the entry `but` left out;
    None when an entry has another shape (no backfill then: it fails closed)."""
    reservations = [(entry.get("unmet"), entry.get("need")) for name, entry in held_entries(directory).items()
                    if name != but]
    if all(type(unmet) is int and type(need) is int and 0 <= unmet <= need for unmet, need in reservations):
        return reservations
    return None


def heads_capacity(directory):
    """The smallest capacity (slots) the waiting queue heads publish: slots from it on are beyond
    every head's budget, so none of them can ever take them. None when an entry names none (a
    guard of an older checkout): then no slot counts as beyond (fail closed)."""
    capacities = [entry.get("capacity") for entry in held_entries(directory).values()]
    if capacities and all(type(capacity) is int and capacity > 0 for capacity in capacities):
        return min(capacities)
    return None


class Admission:
    """The locks a workload holds while it runs (module docstring). flock locks end with their
    descriptors, also when the guard dies; lock files are never unlinked (waiters reuse them)."""

    def __init__(self, a, cover=None):
        self.a = a
        self.directory = Path(str(a.lock) + ".d")
        self.capacity = max(1, int(a.mem_budget_mib // SLOT_MIB))
        self.declared = self.capacity if a.exclusive else self.slots(a.rss_mib)
        self.weight = self.declared  # the slots it holds: `plan` may charge fewer
        self.workspace = workspace(a.cwd)
        self.history = self.directory / "history" / (command_key(a, self.workspace) + ".json")
        self.running = self.directory / "running"
        self.registered = None  # its entry in `running` while it is overcommitted
        self.overcommit = False
        self.why_declared = self.charge_mib = self.history_runs = self.preempted_at_mib = None
        self.backstop = backstop_mib()
        self.next_backstop_check = 0.0
        # The admission lane: an exclusive guard drains in arrival order with merge guards, so a
        # merge priority adds nothing to it.
        self.priority = "exclusive" if a.exclusive else a.priority
        self.tickets = self.directory / "merge"
        # Lifeline tickets (LEAF) live apart: guards of checkouts before them read every ticket in
        # `merge/` as a drain ticket, and a lifeline reserves, it does not drain (`my_turn`).
        self.lifeline_tickets = self.directory / "lifeline-tickets"
        self.ticket = None
        self.mirror = None  # (entry name, handle) of a lifeline's ticket mirrored in `merge/`
        self.holds_queue = False  # while it collects as the queue head
        self.ramp_start = None  # set only after reaching the head, to the time it joined the queue
        self.slot_handles = None  # its handles on the slot files (`slot_files`)
        self.held = []  # those it holds as the queue head (while it collects, and once admitted)
        self.next_probe = 0.0
        self.probing = None  # its handle on `<lock>.d/register` for the probe (`pinned`)
        self.pinned_slots = 0  # `pinned`, as of the last probe
        self.heads = self.directory / "heads"
        self.head = None  # (entry name, handle, content) while this guard is the waiting queue head
        self.waiters = self.directory / "waiting"
        self.waiting = None  # (entry name, handle) while this guard waits for admission (not background)
        self.lined_up = self.directory / "queued"
        self.in_line = None  # (entry name, handle) while it waits in the queue loop (`line_up`)
        self.backfilled = False
        self.next_attempt = 0.0
        self.waited = False
        self.handles = []
        # Elastic workloads: an --elastic guard's entry in `elastic/` (its base, for the bound), the
        # enclosing grant (the elastic admission of a sub-admission, the admission an inheriting
        # guard runs in), the lifeline a sub-admission may lock (held while its priority is LEAF)
        # and its entry in `leaves/` while it runs. Its cover (`publish_cover`) is the caller's when
        # it passes one that outlives this admission (`guarded`: across a run again), else its own.
        self.cover, self.owns_cover = ([], True) if cover is None else (cover, False)
        self.elastic = self.directory / "elastic"
        self.elastic_entry = None
        self.enclosing = None
        self.lifeline_handle = None
        self.next_lifeline = 0.0
        self.leaves = self.directory / "leaves"
        self.leaf_entry = None

    def slots(self, mib):
        return min(self.capacity, max(1, math.ceil(mib / SLOT_MIB)))

    def evidence(self):
        return {"budget_mib": self.a.mem_budget_mib, "slot_mib": SLOT_MIB, "capacity": self.capacity,
                "weight": self.weight, "exclusive": self.a.exclusive, "workspace": str(self.workspace),
                "shared_workspace": self.a.shared_workspace, "priority": self.priority,
                "declared_slots": self.declared, "overcommit": self.overcommit,
                "charge_mib": self.charge_mib, "history_runs": self.history_runs,
                "why_declared": self.why_declared, "preempted_at_available_mib": self.preempted_at_mib,
                "backfilled": self.backfilled}

    def open(self, name):
        """A handle on `<lock>.d/name` (a path: that path; None: `<lock>`), held until release."""
        handle = (self.directory / name if name else self.a.lock).open("a")
        self.handles.append(handle)
        return handle

    def runs(self):
        """The recorded recent runs of this guard's command (oldest first)."""
        try:
            with self.history.open() as handle:
                fcntl.flock(handle, fcntl.LOCK_SH)
                return read_runs(handle)
        except FileNotFoundError:
            return []

    def record(self, report):
        """Append this run (outcome, exit code, sampled peak) to the command's history."""
        peak = math.ceil(report["peak_sampled_rss_kib"] / 1024) if report["samples"] else None
        self.history.parent.mkdir(exist_ok=True)
        with self.history.open("a+") as handle:
            fcntl.flock(handle, fcntl.LOCK_EX)
            handle.seek(0)
            runs = read_runs(handle)[-(HISTORY_RUNS - 1):]
            runs.append({"utc": report["started_utc"], "outcome": report["outcome"],
                         "exit_code": report["exit_code"], "peak_mib": peak})
            handle.seek(0)
            handle.truncate()
            handle.write(json.dumps(runs))

    def overcommit_refused(self):
        """Why this guard holds its declared slots whatever its history says, else None."""
        if self.a.exclusive:
            return "--exclusive"
        if self.a.elastic:
            return "--elastic (its base bounds the elastic workloads)"
        if self.a.no_overcommit:
            return "--no-overcommit"
        if not self.a.lock_wait:
            return "--lock-wait 0 (a preempted run could not wait to run again)"
        if mem_available_mib() is None:
            return "no MemAvailable (not Linux)"
        if cgroup_limited():
            return "a cgroup memory limit (MemAvailable does not show its pressure)"
        return None

    def plan(self):
        """Charge the command's measured need when its history allows (module docstring). A
        sub-admission's charge is also its limit, so it overcommits nothing, on every system."""
        if self.a.sub_admission:
            self.charge_mib = self.a.charge_mib
            self.weight = self.slots(self.charge_mib)
            return
        if refused := self.overcommit_refused():
            self.why_declared = refused
            return
        runs = self.runs()
        self.history_runs = len(runs[-HISTORY_RUNS:])
        self.charge_mib, self.why_declared = history_charge(runs, self.a.rss_mib)
        self.weight = self.slots(self.charge_mib)

    def within_bound(self):
        """Whether the declared limits of the running workloads stay within DECLARED_BOUND x the
        budget with this one overcommitted. Held slots never exceed the budget, so it suffices that
        the excess of the overcommitted workloads (declared minus held slots, registered under
        `<lock>.d/register`) stays within (DECLARED_BOUND - 1) x the budget, whatever else is admitted
        (guards at their declared charge, guards of older checkouts)."""
        excess = sum(entry.get("excess_slots", 0) for entry in held_entries(self.running).values())
        return excess + self.declared - self.weight <= (DECLARED_BOUND - 1) * self.capacity

    def register(self):
        """Publish this workload's excess (declared minus held slots) while it runs."""
        name = entry_name()
        publish_entry(self.running, name, {"pid": os.getpid(), "excess_slots": self.declared - self.weight},
                      self.open)
        self.registered = name
        self.overcommit = True

    def unregister(self):
        if self.registered:
            (self.running / self.registered).unlink(missing_ok=True)
            self.registered = None

    def preempt(self):
        """The backstop: whether this workload is to stop now, being the youngest overcommitted
        workload while MemAvailable is below the backstop (at most one per PREEMPT_HOLDOFF). The
        chosen one leaves the registry at once, so the next one can be chosen during its teardown.
        MemAvailable is read once a second; the choice is made under the marker's flock, so two
        guards never both choose within one hold-off."""
        if not self.registered or time.monotonic() < self.next_backstop_check:
            return False
        self.next_backstop_check = time.monotonic() + 1
        available = mem_available_mib()
        if available is None or available >= self.backstop:
            return False
        with (self.directory / "preempted").open("a+") as marker:  # the last preemption's time
            try:
                fcntl.flock(marker, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                return False  # another guard is choosing now
            marker.seek(0)
            try:
                last = float(marker.read() or 0)
            except ValueError:
                last = 0.0
            if time.time() - last < PREEMPT_HOLDOFF:
                return False
            if list(held_entries(self.running))[-1:] != [self.registered]:  # every entry is overcommitted
                return False
            marker.seek(0)
            marker.truncate()
            marker.write(str(time.time()))
        self.preempted_at_mib = available
        self.unregister()
        return True

    def queued_tickets(self):
        """Names of the tickets of the merge, exclusive and lifeline guards waiting for admission,
        oldest first (`held_entries`), the lifelines moved ahead of the first exclusive ticket: an
        exclusive guard waits for every running workload, an elastic one included, which may need
        its lifeline to end; a merge guard does not, so lifelines stay behind those before it."""
        drains = self.drain_tickets()
        cut = next((i for i, name in enumerate(drains) if name.endswith("-exclusive")), len(drains))
        return drains[:cut] + list(held_entries(self.lifeline_tickets)) + drains[cut:]

    def drain_tickets(self):
        """The merge and exclusive tickets (`<lock>.d/merge/` but a lifeline's mirror)."""
        return [name for name in held_entries(self.tickets) if not is_lifeline(name)]

    @property
    def ticket_dir(self):
        return self.lifeline_tickets if self.priority == LEAF else self.tickets

    def join_queue(self):
        """Take a ticket named by the arrival time and the lane (`publish_entry`)."""
        name = entry_name(self.priority)
        publish_entry(self.ticket_dir, name, {}, self.open)
        self.ticket = name
        self.mirror_lifeline()

    def leave_queue(self):
        if self.ticket:
            (self.ticket_dir / self.ticket).unlink(missing_ok=True)
            self.ticket = None
        self.mirror_lifeline()

    def hold_queue(self, held):
        """Record whether this guard holds the queue (as the head), and sync its mirror."""
        self.holds_queue = held
        self.mirror_lifeline()

    def mirror_lifeline(self):
        """Guards of checkouts before lifeline tickets do not see them, so one of them may keep the
        queue from a lifeline. A queued lifeline whose turn it is (`my_turn`), while it does not
        hold the queue and no queue head that knows lifelines publishes its reservation
        (`lifeline_aware`), mirrors its ticket in `<lock>.d/merge/`. The mirror is named for time
        0 (first in name order) and ignored by `drain_tickets`; those guards read it as the oldest
        drain ticket and give the queue back. It is withdrawn as soon as that no longer holds, so
        they drain only while one of them stands in the lifeline's way, never while it waits for a
        head that may lead. A workaround for those checkouts only: ledger `guard-lifeline-mirror`
        records when it is deleted."""
        wanted = self.priority == LEAF and self.ticket and not self.holds_queue and self.my_turn() \
            and not any(entry.get("lifeline_aware") for entry in held_entries(self.heads).values())
        if wanted and self.mirror is None:
            name = entry_name(LEAF, at=0)
            self.mirror = (name, publish_entry(self.tickets, name, {}, lambda path: path.open("a")))
        elif not wanted and self.mirror:
            name, handle = self.mirror
            (self.tickets / name).unlink(missing_ok=True)
            handle.close()
            self.mirror = None

    def elastic_bases(self):
        """The slots the admitted elastic workloads' bases hold; None for an entry of another shape."""
        return entry_slots(self.elastic)

    def slot_files(self):
        """This guard's handles on the slot files of its capacity, opened once, held until release."""
        if self.slot_handles is None:
            self.slot_handles = [self.open("slot-%03d" % i) for i in range(self.capacity)]
        return self.slot_handles

    def pinned(self):
        """The slots that stay held while every elastic workload waits for its lifeline: those
        other guards hold now (the elastic bases, the running workloads, what a queue head has
        collected), less those of the running parts of elastic workloads (`publish_leaf`), which
        end on their own. While a part's entry has another shape (a guard of an older checkout
        names no slots), none counts as staying held beyond the bases `leads` checks (as for an
        elastic entry of another shape): the rule those guards have, until that part ends. Slots
        are probed (locked and released at once, as `free_mib` does) at most once per
        ATTEMPT_EVERY and under `<lock>.d/register`, taken without blocking: a backfilling guard,
        which counts the free slots under it to see whether they admit the head, never sees one
        as held by this probe. A collecting head that misses a slot meanwhile tries again."""
        if time.monotonic() < self.next_probe:
            return self.pinned_slots
        if self.probing is None:
            # Its own descriptor, not `acquire`'s: were this guard to hold `register` here, the
            # probe fails to take it, instead of releasing it under the admission.
            self.probing = self.open("register")
        if not try_flock(self.probing, fcntl.LOCK_EX):
            return self.pinned_slots  # another guard admits now: as of the last probe, until the next poll
        self.next_probe = time.monotonic() + ATTEMPT_EVERY
        try:
            others = 0
            for handle in self.slot_files():
                if handle in self.held:
                    continue
                if try_flock(handle, fcntl.LOCK_EX):
                    fcntl.flock(handle, fcntl.LOCK_UN)
                else:
                    others += 1
        finally:
            fcntl.flock(self.probing, fcntl.LOCK_UN)
        parts = entry_slots(self.leaves)
        self.pinned_slots = 0 if parts is None else max(0, others - parts)
        return self.pinned_slots

    def lend(self, queued):
        """While this normal guard keeps its place ahead of the queued lifelines (`leads`) without
        the queue, having been the head: publish its reservation, none of it held, as a head's.
        Backfilling guards leave it free, so only the lifelines, which collect as queue heads, run
        in the slots it gave back: giving way opens no backfill a head would not allow. Not marked
        `lifeline_aware`: it holds no queue (`mirror_lifeline`)."""
        if self.ramp_start is not None and not self.ticket and queued and self.leads(queued):
            self.publish_head(self.reservation(time.monotonic() - self.ramp_start), self.weight, head=False)
        else:
            self.clear_head()

    def leads(self, queued=None):
        """Whether this normal guard's place is ahead of the queued lifelines (no drain ticket
        queued): it began to wait before each of them, and its weight fits beside the elastic
        bases. A sub-admission must already have been the head. Otherwise an entire batch
        can precede a workload with no running part. Siblings can still backfill and take
        their own lifeline once idle. They keep their FIFO names across the interruption."""
        if self.a.sub_admission and self.ramp_start is None:
            return False
        queued = self.queued_tickets() if queued is None else queued
        return bool(self.waiting) and all(is_lifeline(name) and self.waiting[0] < name for name in queued) \
            and (bases := self.elastic_bases()) is not None and self.weight + bases <= self.capacity

    def my_turn(self, queued=None):
        """Whether this guard may hold the queue now (`queued`: the tickets, if just read).
        Ticket holders go in arrival order and ahead of normal guards. A lifeline reserves, it does not drain: behind no drain ticket a normal
        guard holds the queue (as its head, `backfill` beside it stays open) only ahead of the
        lifelines queued after it began to wait (`leads`), and only while it is admitted once
        the running parts of the elastic workloads end, every elastic workload waiting for its
        lifeline: its weight fits beside the slots that stay held then (`pinned`). Else the first
        lifeline leads the normal lane, in the slots this guard gives back. So a lifeline waits
        for finitely many heads, each admitted once parts end (no head waits for another running
        workload while a lifeline is queued), and a large normal guard is not sent back for good
        by later lifelines: it keeps its place in line and its ramp (`ramp_start`), and leads again
        as soon as the running workloads leave it room."""
        queued = self.queued_tickets() if queued is None else queued
        if not queued:
            return True
        if self.ticket:
            return queued[0] == self.ticket
        return self.leads(queued) and self.weight + self.pinned() <= self.capacity

    def reservation(self, waited):
        """Slots the waiting queue head keeps after `waited` seconds: a share of its weight that
        grows linearly to all of it over --backfill-ramp."""
        if self.a.backfill_ramp <= 0 or waited >= self.a.backfill_ramp:
            return self.weight
        return min(self.weight, math.ceil(self.weight * waited / self.a.backfill_ramp))

    def publish_head(self, unmet, need, head=True):
        """As the waiting queue head (or in its place in line, `lend`: not `head`), publish the
        slots it reserves but does not hold yet (unmet) and those it still lacks (need). A new
        entry, then the old one goes: a reader may count both, never neither."""
        content = {"pid": os.getpid(), "unmet": unmet, "need": need, "lifeline_aware": head,
                   "capacity": self.capacity}
        if self.head and self.head[2] == content:
            return
        name = entry_name()
        handle = publish_entry(self.heads, name, content, lambda path: path.open("a"))
        self.clear_head()
        self.head = (name, handle, content)

    def clear_head(self):
        if self.head:
            name, handle, _ = self.head
            (self.heads / name).unlink(missing_ok=True)
            handle.close()
            self.head = None

    def admit_overcommitted(self):
        """Under `<lock>.d/register`: register this workload's excess if it stays within the
        bound; else fall back to the declared slots (False: collect them first). An elastic guard
        instead registers its base if the bound on the elastic bases allows (False: not now)."""
        if self.a.elastic:
            return self.register_elastic()
        if self.weight == self.declared or self.a.sub_admission:  # its charge is its limit: no excess
            return True
        if self.within_bound():
            self.register()
            return True
        self.weight = self.declared
        self.why_declared = f"declared limits would exceed {DECLARED_BOUND} x budget"
        return False

    def elastic_room(self):
        """The slots the admitted elastic workloads leave besides the largest sub-admission
        (PROCESS_MIB): an entry of another shape leaves none (fail closed)."""
        bases = self.elastic_bases()
        return 0 if bases is None else self.capacity - self.slots(PROCESS_MIB) - bases

    def needs_elastic_release(self):
        """A ticket cannot drain slots held by a base that still needs a lifeline."""
        if self.a.elastic:
            return self.weight > self.elastic_room()
        if self.priority == "merge":
            bases = self.elastic_bases()
            return bases is None or self.weight + bases > self.capacity
        return False

    def register_elastic(self):
        """Under `<lock>.d/register`: whether this elastic guard's base fits beside the others
        (`elastic_room`); if so, register it while it runs. A sub-admission then always finds
        PROCESS_MIB of slots that no elastic base holds, so the parts of the running elastic
        workloads end and give their bases back (module docstring)."""
        if self.weight > self.elastic_room():
            return False
        self.elastic_entry = entry_name()
        publish_entry(self.elastic, self.elastic_entry, {"pid": os.getpid(), "slots": self.weight}, self.open)
        return True

    def take_lifeline(self):
        """Whether this sub-admission now holds its elastic workload's lifeline (taken without
        blocking, only while no part of that workload runs): at most one part of each elastic
        workload queues with a lifeline ticket: it leads the normal lane, behind the merge tickets
        and ahead of the exclusive ones, so a workload none of whose parts runs always progresses
        (module docstring). A running part ends on its own.
        Tried at most once per ATTEMPT_EVERY: parts run for seconds, so a faster reaction buys
        nothing."""
        if not self.a.sub_admission or self.priority == LEAF or not self.enclosing \
                or time.monotonic() < self.next_lifeline:
            return self.priority == LEAF
        self.next_lifeline = time.monotonic() + ATTEMPT_EVERY
        workload = self.enclosing["elastic"]["id"]
        if any(entry.get("elastic") == workload for entry in held_entries(self.leaves).values()):
            return False
        if self.lifeline_handle is None:  # one descriptor, kept until release
            (self.directory / "lifeline").mkdir(exist_ok=True)
            self.lifeline_handle = self.open(Path("lifeline") / workload)
        if not try_flock(self.lifeline_handle, fcntl.LOCK_EX):
            return False
        self.leave_queue()
        self.priority = LEAF
        self.join_queue()
        return True

    def publish_leaf(self):
        """While this sub-admission runs: its pid, so the enclosing guards leave its subtree out
        of their sums (it holds and enforces its own charge), in its cover (published once, it
        outlives this entry: `leaf_roots`) and in `leaves/` (its slots and workload)."""
        if not self.cover:
            self.cover.append(publish_cover(self.directory))
        self.leaf_entry = entry_name()
        publish_entry(self.leaves, self.leaf_entry, {"pid": os.getpid(), "elastic": self.enclosing["elastic"]["id"],
                                                     "slots": self.weight}, self.open)

    def backfill(self, main, slots, register):
        """Whether this normal guard, waiting behind the queue head, ran ahead of it: it takes
        all its slots at once, only if the head's unmet reservation stays free besides them and
        the free slots would not admit the head now, so the head is never delayed beyond its
        reservation. A queue holder that publishes no reservation (a guard of an older checkout)
        gets no backfill; nor does a head's entry of another shape."""
        if self.priority != "normal" or not self.attempt_due():
            return False
        reservations = head_reservations(self.heads, but=self.head and self.head[0])  # not its own (`lend`)
        if not reservations or self.drain_tickets():
            return False
        if self.backfill_beyond(main, slots, register):
            return True
        want = self.weight + sum(unmet for unmet, _ in reservations)
        head_need = max(need for _, need in reservations)
        if want >= head_need or not try_flock(register, fcntl.LOCK_EX):
            return False  # past its ramp the head reserves all it lacks; or another admits now
        try:
            if not try_flock(main, fcntl.LOCK_SH):
                return False
            taken = []
            for handle in slots:
                if len(taken) == head_need:
                    break
                if try_flock(handle, fcntl.LOCK_EX):
                    taken.append(handle)
            keep = taken[:self.weight] if want <= len(taken) < head_need else []
            for handle in taken[len(keep):]:
                fcntl.flock(handle, fcntl.LOCK_UN)
            if keep and self.admit_overcommitted():
                self.backfilled = True
                return True
            for handle in (*keep, main):
                fcntl.flock(handle, fcntl.LOCK_UN)
            return False
        finally:
            fcntl.flock(register, fcntl.LOCK_UN)

    def backfill_beyond(self, main, slots, register):
        """Whether this guard ran ahead in slots beyond every waiting head's capacity
        (`heads_capacity`): guards started with a larger budget than the heads' (AIR2LEAN_BUILD_MEM_MIB
        raised while they wait) number more slots, and a head never takes one past its own capacity,
        so running there delays no head. Without it those slots stayed idle behind a head that
        could not use them (remote host, 2026-11-25: 16 GiB idle beside a 46-slot head)."""
        capacity = heads_capacity(self.heads)
        beyond = slots[capacity:] if capacity is not None else []
        if len(beyond) < self.weight or not try_flock(register, fcntl.LOCK_EX):
            return False
        try:
            if not try_flock(main, fcntl.LOCK_SH):
                return False
            taken = []
            for handle in beyond:
                if len(taken) == self.weight:
                    break
                if try_flock(handle, fcntl.LOCK_EX):
                    taken.append(handle)
            if len(taken) == self.weight and self.admit_overcommitted():
                self.backfilled = True
                return True
            for handle in (*taken, main):
                fcntl.flock(handle, fcntl.LOCK_UN)
            return False
        finally:
            fcntl.flock(register, fcntl.LOCK_UN)

    def attempt_due(self):
        """Whether a backfill or background attempt is due (at most one per ATTEMPT_EVERY)."""
        if time.monotonic() < self.next_attempt:
            return False
        self.next_attempt = time.monotonic() + ATTEMPT_EVERY
        return True

    def publish_waiting(self):
        """Mark this guard as waiting for admission (`<lock>.d/waiting/`), so no background guard
        is admitted ahead of it, also while no guard holds the queue (between two heads)."""
        if self.waiting is None:
            name = entry_name()
            self.waiting = (name, publish_entry(self.waiters, name, {"pid": os.getpid()},
                                                lambda path: path.open("a")))

    def clear_waiting(self):
        if self.waiting:
            name, handle = self.waiting
            (self.waiters / name).unlink(missing_ok=True)
            handle.close()
            self.waiting = None

    def line_up(self, turn, queued=None):
        """Keep this normal guard's place in line while it waits in the queue loop: an entry in
        `<lock>.d/queued/` named for when it entered the loop, its mtime refreshed while it is in
        its turn, held up only by drain tickets, which hold up every normal guard alike, or
        ahead of the lifelines (`leads`) but kept out by running workloads: then lifelines pass
        it, no later normal guard does (`first_in_line`). A ticket holder has none (its ticket
        orders it)."""
        if self.ticket:
            self.leave_line()
            return
        name = self.in_line[0] if self.in_line else entry_name()
        path = self.lined_up / name
        queued = self.queued_tickets() if queued is None and not turn else queued
        fresh = turn or not all(map(is_lifeline, queued)) or self.leads(queued)
        if self.in_line is None or not path.exists():  # new, or removed under it: its place again
            if self.in_line:
                self.in_line[1].close()
            self.in_line = (name, publish_entry(self.lined_up, name, {"pid": os.getpid()},
                                                lambda path: path.open("a")))
        with contextlib.suppress(FileNotFoundError):
            os.utime(path, None if fresh else (0, 0))

    def leave_line(self):
        if self.in_line:
            name, handle = self.in_line
            (self.lined_up / name).unlink(missing_ok=True)
            handle.close()
            self.in_line = None

    def first_in_line(self):
        """Whether no normal guard that entered the queue loop before this one is still in line
        and in its turn (its entry refreshed within IN_LINE_FRESH). Normal guards take the queue
        in that order, not by whoever polls the free queue lock first: the parts of an elastic
        workload, several waiting at any time and each followed by the next, won that race again
        and again (remote host, 2026-11-05: three lane jobs waited behind a full build's parts
        with 86% of the memory free). A guard that has no place ahead of the queued tickets
        (`line_up`: behind a lifeline, or too large beside the elastic bases), or stopped while alive,
        stops refreshing and holds up nobody: it falls back to the race. Freshness is measured
        against its own entry, just refreshed (`line_up`): one clock, the file system's."""
        mine = self.in_line[0]
        try:
            now = (self.lined_up / mine).stat().st_mtime
        except FileNotFoundError:
            return True  # its entry is published again at its next attempt
        for name, _ in iter_held_entries(self.lined_up):
            if name >= mine:
                return True
            with contextlib.suppress(FileNotFoundError):
                if now - (self.lined_up / name).stat().st_mtime < IN_LINE_FRESH:
                    return False
        return True

    def takes_queue(self, queue):
        """Whether this guard takes the queue now (as its head): in its turn (`my_turn`) and, a
        normal guard, first in line (`first_in_line`)."""
        queued = self.queued_tickets()
        turn = self.my_turn(queued)
        self.line_up(turn, queued)
        self.lend(queued)
        return turn and (bool(self.ticket) or self.first_in_line()) and try_flock(queue, fcntl.LOCK_EX)

    def try_background(self, workspace, queue, main, slots, register):
        """Whether this background guard was admitted now (module docstring): only while no other
        guard waits (no ticket, no head, no waiting entry), and only with its workspace and all its
        slots at once; else it gives back everything it took."""
        if not self.attempt_due() or not self.my_turn() or held_entries(self.waiters):
            return False
        mode = fcntl.LOCK_SH if self.a.shared_workspace else fcntl.LOCK_EX
        taken = []
        for handle, how in ((workspace, mode), (queue, fcntl.LOCK_EX), (main, fcntl.LOCK_SH)):
            if handle is None:  # a sub-admission: its elastic guard holds the workspace
                continue
            if not try_flock(handle, how):
                break
            taken.append(handle)
        else:
            held = []
            for handle in slots:
                if len(held) < self.weight and try_flock(handle, fcntl.LOCK_EX):
                    held.append(handle)
            taken += held
            if len(held) == self.weight and try_flock(register, fcntl.LOCK_EX):
                try:
                    if self.admit_overcommitted():
                        fcntl.flock(queue, fcntl.LOCK_UN)
                        return True
                finally:
                    fcntl.flock(register, fcntl.LOCK_UN)
        for handle in taken:
            fcntl.flock(handle, fcntl.LOCK_UN)
        return False

    def announce(self):
        if self.a.quiet:  # a Lean process: its stderr goes into Lake's build log
            return
        queued = self.queued_tickets()
        exclusive = sum(name.endswith("-exclusive") for name in queued)
        lifelines = sum(map(is_lifeline, queued))
        print(f"build-guard: waiting for admission, {self.priority} priority, {self.weight} slot(s), "
              f"{len(queued) - exclusive - lifelines} merge, {exclusive} exclusive and {lifelines} "
              f"lifeline guard(s) queued: {self.a.cwd}", file=sys.stderr, flush=True)

    def acquire(self, cancelled):
        """None once every lock is held; "cancelled" or "lock_busy" (--lock-wait exceeded)."""
        deadline = time.monotonic() + self.a.lock_wait

        def wait(publish=True):
            if cancelled[0]:
                return "cancelled"
            if time.monotonic() >= deadline:
                return "lock_busy"
            if not self.waited:
                self.waited = True
                self.announce()
            self.take_lifeline()  # a sub-admission queues with a lifeline ticket once it holds it
            self.mirror_lifeline()  # what the lifeline waits for changes while it waits
            if publish and self.priority != "background":
                self.publish_waiting()  # until its admission ends the wait (`run`)
            time.sleep(min(0.05, self.a.lock_wait))
            return "cancelled" if cancelled[0] else None

        def take(handle, mode):
            while True:
                if cancelled[0]:
                    return "cancelled"
                if try_flock(handle, mode):
                    return None
                if refused := wait():
                    return refused

        self.a.lock.parent.mkdir(parents=True, exist_ok=True)
        self.directory.mkdir(exist_ok=True)
        self.plan()
        if self.a.elastic and self.weight > self.capacity - self.slots(PROCESS_MIB):
            return "elastic_too_large"
        # A sub-admission's workspace is held by the elastic guard it belongs to.
        digest = hashlib.sha256(str(self.workspace).encode()).hexdigest()[:16]
        workspace = None if self.a.sub_admission else self.open("ws-" + digest)
        # `register`: the short lock under which an admission checks the declared bound and
        # registers (the queue head and backfilling guards admit outside each other's queue lock).
        queue, main, register = self.open("queue"), self.open(None), self.open("register")
        # An exclusive guard collects `<lock>` itself instead of slots: nothing else runs then.
        slots = [] if self.a.exclusive else self.slot_files()
        self.take_lifeline()
        # Its workspace too only at once, with everything else. A sub-admission that takes its
        # workload's lifeline meanwhile queues with a lifeline ticket instead (below).
        while self.priority == "background":
            if self.try_background(workspace, queue, main, slots, register):
                return None
            if refused := wait():
                return refused
        # The workspace first: waiting for one's own checkout must not hold up the queue.
        if workspace and (refused := take(workspace, fcntl.LOCK_SH if self.a.shared_workspace else fcntl.LOCK_EX)):
            return refused
        while True:
            # A request that needs an elastic workload to finish must leave its
            # parts free to take the queue, even at merge priority.
            while self.needs_elastic_release():
                self.leave_queue()
                self.clear_waiting()
                self.leave_line()
                self.clear_head()
                if refused := wait(publish=False):
                    return refused
            # Start after workspace and elastic eligibility waits. Only the head
            # may reserve slots, but its wait behind earlier jobs counts too.
            queued_at = time.monotonic()
            if self.priority != "normal" and not self.ticket:
                self.join_queue()
            # The queue holder (the head) collects; a guard waiting behind it may backfill.
            while not self.takes_queue(queue):
                if cancelled[0]:
                    return "cancelled"
                if self.backfill(main, slots, register):
                    self.clear_head()  # a reservation it lent (`lend`)
                    return None
                if refused := wait():
                    return refused
            if self.ramp_start is None:
                self.ramp_start = queued_at
            self.hold_queue(True)  # older guards may backfill beside it again
            if not self.a.exclusive and (refused := take(main, fcntl.LOCK_SH)):
                return refused
            # Only the queue holder collects. Short of its weight it keeps its reservation (growing
            # with its wait) and publishes the part it lacks, which backfilling guards leave free.
            # An exclusive head keeps the queue and its ticket until the running workloads end
            # (the drain): no other guard is admitted meanwhile.
            free, held = list(slots), self.held
            # A competing base may have started while this guard waited. A
            # failed discounted admission can also raise the requested weight.
            while self.my_turn() and not self.needs_elastic_release():
                if self.a.exclusive:
                    admitted = try_flock(main, fcntl.LOCK_EX)
                else:
                    for handle in list(free):
                        if len(held) < self.weight and try_flock(handle, fcntl.LOCK_EX):
                            free.remove(handle)
                            held.append(handle)
                    admitted = len(held) == self.weight
                    if admitted:
                        if refused := take(register, fcntl.LOCK_EX):  # the bound, also against backfills
                            return refused
                        try:
                            admitted = self.admit_overcommitted()
                        finally:
                            fcntl.flock(register, fcntl.LOCK_UN)
                        if not admitted and self.a.elastic:
                            break  # another elastic base came first: give everything back, wait outside
                        if not admitted:
                            continue  # collect the declared slots
                    else:
                        keep = self.reservation(time.monotonic() - self.ramp_start)
                        while len(held) > keep:
                            handle = held.pop()
                            fcntl.flock(handle, fcntl.LOCK_UN)
                            free.append(handle)
                        self.publish_head(keep - len(held), self.weight - len(held))
                if admitted:
                    self.clear_head()
                    fcntl.flock(queue, fcntl.LOCK_UN)  # admitted: the next acquirer may collect
                    self.leave_queue()
                    return None
                if refused := wait():
                    return refused
            # Its turn has passed (`my_turn`: an older ticket, or for a normal guard a lifeline it
            # must let lead) and this guard runs nothing yet: it gives back what it collected so far
            # and goes behind it. Running workloads are not touched.
            self.clear_head()
            for handle in (main, queue, *slots):
                fcntl.flock(handle, fcntl.LOCK_UN)
            held.clear()
            self.hold_queue(False)

    def release(self):
        self.leave_queue()
        self.clear_head()
        self.clear_waiting()
        self.leave_line()
        self.unregister()
        for directory, name in ((self.leaves, self.leaf_entry), (self.elastic, self.elastic_entry),
                                (self.directory / "lifeline", self.elastic_entry)):
            if name:  # an elastic guard's lifeline: its parts have ended with its workload
                (directory / name).unlink(missing_ok=True)
        self.leaf_entry = self.elastic_entry = self.lifeline_handle = self.slot_handles = self.probing = None
        for handle in self.handles:
            handle.close()
        self.handles, self.held = [], []
        if self.owns_cover:  # after its leaf entry is gone (`leaf_roots`)
            close_cover(self.cover)

    def grant(self):
        """What a guard nested in this workload may inherit (INHERIT, `inherited`), and, in an
        elastic workload, the elastic admission its sub-admissions belong to (`enclosing_elastic`):
        an --elastic guard's own, passed on by the guards that inherit it. A sub-admission passes
        none on: its parts run within its own charge."""
        elastic = None
        if self.elastic_entry:
            elastic = {"id": self.elastic_entry}
        elif self.enclosing and not self.a.sub_admission:
            elastic = self.enclosing.get("elastic")
        return {"pid": os.getpid(), "lock": str(self.a.lock), "workspace": str(self.workspace),
                "rss_mib": self.a.rss_mib, "exclusive": self.a.exclusive,
                "shared_workspace": self.a.shared_workspace, "elastic": elastic,
                "budget_mib": self.a.mem_budget_mib}


# A guard's workload runs with INHERIT set to its admission (`Admission.grant`). A guard started
# inside that workload (a phase of scripts/full-build.sh) holds no locks of its own: the outer
# guard's admission covers it when it is the same lock and Lake workspace, a limit within the
# outer one, no stronger exclusivity, and the granting guard is its ancestor. The outer guard
# keeps sampling the whole tree against its own limit; the nested one enforces its own limit and
# writes its own report. A nested guard of the same workspace that cannot inherit would wait for
# the workspace lock its ancestor holds: it fails instead (`inheritance_refused`, exit 75).
INHERIT = "AIR2LEAN_GUARD_ADMISSION"


def read_grant():
    """The enclosing guard's admission (INHERIT) as a dict, else None (absent or malformed). Its
    readers check the fields they rely on."""
    try:
        grant = json.loads(os.environ.get(INHERIT) or "null")
    except ValueError:
        return None
    return grant if isinstance(grant, dict) else None


def ancestors(pid=None):
    # A failed ps is retried for SAMPLE_STALE seconds, as the monitoring loop does: one failure
    # under load (a sub-admission refused with "ps failed", 2026-12-08) is not an answer.
    rows = Sampler(PS_TIMEOUT, SAMPLE_STALE).require()
    pid, seen = (os.getpid() if pid is None else pid), set()
    while pid in rows and pid not in seen and pid > 1:
        seen.add(pid)
        pid = rows[pid]["parent"]
    return seen | {pid}


def inherited(lock):
    """(grant, None) when the enclosing guard's admission covers this guard, (None, reason) when
    an enclosing guard of the same lock and workspace does not, (None, None) without one."""
    grant = read_grant()
    if grant is None or grant.get("lock") != str(lock.a.lock) \
            or grant.get("workspace") != str(lock.workspace):
        return None, None
    try:
        if not isinstance(grant.get("pid"), int) or grant["pid"] not in ancestors():
            return None, None  # a stale variable, not an enclosing guard
    except (OSError, subprocess.SubprocessError, RuntimeError, ValueError):
        return None, "the enclosing guard could not be confirmed (ps failed)"
    if not isinstance(grant.get("rss_mib"), (int, float)) or lock.a.rss_mib > grant["rss_mib"]:
        return None, f"--rss-mib {lock.a.rss_mib} exceeds the enclosing guard's {grant.get('rss_mib')}"
    if lock.a.exclusive and not grant.get("exclusive"):
        return None, "--exclusive inside a shared admission"
    if not lock.a.shared_workspace and grant.get("shared_workspace"):
        return None, "an exclusive workspace inside a shared-workspace admission"
    if (lock.a.elastic or lock.a.lean_processes) and not grant.get("elastic"):
        return None, "--elastic or --lean-processes inside an admission that is not elastic"
    return grant, None


def enclosing_elastic(lock):
    """(grant, None) when a sub-admission belongs to the enclosing guard's elastic admission (the
    same lock and workspace, and the granting guard is its ancestor), else (None, why not)."""
    grant = read_grant()
    if grant is None or grant.get("lock") != str(lock.a.lock) \
            or not isinstance(grant.get("elastic"), dict) or not isinstance(grant["elastic"].get("id"), str):
        return None, "no enclosing --elastic admission of this lock"
    if grant.get("workspace") != str(lock.workspace):
        return None, "another workspace than the enclosing --elastic admission's"
    try:
        if not isinstance(grant.get("pid"), int) or grant["pid"] not in ancestors():
            return None, "the enclosing --elastic guard is not an ancestor"
    except (OSError, subprocess.SubprocessError, RuntimeError, ValueError):
        return None, "the enclosing guard could not be confirmed (ps failed)"
    return grant, None


def publish_cover(directory):
    """A sub-admission's cover (`leaf_roots`): its pid in `<lock>.d/leaf-covers/`, flock-held
    through the returned handle until its guard closes it."""
    return publish_entry(directory / "leaf-covers", entry_name(), {"pid": os.getpid(), "ended": None},
                         lambda path: path.open("a"))


def leaf_roots(directory):
    """The pids whose subtrees an enclosing guard leaves out of its sum (`outside_leaves`): those
    of the covers in `<lock>.d/leaf-covers/` and of the running parts in `<lock>.d/leaves/` (all
    that a part of a checkout before covers publishes). A cover stays LEAF_GRACE seconds after
    the first read that finds it no longer held: that read stamps the time (`ended`,
    time.monotonic, which is host-wide) and a read after LEAF_GRACE removes it (also one stamped
    more than LEAF_GRACE ahead, from before a reboot). So a read that ends within LEAF_GRACE of a
    time when a cover was held still finds it (module docstring)."""
    roots = {entry.get("pid") for entry in held_entries(directory / "leaves").values()}
    covers = directory / "leaf-covers"
    try:
        names = [name for name in os.listdir(covers) if not name.startswith(".")]
    except FileNotFoundError:
        return roots
    for name in names:
        path = covers / name
        try:
            with path.open("rb") as handle:
                held = not try_flock(handle, fcntl.LOCK_EX)
                entry = json.loads(handle.read() or "{}")
                ended = entry.get("ended") if isinstance(entry, dict) else name
                if ended is not None and type(ended) is not float:
                    raise ValueError(name)
                if not held and ended is None:  # stamped once it is no longer held, never before
                    ended = entry["ended"] = time.monotonic()
                    atomic_report(path, entry)  # under a hidden name, which no read lists
        except FileNotFoundError:
            continue
        except ValueError:  # not a cover's shape: nothing to leave out (`held` is a dead guard's)
            if not held:
                path.unlink(missing_ok=True)
            continue
        if ended is not None and abs(time.monotonic() - ended) > LEAF_GRACE:
            path.unlink(missing_ok=True)
        else:
            roots.add(entry.get("pid"))
    return roots


def close_cover(cover):
    """End a sub-admission's cover (`publish_cover`): it stays LEAF_GRACE more (`leaf_roots`)."""
    while cover:
        cover.pop().close()


def outside_leaves(rows, owned, roots):
    """The owned processes no sub-admission covers: a sub-admission's guard and its descendants
    are bounded by its own charge, so an enclosing guard leaves them out of its sum (`roots`:
    `leaf_roots`). A sub-admission publishes its cover before it starts its workload, holds it
    until it has ended, and the roots are read after the process table, so a process of a
    sub-admission is never counted twice."""
    children = {}
    for pid in owned:
        children.setdefault(rows[pid]["parent"], []).append(pid)
    covered, pending = set(), [pid for pid in roots if pid in owned]
    while pending:
        pid = pending.pop()
        if pid not in covered:
            covered.add(pid)
            pending.extend(children.get(pid, []))
    return owned - covered


def run(a, retry_of=None, cover=None):
    """One guarded run; `retry_of`: (report key, record) of the run before it that was stopped
    (`guarded`): `preempted_run` by the backstop, `stopped_run` at a sub-admission's charge;
    `cover`: the holder of a sub-admission's cover when it outlives the run (`guarded`)."""
    cancelled = [None]
    def cancel(sig, _frame):
        cancelled[0] = sig
    previous = {sig: signal.signal(sig, cancel) for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)}
    previous[signal.SIGCHLD] = signal.signal(signal.SIGCHLD, signal.SIG_DFL)
    lock = None
    child = None
    tree = None
    cleanup_confirmed = False
    selector = selectors.DefaultSelector()
    report = {"schema": 1, "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
              "cwd": str(a.cwd), "requested_command": a.command, "profile": a.profile,
              "phase": a.phase, "cache_label": a.cache,
              "host": {"system": platform.system(), "machine": platform.machine()},
              "budget": {"timeout_seconds": a.timeout, "idle_minutes": a.idle_minutes, "rss_mib": a.rss_mib,
                         "sample_interval_seconds": a.interval, "term_grace_seconds": a.grace,
                         "ps_timeout_seconds": a.ps_timeout, "sample_stale_seconds": a.sample_stale,
                         "jobs": a.jobs, "lean_threads": a.lean_threads},
              "lock": str(a.lock), "log": str(a.log), "outcome": "setup_error", "exit_code": 70,
              "child_status": None, "peak_sampled_rss_kib": 0, "samples": 0, "failed_samples": 0,
              "output_bytes": 0, "log_truncated": False, "drain_incomplete": False}
    if retry_of:
        report[retry_of[0]] = retry_of[1]
    started = time.monotonic()
    say = (lambda text: None) if a.quiet else \
        (lambda text: print("build-guard: " + text, file=sys.stderr, flush=True))
    try:
        names = {"zig", "zig-air", "zig-unlocked", *a.zig_name}
        command = sequential_command(a.command, names)
        lock = Admission(a, cover)
        report["admission"] = lock.evidence()
        lock_start = time.monotonic()
        if a.sub_admission:
            grant, reason = enclosing_elastic(lock)
            if grant and grant.get("budget_mib") != a.mem_budget_mib:
                # Its slots come from the pool its elastic workload was admitted from.
                if not isinstance(grant.get("budget_mib"), (int, float)) or grant["budget_mib"] <= 0:
                    grant, reason = None, "the enclosing --elastic admission names no budget"
                else:
                    a.mem_budget_mib = grant["budget_mib"]
                    lock = Admission(a, cover)
                    report["admission"] = lock.evidence()
            lock.enclosing = grant
        else:
            grant, reason = inherited(lock)
            lock.enclosing = grant
            if not reason and a.lean_processes and not (a.elastic or grant):
                reason = "--lean-processes needs an --elastic admission"
        if reason:
            say(f"cannot run inside the enclosing guard's admission: {reason}")
            report.update(outcome="inheritance_refused", exit_code=75, error=reason)
            return report
        if grant and a.sub_admission:
            report["admission"]["elastic"] = grant["elastic"]
        elif grant:
            report["admission"]["inherited_from"] = grant
        refused = None if grant and not a.sub_admission else lock.acquire(cancelled)
        lock.clear_waiting()  # admitted or refused, it waits no longer
        lock.leave_line()
        if refused == "cancelled":
            report.update(outcome="cancelled", exit_code=128 + cancelled[0])
            return report
        if refused == "elastic_too_large":
            error = (f"an --elastic base of {lock.weight} slot(s) leaves less than one sub-admission "
                     f"({PROCESS_MIB} MiB) of the {lock.capacity}-slot budget")
            say(error)
            report.update(outcome="elastic_too_large", exit_code=75, error=error)
            return report
        if refused:
            report.update(outcome="lock_busy", exit_code=75)
            return report
        report["lock_wait_seconds"] = round(time.monotonic() - lock_start, 3)
        if lock.waited:
            say(f"admitted after {report['lock_wait_seconds']} s, {lock.priority} priority")
        report["command"] = command
        if a.report and not a.quiet:  # a Lean process: its full build records them
            # Execution fingerprints belong to the acquired-lock state, not the
            # state before a different worktree's build finished.
            fingerprints = {}
            report["guard"] = file_evidence(__file__, fingerprints)
            report["revision"] = revision(a.cwd)
            report["inputs"] = [file_evidence(a.cwd / path, fingerprints) for path in a.input]
            tools = [command[0], sys.executable, "ps", *a.tool]
            report["tools"] = [file_evidence(path, fingerprints) if (path := executable(tool, a.cwd)) else
                               {"requested": tool, "unavailable": True} for tool in tools]
            for path in ("lean-toolchain", "zig-patch/versions.toml"):
                if (a.cwd / path).is_file():
                    report.setdefault("pins", []).append(file_evidence(a.cwd / path, fingerprints))
        if cancelled[0]:
            report.update(outcome="cancelled", exit_code=128 + cancelled[0])
            return report
        if a.log:
            a.log.parent.mkdir(parents=True, exist_ok=True)
        # After a preemption or a stop at the charge the log keeps the stopped run's output (`main`).
        # Without --log (a sub-admission) its stdout is collected, its stderr inherited, and the
        # stdout passed on once it ends: a run stopped at its charge prints nothing.
        with a.log.open("ab" if retry_of else "wb") if a.log else tempfile.TemporaryFile() as output:
            # scripts/par.py sizes its worker pool by AIR2LEAN_JOBS and AIR2LEAN_MEM_MIB.
            # AIR2LEAN_GUARD_MODE tells a timing workload whether it runs alone (--exclusive).
            # A sub-admission's environment already has the Lake cache settings of its workload.
            # Size child pools to the enforced limit of this attempt. Only the retry
            # at the declared bound has the full allowance.
            limit_mib = a.charge_mib if a.sub_admission else a.rss_mib
            overrides = {"LEAN_NUM_THREADS": str(a.lean_threads), "ELAN_NO_OVERRIDE_NOTICE": "1",
                         "AIR2LEAN_JOBS": str(a.jobs), "AIR2LEAN_MEM_MIB": str(max(1, int(limit_mib))),
                         "AIR2LEAN_GUARD_MODE": "exclusive" if a.exclusive else "shared",
                         INHERIT: json.dumps(lock.grant(), sort_keys=True),
                         **({} if a.sub_admission else lake_cache_env()),
                         **(lean_processes_env(a.lean_processes, a.lock) if a.lean_processes else {})}
            env = os.environ | overrides
            report["environment_overrides"] = overrides
            if a.sub_admission:
                lock.publish_leaf()  # before its workload starts (`outside_leaves`)
            try:
                child = subprocess.Popen(command, cwd=a.cwd, env=env, stdout=subprocess.PIPE,
                                         stderr=subprocess.STDOUT if a.log else None, start_new_session=True)
            except OSError as error:
                report.update(outcome="spawn_error", exit_code=127, error=str(error)[:256])
                return report
            report["drain_incomplete"] = True
            tree = Tree(child.pid)
            sampler = Sampler(a.ps_timeout, a.sample_stale)
            report["budget"]["limit_mib"] = limit_mib
            elastic_tree = bool(json.loads(overrides[INHERIT]).get("elastic"))
            os.set_blocking(child.stdout.fileno(), False)
            selector.register(child.stdout, selectors.EVENT_READ)
            build_start = time.monotonic()
            next_sample = build_start
            progress = Progress(60 * a.idle_minutes, build_start) if a.idle_minutes else None
            reason = None
            code = None
            while True:
                now = time.monotonic()
                if cancelled[0]:
                    reason, code = "cancelled", 128 + cancelled[0]
                elif now - build_start >= a.timeout:
                    reason, code = "timeout", 124
                if now >= next_sample:
                    window = time.monotonic()  # a cover held since then stays until window + LEAF_GRACE
                    rows = sampler.sample()
                    # Only an elastic workload (or a guard inside one) has parts in its tree; each
                    # part enforces its own limit and --jobs. Their roots are read after the table:
                    # a table whose sample took longer than LEAF_GRACE is not decided on, since a
                    # cover held during it may be gone (module docstring).
                    roots = leaf_roots(lock.directory) if elastic_tree and rows is not None else None
                    if roots is not None and time.monotonic() - window > LEAF_GRACE:
                        rows = None
                        report["slow_samples"] = report.get("slow_samples", 0) + 1
                    next_sample = time.monotonic() + a.interval
                    if rows is not None:
                        owned = tree.owned(rows)
                        own = owned if roots is None else outside_leaves(rows, owned, roots)
                        rss = sum(rows[pid]["rss_kib"] for pid in own)
                        report["samples"] += 1
                        report["peak_sampled_rss_kib"] = max(report["peak_sampled_rss_kib"], rss)
                        if not reason and rss > limit_mib * 1024:
                            reason, code = "rss_limit", 125
                        if not reason and parallel_zig(rows, own, names, a.jobs):
                            reason, code = "parallel_zig", 126
                        if not reason and progress and progress.hung(rows, owned, report["output_bytes"],
                                                                     time.monotonic()):
                            # A slow sample can outlast the workload. Its final CPU time
                            # disappears from ps, so handle its exit and check for orphans.
                            if peek_status(child) is None:
                                reason, code = "hung", 123
                    if not reason and lock.preempt():  # also when ps stalls under memory pressure
                        reason, code = "preempted", 75
                    report["failed_samples"] = sampler.failures
                status = peek_status(child)
                if reason:
                    cleanup_confirmed = stop_tree(child, tree, a.grace, a.ps_timeout)
                    break
                if status is not None:
                    if tree.owned(sampler.require()):
                        reason, code = "orphaned_children", 71
                        cleanup_confirmed = stop_tree(child, tree, a.grace, a.ps_timeout)
                    else:
                        cleanup_confirmed = True
                        reason = "success" if status == 0 else "child_failed"
                        code = status if status >= 0 else 128 - status
                    break
                for key, _events in selector.select(min(a.interval, 0.05)):
                    # Bounded read batches allow cancellation even with endless output.
                    for _ in range(16):
                        try:
                            chunk = os.read(key.fd, 65536)
                        except BlockingIOError:
                            break
                        if not chunk:
                            selector.unregister(key.fileobj)
                            break
                        write_chunk(output, report, a.log_bytes, chunk)
            report["drain_incomplete"] = drain_pipe(
                child.stdout.fileno(), output, report, a.log_bytes, lambda: cancelled[0],
                min(time.monotonic() + 0.05, build_start + a.timeout))
            if cancelled[0]:
                reason, code = "cancelled", 128 + cancelled[0]
            report.update(outcome=reason, exit_code=code, child_status=peek_status(child),
                          workload_seconds=round(time.monotonic() - build_start, 3),
                          log_truncated=report["output_bytes"] > a.log_bytes or report["drain_incomplete"])
            if not a.log and not retries_at_declared(a, report):
                output.seek(0)
                try:
                    shutil.copyfileobj(output, sys.stdout.buffer)
                    sys.stdout.flush()
                except OSError:  # its reader is gone (Lake was stopped): nothing to pass on
                    pass
        if a.log:
            report["log_sha256"] = digest(a.log)
            report["log_bytes"] = a.log.stat().st_size
        report["outputs"] = [file_evidence(a.cwd / path) for path in a.output]
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        report.update(outcome="guard_error", exit_code=70, error=str(error)[:256])
    finally:
        if child is not None:
            try:
                if not cleanup_confirmed and not stop_tree(child, tree, a.grace, a.ps_timeout):
                    report.update(outcome="cleanup_failed", exit_code=70)
            except (OSError, RuntimeError, subprocess.SubprocessError) as error:
                # Keep the first error (e.g. the sampling abort): it is the root cause.
                report.update(outcome="cleanup_failed", exit_code=70)
                report.setdefault("error", str(error)[:256])
            finally:
                # The kernel's high-water mark of the child's own tree (exact, unlike the sampled
                # sum): for a sub-admission of one Lean process, that process's peak.
                if child.returncode is None:
                    try:
                        pid, status, usage = os.wait4(child.pid, os.WNOHANG)
                    except ChildProcessError:
                        pid = 0
                    if pid:
                        child.returncode = os.waitstatus_to_exitcode(status)
                        report["peak_process_rss_kib"] = (usage.ru_maxrss // 1024 if platform.system() == "Darwin"
                                                          else usage.ru_maxrss)
                try:
                    report["child_status"] = child.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    report.update(outcome="cleanup_failed", exit_code=70)
                child.stdout.close()
        selector.close()
        if lock is not None:
            report["admission"].update(lock.evidence())
            # A sub-admission is charged by its caller's measurement: it records no history.
            if child is not None and "inherited_from" not in report["admission"] and not a.sub_admission:
                try:
                    lock.record(report)
                except OSError as error:
                    say(f"warning: run history not recorded: {error}")
            lock.release()
        if cancelled[0] and report["outcome"] == "preempted":  # a cancellation during the teardown
            report.update(outcome="cancelled", exit_code=128 + cancelled[0])
        for sig, handler in previous.items():
            signal.signal(sig, handler)
        report["log_truncated"] = report["output_bytes"] > a.log_bytes or report["drain_incomplete"]
        report["elapsed_seconds"] = round(time.monotonic() - started, 3)
        if a.report:
            atomic_report(a.report, report)
    return report


def retries_at_declared(a, report):
    """Whether a sub-admission stopped at its charge runs again at its declared --rss-mib."""
    return a.sub_admission and report["outcome"] == "rss_limit" and a.charge_mib < a.rss_mib


def lean_processes_env(sysroot, lock):
    """The environment of a --lean-processes workload: Lake takes its Lean from a sysroot whose
    `bin/lean` runs every elaboration of a .lean file as `build-guard.py --lean-process` (each its
    own sub-admission, `lean_process`) and anything else as the toolchain's lean. Lake supports
    this: LAKE_OVERRIDE_LEAN makes it use LEAN_SYSROOT, and the sysroot's paths are not part of
    any Lake trace (Lake passes `-I`/`-L` as untraced arguments, its Lean trace is the githash
    `lean --githash` reports), so the same modules are up to date with or without it. Lake's own
    `lake env` puts the toolchain's bin first on PATH, so a script runs `$LEAN FILE` there
    (scripts/lean-deps.py). Modes that stream (the server and its workers, `--run`, `--stdin`,
    `--deps`) run the toolchain's lean directly. The sysroot is links to the toolchain's entries
    besides that script, under `<lock>.d/lean-sysroot/`, keyed by the toolchain (and its bin
    entries), the script's text, the guard and Python."""
    real = Path(sysroot).resolve()
    if not (real / "bin" / "lean").is_file():
        raise ValueError(f"--lean-processes {sysroot}: no bin/lean (expected `lean --print-prefix`)")
    if "lean-sysroot" in real.parts:  # its bin/lean would be this script: it would run itself
        raise ValueError(f"--lean-processes {sysroot}: a --lean-processes sysroot, not the toolchain's")
    lean, guard = shlex.quote(str(real / "bin" / "lean")), shlex.quote(str(Path(__file__).resolve()))
    text = ("#!/bin/sh\n# scripts/build-guard.py --lean-processes: an elaboration of a .lean file is "
            "admitted on its own.\nfor arg do\n  case $arg in\n    --server|--worker|--run|--stdin|--deps*) "
            "exec %s \"$@\" ;;\n  esac\ndone\nfor arg do\n  case $arg in\n    *.lean) exec %s -B %s "
            "--lean-process %s \"$@\" ;;\n  esac\ndone\nexec %s \"$@\"\n"
            % (lean, shlex.quote(sys.executable), guard, lean, lean))
    entries = sorted(entry.name for entry in (real / "bin").iterdir())
    key = hashlib.sha256("\0".join([str(real), text, *entries]).encode()).hexdigest()[:16]
    root = Path(str(lock) + ".d") / "lean-sysroot" / key
    if not (root / "bin" / "lean").is_file():
        root.parent.mkdir(parents=True, exist_ok=True)
        staging = Path(tempfile.mkdtemp(dir=root.parent, prefix=".staging-"))
        try:
            for entry in real.iterdir():
                if entry.name != "bin":
                    (staging / entry.name).symlink_to(entry)
            (staging / "bin").mkdir()
            for name in entries:
                if name != "lean":
                    (staging / "bin" / name).symlink_to(real / "bin" / name)
            script = staging / "bin" / "lean"
            script.write_text(text)
            script.chmod(0o755)
            os.rename(staging, root)  # a concurrent guard that came first: its equal copy stays
        except OSError:
            if not (root / "bin" / "lean").is_file():
                raise
        finally:
            shutil.rmtree(staging, ignore_errors=True)
    path = os.environ.get("PATH", "")
    return {"LAKE_OVERRIDE_LEAN": "true", "LEAN_SYSROOT": str(root), "LEAN": str(root / "bin" / "lean"),
            "PATH": str(root / "bin") + (os.pathsep + path if path else "")}


def lean_process(lean, args):
    """One Lean elaboration of a --lean-processes workload (its sysroot's `bin/lean`): a
    sub-admission charged by the module's measured peak (scripts/lean-peaks.py `charge_peak_kib`:
    a guess for a changed or new module), stopped there and run again at PROCESS_MIB if it
    outgrows it. One Lean thread, so the peaks are comparable. Its exact peak
    (`peak_process_rss_kib`) is recorded for the next charge, its report written to
    AIR2LEAN_LEAN_REPORTS when set (scripts/full-build.sh: the build's logs). Outside an elastic
    admission (a sub-admission's own Lake) it is the toolchain's lean."""
    source = next((arg for arg in args if arg.endswith(".lean")), None)
    grant = read_grant()
    if source is None or grant is None or not grant.get("elastic") \
            or not isinstance(grant.get("workspace"), str) or not isinstance(grant.get("lock"), str):
        os.execv(lean, [lean, *args])
    peaks = load_sibling("lean-peaks.py")
    path = Path(source).resolve()
    workspace = Path(grant["workspace"])
    module = path.relative_to(workspace).as_posix() if path.is_relative_to(workspace) else str(path)
    sha = digest(path) if path.is_file() else None
    store = peaks.store_of(Path(grant["lock"]))
    peak = peaks.charge_peak_kib(store, workspace, module, sha)
    charge = PROCESS_MIB if peak is None else margin_charge(peak / 1024, PROCESS_MIB)
    reports = os.environ.get("AIR2LEAN_LEAN_REPORTS")
    report_path = Path(reports) / ("%s.%d.json" % (module.replace("/", "__"), os.getpid())) if reports else None
    a = parse_args([*part_options(charge, grant["lock"], 1),
                    *(["--report", str(report_path)] if report_path else []), "--", lean, *args])
    # Its stderr is Lean's, which Lake keeps in the module's build log and replays on every later
    # build: the guard says nothing there unless it fails the elaboration itself.
    a.quiet = True
    report = guarded(a)
    if report["outcome"] not in ("success", "child_failed"):
        print(f"build-guard: this Lean process was not run to its end: {report['outcome']} "
              f"{report.get('error') or ''}".rstrip(), file=sys.stderr, flush=True)
    if report["outcome"] == "success" and sha:
        try:
            peaks.record(store, module, sha, report.get("peak_process_rss_kib"))
        except OSError:
            pass  # a lost measurement: the next run of the module is charged as before
    return report["exit_code"]


def part_options(charge_mib, lock, interval):
    """The guard options of a part of an elastic workload (a Lean process, a fixture unit): a
    sub-admission charged charge_mib, run again at PROCESS_MIB if it outgrows that, sampled every
    `interval` seconds. Its wait and run are bounded by PART_TIMEOUT, the enclosing workload's
    --timeout: the elastic bounds admit it in the end."""
    return ["--sub-admission", "--charge-mib", str(charge_mib), "--rss-mib", str(PROCESS_MIB),
            "--lock", str(lock), "--interval", str(interval), "--timeout", str(PART_TIMEOUT),
            "--lock-wait", str(PART_TIMEOUT)]


def guarded(a):
    """run(a), and once more holding its declared --rss-mib when it ran below that and ran out of
    memory: the backstop preempted it (an overcommitted workload, module docstring) or it outgrew
    its charge (a sub-admission). Within what is left of --lock-wait and --timeout, so the
    caller's bounds still hold. A sub-admission's cover is held from its first run's start to the
    end of the last, so the enclosing guards also leave out its guard between the two."""
    # Once the workload starts we must be able to observe its exit without
    # releasing its process group ID. Check this before admission or spawn.
    if not callable(getattr(os, "waitid", None)) or not hasattr(os, "WNOWAIT"):
        raise SystemExit("build-guard requires os.waitid with WNOWAIT "
                         "(Python 3.13+ on macOS). No workload started.")
    cover = []
    try:
        report = run(a, cover=cover)
        stopped = retries_at_declared(a, report)
        if stopped or report["outcome"] == "preempted":
            if not a.quiet:
                why = (f"over its charge of {int(a.charge_mib)} MiB" if stopped else
                       "preempted (memory low, the youngest overcommitted workload)")
                print(f"build-guard: {why}; running it again at --rss-mib {int(a.rss_mib)}",
                      file=sys.stderr, flush=True)
            if stopped:
                a.charge_mib = a.rss_mib
            else:
                a.no_overcommit = True
            a.lock_wait = max(0.0, a.lock_wait - report.get("lock_wait_seconds", 0))
            a.timeout = max(1.0, a.timeout - report.get("workload_seconds", 0))
            first = {key: report.get(key) for key in (
                "started_utc", "lock_wait_seconds", "workload_seconds", "peak_sampled_rss_kib", "admission")}
            report = run(a, ("stopped_run" if stopped else "preempted_run", first), cover)
        return report
    finally:
        close_cover(cover)


def main():
    if sys.argv[1:] == ["--capacity"]:
        print(json.dumps(capacity_snapshot()))
        return 0
    if sys.argv[1:2] == ["--lean-process"]:  # the Lean of --lean-processes (`lean_processes_env`)
        return lean_process(sys.argv[2], sys.argv[3:])
    if sys.argv[1:2] == ["--elastic-plan"] and len(sys.argv) == 3:  # scripts/full-build.sh, fixture-checks.sh
        print(*elastic_plan(positive(sys.argv[2])))
        return 0
    a = parse_args(sys.argv[1:])
    report = guarded(a)
    summary = json.dumps({key: report[key] for key in ("outcome", "exit_code", "elapsed_seconds", "peak_sampled_rss_kib")})
    # A sub-admission's stdout is its workload's (`run`).
    print(summary, file=sys.stderr if a.sub_admission else sys.stdout)
    return report["exit_code"]


if __name__ == "__main__":
    sys.exit(main())
