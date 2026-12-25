#!/usr/bin/env python3
"""Run independent jobs on a bounded number of workers; print their output in job order.

    par.py [--jobs N] [--mem-mib M] [--timeout SECONDS] [--log-dir DIR] -- COMMAND... ::: ITEM...
    par.py --print-jobs [--jobs N] [--mem-mib M] [--count K]

One job per ITEM: COMMAND with every `{}` in its arguments replaced by the item (the item is
appended when no argument contains `{}`). For a list of shell commands: `-- bash -c {} ::: ...`.

Workers (`workers`): --jobs, else $AIR2LEAN_JOBS, else the CPU count (the process's CPU affinity
and a Linux cgroup CPU quota, so `docker --cpus 4` counts 4). With --mem-mib (the peak memory of
one job), at most budget/M jobs run at once; the budget is $AIR2LEAN_MEM_MIB, else 80% of the
physical memory or of a lower cgroup memory limit. scripts/build-guard.py exports both variables
(its --jobs, default 1, and its --rss-mib), so a guarded run stays within its lane's budget.
Each job gets AIR2LEAN_JOBS=1: a job does not start a parallel run of its own.

Output: each job's stdout and stderr are captured separately and written to this process's
stdout and stderr in job order, each chunk to the stream it came from and in the order it
arrived. The first unfinished job streams live, so with one worker the output is exactly that of
running the jobs one after another. --log-dir DIR also writes each job's combined output to
DIR/<item>.log.

Statistics (`run(..., stats=[])`, scripts/fixture-checks.py's report): each job's wall time, the
peak RSS of its processes (summed, sampled with `ps` every SAMPLE_SECONDS: its process group and
every descendant of it, also one in a session of its own such as the workload of a build-guard
sub-admission) and its wall time
by the kind of process running in it (KINDS: the first kind present in a sample, in that order,
takes the sample's interval). Scheduling (`run(..., order=, mem_budget_mib=)`): the start order
and per-job memory requests (`Job.mem_mib`) admitted within a budget; scripts/fixture-checks.py
takes both from a previous run's statistics. Statistics never decide a job's result.

Exit status: 0 when every job succeeded; otherwise the status of the first failed job in job
order (a job killed by a signal: 128 + signal), after a list of every failed job on stderr. Every
job runs to completion; a failure does not cancel the others. With --timeout SECONDS (`Job.timeout_s`)
a job that runs longer is stopped (its process group: TERM, then KILL after 10 seconds) and fails
with status 124; nothing else is stopped. SIGINT, SIGTERM and SIGHUP stop
every running job's process group (TERM, then KILL after 10 seconds) and exit 128 + signal.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import os
from pathlib import Path
import re
import selectors
import signal
import subprocess
import sys
import tempfile
import threading
import time

MEM_FRACTION = 0.8
GRACE_SECONDS = 10
TIMEOUT_STATUS = 124  # a job stopped at its timeout, as timeout(1) reports it
CGROUP = Path('/sys/fs/cgroup')
SAMPLE_SECONDS = 2.0
KINDS = ('lean', 'leanchecker', 'zig', 'air2lean', 'lake', 'python', 'other')  # a sample's interval goes to the first present


def _read(path: str) -> str | None:
    try:
        return (CGROUP / path).read_text()
    except OSError:
        return None


def cpu_count() -> int:
    """CPUs this process may use: affinity, then a Linux cgroup (v2 or v1) CPU quota."""
    try:
        count = len(os.sched_getaffinity(0))
    except AttributeError:  # macOS
        count = os.cpu_count() or 1
    quota = None
    text = _read('cpu.max')
    if text and text.split()[0] != 'max':
        limit, period = text.split()[:2]
        quota = int(limit) / int(period)
    else:
        limit, period = _read('cpu/cpu.cfs_quota_us'), _read('cpu/cpu.cfs_period_us')
        if limit and period and int(limit) > 0:
            quota = int(limit) / int(period)
    if quota:
        count = min(count, max(1, int(quota + 0.5)))
    return max(1, count)


def build_ceiling() -> int:
    return min(256 if sys.platform == 'darwin' else 8, cpu_count())


def idle_cores() -> int | None:
    """Estimate spare CPU capacity, including zero when fully busy.

    On the dev Mac, sample total CPU use (100% per busy core). A one-minute load
    average still counts the previous build. Keep the existing default elsewhere,
    including containers where ps may see a different CPU set.
    """
    cores = build_ceiling()
    if sys.platform == 'darwin':
        try:
            sample = subprocess.check_output(
                ['ps', '-A', '-o', '%cpu='], text=True, timeout=3,
                env={**os.environ, 'LC_ALL': 'C'}).split()
            if sample:
                busy = sum(map(float, sample)) / 100
                return max(0, min(cores, round(cores - busy)))
        except (OSError, subprocess.SubprocessError, ValueError, OverflowError):
            pass
    return None


def build_workers(running: int = 0) -> int:
    """Keep running work and admit more when CPU capacity becomes available."""
    spare = idle_cores()
    if spare is None:
        return min(8, build_ceiling())
    return max(1, min(build_ceiling(), running + spare))


def memory_budget_mib() -> int:
    """$AIR2LEAN_MEM_MIB, else 80% of the physical memory or of a lower cgroup limit."""
    if os.environ.get('AIR2LEAN_MEM_MIB'):
        return positive_int(os.environ['AIR2LEAN_MEM_MIB'], 'AIR2LEAN_MEM_MIB')
    total = os.sysconf('SC_PAGE_SIZE') * os.sysconf('SC_PHYS_PAGES')
    for path in ('memory.max', 'memory/memory.limit_in_bytes'):
        text = _read(path)
        if text and text.strip().isdigit():
            total = min(total, int(text))
    return max(1, int(total * MEM_FRACTION) >> 20)


def positive_int(text: str, what: str) -> int:
    if not re.fullmatch(r'[1-9][0-9]*', text.strip()):
        raise SystemExit(f'par: {what} must be a positive integer, not {text!r}')
    return int(text)


def workers(jobs: int | None = None, mem_mib: int | None = None, count: int | None = None) -> int:
    """The number of jobs to run at once."""
    if jobs is None:
        env = os.environ.get('AIR2LEAN_JOBS')
        jobs = positive_int(env, 'AIR2LEAN_JOBS') if env else cpu_count()
    if mem_mib:
        jobs = min(jobs, max(1, memory_budget_mib() // mem_mib))
    if count is not None:
        jobs = min(jobs, max(1, count))
    return max(1, jobs)


@dataclass
class Job:
    name: str
    argv: list[str]
    cwd: str | None = None
    env: dict | None = None
    mem_mib: int | None = None  # the memory request of `run(..., mem_budget_mib=...)`
    timeout_s: float | None = None  # wall time after which the job is stopped and fails (TIMEOUT_STATUS)


@dataclass
class _Running:
    job: Job
    process: subprocess.Popen
    spool: object  # binary temporary file: the captured bytes, in arrival order
    chunks: list = field(default_factory=list)  # (stream number 1|2, byte count)
    open_streams: int = 2
    status: int | None = None
    started: float = field(default_factory=time.monotonic)
    stopped: float | None = None  # when the job passed its timeout and its group got SIGTERM


class Interrupted(Exception):
    def __init__(self, sig: int):
        super().__init__(f'interrupted by signal {sig}')
        self.status = 128 + sig


def _status(code: int) -> int:
    return code if code >= 0 else 128 - code


def _kind(name: str) -> str:
    name = name.lower()
    return next((k for k in KINDS[:-1] if name == k or (k == 'python' and name.startswith('python'))), 'other')


def group_usage(text: str, groups: set[int]) -> tuple[dict[int, int], dict[int, set]]:
    """From `ps -o pid=,ppid=,pgid=,rss=,comm=` output: each tracked group's summed RSS (KiB) and
    process kinds. A group's processes are its members and their descendants: a child that starts
    a session of its own (build-guard runs its workload so; a fixture unit in an elastic guard is
    such a sub-admission) still counts for the job that started it. Counting only the members
    measured the sub-admission guard's own ~36 MB, so every unit was charged the 1 GiB floor, outgrew
    it and ran again at 11 GiB, one at a time (remote hosts, 2026-11-25)."""
    rows = {}
    for line in text.splitlines():
        fields = line.split(None, 4)
        if len(fields) == 5 and all(f.isdigit() for f in fields[:4]):
            pid, parent, group, rss = map(int, fields[:4])
            rows[pid] = (parent, group, rss, _kind(Path(fields[4]).name))
    children: dict[int, list[int]] = {}
    for pid, (parent, *_) in rows.items():
        children.setdefault(parent, []).append(pid)
    usage: dict[int, int] = {}
    kinds: dict[int, set] = {}
    for group in groups:
        owned = {pid for pid, row in rows.items() if row[1] == group}
        pending = list(owned)
        while pending:
            for child in children.get(pending.pop(), []):
                if child not in owned:
                    owned.add(child)
                    pending.append(child)
        usage[group] = sum(rows[pid][2] for pid in owned)
        kinds[group] = {rows[pid][3] for pid in owned}
    return usage, kinds


class _Sampler(threading.Thread):
    """Per process group (a job's): the peak summed RSS and the wall time by kind, from `ps`."""

    def __init__(self):
        super().__init__(daemon=True)
        self.lock = threading.Lock()
        self.groups: dict[int, dict] = {}  # pgid -> {'peak_rss_kib', 'busy_s': {kind: s}, 'last'}
        self.done = threading.Event()

    def add(self, group: int):
        with self.lock:
            self.groups[group] = {'peak_rss_kib': 0, 'busy_s': {}, 'last': time.monotonic()}

    def remove(self, group: int) -> dict:
        with self.lock:
            entry = self.groups.pop(group)
        return {'peak_rss_kib': entry['peak_rss_kib'],
                'busy_s': {k: round(v, 1) for k, v in sorted(entry['busy_s'].items())}}

    def run(self):
        while not self.done.wait(SAMPLE_SECONDS):
            try:
                text = subprocess.run(['ps', '-axo', 'pid=,ppid=,pgid=,rss=,comm='], capture_output=True, text=True,
                                      timeout=30, env=dict(os.environ, LC_ALL='C')).stdout
            except (OSError, subprocess.SubprocessError):
                continue
            with self.lock:
                tracked = set(self.groups)
            rss, kinds = group_usage(text, tracked)
            now = time.monotonic()
            with self.lock:
                for group, entry in self.groups.items():
                    entry['peak_rss_kib'] = max(entry['peak_rss_kib'], rss.get(group, 0))
                    kind = next((k for k in KINDS if k in kinds.get(group, ())), 'other')
                    entry['busy_s'][kind] = entry['busy_s'].get(kind, 0.0) + now - entry['last']
                    entry['last'] = now


def run(jobs: list[Job], max_workers: int, out=None, err=None, log_dir: Path | None = None,
        stats: list | None = None, order: list[int] | None = None,
        mem_budget_mib: int | None = None, progress=None, adaptive=False, wall_only=False) -> list[int]:
    """Run `jobs`, at most `max_workers` at once; return their exit statuses in job order. With
    `stats` (a list), set each finished job's {'status', 'elapsed_s', 'peak_rss_kib', 'busy_s'} in
    job order (None for a job that did not finish). With wall_only, omit process sampling
    and report just status and elapsed_s.
    `adaptive`: periodically resize dispatch within max_workers for separately guarded jobs.
    `progress`: optional text stream for live dispatch and completion events, independent
    of the ordered output. Counts cover finished jobs, including failures.
    `order`: the job indices in the order to start them (default: job order). `mem_budget_mib`:
    a job starts only while the `mem_mib` requests of the running jobs and its own fit in it (one
    job always runs). The first job in `order` that fits starts; jobs pass the first waiting one
    at most `max_workers` times, then it is next (a large job is delayed, never starved).
    A job with a `timeout_s` that runs longer is stopped (its process group: TERM, then KILL after
    GRACE_SECONDS) and has the status TIMEOUT_STATUS, with a line on its stderr; the other jobs
    go on."""
    sampler = None
    if stats is not None:
        if not wall_only:
            sampler = _Sampler()
            sampler.start()
        stats[:] = [None] * len(jobs)
    out = out or sys.stdout.buffer
    err = err or sys.stderr.buffer
    streams = {1: out, 2: err}
    statuses: list[int | None] = [None] * len(jobs)
    running: dict[int, _Running] = {}
    finished: dict[int, _Running] = {}
    selector = selectors.DefaultSelector()
    head = 0  # the first job whose output is not yet fully written
    pending = list(range(len(jobs))) if order is None else list(order)
    if sorted(pending) != list(range(len(jobs))):
        raise ValueError('order must be a permutation of the job indices')
    reserved = 0  # MiB: the requests of the running jobs
    dispatch_limit, next_sample = max_workers, 0.0
    bypassed = 0  # jobs started past the first pending one since it became first
    received = []

    def on_signal(sig, _frame):
        received.append(sig)

    previous = {sig: signal.signal(sig, on_signal) for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)}

    def write(stream: int, data: bytes):
        streams[stream].write(data)
        streams[stream].flush()

    def replay(entry: _Running):
        """Write a finished or head job's buffered chunks."""
        entry.spool.seek(0)
        for stream, size in entry.chunks:
            write(stream, entry.spool.read(size))
        entry.chunks.clear()
        entry.spool.seek(0)
        entry.spool.truncate()

    completed = failures = 0

    def event(index, status=None):
        nonlocal completed, failures, progress
        if progress is None:
            return
        if status is not None:
            completed += 1
            failures += int(status != 0)
        action = 'start' if status is None else ('ok' if status == 0 else f'FAILED exit={status}')
        try:
            print(f'{completed}/{len(jobs)} done, {failures} failed | {action} {jobs[index].name}',
                  file=progress, flush=True)
        except OSError:
            # A lost observer must not leave the other process groups running unattended.
            progress = None

    def start(index: int):
        job = jobs[index]
        event(index)
        env = dict(job.env if job.env is not None else os.environ, AIR2LEAN_JOBS='1')
        try:
            process = subprocess.Popen(job.argv, cwd=job.cwd, env=env, stdin=subprocess.DEVNULL,
                                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
        except OSError as error:
            message = f'par: {job.name}: cannot start {job.argv[0]}: {error}\n'.encode()
            entry = _Running(job, None, tempfile.TemporaryFile(), open_streams=0, status=127)
            entry.spool.write(message)
            entry.chunks.append((2, len(message)))
            finished[index] = entry
            event(index, entry.status)
            return
        entry = _Running(job, process, tempfile.TemporaryFile())
        running[index] = entry
        if sampler:
            sampler.add(process.pid)  # its own session: the group id is its pid
        for number, pipe in ((1, process.stdout), (2, process.stderr)):
            os.set_blocking(pipe.fileno(), False)
            selector.register(pipe, selectors.EVENT_READ, (index, number))

    def emit(index: int, entry: _Running, stream: int, data: bytes):
        """One chunk of a running job: written now for the head job, kept for the others."""
        if index == head:
            write(stream, data)
        else:
            entry.spool.write(data)
            entry.chunks.append((stream, len(data)))
        if log_dir is not None:
            _log(log_dir, entry.job.name, data)

    def signal_group(entry: _Running, sig: int):
        try:
            os.killpg(entry.process.pid, sig)
        except (ProcessLookupError, PermissionError):
            pass

    def stop_all():
        for sig in (signal.SIGTERM, signal.SIGKILL):
            for entry in running.values():
                signal_group(entry, sig)
            deadline = time.monotonic() + GRACE_SECONDS
            while time.monotonic() < deadline and any(e.process.poll() is None for e in running.values()):
                time.sleep(0.05)
        for entry in running.values():
            entry.process.wait()

    def advance():
        """Write every finished job at the head, then the new head's buffered output."""
        nonlocal head
        while head < len(jobs):
            if head in finished:
                entry = finished.pop(head)
                replay(entry)
                entry.spool.close()
                statuses[head] = entry.status
                head += 1
                continue
            if head in running:
                replay(running[head])
            break

    try:
        while head < len(jobs):
            if received:
                stop_all()
                # Keep what the stopped jobs wrote, in job order, for the diagnosis.
                for index in sorted(set(finished) | set(running)):
                    entry = finished.get(index) or running[index]
                    replay(entry)
                raise Interrupted(received[0])
            if adaptive and pending and time.monotonic() >= next_sample:
                dispatch_limit = min(max_workers, build_workers(len(running)))
                next_sample = time.monotonic() + SAMPLE_SECONDS
            while pending and len(running) < dispatch_limit:
                # The first pending job that fits; a later one passes the first at most
                # max_workers times, then the first waits for room (it is not starved).
                fits = [i for i in (pending if bypassed < max_workers else pending[:1])
                        if mem_budget_mib is None or not running
                        or reserved + (jobs[i].mem_mib or 0) <= mem_budget_mib]
                if not fits:
                    break
                index = fits[0]
                bypassed = 0 if index == pending[0] else bypassed + 1
                pending.remove(index)
                start(index)
                if index in running:
                    reserved += jobs[index].mem_mib or 0
            advance()
            if not running:
                continue
            for key, _events in selector.select(timeout=0.1):
                index, number = key.data
                entry = running[index]
                try:
                    data = os.read(key.fd, 65536)
                except BlockingIOError:
                    continue
                if not data:
                    selector.unregister(key.fileobj)
                    key.fileobj.close()
                    entry.open_streams -= 1
                    continue
                emit(index, entry, number, data)
            now = time.monotonic()
            for index, entry in running.items():
                limit = entry.job.timeout_s
                if limit is None or entry.open_streams == 0:  # no limit, or it has just ended
                    continue
                if entry.stopped is None and now - entry.started >= limit:
                    entry.stopped = now
                    emit(index, entry, 2, f'par: {entry.job.name}: timed out after {limit:g} s\n'.encode())
                    signal_group(entry, signal.SIGTERM)
                elif entry.stopped is not None and now - entry.stopped >= GRACE_SECONDS:
                    # A descendant in a session of its own survives the group and may hold the
                    # pipes open: stop reading, so the job ends here.
                    signal_group(entry, signal.SIGKILL)
                    entry.process.kill()  # also when the group could not be signalled: `wait` must return
                    for pipe in (entry.process.stdout, entry.process.stderr):
                        if not pipe.closed:
                            selector.unregister(pipe)
                            pipe.close()
                    entry.open_streams = 0
            for index in [i for i, e in running.items() if e.open_streams == 0]:
                entry = running.pop(index)
                status = _status(entry.process.wait())
                entry.status = status if entry.stopped is None else TIMEOUT_STATUS
                finished[index] = entry
                event(index, entry.status)
                reserved -= entry.job.mem_mib or 0
                if stats is not None:
                    stats[index] = {'status': entry.status, 'elapsed_s': round(time.monotonic() - entry.started, 1),
                                    'ended': round(time.time(), 1),
                                    **(sampler.remove(entry.process.pid) if sampler else {})}
        return statuses
    finally:
        if sampler:
            sampler.done.set()
        selector.close()
        for sig, handler in previous.items():
            signal.signal(sig, handler)


def _log(log_dir: Path, name: str, data: bytes):
    with open(log_dir / (name + '.log'), 'ab') as handle:
        handle.write(data)


def safe_name(item: str) -> str:
    return re.sub(r'[^A-Za-z0-9._-]', '_', item)[:128] or '_'


def main(argv=None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    command: list[str] = []
    if '--' in argv:
        split = argv.index('--')
        argv, command = argv[:split], argv[split + 1:]
    parser = argparse.ArgumentParser(description=__doc__.split('\n\n')[0],
                                     usage='%(prog)s [options] -- COMMAND... ::: ITEM...')
    parser.add_argument('--jobs', type=lambda v: positive_int(v, '--jobs'))
    parser.add_argument('--mem-mib', type=lambda v: positive_int(v, '--mem-mib'),
                        help='peak memory of one job (MiB): bounds the workers by the memory budget')
    parser.add_argument('--timeout', type=lambda v: positive_int(v, '--timeout'), metavar='SECONDS',
                        help=f'stop a job that runs longer; it fails with exit status {TIMEOUT_STATUS}')
    parser.add_argument('--log-dir', type=Path, help="also write each job's output to DIR/<item>.log")
    parser.add_argument('--build-workers', action='store_true', help='print initial elastic build concurrency')
    parser.add_argument('--build-ceiling', action='store_true', help='print maximum elastic build concurrency')
    parser.add_argument('--print-jobs', action='store_true', help='print the number of workers and exit')
    parser.add_argument('--count', type=int, help='with --print-jobs: the number of jobs')
    args = parser.parse_args(argv)
    if args.build_ceiling:
        print(build_ceiling())
        return 0
    if args.build_workers:
        print(build_workers())
        return 0
    if args.print_jobs:
        print(workers(args.jobs, args.mem_mib, args.count))
        return 0
    if ':::' not in command or command.index(':::') == 0:
        parser.error('expected -- COMMAND... ::: ITEM...')
    split = command.index(':::')
    template, items = command[:split], command[split + 1:]
    if not any('{}' in arg for arg in template):
        template = template + ['{}']
    jobs = [Job(item, [arg.replace('{}', item) for arg in template], timeout_s=args.timeout) for item in items]
    if not jobs:
        return 0
    # Only log filenames are sanitized and truncated. Distinct input paths
    # often share a long prefix in fixture runners' temporary directories.
    names = items if args.log_dir is None else [safe_name(item) for item in items]
    if len(set(names)) != len(names):
        parser.error('items must be distinct')
    if args.log_dir is not None:
        args.log_dir.mkdir(parents=True, exist_ok=True)
        for name in names:
            (args.log_dir / (name + '.log')).write_bytes(b'')
        for job, name in zip(jobs, names):
            job.name = name
    try:
        statuses = run(jobs, workers(args.jobs, args.mem_mib, len(jobs)), log_dir=args.log_dir)
    except Interrupted as stop:
        return stop.status
    failed = [(job, status) for job, status in zip(jobs, statuses) if status]
    if failed:
        sys.stderr.write(f'par: {len(failed)} of {len(jobs)} jobs failed: '
                         + ', '.join(f'{job.name} (exit {status})' for job, status in failed) + '\n')
        return failed[0][1]
    return 0


if __name__ == '__main__':
    sys.exit(main())
