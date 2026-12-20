#!/usr/bin/env python3
"""Bounded stage execution and atomic artifact publication for the shell workflows.

  safe-output.py run [--timeout SECONDS] [--grace SECONDS] -- COMMAND...
  safe-output.py publish (--overwrite | --no-clobber) SOURCE DESTINATION

`run` starts COMMAND in a new session/process group. A timeout or SIGINT/SIGTERM/SIGHUP
sends TERM to the whole group, then KILL after the grace period, and waits for the
leader before exiting. A leader that exits while group members remain has not finished
its stage: the members are killed and the stage fails. Exit status: the command's own
status, 124 on timeout, 125 for leftover descendants, 128+N after signal N.

A descendant that leaves the group (setsid, setpgid, daemonizing) is still stopped. While the
stage runs the runner samples the process table (pid, ppid, start time) and follows the
parent links from the leader, so a reparented escapee stays owned. It also gives the stage
the environment marker AIR2LEAN_STAGE_ID=<token> and treats any process whose environment
shows that token as owned, where `ps` can display other processes' environments (Linux;
not every macOS configuration). A pid is trusted only while its start time is unchanged.
Where the kernel supports it (Linux PR_SET_CHILD_SUBREAPER) the runner also becomes a
subreaper, so a descendant that escapes and whose parent exits is reparented to the runner
rather than to init: every surviving descendant is then either below the leader or a direct
child of the runner, however fast it forked, escaped and scrubbed its environment. There the
sampling only needs to see the table after the fact, and no blind spot remains. Without a
subreaper (macOS) containment is best-effort sampling; `--require-containment` (or
AIR2LEAN_REQUIRE_CONTAINMENT=1) refuses to run the stage there (exit 126).

`publish` copies SOURCE into a temporary file beside DESTINATION, fsyncs it, then
atomically renames it (--overwrite) or hard-links it (--no-clobber, refusing an existing
DESTINATION even when it appears concurrently) and fsyncs the directory. A failure or
interruption at any point leaves DESTINATION exactly as before; it never holds a prefix.
"""
import argparse
import os
from pathlib import Path
import signal
import stat
import subprocess
import sys
import tempfile
import time
import uuid

TIMEOUT, DESCENDANTS, NO_CONTAINMENT = 124, 125, 126
SAMPLE_INTERVAL = 0.25
MARKER = 'AIR2LEAN_STAGE_ID'
MAX_ARTIFACT = 1024 * 1024 * 1024


class Refused(Exception):
    pass


def _group_alive(pgid):
    try:
        os.killpg(pgid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return True


def _members_alive(child):
    """Whether the group of the reaped leader `child` still has a live member. Under a subreaper an
    orphaned member is this runner's child, and once it exits its zombie keeps killpg(0) succeeding
    until it is reaped: reap those first. Only after the leader is reaped, so that the leader's
    status stays with `child`."""
    assert child.returncode is not None
    try:
        while os.waitpid(-child.pid, os.WNOHANG)[0]:
            pass
    except ChildProcessError:
        pass
    return _group_alive(child.pid)


def _signal_group(pgid, signum):
    try:
        os.killpg(pgid, signum)
    except (ProcessLookupError, PermissionError):
        pass


def _become_subreaper():
    """Make orphaned descendants reparent to this process; False where the kernel cannot."""
    if not sys.platform.startswith('linux'):
        return False
    try:
        import ctypes
        return ctypes.CDLL(None, use_errno=True).prctl(36, 1, 0, 0, 0) == 0  # PR_SET_CHILD_SUBREAPER
    except (OSError, AttributeError):
        return False


def _processes():
    """pid -> (ppid, start time, command and, where visible, environment); {} if ps fails."""
    helper = None
    try:
        helper = subprocess.Popen(['ps', '-axeww', '-o', 'pid=,ppid=,lstart=,command='], stdout=subprocess.PIPE,
                                  text=True, env=dict(os.environ, LC_ALL='C'))
        listing, _ = helper.communicate(timeout=5)
        if helper.returncode:
            return {}
    except (OSError, subprocess.SubprocessError):
        if helper is not None:  # A hung `ps` must not hang the runner: kill and reap it.
            helper.kill()
            helper.wait()
        return {}
    rows = {}
    for line in listing.splitlines():
        fields = line.split(None, 7)  # pid ppid and the five lstart words precede the command
        if len(fields) >= 7 and fields[0].isdigit() and fields[1].isdigit():
            rows[int(fields[0])] = (int(fields[1]), ' '.join(fields[2:7]), fields[7] if len(fields) > 7 else '')
    rows.pop(helper.pid, None)  # The listing's own helper is not part of any stage.
    return rows


class Escapees:
    """Descendants of a stage that may have left its process group (setsid and friends)."""

    def __init__(self, leader, token, adopting=False):
        # adopting: this process is a subreaper, so every orphan of the stage is its direct child.
        self.leader, self.marker, self.adopting = leader, f'{MARKER}={token}', adopting
        self.owned = {}  # pid -> start time

    def scan(self):
        """Grow the owned set from the process table; return the owned processes still alive."""
        rows = _processes()
        leader = self.leader.pid if self.leader.returncode is None else None  # Reaped: pid is free.
        grew = True
        while grew:
            grew = False
            for pid, (ppid, started, command) in rows.items():
                if pid in (os.getpid(), leader) or self.owned.get(pid) == started:
                    continue
                parent = rows.get(ppid)
                if (ppid == leader or (parent and self.owned.get(ppid) == parent[1])
                        or (self.adopting and ppid == os.getpid()) or self.marker in command.split()):
                    self.owned[pid] = started
                    grew = True
        if self.adopting:  # Reap adopted children that already died, so zombies do not count as live.
            for pid in [p for p, (ppid, _, _) in rows.items() if ppid == os.getpid() and p in self.owned]:
                try:
                    if os.waitpid(pid, os.WNOHANG)[0] == pid:
                        del rows[pid]
                except ChildProcessError:
                    pass
        return [pid for pid, started in self.owned.items() if pid in rows and rows[pid][1] == started]

    def stop(self, grace):
        """TERM, then KILL, every owned process; rescan so late forks of a victim are caught too."""
        term_until = time.monotonic() + grace
        give_up = term_until + max(grace, 1.0)
        while (alive := self.scan()) and time.monotonic() < give_up:
            killing = time.monotonic() >= term_until
            for pid in alive:
                try:
                    os.kill(pid, signal.SIGKILL if killing else signal.SIGTERM)
                except (ProcessLookupError, PermissionError):
                    pass
            time.sleep(0.05)


def _stop_group(child, grace):
    """TERM, then KILL, the whole group; return only once the leader and members are gone."""
    _signal_group(child.pid, signal.SIGTERM)
    deadline = time.monotonic() + grace
    while time.monotonic() < deadline:
        # Probe members only after reaping: an unreaped leader keeps killpg(0) succeeding.
        if child.poll() is not None and not _members_alive(child):
            return
        time.sleep(0.02)
    # One KILL, sent while the last probe saw members (or the unreaped leader pins the PGID).
    # Afterwards only probe: once the group empties its PGID may be reused by an unrelated group.
    _signal_group(child.pid, signal.SIGKILL)
    child.wait()
    deadline = time.monotonic() + max(grace, 1.0)
    while _members_alive(child) and time.monotonic() < deadline:
        time.sleep(0.02)


def _stop_all(child, escapees, grace):
    escapees.scan()  # Before the leader dies, while its children still point at it.
    _stop_group(child, grace)
    escapees.stop(grace)


def run(argv, timeout, grace, require_containment=False, sample_interval=SAMPLE_INTERVAL):
    adopting = _become_subreaper()
    if require_containment and not adopting:
        print('error: this host cannot contain escaped descendants (no child subreaper); stage not run',
              file=sys.stderr)
        return NO_CONTAINMENT
    received = []

    def handler(signum, frame):
        received.append(signum)
    for signum in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(signum, handler)
    token = uuid.uuid4().hex
    child = subprocess.Popen(argv, start_new_session=True, env=dict(os.environ, **{MARKER: token}))
    escapees = Escapees(child, token, adopting)
    next_sample = time.monotonic()
    deadline = None if timeout <= 0 else time.monotonic() + timeout
    failure = None
    try:
        while child.poll() is None:
            if received:
                failure = 128 + received[0]
                break
            if deadline is not None and time.monotonic() >= deadline:
                failure = TIMEOUT
                break
            if time.monotonic() >= next_sample:
                escapees.scan()
                next_sample = time.monotonic() + sample_interval
            time.sleep(0.02)
        if failure is None:
            if not _members_alive(child) and not escapees.scan():
                status = child.returncode
                return status if status >= 0 else 128 - status
            failure = DESCENDANTS
    except BaseException:
        _stop_all(child, escapees, grace)
        raise
    _stop_all(child, escapees, grace)
    if failure == TIMEOUT:
        print(f'error: stage exceeded its {timeout:g}s timeout; its process group was stopped', file=sys.stderr)
    elif failure == DESCENDANTS:
        print('error: stage exited with live child processes; they were stopped', file=sys.stderr)
    else:
        print(f'error: stage interrupted by signal {failure - 128}; its process group was stopped', file=sys.stderr)
    return failure


def _destination(path):
    path = Path(os.path.abspath(path))
    if not path.parent.is_dir():
        raise Refused(f'output directory does not exist: {path.parent}')
    if path.is_symlink() or (path.exists() and not path.is_file()):
        raise Refused(f'output must be a regular file path (no symlinks or directories): {path}')
    return path


def publish(source, destination, overwrite):
    destination = _destination(destination)
    fd = os.open(source, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    with os.fdopen(fd, 'rb') as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode):
            raise Refused(f'staged artifact is not a regular file: {source}')
        if info.st_size > MAX_ARTIFACT:
            raise Refused(f'staged artifact exceeds {MAX_ARTIFACT} bytes: {source}')
        if not overwrite and destination.exists():
            raise Refused(f'refusing to overwrite existing output (--no-clobber): {destination}')
        try:
            mode = stat.S_IMODE(destination.stat().st_mode)
        except FileNotFoundError:
            umask = os.umask(0)
            os.umask(umask)
            mode = 0o666 & ~umask
        handle = tempfile.NamedTemporaryFile(dir=destination.parent, prefix='.' + destination.name + '.',
                                             suffix='.partial', delete=False)
        temporary = Path(handle.name)
        try:
            with handle:
                while chunk := stream.read(1024 * 1024):
                    handle.write(chunk)
                handle.flush()
                os.fchmod(handle.fileno(), mode)
                os.fsync(handle.fileno())
            if overwrite:
                os.replace(temporary, destination)
            else:
                try:
                    os.link(temporary, destination)  # Atomic no-clobber, including concurrent writers.
                except FileExistsError:
                    raise Refused(f'refusing to overwrite existing output (--no-clobber): {destination}')
        finally:
            temporary.unlink(missing_ok=True)
    directory = os.open(destination.parent, os.O_RDONLY)
    try:
        os.fsync(directory)
    except OSError:
        pass  # Some filesystems reject directory fsync; the rename itself is still atomic.
    finally:
        os.close(directory)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest='command', required=True)
    runner = commands.add_parser('run')
    runner.add_argument('--timeout', type=float, default=0, help='seconds; 0 disables')
    runner.add_argument('--grace', type=float, default=2)
    runner.add_argument('--require-containment', action='store_true',
                        default=os.environ.get('AIR2LEAN_REQUIRE_CONTAINMENT') == '1',
                        help='refuse to run where escaped descendants cannot be contained (exit 126)')
    runner.add_argument('--sample-interval', type=float, default=SAMPLE_INTERVAL, help=argparse.SUPPRESS)
    runner.add_argument('argv', nargs=argparse.REMAINDER)
    publisher = commands.add_parser('publish')
    policy = publisher.add_mutually_exclusive_group(required=True)
    policy.add_argument('--overwrite', action='store_true')
    policy.add_argument('--no-clobber', action='store_true')
    publisher.add_argument('source')
    publisher.add_argument('destination')
    args = parser.parse_args(argv)
    if args.command == 'run':
        command = args.argv[1:] if args.argv[:1] == ['--'] else args.argv
        if not command or args.timeout < 0 or args.grace < 0:
            parser.error('run needs -- COMMAND and nonnegative --timeout/--grace')
        return run(command, args.timeout, args.grace, args.require_containment, args.sample_interval)

    def interrupted(signum, frame):
        raise KeyboardInterrupt  # Unwind through publish() so the temporary file is removed.
    for signum in (signal.SIGTERM, signal.SIGHUP):
        signal.signal(signum, interrupted)
    try:
        publish(args.source, args.destination, args.overwrite)
    except (OSError, Refused) as error:
        print(f'error: {error}; output was not changed', file=sys.stderr)
        return 1
    except KeyboardInterrupt:
        print('error: publication interrupted; output was not changed', file=sys.stderr)
        return 130
    return 0


if __name__ == '__main__':
    sys.exit(main())
