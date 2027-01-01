#!/usr/bin/env python3
"""Certificates of an unlock of a mutex with an owner (`Sem.ownerCheck`, docs/air-semantics.md, V02).

    python3 -B tests/roadmap/air-semantics/owner_certificates.py BINARY

In each Linux export of event-reuse/air-group and thread-rwlock, `Thread.Mutex.FutexImpl.unlock` and every function of `CALLERS`
certify. Lean checks them with what they call, and each mutant of the generated module, without the owner check or with it
at another word or place, must fail at the step theorem of the unlock. The runs in which another thread unlocks are the
`bound.owner` checks of SemArms.lean. The runner is test_lean.py's.
"""
import json
from pathlib import Path
import shutil
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import census  # noqa: E402
import test_lean  # noqa: E402

ROADMAP = test_lean.ROOT / 'tests/roadmap'
UNLOCK = 'Thread.Mutex.FutexImpl.unlock'
RWLOCK = [f'Thread.RwLock.DefaultRwLock.{name}' for name in ('lockShared', 'tryLock', 'tryLockShared', 'unlock')]
# exports -> (prefix, the certified functions whose calls lead to the unlock).
CALLERS = {
    **{f'event-reuse/air-group/{v}': ('group.', ['Thread.Mutex.unlock', 'group.task']) for v in ('0.14.1', '0.15.2')},
    **{f'thread-rwlock/{air}/{v}': ('thread_rwlock.', ['Thread.Mutex.unlock', 'Thread.Semaphore.post', *RWLOCK])
       for air in ('air', 'air-aarch64') for v in ('0.14.1', '0.15.2')},
}
MUTATED = 'event-reuse/air-group/0.15.2'
CHECK = '  Zig.mutexOwnerCheck p0\n'
BODY = """  let e ← ((do
    let i1 ← pure p0
    match ← ((do
      let i3 ← pure i1
      let i4 ← Zig.atomicRmwC Zig.RmwOp.xchg false Zig.AtomicOrder.release 4 i3 (0 : BitVec 32)
"""
# name -> (text of the generated module, its replacement).
MUTANTS = {
    'owner-check-dropped': (CHECK, ''),
    'owner-check-other-word': (CHECK, '  Zig.mutexOwnerCheck (p0.add 4)\n'),
    # After the swap, which has given the word away.
    'owner-check-late': (CHECK + BODY, BODY + '      Zig.callC (Zig.mutexOwnerCheck p0)\n'),
}

test_lean.SELF = 'tests/roadmap/air-semantics/owner_certificates.py'


def reached(air, names, out):
    """`out` gets the files of `names` and of all that they call."""
    texts = {p.name: p.read_text() for p in air.glob('*.json')}
    files = {}
    for file, text in texts.items():
        files.setdefault(json.loads(text).get('name'), []).append(file)
    for name in names:
        for file in files[name]:
            for needed in census.closure(file, texts, files):
                shutil.copy(air / needed, out)


if __name__ == '__main__':
    binary = Path(sys.argv[1]).resolve()
    for export, (prefix, callers) in CALLERS.items():
        with tempfile.TemporaryDirectory() as directory:
            tmp = Path(directory)
            part = tmp / 'air'
            part.mkdir()
            reached(ROADMAP / export, [UNLOCK, *callers], part)
            gen, cert, certified = test_lean.certify(binary, part, tmp, 'Owner', prefix)
            missing = {UNLOCK, *callers} - set(certified)
            assert not missing, (export, missing, cert.read_text()[:cert.read_text().index('-/')])
            test_lean.check_module(gen, cert, tmp)
            if export == MUTATED:
                for name, mutant in MUTANTS.items():
                    test_lean.reject_generated_first(name, gen, cert, *mutant, 'Thread_Mutex_FutexImpl_unlock_step', tmp)
            print(f'owner {export}: {len(certified)} certificates check', flush=True)
    print('certificates of a mutex unlock by its owner: passed')
