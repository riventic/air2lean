#!/usr/bin/env python3
"""E03 mutants of the environment-boundary fixture.

`run WORK` takes the directory `check.sh` built the clean `EnvStd<NN>/Gen.olean` files and
`EnvStdIo.olean` in (LEAN_PATH must reach the Lake libraries) and builds each mutant below
`WORK/mutants/NAME`:

- `client` mutants change the scripted `Ops` instance of `WriteAll.lean`, the non-vacuous witness of
  the contract: the instance no longer satisfies the ENV-01/ENV-02 contract (a handle that stays open after
  `close`, a write that makes no progress or reports more than it was given, a monotonic clock that
  runs backwards, an error outside the allowed list). `WriteAll.lean` must then fail in the
  declarations that state the violated field, not elsewhere.
- `std` mutants change the retained translation of real std I/O (`GEN`): the modules about that generated
  code (`PROOFS`) are compiled again over it, and the first of them that fails must fail in the
  theorems that walk the changed function.
- `shared` mutants change the concrete start state of `EnvStdIo.lean` so that a hypothesis of the
  client theorems is false there: `FileClose/EnvStd15.lean` must fail in the theorems that run the
  clients from it.

A mutant that fails to build, or fails outside the named declarations, aborts the run; a survivor is
a finding. Only a rejected mutant reports its kill (`kill`). `--self-test` checks every anchor.
"""
from pathlib import Path
import shutil
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "scripts"))
from lean_mutant import build_gen, edit, reject, run as run_lean  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

CLIENT = HERE / "WriteAll.lean"
# The translations of `std_io15.zig`, whose `writeAll` and `readAll` have generated invariants.
FILE = ("EnvStd14", "EnvStd15", "EnvStdA64v14", "EnvStdA64v15")
# Those of `std_io16.zig`, whose `posix.read` has one.
READ = ("EnvStd16", "EnvStd17", "EnvStdA64v16", "EnvStdA64v17")
# The mutated ones of `std_thrfile.zig`, whose `fileClose` has one.
THREADED = ("EnvThr17", "EnvThrConc17")
GEN = {**{ns: HERE / ns / "Gen.lean" for ns in FILE + READ + THREADED},
       **{ns: HERE / f"expected/{ns}.lean" for ns in ("EnvWriter16", "EnvWriter17")}}
# The modules about each mutated translation, in import order (EnvWriter16's proofs are the 0.17.1 ones
# renamed). The statements of `posix.write` and `posix.read`, their loops' generated invariants, and the proofs; a
# file client also has the contracts of one write, of one read and of the close, and the generated invariants of
# `writeAll` and `readAll`.
PROOFS = {**{ns: (f"{ns}/PosixSpec.lean", f"{ns}/PosixInv.lean", f"{ns}/StdWriteSpec.lean", f"{ns}/Inv.lean",
                  f"FileClose/{ns}.lean") for ns in FILE},
          **{ns: (f"{ns}/PosixSpec.lean", f"{ns}/PosixInv.lean", f"ReadClose/{ns}.lean") for ns in READ},
          "EnvWriter17": ("Writer/EnvWriter17.lean",),
          **{ns: (f"{ns}/CloseSpec.lean", f"{ns}/Inv.lean", f"ThrFile/{ns}.lean") for ns in THREADED}}

# client: name -> (edits of WriteAll.lean, declarations that must fail). Each `old` occurs once.
CLIENT_MUTANTS = {
    # `close` leaves the handle open.
    "close-keeps-handle-open": ([
        ("close s h := { s.tick with opened := fun h' => if h' = h then false else s.opened h' }",
         "close s h := s.tick"),
    ], ["scripted_contract"]),
    # A write may report zero bytes: the loop would not terminate.
    "write-reports-zero-progress": ([
        ("| .ok n :: rest => (.ok (max 1 (min n buf.length)), { s.tick with script := rest })",
         "| .ok n :: rest => (.ok (min n buf.length), { s.tick with script := rest })"),
    ], ["scripted_contract"]),
    # A write may report more bytes than it was given.
    "write-reports-more-than-given": ([
        ("| .ok n :: rest => (.ok (max 1 (min n buf.length)), { s.tick with script := rest })",
         "| .ok n :: rest => (.ok (max 1 n), { s.tick with script := rest })"),
    ], ["scripted_contract"]),
    # The monotonic clock moves backwards.
    "monotonic-clock-runs-backwards": ([
        ("{ s with mono := s.mono + 1, wall := s.wall - 1 }", "{ s with mono := s.mono - 1, wall := s.wall - 1 }"),
    ], ["scripted_contract"]),
    # A scripted error that the contract's allowed list does not contain.
    "error-outside-allowed-list": ([
        ("[.wouldBlock, .brokenPipe, .noSpaceLeft, .accessDenied, .inputOutput, .connectionReset]",
         "[.wouldBlock, .brokenPipe, .noSpaceLeft, .accessDenied, .inputOutput]"),
    ], ["mem_allErrors"]),
}

# Both clients of `std_io15.zig` return without closing the handle.
FILE_CLOSE_SKIPPED = ([
    ("let _i8 ← Zig.callM (fs_File_close p0)", "let _i8 ← pure ()"),
    ("let _i3 ← Zig.callM (fs_File_close p0)", "let _i3 ← pure ()"),
], ["writeAllClose_host", "readAllClose_host"])
# `readClose` returns without closing the handle.
READ_CLOSE_SKIPPED = ([
    ("let _i3 ← Zig.callM (Io_Threaded_closeFd p0)", "let _i3 ← pure ()"),
], ["readClose_exact"])

# std: name -> (translation, edits, theorems that must fail, all in one of its `PROOFS` modules). Each
# `old` occurs once.
STD_MUTANTS = {
    # The other version's and target's translations: their proofs are about their own code.
    "file-close-skipped-014": ("EnvStd14", *FILE_CLOSE_SKIPPED),
    "file-close-skipped-a64-014": ("EnvStdA64v14", *FILE_CLOSE_SKIPPED),
    "file-close-skipped-a64-015": ("EnvStdA64v15", *FILE_CLOSE_SKIPPED),
    "read-close-skipped-a64-016": ("EnvStdA64v16", *READ_CLOSE_SKIPPED),
    "read-close-skipped-a64-017": ("EnvStdA64v17", *READ_CLOSE_SKIPPED),
    # 0.14.1's `posix.write`, whose switch differs, reports ENOSPC as another error.
    "write-nospace-renamed-014": ("EnvStd14", [
        ("pure (.ret (.error \"NoSpaceLeft\" : Except Zig.ErrName (BitVec 64)))",
         "pure (.ret (.error \"DiskQuota\" : Except Zig.ErrName (BitVec 64)))"),
    ], ["posix_write_spec"]),
    # `writeAll` advances by one byte instead of the bytes the write reported.
    "write-all-advances-one-byte": ("EnvStd15", [
        ("let i38 ← Zig.add false i13 v34", "let i38 ← Zig.add false i13 (1 : BitVec 64)"),
    ], ["writeAllClose_host"]),
    # `writeAllClose` returns without closing the handle after a complete write.
    "write-all-close-skipped": ("EnvStd15", [
        ("let _i8 ← Zig.callM (fs_File_close p0)", "let _i8 ← pure ()"),
    ], ["writeAllClose_host"]),
    # `writeAll` turns a write error into success.
    "write-all-error-swallowed": ("EnvStd15", [
        ("let i36 ← pure ((.error i35) : Except Zig.ErrName (Unit))",
         "let i36 ← pure ((.ok ()) : Except Zig.ErrName (Unit))"),
    ], ["writeAllClose_host"]),
    # `readAllClose` returns without closing the handle.
    "read-all-close-skipped": ("EnvStd15", [
        ("let _i3 ← Zig.callM (fs_File_close p0)", "let _i3 ← pure ()"),
    ], ["readAllClose_host"]),
    # `readAll` stores every read at the buffer's start instead of at the index.
    "read-all-stores-at-start": ("EnvStd15", [
        ("let i33 ← Zig.callM (fs_File_read p0 i32)",
         "let i33 ← Zig.callM (fs_File_read p0 (⟨i15, i24⟩ : Zig.Slice))"),
    ], ["fs_File_readAll_spec"]),
    # `readAll` advances by the bytes it asked for instead of the bytes it received.
    "read-all-advances-by-request": ("EnvStd15", [
        ("let i45 ← Zig.add false i44 v34", "let i45 ← Zig.add false i44 i24"),
    ], ["fs_File_readAll_spec"]),
    # `readAll` reports a read error as a short read.
    "read-all-error-swallowed": ("EnvStd15", [
        ("let i36 ← pure ((.error i35) : Except Zig.ErrName (BitVec 64))",
         "let i36 ← pure ((.ok i14) : Except Zig.ErrName (BitVec 64))"),
    ], ["fs_File_readAll_spec"]),
    "read-close-skipped": ("EnvStd17", *READ_CLOSE_SKIPPED),
    # `posix.read` reports EAGAIN as another error.
    "read-wouldblock-renamed": ("EnvStd17", [
        ("pure (.ret (.error \"WouldBlock\" : Except Zig.ErrName (BitVec 64)))",
         "pure (.ret (.error \"Unexpected\" : Except Zig.ErrName (BitVec 64)))"),
    ], ["posix_read_spec"]),
    # `Io.Writer.flush` calls the vtable's `drain` entry (offset 0) instead of `flush` (16).
    "writer-flush-wrong-entry": ("EnvWriter17", [
        ("let i3 ← Zig.callMC (Zig.ptrProject i2 (·.add 16))",
         "let i3 ← Zig.callMC (Zig.ptrProject i2 (·.add 0))"),
    ], ["flush_spec"]),
    # `Io.Writer.flush` reports success after the implementation's flush failed.
    "writer-flush-error-swallowed": ("EnvWriter17", [
        ("    pure (.ret i5)) : Zig.CM Tgt Io_Writer_flushLocals",
         "    pure (.ret (.ok ()))) : Zig.CM Tgt Io_Writer_flushLocals"),
    ], ["flush_spec"]),
    # The slot `fileClose` of `Io.Threaded` returns without closing a file.
    "threaded-close-skipped": ("EnvThr17", [
        ("let _i30 ← Zig.callM (Io_Threaded_closeFd i29)", "let _i30 ← pure ()"),
    ], ["fileClose_thread"]),
    # The same in the concurrent program.
    "concurrent-threaded-close-skipped": ("EnvThrConc17", [
        ("let _i30 ← Zig.callC (Io_Threaded_closeFd i29)", "let _i30 ← pure ()"),
    ], ["fileClose_spec"]),
    # The slot closes the first file only, whatever the slice's length.
    "threaded-close-first-only": ("EnvThr17", [
        ("let i26 ← pure (Zig.lt false i24 i25)", "let i26 ← pure (Zig.lt false i24 (1 : BitVec 64))"),
    ], ["fileClose_thread"]),
    # `File.close` calls the entry before `fileClose`.
    "file-close-wrong-entry": ("EnvThr17", [
        ("(·.add 376)", "(·.add 368)"),
    ], ["closeFile_spec"]),
}

# shared: name -> (edits of EnvStdIo.lean, theorems of FileClose/EnvStd15.lean that must fail).
SHARED = HERE / "EnvStdIo.lean"
SHARED_MUTANTS = {
    # The start state's descriptor 3 is closed: the hypotheses of the client theorems do not hold there.
    "start-descriptor-closed": ([
        ("def demoHost (n : Nat) : Host := { ops := scripted n }",
         "def demoHost (n : Nat) : Host := { ops := scripted n, env := [.close 3] }"),
    ], ["writeAllClose_start", "readAllClose_start"]),
    # The start state's slice is longer than the buffer that it owns.
    "start-slice-too-long": ([
        ("def demoSlice : Slice := ⟨⟨some 0, 0⟩, 5⟩", "def demoSlice : Slice := ⟨⟨some 0, 0⟩, 6⟩"),
    ], ["writeAllClose_start", "readAllClose_start"]),
}


def run_client(name, work):
    edits, broken = CLIENT_MUTANTS[name]
    target = Path(work) / "mutants" / name / CLIENT.name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(edit(CLIENT.read_text(encoding="utf-8"), edits, name), encoding="utf-8")
    rc, out = run_lean([target], work)
    reject(name, rc, out, target, broken)


def run_proofs(name, work, namespace, source, gen, edits, broken):
    """Build SOURCE with EDITS as the module file GEN, and the modules about NAMESPACE over it: the
    first that fails must fail in the theorems BROKEN."""
    target = Path(work) / "mutants" / name
    # Lean resolves a module by the first search-path entry that holds its root directory, so the
    # copy holds the other translations' oleans too.
    for other in GEN:
        shutil.copytree(Path(work) / other, target / other)
    build_gen(name, target, gen, edit(source.read_text(encoding="utf-8"), edits, name), work)
    for module in PROOFS[namespace]:
        output = (target / module).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        rc, out = run_lean(["-R", HERE, "-o", output, HERE / module], target, work)
        if rc != 0:
            break
    reject(name, rc, out, HERE / module, broken)


def run_std(name, work):
    namespace, edits, broken = STD_MUTANTS[name]
    run_proofs(name, work, namespace, GEN[namespace], f"{namespace}/Gen.lean", edits, broken)


def run_shared(name, work):
    edits, broken = SHARED_MUTANTS[name]
    run_proofs(name, work, "EnvStd15", SHARED, SHARED.name, edits, broken)


def run(work):
    for name in CLIENT_MUTANTS:
        run_client(name, work)
    for name in STD_MUTANTS:
        run_std(name, work)
    for name in SHARED_MUTANTS:
        run_shared(name, work)
    log_kill("tests/roadmap/env-boundaries/mutations.py",
             [*CLIENT_MUTANTS, *STD_MUTANTS, *SHARED_MUTANTS], "tests/roadmap/env-boundaries/check.sh")


def main(argv):
    if argv[1:] == ["--self-test"]:
        source = CLIENT.read_text(encoding="utf-8")
        for name, (edits, _) in CLIENT_MUTANTS.items():
            assert edit(source, edits, name) != source, name
        for name, (namespace, edits, _) in STD_MUTANTS.items():
            text = GEN[namespace].read_text(encoding="utf-8")
            assert edit(text, edits, name) != text, name
        shared = SHARED.read_text(encoding="utf-8")
        for name, (edits, _) in SHARED_MUTANTS.items():
            assert edit(shared, edits, name) != shared, name
        total = len(CLIENT_MUTANTS) + len(STD_MUTANTS) + len(SHARED_MUTANTS)
        print(f"env-boundaries mutant self-test: {total}")
    elif len(argv) == 3 and argv[1] == "run":
        run(argv[2])
    else:
        raise SystemExit("usage: mutations.py --self-test | run WORK")


if __name__ == "__main__":
    main(sys.argv)
