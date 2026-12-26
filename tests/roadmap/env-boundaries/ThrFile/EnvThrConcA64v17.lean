import ZigLean.Sep.Core.Retarget
import ZigLean.Sep.Fsym.AutoAll
import EnvThrConcA64v17.Inv

/-!
# E03: the slot `fileClose` of std's `Io.Threaded` on Linux, translated from AIR

`std_thrfile.zig` takes std's `Io.Threaded.fileClose` from the vtable that `Io.Threaded.io` builds
and calls it through std's `File.close`. This file proves the code generated for a concurrent
program (`closeCounted`, whose threads close files and count them), for every host that meets ENV-01's
contract and from the ENV-03 model of `os.linux.close` only. A thread stops before each
`os.linux.close`, because the host is shared (EXT-04), so the functions are `Zig.ConcM` and their
triples `CTriple`s: these are partial, and `ThrFile/EnvThr17.lean` has the total ones for a program
with one thread.

* `fileClose_slot`: the slot meets the contract that a client of any `Io` relies on
  (`fileClosePre`, `fileClosePost`, `ZigLean/Sep/Iface/FileIface.lean`), in every thread and for any
  number of files. Every file is closed: the host's log has its close, and up to there the log the
  file had (`ClosedWith`); a repeated close would be `.illegal`. The slice is unchanged. The files are
  tokens over the host (`ZigLean/Sep/Os/EnvFiles.lean`), and `Shared` is what the calls
  share.
* `closeFile_spec`: `File.close` over an `Io` whose vtable holds the slot. This triple is partial: the
  generated code pushes a stack block, which can exhaust the address space (STK-01).

std's function has no cancelation point, so nothing here is about `Syscall.start`. It ignores what
`close` returns (`closeFd`: `EBADF` and unknown codes reach `recoverableOsBugDetected`, which does
nothing in this build); the model answers 0 for an open file.

The file is about Zig 0.17.1 on x86_64-linux. `check.sh` compares the ones for 0.16.0 and for
aarch64-linux with it (`scripts/fixtures.py instance`). No invariant is
written here: `EnvThrConcA64v17/CloseSpec.lean` states what `closeFd` promises, and `air2lean-invgen` generates the
loop's invariant and exit post from it (`EnvThrConcA64v17/Inv.lean`, P09).
-/

namespace EnvThrConcA64v17.Proofs
open Zig Zig.Env Zig.Env.Linux Zig.FAssn

/-- What the slot reads of its `userdata`: the address of the `Io.Threaded`, 8-aligned. -/
def threadedAt (t : Ptr) : FAssn := FAssn.ex fun b : BlockId => FAssn.ex fun A : Nat =>
  ⟪t.block = some b ∧ 0 ≤ t.off ∧ 0 < A + t.off.toNat ∧ A + t.off.toNat < 2 ^ 64 ∧
    (A + t.off.toNat) % 8 = 0⟫ ⋆ known b A

/-- An open file of `Io.Threaded`: its handle is an open descriptor of the host. -/
abbrev Open (γ : Nat) (f : Io_File) (l : FileLog) : FAssn := openFile γ f.handle l
/-- A closed file. -/
abbrev Closed (γ : Nat) (f : Io_File) (l : FileLog) : FAssn := closedFile γ f.handle l

/-- The slot closes every file of the slice. -/
theorem fileClose_spec {errs : List IoError} {γ : Nat} {t : Ptr} {s : Slice}
    {fs : List (Io_File × FileLog)} (hn : s.len.toNat = fs.length) :
    CTriple (threadedAt t ⋆ hostFiles errs γ ⋆ filesAt s.ptr 4 (fs.map (·.1)) ⋆
        eachFile (Open γ) fs ⋆ plain)
      (Io_Threaded_fileClose (some t) s)
      (fun _ => threadedAt t ⋆ hostFiles errs γ ⋆ filesAt s.ptr 4 (fs.map (·.1)) ⋆
        eachFile (Closed γ) fs ⋆ plain) := by
  unfold threadedAt
  fsym [closeFd_spec]

/-- What `fileClose` shares between its calls (the contract's `R`). -/
abbrev Shared (errs : List IoError) (γ : Nat) (t : Ptr) : FAssn := threadedAt t ⋆ hostFiles errs γ ⋆ plain

/-- **The translated slot `fileClose` of `Io.Threaded` meets the contract of the slot**
(`fileClosePre`, `fileClosePost`), for every host with ENV-01's contract. The client's program can have
any spawn targets `T` (`ConcM.retarget`). -/
theorem fileClose_slot {T : Type} {errs : List IoError} {γ : Nat} {t : Ptr}
    (fs : List (Io_File × FileLog)) :
    FnSpec (Tgt := T) (fileClosePre (some t) 4 (Shared errs γ t) (Open γ) fs)
      (fileClosePost 4 (Shared errs γ t) (Closed γ) fs)
      (fun a => (Io_Threaded_fileClose a.1 a.2).retarget fun t : Tgt => nomatch t) := by
  rintro ⟨c, s⟩
  refine CTriple.lift fun ⟨hc, hn⟩ => CTriple.retarget _ ?_
  cases hc
  fsym [fileClose_spec]

/-- The slot at one file, as `File.close` calls it. -/
theorem fileClose_one {errs : List IoError} {γ : Nat} {t p : Ptr} {f : Io_File} {l : FileLog} :
    CTriple (threadedAt t ⋆ hostFiles errs γ ⋆ up (pts p 4 f) ⋆ openFile γ f.handle l ⋆ plain)
      (Io_Threaded_fileClose (some t) ⟨p, 1⟩)
      (fun _ => threadedAt t ⋆ hostFiles errs γ ⋆ up (pts p 4 f) ⋆ closedFile γ f.handle l ⋆ plain) := by
  have h := fileClose_spec (errs := errs) (γ := γ) (t := t) (s := ⟨p, 1⟩) (fs := [(f, l)]) rfl
  simpa only [List.map_cons, List.map_nil, filesAt, eachFile, itemCells, eachItem, Zig.sep_emp_eq] using h

attribute [fsym_atom] threadedAt

/-- **std's `File.close` over an `Io` whose `fileClose` is the threaded one** closes the file. -/
theorem closeFile_spec {errs : List IoError} {γ : Nat} {t : Ptr} {f : Io_File} {l : FileLog} :
    CTriple (threadedAt t ⋆ hostFiles errs γ ⋆ vtR ((⟨some 0, 0⟩ : Ptr).add 376) [⟨some 48, 0⟩] ⋆
        openFile γ f.handle l ⋆ plain) (closeFile t f)
      (fun _ => threadedAt t ⋆ hostFiles errs γ ⋆ vtR ((⟨some 0, 0⟩ : Ptr).add 376) [⟨some 48, 0⟩] ⋆
        closedFile γ f.handle l ⋆ plain) := by
  fsym [fileClose_one]

end EnvThrConcA64v17.Proofs
