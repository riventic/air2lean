import EnvStdA64v14.PosixInv

/-!
# E03: the contracts of `fs.File.write`, `fs.File.read` and `fs.File.close` over the ENV-03 primitives

`EnvStdA64v14.Gen` is a translation of `std_io15.zig` (`FileClose/EnvStdA64v14.lean`). Each contract owns the
installed host with the open handle (`openHost`) and says what the call made of it (`HostWrote`
and `HostRead`, `EnvStdIo.lean`). `air2lean-invgen` reads the invariants and the measures of std's `writeAll` and
`readAll` from the contracts of `write` and `read` (`EnvStdA64v14/Inv.lean`, `docs/invariant-synthesis.md`, the offer and
the fill family). The file of the
Zig 0.15.2 translation for x86_64-linux is the written one; the other translations of `std_io15.zig` have
the same text with their names (`scripts/fixtures.py instance`, `check.sh`).

`posix.write` and `posix.read` (`EnvStdA64v14/PosixSpec.lean`) are proved here too: the invariants of their loops are
generated from their statements (`EnvStdA64v14/PosixInv.lean`, the retry loop).
-/

namespace EnvStdA64v14.Proofs
open Zig Zig.Env Zig.Env.Linux Zig.FAssn EnvStdIo

set_option maxHeartbeats 4000000 in
/-- `posix.write`: its loop never repeats, by the generated invariant (`EnvStdA64v14/PosixInv.lean`). -/
theorem posix_write_spec : WriteStmt := by
  intro fd s H errs A S K bytes hfd hs
  fsym [posix_write]

set_option maxHeartbeats 4000000 in
/-- `posix.read`: the same. -/
theorem posix_read_spec : ReadStmt := by
  intro fd s H errs q A S K cs hfd hC ho hb hq h0 hl hK
  fsym [posix_read]

set_option maxHeartbeats 4000000 in
/-- **`fs.File.write`** offered the bytes at `s`: the host afterwards, and what the result says of it. -/
theorem fs_File_write_spec {f : fs_File} {s : Slice} {H : Host} {errs : List IoError} {A S : Nat} {K : BlockKind}
    {bytes : List UInt8} (hfd : handle? f.handle = some f.handle.toNat) (hs : s.len.toNat = bytes.length) :
    FTotalTriple (openHost errs f.handle.toNat H ⋆ up (bytesAt s.ptr A S K (bytes.map wbyte).toArray) ⋆ plain)
      (fs_File_write f s)
      (fun r => up (bytesAt s.ptr A S K (bytes.map wbyte).toArray) ⋆ plain ⋆ FAssn.ex fun H' : Host =>
        ⟪HostWrote errs f.handle.toNat H H' bytes r ∧ AtMost r bytes.length ∧ SomeOf r bytes.length⟫ ⋆
          openHost errs f.handle.toNat H') := by
  have hb : (bytes.map wbyte).toArray = received bytes := (received_eq bytes).symm
  rw [hb]
  unfold openHost
  fsym [fs_File_write, posix_write_spec f.handle]
  all_goals exact HostWrote.isOpen ‹_› ‹_›

/-- `posix.read` into the bytes at `s`, by the relation that composes (`HostRead`). -/
theorem posix_read_host {fd : BitVec 32} {s : Slice} {H : Host} {errs : List IoError} {A S : Nat} {K : BlockKind}
    {xs : List Byte} (hfd : handle? fd = some fd.toNat) (hK : K ≠ .constGlobal) (hs : s.len.toNat = xs.length)
    (h0 : 0 < xs.length) :
    FTotalTriple (openHost errs fd.toNat H ⋆ up (bytesAt s.ptr A S K xs.toArray) ⋆ plain) (posix_read fd s)
      (fun r => FAssn.ex fun H' : Host => FAssn.ex fun ys : List Byte =>
        ⟪HostRead errs fd.toNat H H' xs ys r ∧ MetEnd fd.toNat H H' r ∧ AtMost r xs.length ∧ ys.length = xs.length⟫ ⋆
          openHost errs fd.toNat H' ⋆ up (bytesAt s.ptr A S K ys.toArray) ⋆ plain) := by
  refine (FTotalTriple.lift fun ⟨hC, ho⟩ => ?_).pre fun _ hp => sep_assoc hp
  refine (posix_read_spec fd s H errs s.ptr A S K xs.toArray hfd hC ho rfl (Int.le_refl _) (by omega)
    (by simp; omega) hK).post fun r _ hq => ?_
  obtain ⟨c, hq⟩ := hq
  obtain ⟨⟨hc, ha, hm⟩, hq⟩ := sep_lift.mp hq
  have hr := HostRead.one hC ho ha hm (by omega) h0
  refine ⟨_, _, sep_lift.mpr ⟨⟨hr, .one ha, ?_, hr.length⟩, sep_assoc' (sep_lift.mpr ⟨⟨?_, isOpen_afterRead hC ho⟩, ?_⟩)⟩⟩
  · cases r with
    | error _ => trivial
    | ok n => exact Nat.le_trans hm (by omega)
  · rwa [Host.afterRead_ops]
  · simpa using hq

set_option maxHeartbeats 4000000 in
/-- **`fs.File.read`** into the bytes at `s`: the host and the bytes afterwards, and what the result says of them. -/
theorem fs_File_read_spec {f : fs_File} {s : Slice} {H : Host} {errs : List IoError} {A S : Nat} {K : BlockKind}
    {xs : List Byte} (hfd : handle? f.handle = some f.handle.toNat) (hK : K ≠ .constGlobal)
    (hs : s.len.toNat = xs.length) (h0 : 0 < xs.length) :
    FTotalTriple (openHost errs f.handle.toNat H ⋆ up (bytesAt s.ptr A S K xs.toArray) ⋆ plain)
      (fs_File_read f s)
      (fun r => plain ⋆ FAssn.ex fun H' : Host => FAssn.ex fun ys : List Byte =>
        ⟪HostRead errs f.handle.toNat H H' xs ys r ∧ MetEnd f.handle.toNat H H' r ∧ AtMost r xs.length ∧ ys.length = xs.length⟫ ⋆
          openHost errs f.handle.toNat H' ⋆ up (bytesAt s.ptr A S K ys.toArray)) := by
  fsym [fs_File_read, posix_read_host (hfd := hfd) (hK := hK)]

/-- **`fs.File.close`** of the open handle. -/
theorem fs_File_close_spec {f : fs_File} {H : Host} {errs : List IoError} (hfd : handle? f.handle = some f.handle.toNat) :
    FTotalTriple (openHost errs f.handle.toNat H) (fs_File_close f)
      (fun _ => ⟪H.ops.isOpen H.env f.handle.toNat = true⟫ ⋆ hostOwn (H.afterClose f.handle.toNat)) := by
  unfold openHost
  fsym [fs_File_close]

end EnvStdA64v14.Proofs
