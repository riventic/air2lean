import ZigLean.Env.Linux
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Inv.Offer
import EnvStdIo
import EnvStdA64v14.Gen

/-!
# E03: the contracts of `fs.File.write` and `fs.File.close` over the ENV-03 primitives

`EnvStdA64v14.Gen` is a translation of `std_io15.zig` (`FileClose/EnvStdA64v14.lean`). Each contract owns the
installed host with the open handle (`openHost`) and says what the call made of it (`HostWrote`,
`EnvStdIo.lean`). `air2lean-invgen` reads the invariant and the measure of std's `writeAll` from the
contract of `write` (`EnvStdA64v14/Inv.lean`, `docs/invariant-synthesis.md`, the offer family). The file of the
Zig 0.15.2 translation for x86_64-linux is the written one; the other translations of `std_io15.zig` have
the same text with their names (`scripts/fixtures.py instance`, `check.sh`).

P09 debt: `posix.write`'s retry loop has a hand-written invariant. No family covers it: it repeats only
`EINTR`, which no modelled answer is (engine-ledger row `p09-host-call-loops`).
-/

namespace EnvStdA64v14.Proofs
open Zig Zig.Env Zig.Env.Linux Zig.FAssn EnvStdIo

theorem errno_err (e : IoError) :
    posix_errno__anon_c57b4435c781 (errReturn e) = pure ⟨BitVec.ofNat 16 (errno e)⟩ := by
  cases e <;> rfl

theorem errno_ok (n : Nat) (h1 : n < 2 ^ 63) :
    posix_errno__anon_c57b4435c781 (BitVec.ofNat 64 n) = pure os_linux_E__enum_1.SUCCESS := by
  have hti : (BitVec.ofNat 64 n).toInt = n := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> simp <;> omega
  have hgt : Zig.gt true (BitVec.ofNat 64 n) 18446744073709547520#64 = true := by
    have hm : (18446744073709547520#64).toInt = -4096 := by decide
    simp only [Zig.gt, Zig.lt, ite_true, BitVec.slt, hm, hti, decide_eq_true_eq]
    omega
  have hlt : Zig.lt true (BitVec.ofNat 64 n) 0#64 = false := by
    simp [Zig.lt, BitVec.slt, hti]
  simp [posix_errno__anon_c57b4435c781, zig_unfold, hgt, hlt, Zig.enumOf, os_linux_E__enum_1.ofInt?,
    Zig.val]
  rfl

set_option linter.unusedVariables false in
/-- The loop repeats only `EINTR`, which no modelled answer is: one iteration. -/
@[fsym_inv] def _root_.EnvStdA64v14.posix_write.loop9.inv (p0 : BitVec 32) (p1 : Slice) (errs : List IoError) (H : Host)
    (A S : Nat) (K : BlockKind) (bytes : List UInt8) (s : posix_writeLocals) : FAssn :=
  ⟪Contract H.ops errs ∧ H.ops.isOpen H.env p0.toNat = true⟫ ⋆ hostOwn H ⋆
    up (bytesAt p1.ptr A S K (received bytes)) ⋆ plain

set_option linter.unusedVariables false in
@[fsym_inv] def _root_.EnvStdA64v14.posix_write.loop9.meas (s : posix_writeLocals) : Nat := 0

/-- What the write returns, and the host after it. -/
@[fsym_inv] def _root_.EnvStdA64v14.posix_write.loop9.post (p0 : BitVec 32) (p1 : Slice) (errs : List IoError) (H : Host)
    (A S : Nat) (K : BlockKind) (bytes : List UInt8) (r : posix_writeExit × posix_writeLocals) : FAssn :=
  FAssn.ex fun v : Except ErrName (BitVec 64) => FAssn.ex fun H' : Host =>
    ⟪r.1 = .ret v ∧ HostWrote errs p0.toNat H H' bytes v ∧ AtMost v bytes.length ∧ SomeOf v bytes.length ∧
        Contract H'.ops errs ∧ H'.ops.isOpen H'.env p0.toNat = true⟫ ⋆
      hostOwn H' ⋆ up (bytesAt p1.ptr A S K (received bytes)) ⋆ plain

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
  fsym [fs_File_write, FTotalTriple.errno_ok_step errno_ok, FTotalTriple.errno_err_step errno_err]
  all_goals exact isOpen_afterWrite ‹_› ‹_›

/-- **`fs.File.close`** of the open handle. -/
theorem fs_File_close_spec {f : fs_File} {H : Host} {errs : List IoError} (hfd : handle? f.handle = some f.handle.toNat) :
    FTotalTriple (openHost errs f.handle.toNat H) (fs_File_close f)
      (fun _ => ⟪H.ops.isOpen H.env f.handle.toNat = true⟫ ⋆ hostOwn (H.afterClose f.handle.toNat)) := by
  unfold openHost
  fsym [fs_File_close, FTotalTriple.errno_ok_step errno_ok, FTotalTriple.errno_err_step errno_err]

end EnvStdA64v14.Proofs
