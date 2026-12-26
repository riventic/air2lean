import ZigLean.Env.Linux
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Inv.Offer
import EnvStdIo
import EnvStdA64v15.Gen

/-!
# E03: what `posix.write` and `posix.read` promise over the ENV-03 primitives

The input of `air2lean-invgen` for the two loops that repeat a system call at `EINTR`
(`EnvStdA64v15/PosixInv.lean`, docs/invariant-synthesis.md, the retry loop): the statement of each function, of
total correctness, and the facts of the translated `posix.errno` as rules that every walk uses. No modelled answer
is `EINTR`, so no iteration repeats; the generator's walk shows it, and the proofs that call the two functions
(`EnvStdA64v15/StdWriteSpec.lean`, `FileClose/EnvStdA64v15.lean`) check it again. The file of the Zig 0.15.2
translation for x86_64-linux is the written one; the other translations of `std_io15.zig` have the same text with
their names (`scripts/fixtures.py instance`, `check.sh`).
-/

namespace EnvStdA64v15.Proofs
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

/-- `errno` of a count, as a step. -/
@[fsym] theorem errno_ok_step {P : FAssn} {n : Nat} (hn : n < 2 ^ 63) :
    FTotalTriple P (StateT.lift (posix_errno__anon_c57b4435c781 (BitVec.ofNat 64 n)))
      (fun x => ⟪x = os_linux_E__enum_1.SUCCESS⟫ ⋆ P) :=
  FTotalTriple.errno_ok_step errno_ok hn

/-- `errno` of a modelled error, as a step. -/
@[fsym] theorem errno_err_step {P : FAssn} (e : IoError) :
    FTotalTriple P (StateT.lift (posix_errno__anon_c57b4435c781 (errReturn e)))
      (fun x => ⟪x = ⟨BitVec.ofNat 16 (errno e)⟩⟫ ⋆ P) :=
  FTotalTriple.errno_err_step errno_err e

/-- **`posix.write`** offered the bytes at `s` on an open handle: the host afterwards, and what the result says of it. -/
def WriteStmt : Prop :=
  ∀ (fd : BitVec 32) (s : Slice) (H : Host) (errs : List IoError) (A S : Nat) (K : BlockKind) (bytes : List UInt8),
    handle? fd = some fd.toNat → s.len.toNat = bytes.length →
    FTotalTriple (⟪Contract H.ops errs ∧ H.ops.isOpen H.env fd.toNat = true⟫ ⋆ hostOwn H ⋆
        up (bytesAt s.ptr A S K (received bytes)) ⋆ plain)
      (posix_write fd s)
      (fun r => FAssn.ex fun H' : Host =>
        ⟪HostWrote errs fd.toNat H H' bytes r ∧ AtMost r bytes.length ∧ SomeOf r bytes.length⟫ ⋆
          hostOwn H' ⋆ up (bytesAt s.ptr A S K (received bytes)) ⋆ plain)

/-- **`posix.read`** into the part `s` of the owned buffer at `q`, on an open handle: one request for at most
`max_count` (`0x7ffff000`) bytes, stored at `s`, and what the result says of its answer. -/
def ReadStmt : Prop :=
  ∀ (fd : BitVec 32) (s : Slice) (H : Host) (errs : List IoError) (q : Ptr) (A S : Nat) (K : BlockKind) (cs : Array Byte),
    handle? fd = some fd.toNat → Contract H.ops errs → H.ops.isOpen H.env fd.toNat = true →
    s.ptr.block = q.block → q.off ≤ s.ptr.off → 0 < s.len.toNat →
    (s.ptr.off - q.off).toNat + min 0x7ffff000 s.len.toNat ≤ cs.size → K ≠ .constGlobal →
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K cs) ⋆ plain)
      (posix_read fd s)
      (fun r => FAssn.ex fun c : Nat =>
        ⟪c = min 0x7ffff000 s.len.toNat ∧ ReadAnswer (H.afterRead fd.toNat c).1 r ∧ AtMost r c⟫ ⋆
          hostOwn (H.afterRead fd.toNat c).2 ⋆ up (bytesAt q A S K
            (writeBytes cs (s.ptr.off - q.off).toNat (received (readGot (H.afterRead fd.toNat c).1)))) ⋆ plain)

end EnvStdA64v15.Proofs
