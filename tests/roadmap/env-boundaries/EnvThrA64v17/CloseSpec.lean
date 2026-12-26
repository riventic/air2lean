import ZigLean.Sep.Fsym.AutoAll
import EnvThrA64v17.Gen

/-!
# E03: what `closeFd` of std's `Io.Threaded` promises (one thread)

The contract of the call that the slot `fileClose` makes for each file. In a program
with one thread it returns. The invariant and the measure of the slot's loop are generated from it (`air2lean-invgen --contract`, `EnvThrA64v17/Inv.lean`), and
`ThrFile/EnvThrA64v17.lean` has the slot's proof.
-/

namespace EnvThrA64v17.Proofs
open Zig Zig.Env Zig.Env.Linux Zig.FAssn

/-- `errno` of a result that is no error code. -/
theorem errno_ok (n : Nat) (h1 : n < 2 ^ 63) :
    os_linux_errno__anon_e364564323c2 (BitVec.ofNat 64 n) = pure os_linux_E__enum_1.SUCCESS := by
  have hti : (BitVec.ofNat 64 n).toInt = n := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> simp <;> omega
  have hgt : Zig.gt true (BitVec.ofNat 64 n) 18446744073709547520#64 = true := by
    have hm : (18446744073709547520#64).toInt = -4096 := by decide
    simp only [Zig.gt, Zig.lt, ite_true, BitVec.slt, hm, hti, decide_eq_true_eq]
    omega
  have hlt : Zig.lt true (BitVec.ofNat 64 n) 0#64 = false := by
    simp [Zig.lt, BitVec.slt, hti]
  simp [os_linux_errno__anon_e364564323c2, zig_unfold, hgt, hlt, Zig.enumOf, os_linux_E__enum_1.ofInt?,
    Zig.val]
  rfl

/-- `closeFd` closes the open file `fd`. -/
theorem closeFd_thread {errs : List IoError} {γ : Nat} {fd : BitVec 32} {l : FileLog} :
    FTTotalTriple (hostFiles errs γ ⋆ openFile γ fd l ⋆ plain) (Io_Threaded_closeFd fd)
      (fun _ => hostFiles errs γ ⋆ closedFile γ fd l ⋆ plain) := by
  fsym [FTotalTriple.errno_ok_step errno_ok]

end EnvThrA64v17.Proofs
