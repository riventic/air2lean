import Proofs.Atomics.Gen.V0_15_2.H_6c696e7578.Gen
import Proofs.Atomics.RelaxedInv

/-!
# `mpRelaxed` for each golden case with its own translation

The theorem of `Proofs/Atomics/Relaxed.lean`, with the same statement, over the committed module
of each golden case whose translation is not the public one (0.15.2 on Linux, which differs in
`stackPush` only). Each case is an instance of message passing's code with relaxed atomics
(`MPCode`, `Proofs/Atomics/MPCode.lean`) and takes the generic result (`MPR.run_spec`). The block
between the markers is the public module's, derived by `scripts/gen-integrity.py
write-instances`: its names are the case's own, from the translation the case namespace opens.
-/

open Zig Zig.Conc Zig.Conc.Proto

namespace Atomics.CaseContracts.V0_15_2.H_6c696e7578.MPR

open Atomics.Gen.V0_15_2.H_6c696e7578

-- BEGIN case instances
/-- `mpRelaxed`'s generated code is message passing's (`MPCode`) with relaxed atomics. -/
def code : MPCode Tgt .relaxed .relaxed where
  sw := .mpWriterRelaxed
  wOf
    | .mpWriterRelaxed p => some p
    | _ => none
  σw := mpWriterRelaxedLocals
  Ew := mpWriterRelaxedExit
  wret := .ret
  wfin
    | .ret => pure ()
    | _ => throw .panic
  writer := mpWriterRelaxed
  writer_eq _ := by simp only [mpWriterRelaxed, MPCode.writerOf, bind_assoc, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; rfl
  AV := atomic_Value_u32
  avInit := atomic_Value_u32_init
  av0 := ⟨0⟩
  avInit_zero := rfl
  av0_bytes := by decide +kernel
  σ := mpRelaxedLocals
  init a b c := { (default : mpRelaxedLocals) with data := a, flag := b, c := c }
  dOf l := l.data
  fOf l := l.flag
  cOf l := l.c
  E := mpRelaxedExit
  ret := .ret
  fin
    | .ret v => pure v
    | _ => throw .panic
  main := mpRelaxed
  main_eq := by
    simp only [mpRelaxed, MPCode.mainOf, bind_assoc, pure_bind, Norm.ite_bind]
    rfl

/-- **Every result of `mpRelaxed` is 0** (every oracle `o`, every `fuel`): a run where `main`
reads 1 at the relaxed flag races at `data` and gives no result. -/
theorem mpRelaxed_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o mpRelaxed (mem0 σ)).run = some (.ok (v, m))) : v = .ok 0 :=
  MPR.run_spec code env henv h
-- END case instances

end Atomics.CaseContracts.V0_15_2.H_6c696e7578.MPR
