import Proofs.Atomics.Gen
import Proofs.Atomics.RelaxedInv

/-!
# `mpRelaxed` over all schedules: a relaxed flag passes no message

`mpRelaxed` of `examples/atomics` (the public translation) is an instance of message passing's
code (`MPCode`, `Proofs/Atomics/MPCode.lean`) with a relaxed store and a relaxed load: `code`
gives the translation's names and its code equations. The result is the generic one
(`MPR.run_spec`, `Proofs/Atomics/RelaxedInv.lean`): every run that gives a result gives 0
(`mpRelaxed_spec`).
-/

open Zig Zig.Conc Zig.Conc.Proto

namespace Atomics.MPR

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

end Atomics.MPR
