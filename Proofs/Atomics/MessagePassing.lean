import Proofs.Atomics.Gen
import Proofs.Atomics.MessagePassingInv

/-!
# `mpRelAcq` over all schedules: message passing

`mpRelAcq` of `examples/atomics` (the public translation) is an instance of message passing's
code (`MPCode`, `Proofs/Atomics/MPCode.lean`) with a release store and an acquire load: `code`
gives the translation's names and its code equations. The results are the generic ones
(`MP.run_spec`, `MP.run_safe`, `Proofs/Atomics/MessagePassingInv.lean`): the result is 0 or 42
under every schedule (`mpRelAcq_spec`), and no schedule gives an error (`mpRelAcq_safe`).
-/

open Zig Zig.Conc Zig.Conc.Proto

namespace Atomics.MP

-- BEGIN case instances
/-- `mpRelAcq`'s generated code is message passing's (`MPCode`). -/
def code : MPCode Tgt .release .acquire where
  sw := .mpWriter
  wOf
    | .mpWriter p => some p
    | _ => none
  σw := mpWriterLocals
  Ew := mpWriterExit
  wret := .ret
  wfin
    | .ret => pure ()
    | _ => throw .panic
  writer := mpWriter
  writer_eq _ := by simp only [mpWriter, MPCode.writerOf, bind_assoc, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; rfl
  AV := atomic_Value_u32
  avInit := atomic_Value_u32_init
  av0 := ⟨0⟩
  avInit_zero := rfl
  av0_bytes := by decide +kernel
  σ := mpRelAcqLocals
  init a b c := { (default : mpRelAcqLocals) with data := a, flag := b, c := c }
  dOf l := l.data
  fOf l := l.flag
  cOf l := l.c
  E := mpRelAcqExit
  ret := .ret
  fin
    | .ret v => pure v
    | _ => throw .panic
  main := mpRelAcq
  main_eq := by
    simp only [mpRelAcq, MPCode.mainOf, bind_assoc, pure_bind, Norm.ite_bind]
    rfl

/-- **`mpRelAcq` gives 0 or 42 under every schedule** (every oracle `o`, every `fuel`): after
the acquire load reads the writer's release store, the read of `data` sees 42. -/
theorem mpRelAcq_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o mpRelAcq (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 0 ∨ v = .ok 42 :=
  MP.run_spec code env henv h

/-- **No run of `mpRelAcq` gives an error**: the read of `data` does not race with the write,
under every schedule. -/
theorem mpRelAcq_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o mpRelAcq (mem0 σ)).run ≠ some (.error e) :=
  MP.run_safe code env henv
-- END case instances

end Atomics.MP
