import Proofs.Atomics.Gen.V0_15_2.H_6c696e7578.Gen
import Proofs.Atomics.MessagePassingInv

/-!
# `mpRelAcq` for each golden case with its own translation

The theorems of `Proofs/Atomics/MessagePassing.lean`, with the same statements, over the committed
module of each golden case whose translation is not the public one (0.15.2 on Linux, which differs
in `stackPush` only). Each case is an instance of message passing's code (`MPCode`,
`Proofs/Atomics/MPCode.lean`) and takes the generic results (`MP.run_spec`, `MP.run_safe`). The
block between the markers is the public module's, derived by `scripts/gen-integrity.py
write-instances`: its names are the case's own, from the translation the case namespace opens.
-/

open Zig Zig.Conc Zig.Conc.Proto

namespace Atomics.CaseContracts.V0_15_2.H_6c696e7578.MP

open Atomics.Gen.V0_15_2.H_6c696e7578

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

end Atomics.CaseContracts.V0_15_2.H_6c696e7578.MP
