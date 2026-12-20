import ZigLean.Conc.Lemmas
import ZigLean.Sep.AllocSpec.Norm

/-!
# Message passing of `examples/atomics`, once for every translation

`mpRelAcq` and `mpRelaxed` as one code structure (`MPCode Tgt so lo`): the program's generated
functions with their unfolding equations over a normal form (`writerOf`, `mainOf`), for the
order `so` of the writer's store of the flag and the order `lo` of `main`'s load of it. The
proofs are stated once, for every instance: `Proofs/Atomics/MessagePassingInv.lean` for
`.release`/`.acquire` (`MP.run_spec`, `MP.run_safe`) and `Proofs/Atomics/RelaxedInv.lean` for
`.relaxed`/`.relaxed` (`MPR.run_spec`). An instance supplies a translation's names (the writer's
spawn target, the locals and exits, the flag's start value with its bytes) and the code
equations; it proves nothing about the protocol.
-/

namespace Atomics

open Zig Zig.Conc

namespace MPCode

variable {Tgt σ E AV : Type}

/-- The writer in normal form: the read of `data`'s pointer from its `MpCtx`, the plain write of
42, the field pointer `&ctx.flag`, the read of `flag`'s pointer, the store of 1 with order `so`;
`fin` is the generated match on the function's exit. -/
def writerOf [Inhabited σ] (so : AtomicOrder) (ret : E) (fin : E → ConcM Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let q ← Zig.load Ptr 8 p
      Zig.store (α := BitVec 32) 4 q (42 : BitVec 32)
      let pf ← callMC (ptrProject p (·.add 8))
      let f ← Zig.load Ptr 8 pf
      Zig.atomicStoreC so 4 f (1 : BitVec 32)
      pure ret) : CM Tgt σ E) default
  fin e

/-- `main` in normal form: the three blocks (`data`, `flag`, the `MpCtx`; the locals `init` hold
their pointers, `dOf`, `fOf`, `cOf`), the stores of `data = 0`, `flag = avInit 0` and the two
fields of the `MpCtx`, the spawn of the writer (`sw`; a failure is the result), the load of the
flag with order `lo`, the read of `data` if the flag is 1, the join, the frees, and `fin`, the
match on the function's exit. -/
def mainOf [Enc AV] (lo : AtomicOrder) (sw : Ptr → Tgt) (avInit : BitVec 32 → Result AV)
    (ret : Except ErrName (BitVec 32) → E) (fin : E → ConcM Tgt (Except ErrName (BitVec 32)))
    (init : Ptr → Ptr → Ptr → σ) (dOf fOf cOf : σ → Ptr) :
    ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s0 ← Zig.allocStack 4 4
  let s2 ← Zig.allocStack 4 4
  let s5 ← Zig.allocStack 16 8
  let e ← StateT.run' ((do
      let l ← get
      Zig.store (α := BitVec 32) 4 (dOf l) (0 : BitVec 32)
      let l1 ← get
      let a ← callRC (avInit (0 : BitVec 32))
      Zig.store (α := AV) 4 (fOf l1) a
      let l2 ← get
      Zig.store (α := Ptr) 8 (cOf l2) (dOf l)
      let q ← callMC (ptrProject (cOf l2) (·.add 8))
      Zig.store (α := Ptr) 8 q (fOf l1)
      let t ← spawnC (sw (cOf l2))
      match t with
      | .error _ => do
        let n ← callRC (unwrapErr t)
        pure (ret (.error n))
      | .ok tid => do
        let v ← Zig.atomicLoadC (n := 32) lo 4 (fOf l1)
        let r ← (if v == (1 : BitVec 32) then Zig.load (BitVec 32) 4 (dOf l) else pure 0 :
          CM Tgt σ (BitVec 32))
        let _ ← joinC tid
        pure (ret (.ok r))) : CM Tgt σ E) (init s0 s2 s5)
  Zig.free s5
  Zig.free s2
  Zig.free s0
  fin e

end MPCode

/-- Message passing's code in a program's generated code (module doc), with the writer's store
order `so` and `main`'s load order `lo`. -/
structure MPCode (Tgt : Type) (so lo : AtomicOrder) where
  /-- The writer's spawn target and its reader. -/
  sw : Ptr → Tgt
  wOf : Tgt → Option Ptr
  hsw : ∀ p, wOf (sw p) = some p := by intros; rfl
  /-- The writer: its locals and exits, and the generated match on its exit. -/
  σw : Type
  [inhw : Inhabited σw]
  Ew : Type
  wret : Ew
  wfin : Ew → ConcM Tgt Unit
  wfin_ret : wfin wret = pure () := by rfl
  writer : Ptr → ConcM Tgt Unit
  writer_eq : ∀ p, writer p = MPCode.writerOf (σ := σw) so wret wfin p
  /-- The spawn targets: the writer's target runs the writer. -/
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, wOf tgt = some p → dispatch tgt = (fun _ => ()) <$> writer p
  /-- The flag's type (`atomic.Value(u32)`) and its start value, whose bytes are those of 0. -/
  AV : Type
  [encAV : Enc AV]
  avInit : BitVec 32 → Result AV
  av0 : AV
  avInit_zero : avInit (0 : BitVec 32) = pure av0
  av0_bytes : Enc.encode av0 = Enc.encode (0 : BitVec 32)
  /-- `main`: its locals (with the three blocks' pointers) and its return. -/
  σ : Type
  init : Ptr → Ptr → Ptr → σ
  dOf : σ → Ptr
  fOf : σ → Ptr
  cOf : σ → Ptr
  d_init : ∀ a b c, dOf (init a b c) = a := by intros; rfl
  f_init : ∀ a b c, fOf (init a b c) = b := by intros; rfl
  c_init : ∀ a b c, cOf (init a b c) = c := by intros; rfl
  E : Type
  ret : Except ErrName (BitVec 32) → E
  /-- The generated match on `main`'s exit. -/
  fin : E → ConcM Tgt (Except ErrName (BitVec 32))
  fin_ret : ∀ v, fin (ret v) = pure v := by intros; rfl
  main : ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : main = MPCode.mainOf lo sw avInit ret fin init dOf fOf cOf

namespace MPCode

attribute [instance] MPCode.inhw MPCode.encAV

variable {Tgt : Type} {so lo : AtomicOrder} (K : MPCode Tgt so lo)

/-- The start value of the flag has the 4 bytes of a `u32`. -/
theorem av0_size : (Enc.encode K.av0).size = 4 := by
  rw [K.av0_bytes]; exact size_encode_u32 0

end MPCode

end Atomics
