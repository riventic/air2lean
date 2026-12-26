import Air2Lean.SemTree
import ZigLean.Sep.Fsym.AutoConc

/-!
# Certificates of concurrent AIR functions

The normal form of both sides of a concurrent function's certificate, and the transfer of a loop's
results to the generated loop. The program semantics (`Sem.runConc`) and the laws of the trees are
in `Air2Lean/SemTree.lean`, which the translator links; this file needs `fsym`'s lemmas.
-/

namespace Air2Lean.Sem

open Zig (ConcM MemM Result)
open Lean.Order

variable {Tgt : Type}

/-- The two halves of `Io.Group.async` (`callValue`) are the operation of the generated code, with the
task that the caller runs as its fallback. -/
theorem groupAsyncStep_eq {σ : Type} (g : Zig.Ptr) (io : Zig.Io) (t : Tgt) (eager : ConcM Tgt Unit)
    (policy : Zig.SpawnPolicy) :
    (groupAsyncStep g io t >>= fun left => if left.isSome then Zig.callC eager else pure () :
      Zig.CM Tgt σ Unit) = Zig.groupAsyncWithPolicyC policy g io t eager := by
  unfold groupAsyncStep Zig.groupAsyncWithPolicyC
  rw [bind_assoc]
  refine bind_congr fun choice => ?_
  by_cases h0 : choice = 0
  · simp only [h0, Zig.groupAsyncOutcomeC, Zig.groupAsyncC, ite_true, bind_assoc]
    refine bind_congr fun r => ?_
    cases r with
    | ok tid => simp only [bind_assoc, pure_bind, Option.isSome_none, Bool.false_eq_true, ite_false,
        bind_pure_unit]
    | error e => simp only [pure_bind, Option.isSome_some, ite_true]
  by_cases h1 : choice = 1
  · simp only [h1, Zig.groupAsyncOutcomeC, Nat.one_ne_zero, ite_true, ite_false, pure_bind,
      Option.isSome_some]
  · simp only [h0, h1, Zig.groupAsyncOutcomeC, ite_false, bind_assoc, pure_bind, Option.isSome_none,
      Bool.false_eq_true, bind_pure_unit]

/-- After a loop, two continuations need to agree only on the results that the loop has. -/
theorem bind_congr_returns [SpawnTargets Tgt] {α β : Type} {x : ConcM Tgt α} {Q : α → Prop} (hx : Returns Q x)
    {k₁ k₂ : α → ConcM Tgt β} (h : ∀ a, Q a → k₁ a = k₂ a) : x >>= k₁ = x >>= k₂ :=
  LoopMonad.returns_congr hx h

/-- What every result of a loop of the semantics satisfies, the generated loop it commutes with
satisfies for its encoded results. -/
theorem returns_transfer [SpawnTargets Tgt] {σ₁ σ₂ ε₁ ε₂ : Type} {P : ε₁ → Prop} {x₁ : Zig.CM Tgt σ₁ ε₁}
    {x₂ : Zig.CM Tgt σ₂ ε₂} {enc : ε₂ → ε₁} {F : σ₂ → σ₁} {s : σ₂}
    (heq : x₁.run (F s) = mapRes enc F <$> x₂.run s) (hok : Ok P x₁) :
    Returns (fun r => P (enc r.1)) (x₂.run s) := by
  have h : Returns (fun r => P r.1) (mapRes enc F <$> x₂.run s) := heq ▸ hok (F s)
  intro n m
  have := h n m
  revert this
  show AllLeaves _ (Zig.CoN.bind _ _) → _
  generalize x₂.run s n m = y
  intro hy
  induction y with
  | leaf r => rcases r with _ | _ | a <;> exact hy
  | sync op m₀ k ih => exact fun r m => ih r m (hy r m)

/-! ## Normal form

A certificate brings both trees to one form: `sync` and `ConcM.liftMem` of single memory steps,
their binds associated to the right (`fsym_norm`'s lemmas, as `fsym` walks a concurrent body), with
the interpreter's values as encodings of the generated ones. -/

namespace Cert

variable {α β σ : Type}

theorem liftMem_map (f : α → β) (x : MemM α) :
    (ConcM.liftMem (f <$> x) : ConcM Tgt β) = f <$> ConcM.liftMem x := by
  rw [map_eq_pure_bind, map_eq_pure_bind, Zig.Auto.liftMem_bind]; rfl

/-- A pure call's encoded result, in a concurrent body. -/
theorem liftMem_lift_map (f : α → β) (x : Result α) :
    (ConcM.liftMem (StateT.lift (f <$> x)) : ConcM Tgt β) = f <$> ConcM.liftMem (StateT.lift x) := by
  rw [← liftMem_map]
  congr 1
  apply StateT.ext; intro m
  simp only [map_eq_pure_bind, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]

theorem liftMem_lift_bind (x : Result α) (f : α → Result β) :
    (ConcM.liftMem (StateT.lift (x >>= f)) : ConcM Tgt β) =
      ConcM.liftMem (StateT.lift x) >>= fun a => ConcM.liftMem (StateT.lift (f a)) := by
  rw [← Zig.Auto.liftMem_bind]
  congr 1
  apply StateT.ext; intro m
  simp only [StateT.run_lift, StateT.run_bind, bind_assoc, pure_bind]

theorem liftMem_lift_ite {c : Prop} [Decidable c] (x y : Result α) :
    (ConcM.liftMem (StateT.lift (if c then x else y)) : ConcM Tgt α) =
      if c then ConcM.liftMem (StateT.lift x) else ConcM.liftMem (StateT.lift y) := by
  split <;> rfl

/-- The frees of a frame's blocks, as `free_nil` and `free_cons`. -/
theorem freeC_nil (f : Zig.Ptr → ConcM Tgt PUnit) : List.forM [] f = pure () := rfl

theorem freeC_cons (f : Zig.Ptr → ConcM Tgt PUnit) (p : Zig.Ptr) (ps : List Zig.Ptr) :
    List.forM (p :: ps) f = f p >>= fun _ => List.forM ps f := rfl

private theorem map_callMC (f : α → β) (x : MemM α) :
    (f <$> Zig.callMC x : Zig.CM Tgt σ β) = Zig.callMC (f <$> x) := by
  apply StateT.ext; intro st
  rw [StateT.run_map, Zig.CNorm.run_callMC, Zig.CNorm.run_callMC, liftMem_map]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]

private theorem map_callRC (f : α → β) (x : Result α) :
    (f <$> Zig.callRC x : Zig.CM Tgt σ β) = Zig.callRC (f <$> x) := by
  apply StateT.ext; intro st
  rw [StateT.run_map, Zig.CNorm.run_callRC, Zig.CNorm.run_callRC, liftMem_lift_map]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]

/-- The exchange on a dictionary's bits with one step after the op, not one in each branch. -/
theorem cmpxchgAsCOf_eq {n : Nat} [Zig.Packed α n] (o : Zig.ByteOrder) (s l : Zig.AtomicOrder) (a : Nat)
    (p : Zig.Ptr) (x y : α) : (Zig.cmpxchgAsCOf o s l a p x y : Zig.CM Tgt σ (Option α)) =
      Zig.cmpxchgCOf o s l a p (Zig.Packed.toBits x) (Zig.Packed.toBits y) >>= fun r =>
        Zig.callRC (r.elim (pure none) fun b => some <$> Zig.Packed.ofBits? b) := by
  unfold Zig.cmpxchgAsCOf
  exact bind_congr fun
    | none => rfl
    | some _ => map_callRC ..

theorem cmpxchgWeakAsCOf_eq {n : Nat} [Zig.Packed α n] (o : Zig.ByteOrder) (s l : Zig.AtomicOrder) (a : Nat)
    (p : Zig.Ptr) (x y : α) : (Zig.cmpxchgWeakAsCOf o s l a p x y : Zig.CM Tgt σ (Option α)) =
      Zig.cmpxchgWeakCOf o s l a p (Zig.Packed.toBits x) (Zig.Packed.toBits y) >>= fun r =>
        Zig.callRC (r.elim (pure none) fun b => some <$> Zig.Packed.ofBits? b) := by
  unfold Zig.cmpxchgWeakAsCOf
  exact bind_congr fun
    | none => rfl
    | some _ => map_callRC ..

/-- A spawned thread drops its function's result, so the encoding of the result too. -/
theorem discard_map (f : α → β) (x : ConcM Tgt α) : (discard (f <$> x) : ConcM Tgt Unit) = discard x := by
  simp only [discard, Functor.discard, LawfulFunctor.map_const, Function.comp_apply, Functor.map_map,
    Function.const_apply, Function.const]

/-- A spawn's stop, with the result type written out: `simp` does not unfold `SyncOp.Resp`. -/
def spawnStop (t : Tgt) : ConcM Tgt (Except Zig.ErrName Zig.ThreadId) := ConcM.sync (.spawn t)

/-- `Zig.spawnWithPolicyC` without the locals, which it does not read. -/
def spawnTree (policy : Zig.SpawnPolicy) (t : Tgt) : ConcM Tgt (Except Zig.ErrName Zig.ThreadId) :=
  match policy with
  | .available => spawnStop t
  | .fallible => do
    let c : Nat ← ConcM.sync (.pick (Zig.assignmentCount (Zig.spawnErrors.size + 1)))
    let admits ← ConcM.liftMem (do pure (← get).spawnAdmits)
    let choice := Zig.assignmentOutcome admits c
    if choice = 0 then spawnStop t else pure (.error (Zig.spawnErrorAt (choice - 1)))

theorem spawnWithPolicyC_lift (policy : Zig.SpawnPolicy) (t : Tgt) :
    (Zig.spawnWithPolicyC policy t : Zig.CM Tgt σ _) = StateT.lift (spawnTree policy t) := by
  cases policy with
  | available => rfl
  | fallible =>
    have lift_bind {α β : Type} (x : ConcM Tgt α) (f : α → ConcM Tgt β) :
        (StateT.lift (x >>= f) : Zig.CM Tgt σ β) = StateT.lift x >>= fun a => StateT.lift (f a) := by
      apply StateT.ext; intro s
      simp only [StateT.run_lift, StateT.run_bind, bind_assoc, pure_bind]
    unfold Zig.spawnWithPolicyC Zig.assignmentChoiceC Zig.spawnOutcomeC spawnTree
    simp only [bind_assoc, pure_bind]
    refine .trans ?_ (lift_bind _ _).symm
    refine bind_congr fun c => ?_
    refine .trans ?_ (lift_bind _ _).symm
    refine bind_congr fun a => ?_
    by_cases h : Zig.assignmentOutcome a c = 0
    · simp only [h, ite_true]; rfl
    · simp only [h, ite_false]; rfl

theorem spawnC_lift (t : Tgt) : (Zig.spawnC t : Zig.CM Tgt σ _) = StateT.lift (spawnTree .available t) := rfl

/-! ### Atomic ops on a `bool`

The interpreter's op on the `Value`s of the dictionary `boolPacked` is the generated one on `Bool`. -/

section BoolAtomic
variable (o : Zig.ByteOrder) (r s l : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) (x y : Bool)

theorem boolPacked_ok : boolPacked.ok (.bool x) = true := rfl

/-- The two dictionaries read the same bits to the same value, after any op on the bits. -/
private theorem callMC_bool (m : MemM (BitVec 1)) :
    (Zig.callMC (m >>= fun b => StateT.lift (@Zig.Packed.ofBits? Value 1 boolPacked.inst b)) : Zig.CM Tgt σ Value) =
      Value.bool <$> Zig.callMC (m >>= fun b => StateT.lift (Zig.Packed.ofBits? b)) := by
  rw [map_callMC, map_bind]; rfl

/-- As `callMC_bool`, for the ops at a big-endian target. -/
private theorem callRC_bool (m : Zig.CM Tgt σ (BitVec 1)) :
    (m >>= fun b => Zig.callRC (@Zig.Packed.ofBits? Value 1 boolPacked.inst b)) =
      Value.bool <$> (m >>= fun b => Zig.callRC (Zig.Packed.ofBits? b)) := by
  rw [map_bind]; rfl

theorem atomicLoadBits_bool : (atomicLoadBits o (some r) a p boolPacked : Zig.CM Tgt Frame Value) =
    Value.bool <$> (match o with
      | .little => Zig.atomicLoadAsC Bool r a p
      | .big => Zig.atomicLoadAsCOf .big Bool r a p) := by
  cases o
  · exact (bind_congr fun _ => callMC_bool _).trans (map_bind ..).symm
  · exact callRC_bool _

theorem atomicLoadBits_bool_unordered : (atomicLoadBits o none a p boolPacked : Zig.CM Tgt Frame Value) =
    Value.bool <$> (match o with
      | .little => Zig.atomicLoadUnorderedAsC Bool a p
      | .big => Zig.atomicLoadUnorderedAsCOf .big Bool a p) := by
  cases o
  · exact (bind_congr fun _ => callMC_bool _).trans (map_bind ..).symm
  · exact callRC_bool _

theorem atomicStoreBits_bool :
    (atomicStoreBits o (some r) a p boolPacked (.bool x) : Zig.CM Tgt Frame Unit) = match o with
      | .little => Zig.atomicStoreAsC r a p x
      | .big => Zig.atomicStoreAsCOf .big r a p x := by
  cases o <;> rfl

theorem atomicStoreBits_bool_unordered :
    (atomicStoreBits o none a p boolPacked (.bool x) : Zig.CM Tgt Frame Unit) = match o with
      | .little => Zig.atomicStoreUnorderedAsC a p x
      | .big => Zig.atomicStoreUnorderedAsCOf .big a p x := by
  cases o <;> rfl

theorem atomicRmwBits_bool (op : RmwOp) :
    (atomicRmwBits o op r a p boolPacked (.bool x) : Zig.CM Tgt Frame Value) =
      Value.bool <$> (match o with
        | .little => Zig.atomicRmwAsC (rmwOf op) r a p x
        | .big => Zig.atomicRmwAsCOf .big (rmwOf op) r a p x) := by
  cases o
  · exact (bind_congr fun _ => callMC_bool _).trans (map_bind ..).symm
  · exact callRC_bool _

/-- Two encodings of a step's result agree if they agree after every message. -/
private theorem callMC_map_congr {β γ δ ε : Type} {φ : γ → ε} {ψ : δ → ε} {f : β → MemM γ} {g : β → MemM δ}
    (m : MemM β) (h : ∀ b, φ <$> f b = ψ <$> g b) :
    (φ <$> Zig.callMC (m >>= f) : Zig.CM Tgt σ ε) = ψ <$> Zig.callMC (m >>= g) := by
  rw [map_callMC, map_callMC, map_bind, map_bind]
  exact congrArg _ (bind_congr h)

theorem cmpxchgBits_bool (weak : Bool) :
    (cmpxchgBits o weak s l a p boolPacked (.bool x) (.bool y) : Zig.CM Tgt Frame Value) =
      Value.ofOpt Value.bool <$> (match o, weak with
        | .little, true => Zig.cmpxchgWeakAsC s l a p x y
        | .little, false => Zig.cmpxchgAsC s l a p x y
        | .big, true => Zig.cmpxchgWeakAsCOf .big s l a p x y
        | .big, false => Zig.cmpxchgAsCOf .big s l a p x y) := by
  cases o <;> cases weak <;> simp only [cmpxchgBits]
  · unfold Zig.cmpxchgAsC
    rw [map_bind, map_bind]
    exact bind_congr fun _ => callMC_map_congr _ fun b => by cases b <;> rfl
  · unfold Zig.cmpxchgWeakAsC
    rw [map_bind, map_bind]
    exact bind_congr fun _ => callMC_map_congr _ fun b => by cases b <;> rfl
  · unfold Zig.cmpxchgAsCOf
    rw [map_bind, map_bind]
    exact bind_congr fun b => by cases b <;> rfl
  · unfold Zig.cmpxchgWeakAsCOf
    rw [map_bind, map_bind]
    exact bind_congr fun b => by cases b <;> rfl

end BoolAtomic

attribute [air_sem] boolPacked_ok atomicLoadBits_bool atomicLoadBits_bool_unordered atomicStoreBits_bool
  atomicStoreBits_bool_unordered atomicRmwBits_bool cmpxchgBits_bool

attribute [air_sem] spawnWithPolicyC_lift spawnC_lift Zig.joinC Zig.detachC

attribute [air_sem] freeC_nil freeC_cons liftMem_map liftMem_lift_map liftMem_lift_bind liftMem_lift_ite
  Zig.Auto.liftMem_bind Zig.Auto.liftMem_ite Zig.Auto.liftMem_throw Zig.CNorm.liftMem_pure Zig.CNorm.liftMem_lift_pure
  Zig.CNorm.liftMem_lift_throw Zig.CNorm.run_callC Zig.CNorm.run_callMC Zig.CNorm.run_callRC
  Zig.CNorm.run_pickC Zig.CNorm.run_throw Zig.CNorm.throw_bind Zig.CNorm.pick_assoc
  -- The atomic arms, down to the picks and memory steps that the generated ops unfold to too.
  evalAtomic orderOf? writeOrder readOrder rmwOf atomicAt? Value.asPtr Value.asOptPtr packedOperand Zig.trunc atomicLoadInt atomicStoreInt
  cmpxchgInt atomicLoadPtr atomicStorePtr cmpxchgPtr BitVec.setWidth_eq BitVec.signExtend_eq
  Zig.atomicLoadCOf Zig.atomicStoreCOf Zig.atomicRmwCOf Zig.cmpxchgCOf Zig.cmpxchgWeakCOf
  Zig.atomicLoadUnorderedCOf Zig.atomicStoreUnorderedCOf Zig.ByteOrder.swapBits
  Zig.atomicLoadC Zig.atomicStoreC Zig.atomicRmwC Zig.cmpxchgC Zig.cmpxchgWeakC
  Zig.atomicLoadUnorderedC Zig.atomicStoreUnorderedC Zig.atomicLoadPtrC Zig.atomicStorePtrC
  Zig.atomicXchgPtrC Zig.cmpxchgPtrC Zig.cmpxchgWeakPtrC Zig.atomicLoadUnorderedEncC
  Zig.atomicStoreUnorderedEncC Zig.atomicLoadAsC Zig.atomicStoreAsC Zig.atomicRmwAsC Zig.cmpxchgAsC
  Zig.cmpxchgWeakAsC Zig.atomicLoadUnorderedAsC Zig.atomicStoreUnorderedAsC Zig.atomicLoadAsCOf
  Zig.atomicStoreAsCOf Zig.atomicRmwAsCOf cmpxchgAsCOf_eq cmpxchgWeakAsCOf_eq
  Zig.atomicLoadUnorderedAsCOf Zig.atomicStoreUnorderedAsCOf

end Cert

end Air2Lean.Sem
