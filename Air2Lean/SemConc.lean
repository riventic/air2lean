import Air2Lean.SemSync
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

/-- The task of `t` as the caller runs it: an ordinary call, its result dropped. -/
def eagerTask [SpawnTargets Tgt] (call : Oracle (ConcM Tgt)) (t : Tgt) : ConcM Tgt Unit :=
  match SpawnTargets.task t with
  | some (name, args) => discard (call name args)
  | none => ConcM.liftMem (StateT.lift stuck)

/-- `Io.Group.async` (`callValue`) is the operation of the generated code, with the task that the caller runs
as its fallback. -/
theorem callValue_groupAsync [SpawnTargets Tgt] {c : Ctx (ConcM Tgt)} {name : String}
    (h : boundFn? c.func name = some (.thread .groupAsync)) (env : Env) (worker : Option String) (g io capture : Val) :
    (callValue c env name worker #[g, io, capture] : StateT Frame (ConcM Tgt) Value) = liftC (do
      let p ← Zig.callRC (do (← operand c.func env g).asPtr)
      let t ← Zig.callRC (do spawnTarget inferInstance (some p) worker (← operand c.func env capture))
      let i ← Zig.callRC (do (← operand c.func env io).asIo)
      Zig.groupAsyncWithPolicyC (SpawnTargets.policy Tgt) p i t (eagerTask c.call t)
      pure .void) := by
  have key (g : Zig.Ptr) (io : Zig.Io) (t : Tgt) :
      (groupAsyncStep g io t >>= fun eager => (match eager with
        | some t => match SpawnTargets.task t with
          | some (name, vs) => do let _ ← StateT.lift (c.call name vs); pure .void
          | none => Zig.callRC stuck
        | none => pure .void) : Zig.CM Tgt Frame Value) =
      Zig.groupAsyncWithPolicyC (SpawnTargets.policy Tgt) g io t (eagerTask c.call t) >>= fun _ => pure .void := by
    have eager : (match SpawnTargets.task t with
          | some (name, vs) => do let _ ← StateT.lift (c.call name vs); pure .void
          | none => Zig.callRC stuck : Zig.CM Tgt Frame Value) = Zig.callC (eagerTask c.call t) >>= fun _ => pure .void := by
      unfold eagerTask
      split
      · apply StateT.ext; intro s
        simp only [discard, Functor.discard, Zig.callC, StateT.run_bind, StateT.run_lift, StateT.run_pure,
          LawfulFunctor.map_const, map_eq_pure_bind, Function.comp_apply, Function.const, bind_assoc, pure_bind]
      · rfl
    unfold groupAsyncStep Zig.groupAsyncWithPolicyC
    rw [bind_assoc, bind_assoc]
    refine bind_congr fun choice => ?_
    by_cases h0 : choice = 0
    · simp only [h0, Zig.groupAsyncOutcomeC, Zig.groupAsyncC, ite_true, bind_assoc]
      refine bind_congr fun r => ?_
      cases r with
      | ok tid => simp only [bind_assoc, pure_bind]
      | error e => simp only [pure_bind]; exact eager
    by_cases h1 : choice = 1
    · simp only [h1, Zig.groupAsyncOutcomeC, Nat.one_ne_zero, ite_true, ite_false, pure_bind]; exact eager
    · simp only [h0, h1, Zig.groupAsyncOutcomeC, ite_false, bind_assoc, pure_bind]
  unfold callValue
  rw [h]
  have lift {α : Type} (x : Zig.CM Tgt Frame α) : (liftC x : StateT Frame (ConcM Tgt) α) = x := rfl
  simp only [lift, bind_assoc]
  exact bind_congr fun p => bind_congr fun t => bind_congr fun i => key p i t

/-- `Io.async` (`callValue`) is the operation of the generated code (`Zig.asyncWithPolicyC`), with the worker's call as
the caller's execution: where the targets give the worker's result dictionary `e` and a target for every record. -/
theorem callValue_futureAsync [SpawnTargets Tgt] {c : Ctx (ConcM Tgt)} {name : String}
    (h : boundFn? c.func name = some (.thread .futureAsync)) (env : Env) (worker : Option String) (io capture : Val)
    {n : String} {vs : List Value} {e : Zig.Enc Value} {mk : Zig.Ptr → Tgt}
    (hi : (do (← operand c.func env io).asIo) = (pure ⟨⟩ : Result Zig.Io))
    (hc : (do captured worker (← operand c.func env capture)) = (pure (n, vs) : Result _))
    (he : (SpawnTargets.worker Tgt n).bind resultEnc? = some e) (hm : ∀ p, SpawnTargets.future? p n vs = some (mk p)) :
    (callValue c env name worker #[io, capture] : StateT Frame (ConcM Tgt) Value) =
      futureVal <$> @Zig.asyncWithPolicyC Tgt Frame Value e (SpawnTargets.policy Tgt) mk (c.call n vs) := by
  have hp {α : Type} (a : α) : (Zig.callRC (pure a) : Zig.CM Tgt Frame α) = pure a := rfl
  have lift {α : Type} (x : Zig.CM Tgt Frame α) : (liftC x : StateT Frame (ConcM Tgt) α) = x := rfl
  have he' : ((BodyMonad.targets (ConcM Tgt) : SpawnTargets Tgt).worker n).bind resultEnc? = some e := he
  have hm' : ∀ p, (BodyMonad.targets (ConcM Tgt) : SpawnTargets Tgt).future? p n vs = some (mk p) := hm
  unfold callValue
  rw [h]
  simp only [hi, hc, pure_bind, lift, futureAsyncStep, he', hm', hp, Zig.asyncWithPolicyC, bind_assoc, map_eq_pure_bind]
  refine bind_congr fun choice => ?_
  by_cases h1 : choice = 1
  · simp only [h1, ite_true, Zig.asyncOutcomeC, Zig.asyncEagerC, Zig.callC, bind_assoc, pure_bind]
  · simp only [h1, ite_false, Zig.asyncOutcomeC, Zig.asyncC, bind_assoc]
    refine bind_congr fun slot => bind_congr fun r => ?_
    cases r with
    | ok tid => simp only [bind_assoc, pure_bind]
    | error e => simp only [Zig.asyncEagerC, Zig.callC, bind_assoc, pure_bind]

/-- After a loop, two continuations need to agree only on the results that the loop has. -/
theorem bind_congr_returns [SpawnTargets Tgt] {α β : Type} {x : ConcM Tgt α} {Q : α → Prop} (hx : Returns Q x)
    {k₁ k₂ : α → ConcM Tgt β} (h : ∀ a, Q a → k₁ a = k₂ a) : x >>= k₁ = x >>= k₂ :=
  LoopMonad.returns_congr hx h

/-- The rest of a tree after a pure step, for the results of the step (`bind_congr_result`). -/
theorem bind_congr_pureC [SpawnTargets Tgt] {α β : Type} {x : Result α} {k₁ k₂ : α → ConcM Tgt β}
    (h : ∀ r, x.run = some (.ok r) → k₁ r = k₂ r) :
    ConcM.liftMem (StateT.lift x) >>= k₁ = ConcM.liftMem (StateT.lift x) >>= k₂ :=
  bind_congr_returns (LoopMonad.returns_lift (M := ConcM Tgt) fun _ hr => hr) h

/-- `memcpy_count` in a tree. -/
theorem memcpy_countC {β : Type} {k l : BitVec 64} (h : k.toNat = l.toNat) (size da sa : Nat) (d s : Zig.Ptr)
    (rest : Unit → ConcM Tgt β) :
    ConcM.liftMem (Zig.memcpy size da sa d s k k) >>= rest = ConcM.liftMem (Zig.memcpy size da sa d s k l) >>= rest := by
  rw [BitVec.eq_of_toNat_eq h]

/-- What the mapped results of a run satisfy, its results satisfy through the map. -/
theorem returns_of_map [SpawnTargets Tgt] {α β : Type} {P : β → Prop} {f : α → β} {x : ConcM Tgt α}
    (h : Returns P (f <$> x)) : Returns (fun a => P (f a)) x := by
  intro n m
  have := h n m
  revert this
  show AllLeaves _ (Zig.CoN.bind _ _) → _
  generalize x n m = y
  intro hy
  induction y with
  | leaf r => rcases r with _ | _ | a <;> exact hy
  | sync op m₀ k ih => exact fun r m => ih r m (hy r m)

/-- What every result of a loop of the semantics satisfies, the generated loop it commutes with
satisfies for its encoded results. -/
theorem returns_transfer [SpawnTargets Tgt] {σ₁ σ₂ ε₁ ε₂ : Type} {P : ε₁ → Prop} {x₁ : Zig.CM Tgt σ₁ ε₁}
    {x₂ : Zig.CM Tgt σ₂ ε₂} {enc : ε₂ → ε₁} {F : σ₂ → σ₁} {s : σ₂}
    (heq : x₁.run (F s) = mapRes enc F <$> x₂.run s) (hok : Ok P x₁) :
    Returns (fun r => P (enc r.1)) (x₂.run s) :=
  returns_of_map (P := fun r : ε₁ × σ₁ => P r.1) (heq ▸ hok (F s))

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

theorem map_throwC (f : α → β) (e : Zig.Error) : (f <$> throw e : ConcM Tgt β) = throw e := rfl

theorem map_callMC (f : α → β) (x : MemM α) :
    (f <$> Zig.callMC x : Zig.CM Tgt σ β) = Zig.callMC (f <$> x) := by
  apply StateT.ext; intro st
  rw [StateT.run_map, Zig.CNorm.run_callMC, Zig.CNorm.run_callMC, liftMem_map]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]

theorem map_callRC (f : α → β) (x : Result α) :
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

/-! ### The futex waits

The interpreter waits on a `Value` with the dictionary of its type, the generated code on a value of its own
type with its own dictionary. Only the bits count. -/

theorem futexWait_int (o : Zig.ByteOrder) (cancelable s : Bool) (io : Zig.Io) (p : Zig.Ptr) (x : BitVec 32) :
    (futexWait o cancelable io p (intPacked s 32) (.int s 32 x) : Zig.CM Tgt Frame Value) =
      if cancelable then .ofExcept (fun _ => .void) <$> StateT.lift (RowCall.futexWait o p x).tree
      else (fun _ => .void) <$> StateT.lift (RowCall.futexWaitU o p x).tree := by
  cases o <;> cases cancelable <;>
    simp only [futexWait, futexWaitC_tree, futexWaitCOf_tree, futexWaitCancelableC_tree, futexWaitCancelableCOf_tree,
      Bool.false_eq_true, ite_true, ite_false] <;> rfl

theorem futexWait_enum (o : Zig.ByteOrder) (cancelable s e : Bool) (fs : Array (String × Int)) (io : Zig.Io)
    (p : Zig.Ptr) (x : BitVec 32) :
    (futexWait o cancelable io p (enumPacked s 32 e fs) (.int s 32 x) : Zig.CM Tgt Frame Value) =
      if cancelable then .ofExcept (fun _ => .void) <$> StateT.lift (RowCall.futexWait o p x).tree
      else (fun _ => .void) <$> StateT.lift (RowCall.futexWaitU o p x).tree :=
  futexWait_int o cancelable s io p x

theorem intPacked_bits (s : Bool) (w : Nat) : (intPacked s w).bits = w := rfl
theorem intPacked_det (s : Bool) (w : Nat) : (intPacked s w).det = true := rfl
theorem intPacked_ok (s : Bool) (w : Nat) (x : BitVec w) : (intPacked s w).ok (.int s w x) = true := by
  simp only [intPacked, beq_self_eq_true, Bool.and_self]
theorem enumPacked_bits (s : Bool) (w : Nat) (e : Bool) (fs : Array (String × Int)) :
    (enumPacked s w e fs).bits = w := rfl
theorem enumPacked_det (s : Bool) (w : Nat) (e : Bool) (fs : Array (String × Int)) :
    (enumPacked s w e fs).det = true := rfl
theorem enumPacked_ok (s : Bool) (w : Nat) (e : Bool) (fs : Array (String × Int)) (x : BitVec w) :
    (enumPacked s w e fs).ok (.int s w x) = (!e || (Value.int s w x).named fs) := by
  simp only [enumPacked, beq_self_eq_true, Bool.and_self, Bool.true_and]
theorem isFutexWait : (ThreadFn.futexWait == .futexWait) = true := rfl
theorem isFutexWaitU : (ThreadFn.futexWaitU == .futexWait) = false := rfl
theorem packed_bitVec {w : Nat} (x : BitVec w) : Zig.Packed.toBits x = x := rfl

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
theorem callMC_map_congr {β γ δ ε : Type} {φ : γ → ε} {ψ : δ → ε} {f : β → MemM γ} {g : β → MemM δ}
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

attribute [air_sem] callValue_groupAsync discard_map futexWait_int intPacked_bits intPacked_det
  intPacked_ok futexWait_enum enumPacked_bits enumPacked_det enumPacked_ok isFutexWait isFutexWaitU packed_bitVec

attribute [air_sem] liftMem_map liftMem_lift_map liftMem_lift_bind liftMem_lift_ite
  Zig.Auto.liftMem_bind Zig.Auto.liftMem_ite Zig.Auto.liftMem_throw Zig.CNorm.liftMem_pure Zig.CNorm.liftMem_lift_pure
  Zig.CNorm.liftMem_lift_throw Zig.CNorm.run_callC Zig.CNorm.run_callMC Zig.CNorm.run_callRC
  Zig.CNorm.run_pickC Zig.CNorm.run_throw Zig.CNorm.throw_bind Zig.CNorm.pick_assoc map_throwC
  -- The atomic arms, down to the picks and memory steps that the generated ops unfold to too.
  evalAtomic orderOf? writeOrder readOrder rmwOf atomicAt? Value.asPtr packedOperand Zig.trunc atomicLoadInt atomicStoreInt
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
