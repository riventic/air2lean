import ZigLean.Sep.Fsym.AutoThread
import ZigLean.Vec

/-!
# Operations of a vector, lane by lane (`ZigLean/Sep/Fsym/Lanes.lean`)

The translator emits an elementwise operation as `Vec.mapM f v`, lane 0 first (`ZigLean/Vec.lean`). Its rule
follows from the rule of the scalar operation `f`:

* `FTotalTriple.vecMapM`: if `f` on each lane gives a fact of the lane, the vector has the fact at every lane.
  `vecMapM₂` is the operation with two operands.
* `Vec.map2M_eq_pure`, `Vec.mapM_eq_pure`: checked operations that succeed at every lane.
* `ThreadLocal.vecMapM_bind`, `bind_bind`, ...: a step is local before any local rest, so a composite operation
  is local in a thread by its shape.

`fsym` takes no triple as a premise of a rule, so each vector operation has a one-line `@[fsym]` instance
(`FastFloat.lean`).
-/

namespace Zig

open FAssn

variable {P : FAssn}

theorem _root_.Vector.mapM_push {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} {n : Nat}
    (f : α → m β) (v : Vector α n) (a : α) :
    (v.push a).mapM f = (do let xs ← v.mapM f; let x ← f a; pure (xs.push x)) := by
  rw [← Vector.append_singleton, Vector.mapM_append]
  have h : (#v[a] : Vector α 1).mapM f = (do let x ← f a; pure #v[x]) := by
    apply Vector.map_toArray_inj.mp
    simp [Vector.toArray_mapM]
  simp [h]

private theorem vector_mapM_eq_pure {α β : Type} {f : α → Result β} {g : α → β} :
    ∀ {n : Nat} {v : Vector α n}, (∀ i (hi : i < n), f v[i] = pure (g v[i])) → v.mapM f = pure (v.map g)
  | 0, v, _ => by rw [show v = #v[] from by ext i h; omega]; simp
  | n + 1, v, h => by
    rw [← Vector.push_pop_back v, Vector.mapM_push,
      vector_mapM_eq_pure (v := v.pop) (g := g) fun i hi => by simpa using h i (by omega)]
    have := h n (by omega)
    simp [Vector.back, this]

@[simp] theorem Vec.lanes_map {α β : Type} {n : Nat} (f : α → β) (v : Vec α n) : (v.map f).lanes = v.lanes.map f := rfl

@[simp] theorem Vec.lanes_map2 {α β γ : Type} {n : Nat} (f : α → β → γ) (a : Vec α n) (b : Vec β n) :
    (Vec.map2 f a b).lanes = Vector.zipWith f a.lanes b.lanes := rfl

/-- A checked operation that succeeds at every lane. -/
theorem Vec.mapM_eq_pure {α β : Type} {f : α → Result β} {g : α → β} {n : Nat} {v : Vec α n}
    (h : ∀ i (hi : i < n), f v.lanes[i] = pure (g v.lanes[i])) : Vec.mapM f v = pure (v.map g) := by
  unfold Vec.mapM
  rw [vector_mapM_eq_pure h]
  rfl

/-- `mapM_eq_pure` for two operands. -/
theorem Vec.map2M_eq_pure {α β γ : Type} {f : α → β → Result γ} {g : α → β → γ} {n : Nat} {a : Vec α n}
    {b : Vec β n} (h : ∀ i (hi : i < n), f a.lanes[i] b.lanes[i] = pure (g a.lanes[i] b.lanes[i])) :
    Vec.map2M f a b = pure (Vec.map2 g a b) := by
  have e : (a.lanes.zip b.lanes).map (fun x => g x.1 x.2) = Vector.zipWith g a.lanes b.lanes := by
    ext i hi; simp
  unfold Vec.map2M
  rw [vector_mapM_eq_pure (g := fun x => g x.1 x.2) fun i hi => by simpa using h i hi, e]
  rfl

namespace FTotalTriple

/-- The end of a sequence of steps with facts. -/
theorem done {α : Type} {φ : α → Prop} {v : α} (h : φ v) :
    FTotalTriple P (pure v : MemM α) (fun r => ⟪φ r⟫ ⋆ P) :=
  (FTotalTriple.ret (Q := fun r => ⟪φ r⟫ ⋆ P) v).pre fun _ hp => sep_lift.mpr ⟨h, hp⟩

/-- A step with a fact, then the rest. -/
theorem andThen {α β : Type} {φ : α → Prop} {c : MemM α} {f : α → MemM β} {Q : β → FAssn}
    (hc : FTotalTriple P c (fun r => ⟪φ r⟫ ⋆ P)) (hf : ∀ v, φ v → FTotalTriple P (f v) Q) :
    FTotalTriple P (c >>= f) Q := hc.bind fun v => FTotalTriple.lift (hf v)

private theorem vectorMapM {α β : Type} {f : α → MemM β} : ∀ {n : Nat} {v : Vector α n}
    {φ : ∀ i, i < n → β → Prop}, (∀ i (hi : i < n), FTotalTriple P (f v[i]) (fun r => ⟪φ i hi r⟫ ⋆ P)) →
    FTotalTriple P (v.mapM f) (fun w => ⟪∀ i (hi : i < n), φ i hi w[i]⟫ ⋆ P)
  | 0, v, φ, _ => by
    rw [show v = #v[] from by ext i h; omega]
    simpa using done (P := P) (φ := fun w : Vector β 0 => ∀ i (hi : i < 0), φ i hi w[i]) (v := #v[])
      fun _ h => absurd h (Nat.not_lt_zero _)
  | n + 1, v, φ, h => by
    rw [← Vector.push_pop_back v, Vector.mapM_push]
    refine andThen (vectorMapM (v := v.pop) (φ := fun i hi => φ i (Nat.lt_succ_of_lt hi)) fun i hi => by
      simpa using h i (by omega)) fun w hw => ?_
    refine andThen (by simpa [Vector.back] using h n (by omega)) fun x hx => done fun i hi => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · simpa [Vector.getElem_push, hi] using hw i hi
    · simpa using hx

/-- **An elementwise operation**: what `f` gives at each lane. -/
theorem vecMapM {α β : Type} {f : α → MemM β} {n : Nat} {v : Vec α n} {φ : ∀ i, i < n → β → Prop}
    (h : ∀ i (hi : i < n), FTotalTriple P (f v.lanes[i]) (fun r => ⟪φ i hi r⟫ ⋆ P)) :
    FTotalTriple P (Vec.mapM f v) (fun w => ⟪∀ i (hi : i < n), φ i hi w.lanes[i]⟫ ⋆ P) :=
  andThen (vectorMapM h) fun _ hw => done hw

/-- **An elementwise operation with two operands**, in the form that the translator emits. -/
theorem vecMapM₂ {α β γ : Type} {f : α → β → MemM γ} {n : Nat} {a : Vec α n} {b : Vec β n}
    {φ : ∀ i, i < n → γ → Prop}
    (h : ∀ i (hi : i < n), FTotalTriple P (f a.lanes[i] b.lanes[i]) (fun r => ⟪φ i hi r⟫ ⋆ P)) :
    FTotalTriple P (Vec.mapM (fun x => f x.1 x.2) (Vec.map2 Prod.mk a b))
      (fun w => ⟪∀ i (hi : i < n), φ i hi w.lanes[i]⟫ ⋆ P) :=
  vecMapM fun i hi => by simpa using h i hi

end FTotalTriple

namespace ThreadLocal

/-! ### A step, then any local command

Each step below keeps what it needs, so it is local before a local rest `k` (as `ThreadLocal.liftR_bind`). A composite
operation is local by its shape: one lemma for each of its steps. -/

variable {α β γ : Type} {k : α → MemM β}

/-- A sequence, then the rest. -/
theorem bind_bind {c : MemM γ} {f : γ → MemM α} (h : ThreadLocal P (c >>= fun x => f x >>= k)) :
    ThreadLocal P (c >>= f >>= k) := by rwa [bind_assoc]

theorem of_pure_bind {v : α} (h : ThreadLocal P (k v)) : ThreadLocal P (Pure.pure v >>= k) := by rwa [pure_bind]

theorem throw_bind (e : Error) (h : ∀ v, ThreadLocal P (k v)) : ThreadLocal P (MonadExcept.throw e >>= k) :=
  liftR_bind (g := MonadExcept.throw e) h

theorem ite_bind {p : Prop} [Decidable p] {a b : MemM α} (ha : ThreadLocal P (a >>= k))
    (hb : ThreadLocal P (b >>= k)) : ThreadLocal P ((if p then a else b) >>= k) := by split <;> assumption

/-- A step that is local before any local rest is local. -/
theorem of_bind {c : MemM α} (h : ThreadLocal P (c >>= fun v => Pure.pure v)) : ThreadLocal P c := by
  rwa [bind_pure] at h

private theorem vectorMapM_bind {f : γ → MemM α}
    (hf : ∀ x {k : α → MemM β}, (∀ v, ThreadLocal P (k v)) → ThreadLocal P (f x >>= k)) :
    ∀ {n : Nat} {v : Vector γ n} {k : Vector α n → MemM β}, (∀ w, ThreadLocal P (k w)) →
      ThreadLocal P (v.mapM f >>= k)
  | 0, v, _, hk => by rw [show v = #v[] from by ext i h; omega]; simpa using hk _
  | n + 1, v, _, hk => by
    rw [← Vector.push_pop_back v, Vector.mapM_push]
    exact bind_bind <| vectorMapM_bind hf fun _ => bind_bind <| hf _ fun _ => of_pure_bind (hk _)

/-- **An elementwise operation**: local before a local rest if its lane operation is. -/
theorem vecMapM_bind {f : γ → MemM α} {n : Nat} {v : Vec γ n} {k : Vec α n → MemM β}
    (hf : ∀ x {k : α → MemM β}, (∀ v, ThreadLocal P (k v)) → ThreadLocal P (f x >>= k))
    (hk : ∀ w, ThreadLocal P (k w)) : ThreadLocal P (Vec.mapM f v >>= k) :=
  bind_bind <| vectorMapM_bind hf fun _ => of_pure_bind (hk _)

end ThreadLocal

end Zig
