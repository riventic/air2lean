import Air2Lean.SemArray
import Air2Lean.SemConc
import Air2Lean.SemView

/-!
# Defined results, in certificates

The generated type of a tagged union has values with an undefined payload, which no AIR value is
(`Air2Lean/SemUnion.lean`). So a certificate has to know of a union that a step gives that its payload is defined:
that the value `r` is the decoding of its encoding, `f r = r` for `f := dec ∘ enc`. For a called function it states this
once, as an equation of the generated definition: mapping its results by `f` changes nothing (`<g>_defined`). The
equation has the form of a certificate's step, and the same tactic lines prove it. Here is what it says of a single
result, in a run (`map_ok`) and in a tree (`returns_of_map_eq`), and how the payloads of a defined value are defined.
-/

namespace Air2Lean.Sem

open Zig

variable {α β : Type}

/-- Every result of a run that `f` leaves as it is is a fixed point of `f`. -/
theorem map_ok {x : Result α} {f : α → α} (e : f <$> x = x) {r : α} (h : x.run = some (.ok r)) : f r = r := by
  have := congrArg ExceptT.run e
  rw [ExceptT.run_map, h] at this
  exact Except.ok.inj (Option.some.inj this)

/-- `map_ok` for the value of a run in memory. -/
theorem map_run_ok {x : MemM α} {m : Zig.Mem} {f : α → α}
    (e : (fun r : α × Zig.Mem => (f r.1, r.2)) <$> x.run m = x.run m) {m' : Zig.Mem} {r : α}
    (h : (x.run m).run = some (.ok (r, m'))) : f r = r := congrArg Prod.fst (map_ok e h)

/-- `map_ok` for a tree: every result after every schedule. -/
theorem returns_of_map_eq {Tgt : Type} [SpawnTargets Tgt] {x : ConcM Tgt α} {f : α → α} (e : f <$> x = x) :
    Returns (fun r => f r = r) x := by
  intro n m
  have h : Zig.CoN.bind (x n m) (fun r _ => .leaf (some (.ok (f r.1, r.2)))) = x n m := congrFun (congrFun e n) m
  revert h
  generalize x n m = y
  intro h
  induction y with
  | leaf r =>
    rcases r with _ | _ | r
    · trivial
    · trivial
    · simp only [Zig.CoN.bind, Zig.CoN.leaf.injEq, Option.some.injEq, Except.ok.injEq] at h
      exact congrArg Prod.fst h
  | sync op m₀ k ih =>
    simp only [Zig.CoN.bind, Zig.CoN.sync.injEq, heq_eq_eq, true_and] at h
    exact fun r m => ih r m (congrFun (congrFun h r) m)

section Conc
variable {Tgt : Type} [SpawnTargets Tgt]

omit [SpawnTargets Tgt] in
theorem allLeaves_forall {ι : Sort _} {H : ι → Prop} {P : ι → α → Prop} {n : Nat} {y : Zig.CoN Tgt α n}
    (h : ∀ i, H i → AllLeaves (P i) y) : AllLeaves (fun a => ∀ i, H i → P i a) y := by
  induction y with
  | leaf r => rcases r with _ | _ | r <;> first | trivial | exact h
  | sync op m₀ k ih => exact fun r m => ih r m fun i hi => h i hi r m

/-- The results of a tree have everything that all of them have. -/
theorem returns_all (x : ConcM Tgt α) : Returns (fun r => ∀ Q : α → Prop, Returns Q x → Q r) x := fun n m =>
  allLeaves_forall (H := fun Q => Returns Q x) (P := fun Q (r : α × Zig.Mem) => Q r.1) fun _ hQ => hQ n m

/-- The rest of a tree after another one, for the results of that one (`bind_congr_result`). -/
theorem bind_congr_treeC {x : ConcM Tgt α} {k₁ k₂ : α → ConcM Tgt β}
    (h : ∀ r, (∀ Q : α → Prop, Returns Q x → Q r) → k₁ r = k₂ r) : x >>= k₁ = x >>= k₂ :=
  bind_congr_returns (returns_all x) h

/-- `bind_congr_result` after a step in memory. -/
theorem bind_congr_memC {x : MemM α} {k₁ k₂ : α → ConcM Tgt β}
    (h : ∀ r, (∃ m m', (x.run m).run = some (.ok (r, m'))) → k₁ r = k₂ r) :
    ConcM.liftMem x >>= k₁ = ConcM.liftMem x >>= k₂ :=
  bind_congr_returns (LoopMonad.returns_mem (M := ConcM Tgt) fun m r hr => ⟨m, r.2, hr⟩) h

end Conc

/-! A step that is the last one: mapping its results by `f` changes nothing when each is a fixed point of `f`. -/

theorem map_self_result {x : Result α} {f : α → α} (h : ∀ r, x.run = some (.ok r) → f r = r) : f <$> x = x := by
  rw [map_eq_pure_bind]
  exact (bind_congr_result fun r hr => congrArg pure (h r hr)).trans (bind_pure x)

section Conc
variable {Tgt : Type} [SpawnTargets Tgt] {f : α → α}

theorem map_self_treeC {x : ConcM Tgt α} (h : ∀ r, (∀ Q : α → Prop, Returns Q x → Q r) → f r = r) : f <$> x = x := by
  rw [map_eq_pure_bind]
  exact (bind_congr_treeC fun r hr => congrArg pure (h r hr)).trans (bind_pure x)

theorem map_self_memC {x : MemM α} (h : ∀ r, (∃ m m', (x.run m).run = some (.ok (r, m'))) → f r = r) :
    f <$> (ConcM.liftMem x : ConcM Tgt α) = ConcM.liftMem x := by
  rw [map_eq_pure_bind]
  exact (bind_congr_memC fun r hr => congrArg pure (h r hr)).trans (bind_pure _)

theorem map_self_pureC {x : Result α} (h : ∀ r, x.run = some (.ok r) → f r = r) :
    f <$> (ConcM.liftMem (StateT.lift x) : ConcM Tgt α) = ConcM.liftMem (StateT.lift x) := by
  rw [map_eq_pure_bind]
  exact (bind_congr_pureC fun r hr => congrArg pure (h r hr)).trans (bind_pure _)

end Conc

/-! The payload of a defined optional or error union. -/

theorem optPayload_ok {g : α → Value} {d : Value → α} {o : Option α} (e : (Value.ofOpt g o).toOpt d = o) {r : α}
    (h : (Zig.optPayload o).run = some (.ok r)) : d (g r) = r := by
  cases o with
  | none => cases h
  | some a => cases h; exact Option.some.inj e

theorem unwrapPayload_ok_of {g : α → Value} {d : Value → α} {o : Except Zig.ErrName α}
    (e : (Value.ofExcept g o).toExcept d = o) {r : α} (h : (Zig.unwrapPayload o).run = some (.ok r)) :
    d (g r) = r := by
  cases o with
  | error _ => cases h
  | ok a => cases h; exact Except.ok.inj e

theorem noPtr_ofExcept (g : α → Value) (o : Except Zig.ErrName α) :
    (Value.ofExcept g o).noPtr = o.toOption.all fun a => (g a).noPtr := by cases o <;> rfl

/-- An item of an array of defined values. -/
theorem index_ok {Q : α → Prop} {a : Array α} (h : ∀ x ∈ a, Q x) {i : BitVec 64} {r : α}
    (hr : (Zig.index a i).run = some (.ok r)) : Q r := by
  unfold Zig.index at hr
  split at hr
  · cases hr; exact h _ (Array.getElem_mem _)
  · cases hr

/-- The items that a caller read have what the dictionary gives for any bytes (`load_range`). -/
theorem readSlice_range {e : Zig.Enc α} {Q : α → Prop} (h : ∀ bs v, (e.decode bs).run = some (.ok v) → Q v) {al : Nat}
    {s : Zig.Slice} {m m' : Zig.Mem} {a : Array α}
    (hr : ((@Zig.readSlice α e al s).run m).run = some (.ok (a, m'))) : ∀ x ∈ a, Q x := by
  have items : ∀ (bs : Array Zig.Byte) (m₁ : Zig.Mem),
      (((Array.range s.len.toNat).mapM fun i => (liftM (e.decode (bs.extract (i * e.size) ((i + 1) * e.size))) :
        MemM α)).run m₁).run = some (.ok (a, m')) → ∀ x ∈ a, Q x := fun bs m₁ hm x hx => by
    obtain ⟨-, -, hd⟩ := mapM_range_ok _ _ _ _ _ hm
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hx
    exact h _ _ (hd j hj)
  unfold Zig.readSlice at hr
  by_cases hL : s.len.toNat = 0
  · rw [ite_eq_left hL] at hr
    cases hr
    intro x hx
    cases hx
    contradiction
  rw [ite_eq_right hL] at hr
  by_cases hz : e.size = 0
  · rw [ite_eq_left hz] at hr
    rw [pure_bind] at hr
    exact items _ _ hr
  rw [ite_eq_right hz] at hr
  simp only [StateT.run_bind] at hr
  obtain ⟨⟨bs, m₁⟩, -, hm⟩ := Result.bind_ok hr
  exact items _ _ hm

/-- `readSlice_range` for the items of a view (`readAt`). -/
theorem readAt_range {e : Zig.Enc α} {Q : α → Prop} (h : ∀ bs v, (e.decode bs).run = some (.ok v) → Q v) {al : Nat}
    {s : Zig.Slice} {m : Zig.Mem} {a : Array α} (hr : readAt m (@Zig.readSlice α e al s) = pure a) : ∀ x ∈ a, Q x :=
  readSlice_range h (readAt_ok hr).choose_spec

end Air2Lean.Sem
