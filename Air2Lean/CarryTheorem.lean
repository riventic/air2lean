import Air2Lean.CanonChain
import Air2Lean.CarryBody

/-!
# The programs before and after the values are carried as bytes (V02)

`Retype.step P f raw` is the function `f` with the bytes of its values where the plan `P` says so: another type at
each instruction of the plan, and at the parameters and the result of its signature. It is there only where every
instruction does with such a value what its bytes do as well (`Retype.ok`); a function with any other use of one has
no step.

`execFunc_step` is the theorem about one function and `run_carried` the one about two programs: where the run before
ends with a value or an error other than `.illegal` and `.unspecified`, the run after ends alike (`≾`,
`Air2Lean/CarryRel.lean`). Of a run before that is stuck or does not terminate they say nothing. A run that loads a value with an undefined part is `.unspecified` before the step and a
value after it, so no stronger relation holds.
-/

namespace Air2Lean.Sem

open Zig Walk Lean.Order

namespace Retype

/-- The types of the parameters after the step, if each carried one has the shape of its type. -/
def paramTys (f : Func) : List TyId → List (Option Shape) → Option (List TyId)
  | [], [] => some []
  | t :: ts, s :: ss =>
    if s.isNone || shape? f t == s then
      (paramTys f ts ss).map ((if s.isSome then carriedId f t else t) :: ·)
    else none
  | _, _ => none

/-- `f` with the values of the plan carried as bytes, where the theorem holds of it. `raw`: what the translator
records of the function, which no run reads. -/
def step (P : Plan) (f : Func) (raw : RawValues) : Option Func :=
  match paramTys f f.params.toList P.me.params with
  | some ps =>
    let g := f.withCarried (retypeBody P f f.body.toList).toArray ps.toArray
      (if P.me.ret.isSome then carriedId f f.ret else f.ret) raw
    if P.wf f && (everyBody (ok P f g) f.body.toList && decide (slotsOf g = slotsOf f)) then some g else none
  | none => none

/-- The arguments of the call before match the parameters, so those of the call after do. -/
theorem argsOk_held {f : Func} : ∀ {ts us : List TyId} {ss : List (Option Shape)} {vs ws : List Value},
    paramTys f ts ss = some us → HeldAll ss vs ws → argsOk f ts vs = true → argsOk f us ws = true
  | [], us, ss, vs, ws, hp, ha, hv => by
    cases ss with
    | nil => cases hp; cases ha; rfl
    | cons => cases hp
  | t :: ts, us, ss, vs, ws, hp, ha, hv => by
    cases ha with
    | nil => cases hp
    | @cons s ss v vs w ws h ha =>
      simp only [paramTys] at hp
      split at hp
      · next hs =>
        obtain ⟨us', hp', rfl⟩ := Option.map_eq_some_iff.1 hp
        simp only [argsOk, Bool.and_eq_true] at hv ⊢
        refine ⟨?_, argsOk_held hp' ha hv.2⟩
        cases s with
        | none => cases h; exact hv.1
        | some s =>
          obtain ⟨-, rfl⟩ := h
          have hs : shape? f t = some s := by simpa using hs
          simp only [Option.isSome_some, ↓reduceIte, valOkIn, types_carriedId,
            carriedTy?_carriedId (shape?_of hs).lt]
      · cases hp

/-- **One function**, before and after the step, under call oracles that the step relates. -/
theorem execFunc_step {P : Plan} {f g : Func} {raw : RawValues} (h : step P f raw = some g) {p q : Prog}
    (hp : q.tickPolicy f.name = p.tickPolicy f.name) {o o' : Oracle} (ho : OracleRel P o o') {vs ws : List Value}
    (ha : HeldAll P.me.params vs ws) :
    DefM (HeldAs P.me.ret) (execFunc p o f vs) (execFunc q o' g ws) := by
  unfold step at h
  split at h
  · next ps hps =>
    obtain ⟨hk, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨hwf, hb, hs⟩ := hk
    by_cases hv : argsOk f f.params.toList vs = true
    · have hw := argsOk_held hps ha hv
      have hnc := List.all_eq_true.1 (Renumber.noCell_of_argsOk f _ _ hv)
      have hl : q.ticked f.name = p.ticked f.name := congrArg TickPolicy.loop hp
      have he : q.entryTicked f.name = p.entryTicked f.name := congrArg TickPolicy.entry hp
      have hf : q.framed f.name = p.framed f.name := congrArg TickPolicy.frame hp
      simp only [execFunc, hv, argsOk_withCarried, hs, ↓reduceIte,
        show ∀ b ps r raw, (f.withCarried b ps r raw).name = f.name from fun _ _ _ _ => rfl,
        show ∀ b ps r raw, (f.withCarried b ps r raw).params = ps from fun _ _ _ _ => rfl,
        show ∀ b ps r raw, (f.withCarried b ps r raw).body = b from fun _ _ _ _ => rfl, hw, he, hf]
      have hex := fun slots => body_sim (c := ⟨p, f, vs, o, fun _ => none, slots⟩) (b := (retypeBody P f f.body.toList).toArray)
        (ps := ps.toArray) (r := if P.me.ret.isSome then carriedId f f.ret else f.ret) (raw := raw) hwf ha hnc ho hl
        f.body.toList _ _ ⟨fun _ _ => rfl, fun _ _ _ => .inl ⟨rfl, rfl⟩, fun _ _ _ _ h => by cases h⟩ hb {}
      by_cases ht : p.entryTicked f.name = true <;> by_cases hf : p.framed f.name = true <;>
        simp only [ht, hf, Bool.false_eq_true, ↓reduceIte] <;>
        repeat' first
          | refine .bind (hex _) fun e e' h => ?_
          | refine .bind_same fun _ => ?_
      all_goals
        obtain ⟨e, _⟩ := e
        obtain ⟨e', _⟩ := e'
        have h := h.1
        cases e with
        | ret v => cases e' <;> first | exact h.elim | exact .pure h
        | _ => exact .stuck _
    · simp only [execFunc, hv, Bool.false_eq_true, ↓reduceIte]
      exact .stuck _
  · cases h

/-! ## Programs -/

/-- The functions of the signatures `l` have a step from `p` to `q`, each with the signatures `sigs` of them all. -/
def Carried (p q : Prog) (sigs : List (String × Sig)) : List (String × Sig) → Prop
  | [] => True
  | (n, s) :: t => (∃ f g P, p.lookup n = some f ∧ q.lookup n = some g ∧ P.sigs = sigs ∧ P.me = s ∧
      step P f g.raw = some g) ∧ Carried p q sigs t

section Programs
variable {p q : Prog} [Models p] [Models q] {sigs : List (String × Sig)}

omit [Models p] [Models q] in
theorem Carried.get {l : List (String × Sig)} (h : Carried p q sigs l) {n : String} {s : Sig} (hn : (n, s) ∈ l) :
    ∃ f g P, p.lookup n = some f ∧ q.lookup n = some g ∧ P.sigs = sigs ∧ P.me = s ∧ step P f g.raw = some g := by
  induction l with
  | nil => cases hn
  | cons e t ih =>
    rcases List.mem_cons.1 hn with rfl | hn
    · exact h.1
    · exact ih h.2 hn

omit [Models p] [Models q] in
theorem mem_of_lookup {l : List (String × Sig)} {n : String} {s : Sig} (h : l.lookup n = some s) : (n, s) ∈ l := by
  induction l with
  | nil => cases h
  | cons e t ih =>
    obtain ⟨k, s'⟩ := e
    rw [List.lookup_cons] at h
    split at h
    · next hk => cases h; cases beq_iff_eq.1 hk; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- **The programs before and after the step** on the functions with a signature. -/
theorem runOn_carried (h : Carried p q sigs sigs) (hm : SameModels p q)
    (hp : SamePolicy p q (sigs.map (·.1))) (n : String) :
    match sigs.lookup n with
    | some s => ∀ vs ws, HeldAll s.params vs ws →
        DefM (HeldAs s.ret) (runOn p (sigs.map (·.1)) n vs) (runOn q (sigs.map (·.1)) n ws)
    | none => ∀ vs, DefM (· = ·) (runOn p (sigs.map (·.1)) n vs) (runOn q (sigs.map (·.1)) n vs) := by
  revert n
  apply runOn.fixpoint_induct p (sigs.map (·.1)) (motive := fun o => ∀ n, match sigs.lookup n with
    | some s => ∀ vs ws, HeldAll s.params vs ws →
        DefM (HeldAs s.ret) (o n vs) (runOn q (sigs.map (·.1)) n ws)
    | none => ∀ vs, DefM (· = ·) (o n vs) (runOn q (sigs.map (·.1)) n vs))
  · have at_ {R : Value → Value → Prop} (n : String) (vs : List Value) (y : MemM Value) :
        admissible fun o : Oracle => DefM R (o n vs) y :=
      admissible_apply (β := fun _ => List Value → MemM Value) (fun _ (o : List Value → MemM Value) => DefM R (o vs) y) n
        (admissible_apply (β := fun _ => MemM Value) (fun _ (x : MemM Value) => DefM R x y) vs (DefM.admissible_left y))
    refine admissible_pi _ fun n => ?_
    cases sigs.lookup n with
    | some s => exact admissible_pi _ fun vs => admissible_pi _ fun ws => admissible_pi _ fun _ => at_ n vs _
    | none => exact admissible_pi _ fun vs => at_ n vs _
  · intro o ho n
    dsimp only
    cases hs : sigs.lookup n with
    | some s =>
      intro vs ws ha
      have hn : n ∈ sigs.map (·.1) := List.mem_map.2 ⟨_, mem_of_lookup hs, rfl⟩
      obtain ⟨f, g, P, hf, hg, hP, rfl, hst⟩ := h.get (mem_of_lookup hs)
      simp only [hf, List.contains_iff_mem.2 hn, ↓reduceIte]
      rw [runOn_of_lookup hn hg]
      refine execFunc_step hst (by rw [lookup_name hf]; exact (hp n hn).symm) (fun k => ?_) ha
      rw [hP]
      exact ho k
    | none =>
      intro vs
      have hn : n ∉ sigs.map (·.1) := fun hn => by
        obtain ⟨⟨k, s⟩, hk, rfl⟩ := List.mem_map.1 hn
        have := List.lookup_eq_none_iff.1 hs _ hk
        simp at this
      cases hf : p.lookup n with
      | some f =>
        simp only [mt List.contains_iff_mem.1 hn, Bool.false_eq_true, ↓reduceIte]
        exact .stuck _
      | none =>
        cases hi : p.isModel n with
        | true =>
          rw [runOn_of_model ((hm.isModel n).trans hi), hm.modelCall]
          exact .refl _
        | false =>
          simp only [modelCall_stuck hi]
          exact .stuck _

/-- **The programs before and after the step**, whole: the functions with a signature are closed under calls in both.
`called`: these and the registry models that they call. -/
theorem run_carried {called : List String} (h : Carried p q sigs sigs) (hm : SameModels p q)
    (hp : SamePolicy p q (sigs.map (·.1))) (cp : Closed p (sigs.map (·.1)) called = true)
    (cq : Closed q (sigs.map (·.1)) called = true)
    (hcs : ∀ c ∈ called, c ∈ sigs.map (·.1) ∨ q.isModel c = true) {n : String} {s : Sig}
    (hs : sigs.lookup n = some s) {vs ws : List Value} (ha : HeldAll s.params vs ws) :
    run p n vs ≾[HeldAs s.ret] run q n ws := by
  have hn : n ∈ sigs.map (·.1) := List.mem_map.2 ⟨_, mem_of_lookup hs, rfl⟩
  rw [← runOn_eq_run cp hn vs fun c hc => (hcs c hc).imp_right (hm.isModel c ▸ ·), ← runOn_eq_run cq hn ws hcs]
  have := runOn_carried h hm hp n
  rw [hs] at this
  exact this vs ws ha

end Programs

/-- Two programs without a registry have no model to compare. -/
theorem sameModels_of_empty {p q : Prog} [Models p] [Models q] (hp : p.models = #[]) (hq : q.models = #[]) :
    SameModels p q where
  isModel n := by rw [isModel_of_empty hp, isModel_of_empty hq]
  modelCall n args := by rw [modelCall_stuck (isModel_of_empty hp n), modelCall_stuck (isModel_of_empty hq n)]

/-- One policy for the functions with a signature, from the policy tables of the two programs. -/
theorem Carried.samePolicy {p q : Prog} {sigs : List (String × Sig)} {xs ys : Array (String × TickPolicy)}
    (h : Carried p q sigs sigs) (hp : p.tickPolicies = xs) (hq : q.tickPolicies = ys)
    (ht : (xs.toList.all fun e => !(sigs.map (·.1)).contains e.1 || ys.toList.contains e) = true) :
    SamePolicy p q (sigs.map (·.1)) :=
  samePolicy_of_lookup hp hq (fun n hn => by
    obtain ⟨⟨n, s⟩, hs, rfl⟩ := List.mem_map.1 hn
    obtain ⟨f, _, _, hf, _⟩ := h.get hs
    exact ⟨f, hf⟩) ht

/-- **The statement of a certificate** about a function whose values are carried as bytes. The run `x` of the exported
function is stuck, does not terminate, is illegal or `.unspecified`, and nothing is said of the generated definition's run `y`; or the two end
alike: with one error, or with one memory and one value, which `y` gives as its bytes where `s` is a shape. -/
def EndsAlike (s : Option Shape) (x y : Result (Value × Zig.Mem)) : Prop :=
  DefR (fun p q => HeldAs s p.1 q.1 ∧ p.2 = q.2) x y

/-- The run before the step, that of the canonical program after it, and the generated definition's. -/
theorem EndsAlike.of_run {s : Option Shape} {r : Rel} {x y z : MemM Value} (h : x ≾[HeldAs s] y) (hr : RlM r y z)
    {m : Zig.Mem} {w : Result (Value × Zig.Mem)} (hw : z.run m ⊑ w) : EndsAlike s (x.run m) w := by
  have h := h m
  have hr := RlM.ub_at (hr.mono (s := .ub) (by cases r <;> rfl)) m
  unfold EndsAlike
  unfold DefR at h ⊢
  rcases hr with hr | hr
  · rw [hr] at h
    generalize (x.run m).run = o at h
    cases h with
    | stuck => exact .stuck
    | illegal => exact .illegal
    | unspecified => exact .unspecified
    | error => exact .illegal
  · have hw : FlatOrder.rel (b := none) (y.run m).run w.run := PartialOrder.rel_trans hr hw
    generalize (x.run m).run = o at h
    generalize (y.run m).run = o' at h hw
    generalize w.run = o'' at hw
    cases hw with
    | refl => exact h
    | bot =>
      cases h with
      | stuck => exact .stuck
      | illegal => exact .illegal
      | unspecified => exact .unspecified

end Retype

end Air2Lean.Sem
