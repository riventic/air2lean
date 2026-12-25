import ZigLean.Conc.Fair
import ZigLean.Conc.Total

/-!
# A thread that runs alone and never returns

`main` stops only at picks, whatever it reads, while every other thread sleeps at a futex or has
ended (`Alone`). Then every oracle that takes option 1 from there on is weakly fair (`weakFair`):
`main` is the only thread that is ready, and it is picked at every turn. No fuel gives a value
(`never`). So no completion theorem under SCH-01 holds of such a program (`not_returns`).
`Ends.weakFair` is the other way to a weakly fair oracle: the run ends.
-/

namespace Zig.FairGate
open Zig Zig.Sched

variable {Tgt α β γ : Type}

/-- The answer that an oracle with the value 1 gives to a pick among `n` options. -/
def one (n : Nat) : Nat := if n = 0 then 0 else 1 % n

/-- A run that never gives a value while the memory satisfies `J` at every stop and every pick is
answered by `one`: it stops at picks only, and may end in an error. -/
inductive NoRet (J : Mem → Prop) : {n : Nat} → CoN Tgt β n → Prop
  | out {n : Nat} : NoRet J (.leaf (n := n) none)
  | err {n : Nat} (e : Error) : NoRet J (.leaf (n := n) (some (.error e)))
  | pick {n : Nat} {count : Mem → Nat} {m : Mem} {k : Nat → Mem → CoN Tgt β n} (hm : J m)
      (h : ∀ m, J m → NoRet J (k (one (count m)) m)) : NoRet J (.sync (.pick count) m k)

theorem NoRet.bind {J : Mem → Prop} {n : Nat} {x : CoN Tgt β n} (h : NoRet J x)
    (f : β → (k : Nat) → CoN Tgt γ k) : NoRet J (x.bind f) := by
  induction h with
  | out => exact .out
  | err e => exact .err e
  | pick hm _ ih => exact .pick hm ih

/-- The run stops at a pick with memory `m₁`, and never gives a value from there. -/
def Stops (J : Mem → Prop) {n : Nat} (m₁ : Mem) (x : CoN Tgt β n) : Prop :=
  match x with
  | .leaf _ => False
  | .sync op m k => m = m₁ ∧ match op, k with
    | .pick count, k => ∀ m, J m → NoRet J (k (one (count m)) m)
    | _, _ => False

theorem Stops.noRet {J : Mem → Prop} {n : Nat} {m₁ : Mem} {x : CoN Tgt β n} (h : Stops J m₁ x)
    (hm : J m₁) : NoRet J x := by
  cases x with
  | leaf => exact h.elim
  | sync op m k =>
    obtain ⟨rfl, h⟩ := h
    cases op <;> first | exact .pick hm h | exact h.elim

theorem Stops.bind {J : Mem → Prop} {n : Nat} {m₁ : Mem} {x : CoN Tgt β n} (h : Stops J m₁ x)
    (f : β → (k : Nat) → CoN Tgt γ k) : Stops J m₁ (x.bind f) := by
  cases x with
  | leaf => exact h.elim
  | sync op m k =>
    obtain ⟨rfl, h⟩ := h
    cases op <;> first | exact ⟨rfl, fun m hm => (h m hm).bind f⟩ | exact h.elim

/-- The threads other than `main` sleep at a futex (those of `ws` wait) or have ended. -/
def asleep (ws : Array ThreadId) (kids : Array (TS Tgt Unit)) : Bool :=
  kids.zipIdx.all fun (ts, i) => match ts with
    | .paused ⟨_, .wait .., _⟩ => ws.any (· == i + 1)
    | .paused _ => false
    | .done => true

/-- `main` runs alone and never returns: the state of the loop. -/
structure Alone (J : Mem → Prop) (ws : Array ThreadId) (N : Nat) (s : State Tgt α) :
    Prop where
  main : ∃ d count k, s.main = .paused ⟨d, .pick count, k⟩ ∧
    ∀ m, J m → NoRet J (k (one (count m)) m)
  mem : J s.mem
  kids : asleep ws s.kids = true
  step : N ≤ s.step + 1

variable {J : Mem → Prop} {ws : Array ThreadId} {N : Nat} {env : Env}
  {dispatch : Tgt → ConcM Tgt Unit} {o : Nat → Nat} {main : ConcM Tgt α} {m0 : Mem}

theorem Alone.ready (hw : ∀ m, J m → m.waiters.map (·.1) = ws) {s : State Tgt α} (h : Alone J ws N s) :
    s.ready = #[0] := by
  obtain ⟨d, count, k, hm, -⟩ := h.main
  have hk : (s.kids.zipIdx.filterMap fun (ts, i) => match ts with
      | .paused p => if canGo s (i + 1) p.op then some (i + 1) else none
      | .done => none) = #[] := by
    rw [Array.filterMap_eq_empty_iff]
    rintro ⟨ts, i⟩ hts
    have := Array.all_eq_true'.mp h.kids _ hts
    revert this
    rcases ts with ⟨_, op, _⟩ | _
    · cases op
      case wait =>
        intro hts
        have : (s.mem.waiters.map (·.1)).any (· == i + 1) = true := by rw [hw _ h.mem]; exact hts
        rw [Array.any_map] at this
        have : s.mem.waiters.any (·.1 == i + 1) = true := this
        simp [canGo, this]
      all_goals simp
    · simp
  have h0 : (match s.main with | .paused p => if canGo s 0 p.op then #[0] else #[] | .done => #[]) =
      (#[0] : Array ThreadId) := by rw [hm]; rfl
  exact (congr (congrArg HAppend.hAppend h0) hk).trans rfl

/-- One turn from the loop: the loop again, or an end without a value. -/
theorem Alone.next (hw : ∀ m, J m → m.waiters.map (·.1) = ws) (hc : ∀ m, J m → m.current = 0)
    (ho : ∀ i, N ≤ i → o i = 1) {s : State Tgt α} (h : Alone J ws N s) (f : Nat) :
    (∃ s', next env dispatch o f s = .inl (0, s') ∧ Alone J ws N s') ∨
      ∃ r, next env dispatch o f s = .inr r ∧ ∀ v, r.1 ≠ some (.ok v) := by
  have hr := h.ready hw
  obtain ⟨d, count, k, hm, hk⟩ := h.main
  obtain ⟨sm, kids, mem, step, trace⟩ := s
  have hmem := h.mem
  have hkids := h.kids
  have hstep := h.step
  dsimp only at hm hmem hkids hstep
  subst hm
  have hcur : ({ mem with current := 0 } : Mem) = mem := by rw [← hc _ hmem]
  have h1 : o (step + 1) = 1 := ho _ (by omega)
  have hk1 := hk _ hmem
  simp only [Sched.next, nextWith, hr]
  simp only [State.choose, turnTrace, hcur, h1]
  simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add, Nat.mod_one,
    Array.isEmpty_iff, Array.getElem!_eq_getD]
  simp only [one] at hk1
  generalize htree : k (show Nat from if count mem = 0 then 0 else 1 % count mem) mem = tree at hk1
  cases hk1 with
  | out => right; simp [settle, outOf]
  | err e => right; simp [settle, outOf]
  | pick hm' hk' =>
    left
    simp [settle]
    exact ⟨⟨_, _, _, rfl, hk'⟩, hm', hkids, by simp only; omega⟩

theorem Alone.go (hw : ∀ m, J m → m.waiters.map (·.1) = ws) (hc : ∀ m, J m → m.current = 0)
    (ho : ∀ i, N ≤ i → o i = 1) : ∀ (f : Nat) {s : State Tgt α}, Alone J ws N s →
      ∀ v, (go env dispatch o f s).1 ≠ some (.ok v)
  | 0, _, _, v => by simp [Sched.go]
  | f + 1, s, h, v => by
    rw [go_succ]
    rcases h.next (env := env) (dispatch := dispatch) hw hc ho f with ⟨s', hn, h'⟩ | ⟨r, hn, hr⟩
    · rw [hn]; exact Alone.go hw hc ho f h' v
    · rw [hn]; exact hr v

/-- The turn before turn `j + 1`. -/
theorem stateAt_pred : ∀ {j fuel : Nat} {s s₂ : State Tgt α} {f : Nat},
    stateAt env dispatch o fuel s (j + 1) = some (f, s₂) →
    ∃ t s₁, stateAt env dispatch o fuel s j = some (f + 1, s₁) ∧
      next env dispatch o f s₁ = .inl (t, s₂)
  | _, 0, _, _, _, h => by simp [stateAt] at h
  | 0, fuel + 1, s, s₂, f, h => by
    simp only [stateAt] at h
    split at h
    · rename_i t s' hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨t, s, rfl, hn⟩
    · cases h
  | j + 1, fuel + 1, s, s₂, f, h => by
    simp only [stateAt] at h ⊢
    split at h
    · exact stateAt_pred h
    · cases h

theorem turnState_pred {F j : Nat} {s₂ : State Tgt α}
    (h : turnState env dispatch o main m0 F (j + 1) = some s₂) :
    ∃ f t s₁, turnState env dispatch o main m0 F j = some s₁ ∧
      next env dispatch o f s₁ = .inl (t, s₂) := by
  unfold turnState at h ⊢
  cases hs : start main m0 F with
  | none => rw [hs] at h; cases h
  | some s0 =>
    rw [hs] at h
    simp only [Option.bind_some] at h ⊢
    split at h
    · rename_i f s heq
      cases h
      obtain ⟨t, s₁, h1, hn⟩ := stateAt_pred heq
      exact ⟨f + 1, t, s₁, by rw [h1], hn⟩
    · cases h

/-- What the run needs: for every fuel from `B` on, turn `j` starts in the loop. -/
def Reaches (J : Mem → Prop) (ws : Array ThreadId) (N : Nat) (env : Env)
    (dispatch : Tgt → ConcM Tgt Unit) (o : Nat → Nat) (main : ConcM Tgt α) (m0 : Mem) (j B : Nat) :
    Prop :=
  ∀ F, B ≤ F → ∃ s, turnState env dispatch o main m0 F j = some s ∧ Alone J ws N s

section

variable (hw : ∀ m, J m → m.waiters.map (·.1) = ws) (hc : ∀ m, J m → m.current = 0)
  (ho : ∀ i, N ≤ i → o i = 1) {j B : Nat} (h : Reaches J ws N env dispatch o main m0 j B)

include hw hc ho h

theorem Reaches.from {F : Nat} (hF : B ≤ F) : ∀ {i : Nat} {s : State Tgt α},
    turnState env dispatch o main m0 F (j + i) = some s → Alone J ws N s
  | 0, s, hs => by
    obtain ⟨s', hs', ha⟩ := h F hF
    rw [show j + 0 = j from rfl, hs'] at hs
    cases hs; exact ha
  | i + 1, s, hs => by
    obtain ⟨f, t, s₁, h1, hn⟩ := turnState_pred hs
    rcases (Reaches.from hF h1).next (env := env) (dispatch := dispatch) hw hc ho f with
      ⟨s', hn', ha⟩ | ⟨r, hn', -⟩
    · rw [hn'] at hn; cases hn; exact ha
    · rw [hn'] at hn; cases hn

/-- **The oracle is weakly fair**: from turn `j` on only `main` is ready. -/
theorem Reaches.weakFair : WeakFair env dispatch main m0 o := by
  intro t i
  refine ⟨j + (i + B), fun F hr => ?_⟩
  obtain ⟨s, hs, ht⟩ := hr (j + (i + B)) (by omega) (Nat.le_refl _)
  have hF := turnState_lt hs
  have ha := (h.from hw hc ho (by omega) hs).ready hw
  refine ⟨_, by omega, Nat.le_refl _, s, hs, ?_⟩
  rw [ha] at ht
  obtain rfl : t = 0 := by simpa using ht
  simp [State.pick, ha, Nat.mod_one]

/-- **No fuel gives a value.** -/
theorem Reaches.never (F : Nat) (hF : B ≤ F) (v : α × Mem) :
    (run env dispatch F o main m0).run ≠ some (.ok v) := by
  obtain ⟨s, hs, ha⟩ := h F hF
  show (runTrace env dispatch F o main m0).1 ≠ _
  unfold turnState at hs
  cases h0 : start main m0 F with
  | none => rw [h0] at hs; cases hs
  | some s0 =>
    rw [h0] at hs
    simp only [Option.bind_some] at hs
    split at hs
    · rename_i f s' heq
      cases hs
      rw [runTrace_of_start h0, go_of_stateAt heq]
      exact ha.go hw hc ho _ v
    · cases hs

/-- **No completion under SCH-01.** -/
theorem Reaches.not_returns (Q : α → Mem → Prop) :
    ¬ Zig.Conc.Total.EventuallyReturnsUnder (WeakFair env dispatch main m0) env dispatch main m0 Q := by
  intro hr
  obtain ⟨b, hb⟩ := hr o (h.weakFair hw hc ho)
  obtain ⟨v, m', hv, -⟩ := hb (b + B) (Nat.le_add_right _ _)
  exact h.never hw hc ho _ (Nat.le_add_left _ _) _ hv

end

/-! ## Runs that end -/

/-- With enough fuel the run ends before turn `j`. -/
def Ends (env : Env) (dispatch : Tgt → ConcM Tgt Unit) (o : Nat → Nat) (main : ConcM Tgt α)
    (m0 : Mem) (j B : Nat) : Prop :=
  ∀ F, B ≤ F → turnState env dispatch o main m0 F j = none

/-- **Every oracle of a run that ends is weakly fair**: after its last turn nothing is ready. -/
theorem Ends.weakFair {j B : Nat} (h : Ends env dispatch o main m0 j B) :
    WeakFair env dispatch main m0 o := by
  have later : ∀ {F : Nat}, B ≤ F → ∀ i, turnState env dispatch o main m0 F (j + i) = none := by
    intro F hF i
    induction i with
    | zero => exact h F hF
    | succ i ih =>
      rcases hs : turnState env dispatch o main m0 F (j + (i + 1)) with _ | s
      · rfl
      · obtain ⟨_, _, s₁, h1, -⟩ := turnState_pred (j := j + i) hs
        rw [ih] at h1; cases h1
  intro t i
  refine ⟨j + (i + B), fun F hr => ?_⟩
  obtain ⟨s, hs, -⟩ := hr (j + (i + B)) (by omega) (Nat.le_refl _)
  have hF := turnState_lt hs
  rw [later (by omega)] at hs
  cases hs

end Zig.FairGate
