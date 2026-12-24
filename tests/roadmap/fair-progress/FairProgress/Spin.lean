import ZigLean.Conc.Fair

/-!
# `Sched.progress` without one of its conditions

The program is `spinMain` (`ZigLean/Conc/Fair.lean`): two threads that yield forever. It has no
result (`spin_never`), so every variant of the progress theorem that applies to it is false. Each
`*_needed` theorem drops one condition and gives the potential and the due threads that then meet
all the others. `full` is the statement with every condition.
-/

namespace Zig
namespace Sched
namespace SpinCx

theorem go_spin_none (o : Nat → Nat) : ∀ g a b M st tr, g ≤ a + 1 → g ≤ b + 1 →
    (go spinEnv spinDispatch o g (spinState a b M st tr)).1 = none := by
  intro g
  induction g with
  | zero => intros; rfl
  | succ g ih =>
    intro a b M st tr ha hb
    rw [go_succ]
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · rcases Nat.mod_two_eq_zero_or_one (o st) with h | h
      · cases a <;> simp [next, nextWith, spinState, State.ready, State.choose, canGo, turnTrace, settle,
          spin, h, go, outOf]
      · cases b <;> simp [next, nextWith, spinState, State.ready, State.choose, canGo, turnTrace, settle,
          spin, h, go, outOf]
    · obtain ⟨a', b', M', ha', hb', hn⟩ := next_spin o g a b M st tr (by omega) (by omega) hg
      rw [hn]
      exact ih a' b' M' (st + 1) (tr.push 2) ha' hb'

theorem next_start (o : Nat → Nat) (n : Nat) :
    ∃ M tr, next spinEnv spinDispatch o (n + 1) (spinStart (n + 1)) =
      .inl (0, spinState n (n + 1) M 1 tr) := by
  obtain ⟨M, tr, h⟩ := stateAt_one o n
  refine ⟨M, tr, ?_⟩
  simp only [stateAt] at h
  cases hn : next spinEnv spinDispatch o (n + 1) (spinStart (n + 1)) with
  | inr r => rw [hn] at h; cases h
  | inl x =>
    obtain ⟨t, s⟩ := x
    rw [hn] at h
    have hp := next_pick hn
    have : (spinStart (n + 1)).pick o = some 0 := by
      show (#[0] : Array ThreadId)[o 0 % 1]? = some 0
      rw [Nat.mod_one]; rfl
    rw [this] at hp
    cases hp; cases h; rfl

/-- **The spinning program has no result**, for every oracle and every fuel. -/
theorem spin_never (o : Nat → Nat) (F : Nat) :
    (run spinEnv spinDispatch F o (spinMain : ConcM Unit Unit) {}).run = none := by
  show (runTrace spinEnv spinDispatch F o (spinMain : ConcM Unit Unit) {}).1 = none
  match F with
  | 0 => rfl
  | 1 =>
    rw [runTrace_of_start (start_spin 0), go_succ]
    have hr : (spinStart 0).ready = #[0] := rfl
    simp only [next, nextWith, hr]
    simp [spinStart, State.choose, turnTrace, State.spawnOutcome, State.onMem, Thread.fork,
      Thread.forkWith, settle, spin, Nat.mod_one, outOf, go]
    all_goals rfl
  | n + 2 =>
    rw [runTrace_of_start (start_spin (n + 1)), go_succ]
    obtain ⟨M, tr, h⟩ := next_start o n
    rw [h]
    exact go_spin_none o _ _ _ _ _ _ (by omega) (by omega)

/-- `Sched.progress` for the spinning program, with `R` in place of `Sched.Falls`, without the
fairness premise if `fair = false` and without readiness of the due threads if `rdy = false`. -/
def ProgressWith (fair rdy : Bool)
    (R : ThreadId → Nat → (ThreadId → Prop) → Nat → (ThreadId → Prop) → Prop) : Prop :=
  ∀ (o : Nat → Nat) (I : Nat → Nat → Nat → (ThreadId → Prop) → State Unit Unit → Prop) (a0 : Nat),
    (fair = true → WeakFair spinEnv spinDispatch (spinMain : ConcM Unit Unit) {} o) →
    (∀ F, 1 ≤ F → match start (spinMain : ConcM Unit Unit) {} F with
      | some s => ∃ a D, a ≤ a0 ∧ I F F a D s
      | none => (runTrace spinEnv spinDispatch F o (spinMain : ConcM Unit Unit) {}).1 ≠ none) →
    (rdy = true → ∀ {F f a D s u}, I F f a D s → D u → u ∈ s.ready ∧ u + f ≤ F) →
    (∀ {F f a D s}, I F (f + 1) a D s → 1 ≤ f → match next spinEnv spinDispatch o f s with
      | .inl (t, s') => ∃ a' D', I F f a' D' s' ∧ R t a D a' D'
      | .inr r => r.1 ≠ none) →
    ∃ bound, ∀ F, bound ≤ F → (run spinEnv spinDispatch F o (spinMain : ConcM Unit Unit) {}).run ≠ none

/-- The full statement holds (`Sched.progress`). -/
theorem full : ProgressWith true true Falls := by
  intro o I a0 hf hs hr hn
  exact progress (hf rfl) I a0 (fun F hF => by have := hs F hF; split at this <;> simp_all)
    (hr rfl) (fun hI hf1 => by have := hn hI hf1; split at this <;> simp_all)

/-- The invariant of the refutations: potential `1`, due threads `Df step`. -/
def I (Df : Nat → ThreadId → Prop) (F f a : Nat) (D : ThreadId → Prop) (s : State Unit Unit) : Prop :=
  a = 1 ∧ D = Df s.step ∧ ((∃ n, F = n + 1 ∧ f = F ∧ s = spinStart n) ∨
    ∃ a b M st tr, s = spinState a b M (st + 1) tr ∧ f ≤ a + 1 ∧ f ≤ b + 1 ∧ f < F)

set_option maxHeartbeats 1000000 in
theorem refute {fair rdy : Bool}
    {R : ThreadId → Nat → (ThreadId → Prop) → Nat → (ThreadId → Prop) → Prop}
    (o : Nat → Nat) (Df : Nat → ThreadId → Prop)
    (hf : fair = true → WeakFair spinEnv spinDispatch (spinMain : ConcM Unit Unit) {} o)
    (hr : rdy = true → (∀ u, Df 0 u → u = 0) ∧ ∀ st u, Df (st + 1) u → u ≤ 1)
    (h0 : R 0 1 (Df 0) 1 (Df 1))
    (h1 : ∀ st, R (o (st + 1) % 2) 1 (Df (st + 1)) 1 (Df (st + 2))) : ¬ ProgressWith fair rdy R := by
  intro h
  obtain ⟨B, hB⟩ := h o (I Df) 1 hf
    (fun F hF => by
      obtain ⟨n, rfl⟩ : ∃ n, F = n + 1 := ⟨F - 1, by omega⟩
      rw [start_spin]
      exact ⟨1, _, Nat.le_refl _, rfl, rfl, .inl ⟨n, rfl, rfl, rfl⟩⟩)
    (fun hrd {F f a D s u} hI hu => by
      obtain ⟨-, rfl, ⟨n, rfl, rfl, rfl⟩ | ⟨a, b, M, st, tr, rfl, -, -, hlt⟩⟩ := hI
      · obtain rfl := (hr hrd).1 u hu
        exact ⟨show (0 : ThreadId) ∈ (#[0] : Array ThreadId) from Array.mem_singleton.mpr rfl, Nat.le_of_eq (Nat.zero_add _)⟩
      · have := (hr hrd).2 st u hu
        have hu2 : u = 0 ∨ u = 1 := by unfold ThreadId at *; omega
        exact ⟨by rw [spinState_ready]; exact Array.mem_def.mpr (by rcases hu2 with rfl | rfl <;> simp),
          by unfold ThreadId at *; omega⟩)
    (fun {F f a D s} hI hf1 => by
      obtain ⟨rfl, rfl, ⟨n, rfl, hfn, rfl⟩ | ⟨a, b, M, st, tr, rfl, ha, hb, hlt⟩⟩ := hI
      · obtain rfl : f = n := by omega
        obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
        obtain ⟨M, tr, hn⟩ := next_start o k
        rw [hn]
        refine ⟨1, Df 1, ⟨rfl, ?_, .inr ⟨k, k + 1, M, 0, tr, rfl, by omega, by omega, by omega⟩⟩, h0⟩
        simp only [spinState]
      · obtain ⟨a', b', M', ha', hb', hn⟩ := next_spin o f a b M (st + 1) tr (by omega) (by omega) hf1
        rw [hn]
        refine ⟨1, Df (st + 2), ⟨rfl, ?_, .inr ⟨a', b', M', st + 1, _, rfl, ha', hb', by omega⟩⟩, h1 st⟩
        simp only [spinState])
  exact hB B (Nat.le_refl _) (spin_never o B)

/-- Without fairness: `main` always runs, the other thread stays due and never runs. -/
theorem fairness_needed : ¬ ProgressWith false true Falls :=
  refute (fun _ => 0) (fun st u => st ≠ 0 ∧ u = 1) (fun h => by cases h)
    (fun _ => ⟨fun _ h => absurd rfl h.1, fun _ _ h => by rw [h.2]; exact Nat.le_refl _⟩)
    (.inr ⟨rfl, fun h => h.1 rfl, fun _ h => absurd rfl h.1, 1, by simp⟩)
    (fun st => .inr ⟨rfl, fun h => by simp at h, fun _ h => ⟨by omega, h.2⟩, 1, by simp⟩)

/-- Without "a due thread can go on": a due thread that does not exist excuses every turn. -/
theorem readiness_needed : ¬ ProgressWith true false Falls :=
  refute roundRobin (fun _ u => u = 5) (fun _ => roundRobin_weakFair) (fun h => by cases h)
    (.inr ⟨rfl, by simp, fun _ h => h, 5, rfl⟩)
    (fun st => .inr ⟨rfl, by unfold roundRobin ThreadId at *; omega, fun _ h => h, 5, rfl⟩)

/-- Without "a due thread pays" (each thread is excused because the other one has not ended,
the excuse without levels): both threads wait for each other forever. -/
theorem payment_needed : ¬ ProgressWith true true
    (fun _ a D a' D' => a' < a ∨ a' = a ∧ (∀ u, D u → D' u) ∧ ∃ u, D' u) :=
  refute roundRobin (fun st u => u = 0 ∨ st ≠ 0 ∧ u = 1) (fun _ => roundRobin_weakFair)
    (fun _ => ⟨fun _ h => h.elim id fun h => absurd rfl h.1,
      fun _ _ h => by unfold ThreadId at *; omega⟩)
    (.inr ⟨rfl, fun _ h => h.elim .inl fun h => absurd rfl h.1, 0, .inl rfl⟩)
    (fun st => .inr ⟨rfl, fun _ h => h.imp id fun h => ⟨by omega, h.2⟩, 0, .inl rfl⟩)

/-- Without "due threads stay due": the duty moves to the thread that does not run next. -/
theorem persistence_needed : ¬ ProgressWith true true
    (fun t a D a' D' => a' < a ∨ a' = a ∧ ¬ D t ∧ ∃ u, D' u) :=
  refute roundRobin (fun st u => st ≠ 0 ∧ u = (st + 1) % 2) (fun _ => roundRobin_weakFair)
    (fun _ => ⟨fun _ h => absurd rfl h.1, fun _ _ h => by unfold ThreadId at *; omega⟩)
    (.inr ⟨rfl, fun h => h.1 rfl, 0, by simp⟩)
    (fun st => .inr ⟨rfl, fun h => by unfold roundRobin ThreadId at *; omega, (st + 2 + 1) % 2, by simp⟩)

/-- Without "some thread is due" (a token of the waiting thread alone excuses its turn). -/
theorem someone_needed : ¬ ProgressWith true true
    (fun t a D a' D' => a' < a ∨ a' = a ∧ ¬ D t ∧ ∀ u, D u → D' u) :=
  refute roundRobin (fun _ _ => False) (fun _ => roundRobin_weakFair)
    (fun _ => ⟨fun _ h => h.elim, fun _ _ h => h.elim⟩)
    (.inr ⟨rfl, id, fun _ h => h⟩) (fun _ => .inr ⟨rfl, id, fun _ h => h⟩)


end SpinCx
end Sched
end Zig
