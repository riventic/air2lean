import FairGate.Starve

/-!
# Deadlock, starvation and divergence are three properties

Each says why a program gives no value, and each needs a different remedy:

* `Deadlocks`: under some fair schedule no thread can go on. The run ends with `.deadlock`, a safety
  error that a strict proof excludes for every schedule.
* `Starves`: some schedule never picks a thread that could go on, and every fair one ends. SCH-01
  excludes it.
* `Diverges`: no schedule, fair or not, gives a result. A thread goes on forever; only a turn cost or a
  loop variant excludes it.

No program has two of them (`kinds_exclusive`), and each has an example: `mutexCounter` without its
unlock (`noUnlock_deadlocks`), `mutexCounter` itself (`counter_kind`) and one thread that spins
(`spin_diverges`). A run without a result for one fuel, `none`, is none of the three: it says only that
the fuel was too small.
-/

namespace Zig.FairGate
open Zig Zig.Conc Zig.Sched Sync

variable {Tgt α : Type}

/-- Some weakly fair schedule ends in a deadlock. -/
def Deadlocks (dispatch : Tgt → ConcM Tgt Unit) (main : ConcM Tgt α) (m : Mem) : Prop :=
  ∃ o, WeakFair env dispatch main m o ∧
    ∃ B, ∀ F, B ≤ F → (run env dispatch F o main m).run = some (.error .deadlock)

/-- Some schedule gives no result, and every weakly fair one (there is one) gives a result that is no
deadlock. -/
def Starves (dispatch : Tgt → ConcM Tgt Unit) (main : ConcM Tgt α) (m : Mem) : Prop :=
  (∃ o B, ∀ F, B ≤ F → (run env dispatch F o main m).run = none) ∧
    (∃ o, WeakFair env dispatch main m o) ∧
    ∀ o, WeakFair env dispatch main m o → ∃ B, ∀ F, B ≤ F →
      ∃ r, (run env dispatch F o main m).run = some r ∧ r ≠ .error .deadlock

/-- No schedule gives a result, for any fuel. -/
def Diverges (dispatch : Tgt → ConcM Tgt Unit) (main : ConcM Tgt α) (m : Mem) : Prop :=
  ∀ o F, (run env dispatch F o main m).run = none

/-- **No program has two of the three properties.** -/
theorem kinds_exclusive {dispatch : Tgt → ConcM Tgt Unit} {main : ConcM Tgt α} {m : Mem} :
    ¬ (Deadlocks dispatch main m ∧ Starves dispatch main m) ∧
      ¬ (Deadlocks dispatch main m ∧ Diverges dispatch main m) ∧
      ¬ (Starves dispatch main m ∧ Diverges dispatch main m) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨o, ho, B, hB⟩, -, -, h⟩
    obtain ⟨B', hB'⟩ := h o ho
    obtain ⟨r, hr, hne⟩ := hB' (B + B') (Nat.le_add_left _ _)
    rw [hB _ (Nat.le_add_right _ _)] at hr
    cases hr
    exact hne rfl
  · rintro ⟨⟨o, -, B, hB⟩, h⟩
    have := hB B (Nat.le_refl _)
    rw [h] at this
    cases this
  · rintro ⟨⟨-, ⟨o, ho⟩, h⟩, hd⟩
    obtain ⟨B, hB⟩ := h o ho
    obtain ⟨r, hr, -⟩ := hB B (Nat.le_refl _)
    rw [hd] at hr
    cases hr

/-- **Deadlock**: the counter that never unlocks. -/
theorem noUnlock_deadlocks : Deadlocks (counterDispatch noUnlock) (counterWith noUnlock) m0 := by
  have h (F : Nat) (hF : 60 ≤ F) := (Nat.exists_eq_add_of_le' hF).elim fun k hk =>
    hk ▸ noUnlock_ends k
  exact ⟨fun _ => 0, Ends.weakFair fun F hF => (h F hF).1, 60, fun F hF => (h F hF).2⟩

/-- **Starvation**: the counter gives nothing under `starve`, and ends under every weakly fair schedule. -/
theorem counter_kind : Starves dispatch (mutexCounter ⟨⟩) m0 := by
  refine ⟨⟨starve, 60, counter_starves⟩, ⟨early, early_weakFair⟩, fun o ho => ?_⟩
  obtain ⟨B, hB⟩ := MutexCounter.mutexCounter_returns env rfl ⟨⟩ o ho
  refine ⟨B, fun F hF => ?_⟩
  obtain ⟨r, hr, h⟩ := hB F hF
  refine ⟨r, hr, ?_⟩
  rcases h with ⟨_, rfl⟩ | rfl <;> nofun

theorem spin_noRet {E : Error → Prop} {o : Nat → Nat} : ∀ (n i : Nat) (m : Mem),
    NoRet E o 0 (fun _ => True) i (spin n m)
  | 0, _, _ => .out
  | n + 1, _, _ => .sync trivial rfl (spin_noRet n _ _)

/-- From the start one thread that spins never returns, and no other thread is ready. -/
theorem spin_start (E : Error → Prop) (o : Nat → Nat) (F : Nat) (hF : 1 ≤ F) :
    ∃ s, turnState env spinDispatch o (spin : ConcM Unit Unit) m0 F 0 = some s ∧
      s.Stuck E o 0 (fun _ => True) ∧ ∀ s', s.SameBut 0 s' → ∀ u ∈ s'.ready, u = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hF
  refine ⟨_, rfl, .inl ⟨rfl, _, rfl, .sync trivial rfl (spin_noRet n _ _)⟩, fun s' hb u hu => ?_⟩
  obtain ⟨op, hop, -⟩ := ready_iff.mp hu
  refine Classical.byContradiction fun h0 => ?_
  rw [hb.op u h0] at hop
  unfold State.opOf at hop
  rw [ite_eq_right h0] at hop
  cases hop

/-- **Divergence**: one thread that spins gives nothing under any schedule. -/
theorem spin_diverges : Diverges spinDispatch (spin : ConcM Unit Unit) m0 := by
  intro o F
  match F with
  | 0 => rfl
  | F + 1 =>
    cases h : (run env spinDispatch (F + 1) o (spin : ConcM Unit Unit) m0).run with
    | none => rfl
    | some r =>
      have hv := favored_noValue (E := fun _ => False) (B := 1) (fun F hF =>
        (spin_start _ o F hF).imp fun s ⟨hs, hr, h⟩ =>
          ⟨hs, hr, fun s' hb _ hu => ready_only hu (h s' hb) _⟩) (F + 1) (Nat.le_add_left _ _)
      exact (hv r h).choose_spec.1.elim

/-- The thread is picked at every turn: every schedule of it is weakly fair. -/
theorem spin_weakFair (o : Nat → Nat) : WeakFair env spinDispatch (spin : ConcM Unit Unit) m0 o :=
  alone_weakFair fun F hF => (spin_start _ o F hF).imp fun _ ⟨hs, hr, h⟩ =>
    ⟨hs, hr, fun _ _ => h _ ⟨rfl, rfl, fun _ _ => rfl, Nat.le_refl _⟩⟩

end Zig.FairGate
