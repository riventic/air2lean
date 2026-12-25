import ZigLean.Sep.Fsym.AutoAll

/-!
# A return split on what its postcondition or an update leaves undecided

A registered update (`@[fsym_upd]`) is planned against the whole postcondition, with its hypotheses to prove. Where
it serves only some cases of an undecided `if` or `match` of the postcondition, or only the case in which its
hypotheses hold, `fsym` splits the return and tries the updates again in each case (`docs/proof-automation.md`
§Registered updates, ledger #update-before-post-if). Here a small family, a grant within a slot of 16 bytes: it
grows, shrinks, and changes its length either way.
-/

namespace SepAuto.PostSplit

open Zig Zig.FAssn

/-- A grant of `n` bytes within its slot. -/
@[fsym_atom] def Held (n : Nat) : FAssn := fun r => (⟪n ≤ 16⟫ ⋆ emp) r

/-- The `n` bytes that a growth adds. -/
@[fsym_atom] def Added (n : Nat) : FAssn := fun r => (⟪0 ≤ n⟫ ⋆ emp) r

/-- A grant of `n` bytes that had `len`. -/
@[fsym_atom] def Moved (len n : Nat) : FAssn := fun r => (⟪len ≤ 16 ∧ n ≤ 16⟫ ⋆ emp) r

/-- A grant that the caller marked. -/
@[fsym_atom] def Marked (n : Nat) : FAssn := fun r => (⟪n ≤ 16⟫ ⋆ emp) r

@[fsym_upd] theorem grow {len n : Nat} (_h : len < n) (hz : n ≤ 16) : EUpd (Held len) (Held n ⋆ Added (n - len)) :=
  EUpd.of_imp fun _ x => sep_mono_right (fun _ y => sep_lift.mpr ⟨Nat.zero_le (n - len), y⟩)
    (sep_emp.mpr (sep_lift.mpr ⟨hz, (sep_lift.mp x).2⟩))

@[fsym_upd] theorem move_up {len n : Nat} (_h : len ≤ n) (hz : n ≤ 16) : EUpd (Held len) (Moved len n) :=
  EUpd.of_imp fun _ x => have ⟨a, e⟩ := sep_lift.mp x; sep_lift.mpr ⟨⟨a, hz⟩, e⟩

@[fsym_upd] theorem move_down {len n : Nat} (h : n ≤ len) : EUpd (Held len) (Moved len n) :=
  EUpd.of_imp fun _ x => have ⟨a, e⟩ := sep_lift.mp x; sep_lift.mpr ⟨⟨a, Nat.le_trans h a⟩, e⟩

@[fsym_upd] theorem mark {len : Nat} : EUpd (Held len) (Marked len) := EUpd.of_imp fun _ x => x

/-! ## Accepted -/

/-- No update is needed: the planner's own split. -/
theorem no_update (len n : Nat) :
    FTotalTriple (Held len) (pure ()) (fun _ => if len < n then Held len ⋆ ⟪len ≤ n⟫ else ⟪n ≤ len⟫ ⋆ Held len) := by
  fsym

/-- An update serves the first case only. -/
theorem one_case (len n : Nat) (hz : n ≤ 16) :
    FTotalTriple (Held len) (pure ())
      (fun _ => if len < n then Held n ⋆ Added (n - len) else Held len) := by
  fsym

/-- … also through the thread's logic. -/
theorem one_case_thread (len n : Nat) (hz : n ≤ 16) :
    FTTotalTriple (Held len) (pure ())
      (fun _ => if len < n then Held n ⋆ Added (n - len) else Held len) := by
  fsym

/-- The atom that the update gives is under a definition that opens only in its case. -/
def Grown (len n : Nat) : FAssn := Held n ⋆ Added (n - len)

theorem under_def (len n : Nat) (hz : n ≤ 16) :
    FTotalTriple (Held len) (pure ()) (fun _ => if len < n then Grown len n else Held len) := by
  fsym

/-- An `if` in a case of another: three cases, two updates. -/
theorem nested (len n a : Nat) (hz : n ≤ 16) :
    FTotalTriple (Held len) (pure ())
      (fun _ => if len < n then Held n ⋆ Added (n - len) else if a < 3 then Marked len else Held len) := by
  fsym

/-- A `match` of the postcondition on a local. -/
theorem by_match (len : Nat) (o : Option Nat) :
    FTotalTriple (Held len) (pure ())
      (fun _ => match o with | none => Held len | some _ => Marked len) := by
  fsym

/-- The postcondition has no `if`: each update's hypothesis holds in one case. -/
theorem by_hypothesis (len n : Nat) (hz : n ≤ 16) :
    FTotalTriple (Held len) (pure ()) (fun _ => Moved len n) := by
  fsym

/-- An `if` of the postcondition, and in one of its cases the updates' hypotheses. -/
theorem both (len n a : Nat) (hz : n ≤ 16) :
    FTotalTriple (Held len) (pure ()) (fun _ => if a < 3 then Moved len n else Marked len) := by
  fsym

/-! ## Rejected -/

/-- With an update, a fact of its case that does not hold: the goal left is that case, and it names the fact. -/
example (len n x y : Nat) (h : len < n → EUpd (Held len)
      (if len < n then Held n ⋆ (Added (n - len) ⋆ ⟪x < y⟫) else Held len)) :
    FTotalTriple (Held len) (pure ())
      (fun _ => if len < n then Held n ⋆ (Added (n - len) ⋆ ⟪x < y⟫) else Held len) := by
  fsym
  guard_hyp hc : len < n
  guard_target =ₛ EUpd (Held len) (if len < n then Held n ⋆ (Added (n - len) ⋆ ⟪x < y⟫) else Held len)
  exact h hc

/-- Without an update the fact itself is the goal, in its case. -/
example (len n x y : Nat) (h : Unit → x < y) :
    FTotalTriple (Held len) (pure ()) (fun _ => if len < n then Held len ⋆ ⟪x < y⟫ else Held len) := by
  fsym
  guard_hyp hc : len < n
  guard_target =ₛ x < y
  exact h ()

/-- Only one case of the update's hypothesis has an update (the slot is too small for the growth). The return is
left whole. -/
example (len n : Nat) (h : EUpd (Held len) (Moved len n)) : FTotalTriple (Held len) (pure ()) (fun _ => Moved len n) := by
  fail_if_success
    fsym
    done
  fsym
  guard_target =ₛ EUpd (Held len) (Moved len n)
  exact h

set_option linter.unusedVariables false in
/-- The second case asks for a grant that no update gives. -/
example (len n : Nat) (hz : n ≤ 16) : True := by
  fail_if_success
    have : FTotalTriple (Held len) (pure ())
        (fun _ => if len < n then Held n ⋆ Added (n - len) else Added len ⋆ Held n) := by
      fsym
      done
  trivial

end SepAuto.PostSplit
