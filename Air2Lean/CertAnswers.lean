import Air2Lean.PolicyEval
import Air2Lean.Sem

/-!
# The generated definitions of a certificate as a call oracle

A certificate answers the calls of its functions with an oracle that has the generated definition of each name (`gen`,
`genC`). As one `match` on the name, its equations take time that grows faster than the square of the number of names.
Here it is a list (`answer`), whose names one evaluation finds to be different (`names_of`); the equation of a name is
then its place in the list (`answer_at`), and what holds of all names is a proof for each item (`Arms`).
-/

/-- The equations of a certificate's oracles, for the names that it calls. -/
register_simp_attr air_gen

namespace Air2Lean.Sem

variable {β : Type}

/-- The oracle with a definition for each name of a list, and `other` for any other name. -/
def answer (other : String → List Value → β) : List (String × (List Value → β)) → String → List Value → β
  | [], name => other name
  | (n, x) :: arms, name => if name = n then x else answer other arms name

/-- No name is twice in the list or has a number of `acc`. -/
def distinctNames (acc : List Nat) : List String → Bool
  | [] => true
  | s :: ss => Eval.forceNat (Eval.nameCode s) fun c => !acc.any (Nat.beq c) && distinctNames (c :: acc) ss

theorem names_of_acc : ∀ {ss : List String} {acc : List Nat}, distinctNames acc ss = true →
    ss.Nodup ∧ ∀ s ∈ ss, Eval.nameCode s ∉ acc
  | [], _, _ => ⟨List.nodup_nil, nofun⟩
  | s :: ss, acc, h => by
    rw [distinctNames, Eval.forceNat_eq, Bool.and_eq_true, Bool.not_eq_true', ← Eval.nats_contains] at h
    have ⟨hn, hs⟩ := names_of_acc h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hm => hs s hm List.mem_cons_self, hn⟩, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact fun hx => Bool.noConfusion (h.1.symm.trans (List.contains_iff_mem.mpr hx))
    · exact fun hx => hs t ht (List.mem_cons_of_mem _ hx)

/-- The names of the list are different, from one evaluation in the kernel. -/
theorem names_of {arms : List (String × (List Value → β))} {names : List String} (hn : arms.map (·.1) = names)
    (h : distinctNames [] names = true) : (arms.map (·.1)).Nodup := hn ▸ (names_of_acc h).1

/-- The answer for the name at place `i`: no comparison of names. -/
theorem answer_at {other : String → List Value → β} {arms : List (String × (List Value → β))} (h : (arms.map (·.1)).Nodup)
    (i : Nat) {n : String} {x : List Value → β} (hi : arms[i]? = some (n, x)) (args : List Value) :
    answer other arms n args = x args := by
  induction arms generalizing i with
  | nil => simp at hi
  | cons a arms ih =>
    rw [List.map_cons, List.nodup_cons] at h
    cases i with
    | zero => cases hi; rw [answer, ite_eq_left rfl]
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      have : n ≠ a.1 := fun he => h.1 (he ▸ List.mem_map_of_mem (f := (·.1)) (List.mem_of_getElem? hi))
      rw [answer, ite_eq_right this, ih h.2 i hi]

/-- `P` holds of each name of the list with its definition. -/
def Arms (P : String → (List Value → β) → Prop) : List (String × (List Value → β)) → Prop
  | [] => True
  | (n, x) :: arms => P n x ∧ Arms P arms

theorem answer_of {P : String → (List Value → β) → Prop} {other : String → List Value → β} (name : String)
    (ho : P name (other name)) : ∀ {arms : List (String × (List Value → β))}, Arms P arms → P name (answer other arms name)
  | [], _ => ho
  | (n, x) :: arms, h => by
    rw [answer]
    split
    · next he => exact he ▸ h.1
    · exact answer_of name ho h.2

end Air2Lean.Sem
