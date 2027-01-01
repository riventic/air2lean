import ZigLean.Sep.Fsym.AutoAll

/-!
# Sum laws of `fsym` (`@[fsym_plan]`, `docs/proof-automation.md` §Sum laws; engine ledger #T1)

For an atom `X n` of the postcondition whose head has a sum law (`credits_add`, `spent_add`, a
user's own), the planner joins the state's atoms of `X` and splits `X n` off: a step or a call
takes its credits from the credits held, and the receipts of the steps and calls are one sum.
Rejected: more credits than the state holds, the count of other arguments, and a second law of a
head (when the attribute is added; a statement that is neither kind of law: `Plan.lean`).
-/

namespace SepAuto.Sums

open Zig Zig.FAssn Zig.Auto

set_option linter.unusedVariables false

def two : MemM Unit := do
  Zig.tick
  Zig.tick

/-- Each step takes its credit from the two held; the two receipts are one sum (the ledger's
goal). -/
theorem two_credits (R : FAssn) :
    FTotalTriple (R ⋆ credits 2) two (fun _ => R ⋆ spent 2) := by
  unfold two
  fsym

/-- The receipts may be dropped. -/
theorem two_credits_drop (R : FAssn) : FTotalTriple (R ⋆ credits 2) two (fun _ => R) := by
  unfold two
  fsym

theorem two_thread (R : FAssn) :
    FTTotalTriple (R ⋆ credits 2) two (fun _ => R ⋆ spent 2) := by
  unfold two
  fsym

/-- A symbolic count: the credits left over stay. -/
theorem two_of (R : FAssn) (n : Nat) :
    FTotalTriple (R ⋆ credits (n + 2)) two (fun _ => R ⋆ credits n ⋆ spent 2) := by
  unfold two
  fsym

/-- Credits held as several atoms pay as one sum. -/
theorem two_split (R : FAssn) :
    FTotalTriple (credits 1 ⋆ R ⋆ credits 1) two (fun _ => R ⋆ spent 2) := by
  unfold two
  fsym

/-- Calls by a contract with a declared count `k`: each call's credits come out of the sum, in
any order of the addends, and the receipts of the calls and the step are one sum. -/
theorem calls (c : MemM Unit) (k : Nat) (R : FAssn)
    (h : FTotalTriple (R ⋆ credits k) c (fun _ => R ⋆ spent k)) :
    FTotalTriple (R ⋆ credits (k + 1 + k)) (do c; Zig.tick; c) (fun _ => R ⋆ spent (2 * k + 1)) := by
  fsym [h]

/-- Two contracts with their own counts, paid from a sum stated the other way round. -/
theorem calls_two (c d : MemM Unit) (f : Nat → Nat) (x : Nat) (R : FAssn)
    (hc : FTotalTriple (R ⋆ credits (f x)) c (fun _ => R ⋆ spent (f x)))
    (hd : FTotalTriple (R ⋆ credits (f (x + 1))) d (fun _ => R ⋆ spent (f (x + 1)))) :
    FTotalTriple (R ⋆ credits (f (x + 1) + f x)) (do c; d)
      (fun _ => R ⋆ spent (f x + f (x + 1))) := by
  fsym [hc, hd]

/-- A count that is no addend of the count held: by the facts (`k ≤ n`), the rest is `n - k`. -/
theorem by_fact {n k : Nat} (h : k ≤ n) : EUpd (credits n) (credits k ⋆ credits (n - k)) := by
  fsym_entail

/-- Several counts of one sum, and a join. -/
theorem several {a b : Nat} :
    EUpd (spent a ⋆ spent 3 ⋆ spent b) (spent (b + 1) ⋆ spent (a + 2)) := by
  fsym_entail

/-- A user's counted assertion with another argument: only the atoms of the same other arguments
are counted together. -/
def fee (credit : Bool) (n : Nat) : FAssn := if credit then credits n else spent n

theorem fee_add {credit : Bool} (a b : Nat) : (fee credit a ⋆ fee credit b) = fee credit (a + b) := by
  unfold fee
  split
  · exact (credits_add a b).symm
  · exact (spent_add a b).symm

attribute [fsym_plan] fee_add

theorem user_head {a : Nat} :
    EUpd (fee true 3 ⋆ fee false 2 ⋆ fee true a) (fee true (a + 1) ⋆ fee false 2 ⋆ fee true 2) := by
  fsym_entail

/-- **None is nothing** (the zero, `spent_zero`): a count that the facts make `0`, where the state holds no atom
of the head. -/
theorem none_held (R : FAssn) {f : Nat → Nat} {i j : Nat} (h : i = j) : EUpd R (R ⋆ spent (f i - f j)) := by
  subst h
  fsym_entail

/-- The same by a hypothesis, next to credits, which are another head. -/
theorem none_by_fact (R : FAssn) {a b : Nat} (h : a ≤ b) : EUpd (R ⋆ credits 1) (R ⋆ credits 1 ⋆ spent (a - b)) := by
  fsym_entail

/-- Rejected: a count that may be more than `0`. -/
example (R : FAssn) (a b : Nat) : True := by
  fail_if_success
    have : EUpd R (R ⋆ spent (a - b)) := by fsym_entail
  trivial

/-- **An unknown in a count** is the number that a fact of the postcondition gives it, here through a second fact (the
runs left of a counted loop after one more run): the counts are split at that number. -/
theorem count_by_fact (R : FAssn) {f : Nat → Nat} {N i : Nat} (hi : i < N) (h : N ≤ f i) :
    EUpd (R ⋆ credits (f i)) (FAssn.ex fun n : Nat => ⟪N - i = n + 1 ∧ n = N - (i + 1)⟫ ⋆ R ⋆
      credits (f i - (n + 1)) ⋆ credits (n + 1)) := by
  fsym_entail

/-- Rejected: at the number that the fact gives, the credits held are too few. -/
example (R : FAssn) (N : Nat) : True := by
  fail_if_success
    have : EUpd (R ⋆ credits N) (FAssn.ex fun n : Nat => ⟪n = N⟫ ⋆ R ⋆ credits (n + 1) ⋆ credits (N - (n + 1))) := by
      fsym_entail
  trivial

/-- Rejected: one credit does not pay two steps. -/
example (R : FAssn) : True := by
  fail_if_success
    have : FTotalTriple (R ⋆ credits 1) two (fun _ => R) := by
      unfold two
      fsym
  trivial

/-- Rejected: no update makes a credit. -/
example : True := by
  fail_if_success
    have : EUpd (credits 1) (credits 2) := by fsym_entail
  trivial

/-- Rejected: the receipts of another count (of another argument). -/
example : True := by
  fail_if_success
    have : EUpd (fee true 3 ⋆ fee false 2) (fee false 3 ⋆ fee true 2) := by fsym_entail
  trivial

/-- Turns (`ZigLean/Sep/Core/Turns.lean`) are counted as credits are: a step frames them, and a
count is split off the sum. -/
theorem turns_split (R : FAssn) (n : Nat) :
    FTTotalTriple (R ⋆ credits 1 ⋆ turns (n + 3)) Zig.tick
      (fun _ => turns 1 ⋆ R ⋆ turns (n + 2)) := by
  fsym

/-- Turns that are not used are dropped. -/
theorem turns_paid (R : FAssn) : EUpd (turns 3 ⋆ R) (R ⋆ turns 2) := by
  fsym_entail

/-- A duty stays next to a step. -/
theorem duty_framed (R : FAssn) (ℓ : Nat) :
    FTTotalTriple (duty ℓ ⋆ R ⋆ credits 1) Zig.tick (fun _ => R ⋆ duty ℓ) := by
  fsym

/-- Rejected: no update makes a turn. -/
example : True := by
  fail_if_success
    have : EUpd (turns 1) (turns 2) := by fsym_entail
  trivial

/-- Rejected: a duty is not given up in silence (`EUpd.duty_drop` does it by name). -/
example (R : FAssn) : True := by
  fail_if_success
    have : EUpd (duty 0 ⋆ R) R := by fsym_entail
  trivial

/-- error: @[fsym_plan] SepAuto.Sums.fee_add: `SepAuto.Sums.fee` already has the sum law SepAuto.Sums.fee_add -/
#guard_msgs in
attribute [fsym_plan] fee_add

end SepAuto.Sums
