import ZigLean.Sep.Full.Auto

/-!
# Pure lemmas (`@[fsym]`, `docs/proof-automation.md`)

A theorem that concludes a proposition `K …` other than a triple is a pure lemma of `fsym`: a
pure goal `K …` that no hypothesis states is closed by it when its conclusion unifies with the
goal and the solver proves its premises. The predicate `Good` is generic: `Good f n` bounds the
values of a function below `n`.

* `by_hypothesis`: a premise with an unknown (`Good f ?m`) from the context, tried hypothesis by
  hypothesis: the newest one's order is false; `bound_first`: in any order of the premises.
* `by_lemma`: a premise closed by another lemma; `at_side_goal`: a rule's side goal.
* `nested_three`: three lemmas one inside another, `Chain`.
* Rejected: a false fact whose lemma unifies, a premise that no hypothesis states, four nested
  lemmas, a lemma that asks for itself, a registration that is no proposition of its own.
-/

namespace SepAuto.PureLemmas

open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto

/-- Every value of `f` below `n` is at most `n`. -/
def Good (f : Nat → Nat) (n : Nat) : Prop := ∀ i, i < n → f i ≤ n

@[fsym] theorem Good.zero {f : Nat → Nat} {n : Nat} (h : n = 0) : Good f n :=
  fun _ hi => absurd hi (by omega)

/-- `Good` of a function that agrees with `f` below `n`: `f` is only in the premises. -/
@[fsym] theorem Good.congr {f g : Nat → Nat} {n : Nat} (h : Good f n) (hg : ∀ i, i < n → g i = f i) :
    Good g n := fun i hi => hg i hi ▸ h i hi

/-- `f` below `m`, zero from there on. -/
def upTo (f : Nat → Nat) (m : Nat) : Nat → Nat := fun i => if i < m then f i else 0

@[fsym] theorem Good.cut {f : Nat → Nat} {m n : Nat} (h : Good f m) (hm : m ≤ n) :
    Good (upTo f m) n := by
  intro i _
  unfold upTo
  split
  · exact Nat.le_trans (h i ‹_›) hm
  · exact Nat.zero_le _

/-- The bound grows: `m` is only in the premises. -/
@[fsym] theorem Good.const {k n : Nat} (h : k ≤ n) : Good (fun _ => k) n := fun _ _ => h

/-- A predicate whose lemma needs the predicate at another bound: `m` is only in the premises. -/
inductive Le : Nat → Nat → Prop
  | intro {a b : Nat} : a ≤ b → Le a b

@[fsym] theorem Le.grow {a m n : Nat} (h : Le a m) (hm : m ≤ n) : Le a n :=
  let .intro h := h; .intro (Nat.le_trans h hm)

/-- As `Le`, with the bound of the unknown `m` stated before the premise that fixes it. -/
inductive Lt : Nat → Nat → Prop
  | intro {a b : Nat} : a < b → Lt a b

@[fsym] theorem Lt.grow {a m n : Nat} (hm : m ≤ n) (h : Lt a m) : Lt a n :=
  let .intro h := h; .intro (Nat.lt_of_lt_of_le h hm)

theorem bound_first (a k n : Nat) (_h : Lt a k) (hk : k < n) :
    FTotalTriple emp (pure () : MemM Unit) (fun _ => ⟪Lt a n⟫) := by
  fsym

theorem by_hypothesis (a k l n : Nat) (_h1 : Le a k) (hk : k ≤ n) (_h2 : Le a l) (_hl : n < l) :
    FTotalTriple emp (pure () : MemM Unit) (fun _ => ⟪Le a n⟫) := by
  fsym

/-- The premise `Good ?f n` from a hypothesis that the walk unfolded at its entry. -/
theorem by_unfolded (f g : Nat → Nat) (n : Nat) (_h : Good f n) (_hg : ∀ i, i < n → g i = f i) :
    FTotalTriple emp (pure () : MemM Unit) (fun _ => ⟪Good g n⟫) := by
  fsym

theorem by_lemma (f : Nat → Nat) (m n : Nat) (h : m = 0) :
    FTotalTriple emp (pure () : MemM Unit) (fun _ => ⟪n = n + m ∧ Good (upTo f m) n⟫) := by
  fsym

/-- A rule whose precondition states the fact, for any program. -/
theorem at_side_goal (c : MemM Unit) (f : Nat → Nat) (m n : Nat) (hf : Good f m) (hm : m ≤ n)
    (hc : ∀ g, Good g n → FTotalTriple emp c (fun _ => ⟪Good g n⟫)) :
    FTotalTriple emp c (fun _ => ⟪Good (upTo f m) n⟫) := by
  fsym [hc (upTo f m)]

/-- A counter whose lemma asks for the predicate at the predecessor. -/
inductive Chain : Nat → Prop
  | succ {n : Nat} : Chain n → Chain (n + 1)

attribute [fsym] Chain.succ

theorem nested_three (n : Nat) (h : Chain n) :
    FTotalTriple emp (pure () : MemM Unit) (fun _ => ⟪Chain (n + 1 + 1 + 1)⟫) := by
  fsym

/-! ## Rejected attempts -/

set_option linter.unusedVariables false

/-- False facts whose lemma's conclusion unifies: its premise `m ≤ n`, or `n = 0`, is refuted. -/
example (f : Nat → Nat) (m n : Nat) (h : Good f m) (hm : n < m) (hn : 0 < n) : True := by
  fail_if_success
    have : FTotalTriple emp (pure () : MemM Unit) (fun _ => ⟪Good (upTo f m) n⟫) := by
      fsym
  fail_if_success
    have : FTotalTriple emp (pure () : MemM Unit) (fun _ => ⟪Good (fun i => i + n + 1) n⟫) := by
      fsym
  trivial

/-- No hypothesis states the premise `Le a ?m`; one states it at a bound that is too large. -/
example (a l n : Nat) (h : Le (a + 1) n) (h2 : Le a l) (hl : n < l) : True := by
  fail_if_success
    have : FTotalTriple emp (pure () : MemM Unit) (fun _ => ⟪Le a n⟫) := by
      fsym
  trivial

/-- **The depth is bounded**: four nested lemmas are not tried, though the fact holds. -/
example (n : Nat) (h : Chain n) : True := by
  fail_if_success
    have : FTotalTriple emp (pure () : MemM Unit) (fun _ => ⟪Chain (n + 1 + 1 + 1 + 1)⟫) := by
      fsym
  trivial

/-- A lemma that asks for its own conclusion (twice, at every level) ends. -/
def Loop (_ : Nat) : Prop := ∀ n : Nat, n = n + 1

@[fsym] theorem Loop.again {n : Nat} (h : Loop n) (_h : Loop (n + 0)) : Loop n := h

example (n : Nat) : True := by
  fail_if_success
    have : FTotalTriple emp (pure () : MemM Unit) (fun _ => ⟪Loop n⟫) := by
      fsym
  trivial

/-- An equation is a rewrite of `fsym_arith`, no pure lemma. -/
theorem notPure (n : Nat) : n + 0 = n := rfl

/--
error: @[fsym] SepAuto.PureLemmas.notPure: the conclusion
  n + 0 = n
is the solver's own (a rewrite is `@[fsym_arith]`); expected a step rule (a triple about one command) or a pure lemma `… → K …` of a proposition `K`
-/
#guard_msgs in
attribute [fsym] notPure

/-- A contract behind a definition stays a step rule, not a pure lemma of `Contract`. -/
def Contract (c : MemM Unit) : Prop := ∀ P, FTotalTriple P c (fun _ => P)

@[fsym] theorem contract_pure : Contract (pure ()) := fun _ => by fsym

run_meta do
  let s := fsymRuleExt.getState (← Lean.getEnv)
  unless s.steps.contains ``contract_pure && !s.pures.contains ``Contract do
    throwError "a contract is a step rule"
  unless (s.pures.find? ``Good).any (·.contains ``Good.cut) && !s.steps.contains ``Good.cut do
    throwError "a pure lemma is no step rule"

end SepAuto.PureLemmas
