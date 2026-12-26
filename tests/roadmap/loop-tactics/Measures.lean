import Air2Lean.InvGen

/-!
# Which numbers `air2lean-invgen` takes by `--contract`

A sum over a list's items is a definition `params → List V → Nat` (docs/invariant-synthesis.md, "A sum over the
items"). A number of anything else is refused by name: no family takes it, and an invariant without it would say less
than was asked for.
-/

namespace InvGenMeasures

open Lean Meta Air2Lean.InvGen

def total : List Nat → Nat := List.sum
def above (k : Nat) (xs : List Nat) : Nat := (xs.filter (k ≤ ·)).sum
def size (xs : Array Nat) : Nat := xs.size
def first (xs : List Nat) (k : Nat) : Nat := xs.getD k 0
def seven : Nat := 7

/-- What `contractOf` says of a contract: that it stands for itself, or why it is refused. -/
def said (rule : Name) : MetaM String := do
  try return if (← contractOf rule) == rule then "itself" else "another function"
  catch ex => ex.toMessageData.toString

/-- info: ["itself", "itself"] -/
#guard_msgs in
run_meta logInfo (repr (← [``total, ``above].mapM said))

/-- info: a contract `InvGenMeasures.size`: a number that is no sum of a list (`params → List V → Nat`) -/
#guard_msgs in
run_meta logInfo (← said ``size)

/-- info: a contract `InvGenMeasures.first`: a number that is no sum of a list (`params → List V → Nat`) -/
#guard_msgs in
run_meta logInfo (← said ``first)

/-- info: a contract `InvGenMeasures.seven`: a number that is no sum of a list (`params → List V → Nat`) -/
#guard_msgs in
run_meta logInfo (← said ``seven)

end InvGenMeasures
