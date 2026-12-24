import ZigLean.Conc.Sched

/-!
# The results of a program under every schedule

A run is a function of the oracle's choices (`ZigLean/Conc/Sched.lean`), and `runTrace` gives the
number of options of each one. `Sched.outcomes` runs a program for every sequence of choices, depth
first, and collects its results: the exact set of the model's results at this fuel. For tests of
small programs (`tests/roadmap/*/Schedules.lean`); no theorem uses it.
-/

namespace Zig.Sched

variable {Tgt α : Type}

/-- The next sequence of choices in depth-first order, after a run with the choices `pre` (0 from
there on) that had `opts` options; `none` after the last one. -/
def nextChoices (pre opts : Array Nat) : Option (Array Nat) := Id.run do
  let mut i := opts.size
  while i > 0 do
    i := i - 1
    let c := pre.getD i 0
    if c + 1 < opts[i]! then
      return some (((Array.range i).map fun j => pre.getD j 0).push (c + 1))
  return none

/-- A result as text: the value, or the name of the error. -/
def render (value : α → String) : Out α → String
  | none => "no result"
  | some (.error e) => reprStr e
  | some (.ok (v, _)) => value v

/-- The sorted results of `main` under every schedule, and the number of schedules. More than `cap`
schedules is an error: a search that did not end proves nothing. -/
def outcomes (env : Env) (dispatch : Tgt → ConcM Tgt Unit) (value : α → String)
    (main : ConcM Tgt α) (m0 : Mem := {}) (fuel : Nat := 200) (cap : Nat := 3000000) :
    IO (List String × Nat) := do
  let mut pre := #[]
  let mut seen : List String := []
  let mut runs := 0
  repeat
    let p := pre
    let (r, opts) := runTrace env dispatch fuel (fun i => p.getD i 0) main m0
    runs := runs + 1
    let v := render value r
    unless seen.contains v do seen := v :: seen
    match nextChoices pre opts with
    | some q => pre := q
    | none => return (seen.mergeSort, runs)
    if runs > cap then throw (IO.userError "the search did not end")
  return (seen, runs)

end Zig.Sched
