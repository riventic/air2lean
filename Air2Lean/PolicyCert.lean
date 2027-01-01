import Std.Data.HashMap
import Air2Lean.PolicyCalls

/-!
# The step policies of a certificate

`write` prints the theorem `<name> : <prog>.tickPolicies = #[..]` with the facts that it is composed of
(`Eval.tickPolicies_of`): the numbers of the names (`<name>_codes`), the targets of each type of an indirect call
(`<name>_targets_<i>`), a theorem for each function (`<name>_row_<i>`) and one for all (`<name>_all`), and the
evaluation of the call graph over these rows (`<name>_table`). `<name>_names` states that no two functions have one
name, so that a lookup is a place in the program (`Eval.lookup_of_place`).

Each fact is a declaration of its own, so the kernel drops its work before the next one. A second program that differs
in the bodies of some functions only (the exported program, `RawCertificate.lean`) takes the facts of the first one for
the others (`Base`).
-/

namespace Air2Lean.PolicyCert

private def bool (b : Bool) : String := if b then "true" else "false"
private def list {α : Type} (f : α → String) (xs : List α) : String := "[" ++ ", ".intercalate (xs.map f) ++ "]"
private def eval : String := "_root_.Air2Lean.Eval."

/-- What the rows read of a function, by name. -/
private structure Facts where
  callees : Array String
  tasks : Array String
  edges : Array String

/-- The certificate's facts about a program. -/
structure Written where
  name : String
  prog : String
  /-- The place of each name in `<name>_codes`. -/
  places : Std.HashMap String Nat
  /-- The types of indirect calls, each with its theorem. -/
  targets : Array (String × String)
  /-- The row of each function, as it is written. -/
  rows : Array String

/-- The program of `Written`, for one with the same functions but for the bodies of those not in `same`. -/
structure Base where
  written : Written
  same : Nat → Bool
  /-- The proof that the two programs have the same `Eval.refs`. -/
  refs : String

private def printRow (f : Func) (facts : Facts) (place : String → Nat) : String :=
  let names (xs : Array String) := list (toString <| place ·) xs.toList
  s!"⟨{place f.name}, {bool f.usesMemoryLocally}, {bool f.syncLocally}, {bool f.sharedLocally}, {bool f.hasOpenCall}, " ++
    s!"{names facts.callees}, {names facts.tasks}, {names facts.edges}⟩"

private def printPolicy (p : TickPolicy) : String := s!"⟨{bool p.loop}, {bool p.entry}, {bool p.frame}⟩"

/-- Heartbeats for an evaluation of `size` units, a default budget each. -/
private def heartbeats (size : Nat) : String :=
  if size == 0 then "" else s!"set_option maxHeartbeats {200000 * (1 + size)} in\n"

/-- The recursion depth of a proof that goes through a list with an item for each of the program's `size` functions. -/
def depth (size : Nat) : String :=
  if size ≤ 60 then "" else s!"set_option maxRecDepth {512 + 16 * size} in\n"

/-- The budget of a proof whose term has a proof for each of the program's `size` functions. -/
def listBudget (size : Nat) : String := heartbeats (size / 8) ++ depth size

/-- The lines of the theorem `name` about `program`, which the certificate calls `prog` and whose functions it calls
`<source>_<i>`. -/
def write (name prog source : String) (program : Program) (base : Option Base := none) : Array String × Written := Id.run do
  let table := program.tickPolicies
  let refs := fnRefs program.funcs
  let facts := program.funcs.map fun f : Func => ({ callees := f.callees refs, tasks := f.tasks, edges := Eval.edges f refs } : Facts)
  let called (f : Func) : List String := (f.allInsts.filterMap fun i => match i.op with
    | .call callee _ => f.calleeValFnTy? callee | _ => none).toList.eraseDups
  let mut used : Array String := program.funcs.map (·.name) ++ program.modelNames ++ refs.map (·.2)
  for f in facts do used := used ++ f.callees ++ f.tasks ++ f.edges
  let mut names : Std.HashMap String Nat := {}
  for n in used do
    unless names.contains n do names := names.insert n (Eval.nameCode n)
  let base : Option Base := base.filter fun b => used.all b.written.places.contains
  let mut lines : Array String := #[]
  -- The names, in the order of their numbers.
  let (codes, places) : String × Std.HashMap String Nat := match base with
    | some b => (s!"{b.written.name}_codes", b.written.places)
    | none =>
      let sorted := names.toArray.qsort fun a b => a.2 < b.2
      (s!"{name}_codes", .ofList (sorted.zipIdx.map fun ((n, _), i) => (n, i)).toList)
  let place (n : String) : Nat := places.getD n 0
  if base.isNone then
    lines := lines.push (s!"/-- A number for each name that the step policies of `{prog}` read (`Eval.nameCode`). -/\n" ++
      s!"def {codes} : List Nat :=\n  {list toString ((names.toArray.map (·.2)).qsort (· < ·)).toList}\n")
  -- The address-taken functions of the base are this program's.
  let refsOf := s!"({eval}refs {(base.map (·.written.prog)).getD prog}.funcs)"
  let known := (base.map (·.written.targets)).getD #[]
  let mut targets := known
  for ty in (program.funcs.flatMap fun f => (called f).toArray).toList.eraseDups do
    unless targets.any (·.1 == ty) do
      let thm := s!"{name}_targets_{targets.size - known.size}"
      targets := targets.push (ty, thm)
      let found := (refs.filter (·.1 == ty)).map (·.2.quote)
      lines := lines.push (s!"{heartbeats (table.size / 16)}theorem {thm} :\n    {eval}targetsIn " ++
        s!"{refsOf} {ty.quote} =\n      {list id found.toList} :=\n  {eval}targets_of (by decide +kernel)\n")
  let targetOf (ty : String) : String := ((targets.find? (·.1 == ty)).map (·.2)).getD ty
  -- The rows.
  let mut rows : Array String := #[]
  let mut proofs : Array String := #[]
  for f in program.funcs, fs in facts, i in [:program.funcs.size] do
    let row := printRow f fs place
    rows := rows.push row
    if let some b := base then
      if b.same i && b.written.rows[i]? == some row then
        proofs := proofs.push s!"{b.written.name}_row_{i}"
        continue
    let table := (called f).foldr (fun ty rest => s!"(.cons {targetOf ty} {rest})") ".nil"
    proofs := proofs.push s!"{name}_row_{i}"
    lines := lines.push (s!"{heartbeats (f.allInsts.size / 200)}theorem {name}_row_{i} : {eval}Row {codes} {refsOf} " ++
      s!"{source}_{i}\n    {row} :=\n  {eval}row_of {table} (by decide +kernel)\n")
  -- The evaluation over the rows.
  let owner := ((base.filter (·.written.rows == rows)).map (·.written.name)).getD name
  let numbers (xs : Array String) := list (toString <| place ·) xs.toList
  -- As the theorem has them: a function whose address is taken twice is there twice (`Eval.refs`).
  let taken := (Eval.refs program.funcs).toArray.map (·.2)
  if owner == name then
    lines := lines ++ #[s!"/-- The rows of the functions of `{prog}`. -/\ndef {name}_rows : List {eval}Fn :=\n  [{",\n    ".intercalate rows.toList}]\n",
      s!"{heartbeats (table.size / 16)}theorem {name}_table : {eval}policies {codes}.length {name}_rows {numbers program.modelNames} {numbers taken} =\n" ++
      s!"    [{",\n      ".intercalate (table.toList.map (printPolicy ·.2))}] :=\n  {eval}policies_of (by decide +kernel)\n"]
  let entry (p : String × TickPolicy) : String :=
    s!"({p.1.quote}, \{ loop := {bool p.2.loop}, entry := {bool p.2.entry}, frame := {bool p.2.frame} })"
  let codesOf := (base.map (·.written.name)).getD name
  if base.isNone then
    lines := lines.push s!"theorem {name}_order : {eval}increasing {codes} = true := by decide +kernel\n"
  let deep := depth table.size
  lines := lines.push (s!"{deep}theorem {name}_all : {eval}Rows {codes} {refsOf} {prog}.funcs.toList {owner}_rows :=\n" ++
    s!"  ⟨{", ".intercalate (proofs.push "trivial").toList}⟩\n")
  if base.isNone then
    lines := lines.push (s!"theorem {name}_names : ({prog}.funcs.toList.map (·.name)).Nodup :=\n" ++
      s!"  {eval}names_nodup {name}_order {name}_all (by decide +kernel)\n")
  lines := lines.push (s!"{deep}{heartbeats (table.size / 16)}theorem {name} : {prog}.tickPolicies =\n    #[" ++
    ",\n      ".intercalate (table.toList.map entry) ++
    s!"] :=\n  {eval}tickPolicies_of {codesOf}_order {(base.map (·.refs)).getD "rfl"} {name}_all\n" ++
    s!"    (by decide +kernel) (by decide +kernel) rfl {owner}_table\n")
  return (lines, { name := codesOf, prog := (base.map (·.written.prog)).getD prog, places, targets, rows })

end Air2Lean.PolicyCert
