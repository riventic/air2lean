import Air2Lean.InvGenState

/-!
# The struct that a pointer parameter points to, by the names of its fields

`Air2Lean.InvGen.headerStruct` finds the translated structure of a struct of the source. The translator renames
a field whose name is taken (`id`, a name of the runtime, becomes `id_air2lean1`), which is also a name that the
source can use. So a match by the renamed spelling counts only where nothing else has it.

`lake env lean tests/roadmap/alloc-wrappers/Headers.lean`, from `check.sh`.
-/

open Lean Air2Lean.InvGen

structure Plain where
  child : Nat
  owner : Nat

structure Renamed where
  child : Nat
  id_air2lean1 : Nat

structure Twin where
  child : Nat
  id_air2lean1 : Nat

/-- The structure found among `among`, for a struct with the fields `fields` in a program with the structs `all`. -/
def found (among : Array Name) (fields : Array String) (all : Array (Array String)) : CoreM (Option Name) :=
  return (headerStruct (← getEnv) among fields all).toOption

#eval show CoreM Unit from do
  let id := #["child", "id"]
  let owner := #["child", "owner"]
  let named := #["child", "id_air2lean1"]
  -- (what is looked up, the structures there, the program's structs; what must be found)
  for (among, fields, all, want) in [
      (#[``Plain, ``Renamed], owner, #[owner, id], some ``Plain),
      (#[``Plain, ``Renamed], id, #[owner, id], some ``Renamed),
      (#[``Plain, ``Renamed], named, #[owner, named], some ``Renamed),
      -- two structures with one spelling
      (#[``Renamed, ``Twin], id, #[id, named], none),
      -- one structure, which another struct of the program can be as well
      (#[``Plain, ``Renamed], id, #[id, named], none),
      (#[``Plain, ``Renamed], named, #[id, named], none),
      -- another order, another number of fields, a field without the suffix's number
      (#[``Renamed], #["id", "child"], #[], none),
      (#[``Renamed], #["child"], #[], none),
      (#[``Renamed], #["child", "id_air2lean"], #[], none)] do
    let got ← found among fields all
    unless got == want do throwError "{fields} among {among}: {got}, not {want}"
