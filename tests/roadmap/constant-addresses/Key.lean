import Air2Lean.Air.Anon
import Air2Lean.Air.Normalize
import Air2Lean.Program

/-! The blocks of the constants of one export of constants.zig (`assignGlobalBlocks`): for each root, 1 if the two
constants of its pair share a block. `lean --run Key.lean DIR`; mutants.py runs it over mutants of
`Air2Lean/Program.lean`. -/

open Air2Lean

/-- The blocks of the unnamed constants that a root uses. -/
def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD ""
  let paths := ((← dir.readDir).filter (·.fileName.endsWith ".json")).qsort (·.fileName < ·.fileName)
  let (_, texts) := Anon.renumberAllWithNames (← paths.mapM (IO.FS.readFile ·.path))
  let funcs ← texts.mapM fun text => IO.ofExcept do normalize (← Raw.parseFile text)
  let gb := assignGlobalBlocks funcs
  let blocks (f : Func) : List Nat :=
    (((gb.ids.find? (·.1 == f.name)).map (·.2)).getD #[]).toList.zip f.globals.toList
      |>.filterMap fun (b, g) => if g.name.isNone && b != noGlobalBlock then some b else none
  let text := (funcs.filter (·.name == "constants.text")).toList.flatMap blocks
  for f in funcs do
    let bs := blocks f ++ if f.name == "constants.across" then text else []
    if bs.length > 1 then IO.println s!"{f.name.drop 10} {if bs.eraseDups.length == 1 then 1 else 0}"
