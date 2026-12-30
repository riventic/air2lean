import Futures.Gen
import Air2Lean.Air.Anon
import Air2Lean.Air.Effects
import Air2Lean.Air.Normalize
import Air2Lean.SemTree

/-! The AIR semantics (`Air2Lean/Sem.lean`, V01) of the committed futures AIR against the generated code: each
function of `futures.zig`, with its tasks run by the interpreter too (`Sem.dispatch`), has at every schedule the
generated program's outcome and the same number of choices at each stop. An executable check, no proof.
Run by `check.sh` over the fresh translation of each version: `Semantics.lean VERSION`. -/

open Air2Lean Air2Lean.Sem
open Zig (ConcM Mem)

private def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

abbrev Outcome := Option (Except Zig.Error Value)

/-- The outcome and the option counts of every run of `main`, one per path of the choice tree, depth first;
`none` if there are more than 5000. -/
partial def allRuns {Tgt α : Type} (dispatch : Tgt → ConcM Tgt Unit) (value : α → Value) (main : ConcM Tgt α) (m0 : Mem) :
    Option (Array (Outcome × Array Nat)) := Id.run do
  let mut out := #[]
  let mut todo : List (Array Nat) := [#[]]
  while !todo.isEmpty do
    if out.size == 5000 then return none
    let pre := todo.head!
    todo := todo.tail!
    let (r, opts) := Zig.Sched.runTrace ⟨.any, .available⟩ dispatch 200 (fun i => pre.getD i 0) main m0
    out := out.push (r.map (·.map fun x => value x.1), opts)
    for i in [pre.size:opts.size] do
      for c in [1:opts[i]!] do
        todo := (pre ++ Array.replicate (i - pre.size) 0 |>.push c) :: todo
  return some out

def u32 (x : BitVec 32) : Value := .int false 32 x
def errOr : Except Zig.ErrName (BitVec 32) → Value := .ofExcept u32

/-- The runs of the function `name` of `p` by the AIR semantics. -/
def interpreted (p : Program) (m0 : Mem) (name : String) (args : List Value) : Option (Array (Outcome × Array Nat)) :=
  if h : p.models.isEmpty then
    letI : Models p := .empty (Array.isEmpty_iff.1 h)
    letI : SpawnTargets AnyTask := .any p .available
    letI : Environment AnyTask p := ⟨fun _ _ => ConcM.liftMem (StateT.lift stuck)⟩
    let names := p.funcs.toList.map (·.name)
    let conc := p.concFuncs.toList
    allRuns (dispatch p names conc) id (runConc AnyTask p names conc name args) m0
  else none

/-- Do two enumerations have the same runs? -/
def same (a b : Array (Outcome × Array Nat)) : Bool :=
  a.size == b.size && (a.zip b).all fun (x, y) => x.2 == y.2 && match x.1, y.1 with
    | none, none => true
    | some (.ok v), some (.ok w) => v == w
    | some (.error e), some (.error e') => reprStr e == reprStr e'
    | _, _ => false

def main (args : List String) : IO Unit := do
  let [version] := args | throw (IO.userError "usage: Semantics.lean VERSION")
  let entries := (← System.FilePath.readDir s!"tests/roadmap/futures/air/{version}").qsort (·.fileName < ·.fileName)
  let raws ← IO.ofExcept (Anon.parseProgram (← entries.mapM fun entry => IO.FS.readFile entry.path))
  let start ← IO.ofExcept (withGlobals { funcs := ← IO.ofExcept (raws.mapM normalize) })
  let some m0 := start.mem .fresh | throw (IO.userError "no memory at program start")
  let check {α : Type} (name : String) (args : List (BitVec 32)) (value : α → Value) (gen : ConcM Futures.Tgt α) : IO Nat := do
    let some model := allRuns Futures.dispatch value gen (Futures.mem0 .fresh)
      | throw (IO.userError s!"{name}: too many schedules of the generated code")
    let some sem := interpreted start.prog m0 s!"futures.{name}" (.handle .io :: args.map u32)
      | throw (IO.userError s!"{name}: too many schedules of the AIR semantics")
    require (model.all (·.1.isSome)) s!"{name}: a run of the generated code without a result"
    require (same model sem) s!"{name} {args}: the AIR semantics has other runs than the generated code"
    pure sem.size
  let mut runs := 0
  for x in [0, 1, 5, 65536, 4294967295] do
    let x := BitVec.ofNat 32 x
    runs := runs + (← check "awaitValue" [x] u32 (Futures.awaitValue ⟨⟩ x))
    runs := runs + (← check "awaitError" [x] errOr (Futures.awaitError ⟨⟩ x))
    runs := runs + (← check "awaitOwned" [x] u32 (Futures.awaitOwned ⟨⟩ x))
    runs := runs + (← check "awaitTwice" [x] u32 (Futures.awaitTwice ⟨⟩ x))
    runs := runs + (← check "cancelValue" [x] errOr (Futures.cancelValue ⟨⟩ x))
  runs := runs + (← check "awaitPair" [7, 3] u32 (Futures.awaitPair ⟨⟩ 7 3))
  IO.println s!"futures: the AIR semantics and the generated code agree on {runs} runs"
