import Air2Lean.Air.Anon
import Air2Lean.Air.Normalize
import Air2Lean.Check
import Air2Lean.SemGlobals
import Callbacks.Gen

/-! The AIR interpreter against the generated code on one export of callbacks.zig, translated with `ext_visit`
bound to `VisitModel.visit` (check.sh). Each row calls one function on both sides from the same memory: the
program's start and a `u32` context, an array of two items and an `Ops` table on the stack. The pointers are the
model's address, a function of the program, and addresses that are no function of the type. Any difference of the
result, the error, the blocks or the access log fails the run. -/

open Air2Lean

namespace Callbacks.Interp

/-- What a program can see of the memory. -/
def view (m : Zig.Mem) : List (List Zig.Byte × Nat × String × Bool × Nat) × String :=
  (m.blocks.toList.map fun b => (b.bytes.toList, b.align, reprStr b.kind, b.live, b.addr), reprStr m.footprint)

/-- The program of the export DIR: decoded, checked, its extern functions bound. -/
def program (dir registry : System.FilePath) : IO Program := do
  let paths := ((← dir.readDir).filter (·.fileName.endsWith ".json")).qsort (·.fileName < ·.fileName)
  let (names, texts) := Anon.renumberAllWithNames (← paths.mapM (IO.FS.readFile ·.path))
  let funcs ← texts.mapM fun text => IO.ofExcept do
    let f ← normalize (← Raw.parseFile text)
    check f
    pure f
  let funcs := ((names.map (· ++ ".json")).zip funcs).qsort (·.1 < ·.1) |>.map (·.2)
  let models ← IO.ofExcept (ModelRegistry.parse (← IO.FS.readFile registry))
  pure { funcs := ← IO.ofExcept (resolveExterns funcs models #[] false), models }

/-- The oracle of the program: the generated model. -/
def ext : Sem.Oracle
  | "extern:ext_visit", [.ptr ctx, .int _ 32 x] => .bool <$> air2lean_model_0 ctx x
  | _, _ => StateT.lift Sem.stuck

structure Row where
  name : String
  fn : String
  args : List Sem.Value
  gen : Zig.MemM Bool

/-- The rows over the context `c`, the array `a` and the table `t`, whose field is the pointer `f`. -/
def rows (c a t f : Zig.Ptr) (what : String) : List Row :=
  let s : Zig.Slice := ⟨a, 2⟩
  let x : BitVec 32 := 7
  [⟨s!"evaluate {what}", "callbacks.evaluate", [.ptr f, .ptr c, .int false 32 x], evaluate f c x⟩,
   ⟨s!"callOps {what}", "callbacks.callOps", [.ptr t, .ptr c, .int false 32 x], callOps t c x⟩,
   ⟨s!"forEach {what}", "callbacks.forEach", [.slice s, .ptr c, .ptr f], forEach s c f⟩,
   ⟨s!"viaOps {what}", "callbacks.viaOps", [.ptr t, .slice s, .ptr c], viaOps t s c⟩,
   ⟨s!"runExternal {what}", "callbacks.runExternal", [.slice s, .ptr c], runExternal s c⟩,
   ⟨s!"runLocal {what}", "callbacks.runLocal", [.slice s, .ptr c], runLocal s c⟩]

def start (f : Zig.Ptr) : Zig.MemM (Zig.Ptr × Zig.Ptr × Zig.Ptr) := do
  let c ← Zig.alloc .stack 4 4
  Zig.store 4 c (100 : BitVec 32)
  let a ← Zig.alloc .stack 8 4
  Zig.store 4 a (3 : BitVec 32)
  Zig.store 4 (a.elem 4 1) (5 : BitVec 32)
  let t ← Zig.alloc .stack 8 8
  Zig.store 8 t f
  pure (c, a, t)

/-- `CALLBACKS_AIR`: the export; `CALLBACKS_REGISTRY`: its registry. -/
def main : IO Unit := do
  let need (n : String) : IO String := do
    let some v ← IO.getEnv n | throw (IO.userError s!"{n} is not set")
    pure v
  let s ← IO.ofExcept (Sem.withGlobals (← program (← need "CALLBACKS_AIR") (← need "CALLBACKS_REGISTRY")))
  let some own := s.mem .fresh | throw (IO.userError "the program has an `extern` global")
  let block (n : String) : IO Nat := do
    let found := s.prog.funcs.findSome? fun f => f.globals.findSome? fun g => match g.init with
      | some (.func m ..) => if m == n then g.block else none
      | _ => none
    let some b := found | throw (IO.userError s!"`{n}` has no block")
    pure b
  let model ← block "extern:ext_visit"
  let sum ← block "callbacks.sumVisit"
  unless decide (view own = view (mem0 .fresh)) do throw (IO.userError "another memory at program start")
  let _ : Sem.Models s.prog := ⟨ext⟩
  let mut bad := 0
  let mut kinds : List String := []
  for (what, f) in [("model", (⟨some model, 0⟩ : Zig.Ptr)), ("sumVisit", ⟨some sum, 0⟩), ("model+1", ⟨some model, 1⟩),
      ("null", Zig.Ptr.null), ("data", ⟨some 0, 0⟩), ("dangling", ⟨some 99, 0⟩)] do
    let some (.ok ((c, a, t), m)) := ((start f).run (mem0 .fresh)).run | throw (IO.userError "no start memory")
    for r in rows c a t f what do
      let got := ((Sem.run s.prog r.fn r.args).run m).run
      let ok : Bool := match got, (r.gen.run m).run with
        | some (.ok (v, m₁)), some (.ok (w, m₂)) => v == .bool w && decide (view m₁ = view m₂)
        | some (.error e), some (.error e') => reprStr e == reprStr e'
        | _, _ => false
      kinds := kinds ++ [match got with | none => "stuck" | some (.ok _) => "value" | some (.error _) => "error"]
      unless ok do IO.eprintln s!"{r.name}: the interpreter differs from the generated code"; bad := bad + 1
  IO.println s!"{kinds.length} calls: {kinds.count "value"} values, {kinds.count "error"} errors, {kinds.count "stuck"} stuck"
  unless bad == 0 do throw (IO.userError s!"{bad} calls differ")

end Callbacks.Interp
