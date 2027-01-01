import Air2Lean.Air.Anon
import Air2Lean.Air.Normalize
import Air2Lean.Check
import Air2Lean.SemGlobals
import Global.Gen

/-! The AIR interpreter's memory at program start (`Sem.withGlobals`, Air2Lean/SemGlobals.lean) against the
generated one (`mem0`), on one export of parts.zig, tls.zig or escape.zig: check.sh puts the rows of
Rows.lean before this text and the `main` after it.

* **Blocks.** Every block has the same bytes, alignment, kind and address on both sides, and the
  `threadlocal` globals have the same keys and initial bytes. A global that the interpreter has no bytes for
  (`Global.block` and `Global.tlsKey` are `none`) is listed instead of compared.
* **Roots.** Each root, run by the interpreter from the memory that the generated roots before it leave, has
  the generated root's result and blocks. A root that is stuck in the interpreter is listed.

A difference fails the run. The summary goes to interp.txt, so that a global or root that falls out of the
interpreter shows. -/

open Air2Lean

/-- What a program can see of the blocks. -/
def view (m : Zig.Mem) : List (List Zig.Byte × Nat × String × Bool × Nat) :=
  m.blocks.toList.map fun b => (b.bytes.toList, b.align, reprStr b.kind, b.live, b.addr)

/-- The functions of the export DIR as the translator emits them: decoded, checked, by original name. -/
def functions (dir : System.FilePath) : IO (Array Func) := do
  let paths := ((← dir.readDir).filter (·.fileName.endsWith ".json")).qsort (·.fileName < ·.fileName)
  let (names, texts) := Anon.renumberAllWithNames (← paths.mapM (IO.FS.readFile ·.path))
  let funcs ← texts.mapM fun text => IO.ofExcept do
    let f ← normalize (← Raw.parseFile text)
    check f
    pure f
  pure (((names.map (· ++ ".json")).zip funcs).qsort (·.1 < ·.1) |>.map (·.2))

/-- Compare both sides of the program `stem` in DIR under the placement `σ`; print the summary. -/
def compareStart (dir : System.FilePath) (stem : String) (rows : List Row) (m₀ : Zig.Mem)
    (tls : List (Zig.BlockId × Array Zig.Byte × Nat)) (σ : Zig.Placement := .fresh) : IO UInt32 := do
  let s ← IO.ofExcept (Sem.withGlobals { funcs := ← functions dir })
  let some start := s.mem σ | throw (IO.userError "the program has an `extern` global")
  let some h := (if h : s.prog.models.isEmpty then some (PLift.up h) else none)
    | throw (IO.userError "the program has a registry model")
  let _ : Sem.Models s.prog := .empty (Array.isEmpty_iff.1 h.down)
  let mut bad := 0
  -- The blocks that a pointer reaches: the others are the globals without bytes.
  let reached := s.prog.funcs.toList.flatMap fun f => f.globals.toList.filterMap fun g => g.block <|> g.tlsKey
  let globals := s.prog.funcs.toList.flatMap (·.globals.toList)
  let names := (globals.filterMap fun g =>
    if g.block.isNone && g.tlsKey.isNone then g.name else none).eraseDups
  let own := view start
  let gen := view m₀
  unless own.length == gen.length do
    IO.eprintln s!"{own.length} blocks, {gen.length} generated ones"; bad := bad + 1
  let lits := (List.range own.length).filter fun k => !reached.contains k
  for ((a, b), k) in (own.zip gen).zipIdx do
    if reached.contains k && !(decide (a = b)) then
      IO.eprintln s!"block {k}: {repr a}\n  generated {repr b}"; bad := bad + 1
  unless decide ((Sem.tlsOf s.prog) = tls) do
    IO.eprintln s!"thread-locals {repr (Sem.tlsOf s.prog)}\n  generated {repr tls}"; bad := bad + 1
  -- The roots, each from the generated side's memory.
  let mut m := m₀
  let mut stuck := #[]
  for r in rows do
    let want := r.run m
    match ((Sem.run s.prog s!"{stem}.{r.name}" []).run m).run, want with
    | none, some _ => stuck := stuck.push r.name
    | none, none => pure ()
    | some (.ok (v, m₁)), some (.ok (w, m₂)) =>
      unless v == .int false 32 w && decide (view m₁ = view m₂) do
        IO.eprintln s!"{r.name}: another result or memory"; bad := bad + 1
    | some (.error e), some (.error e') =>
      unless reprStr e == reprStr e' do
        IO.eprintln s!"{r.name}: {repr e}, generated {repr e'}"; bad := bad + 1
    | some _, _ => IO.eprintln s!"{r.name}: another outcome"; bad := bad + 1
    if let some (.ok (_, m')) := want then
      unless r.name.startsWith "u" do m := m'
  let list (l : List String) := if l.isEmpty then "none" else " ".intercalate l
  IO.println s!"{own.length} blocks, without bytes: {list names} ({lits.length} blocks); \
    {rows.length} roots, stuck: {list stuck.toList}"
  return if bad == 0 then 0 else 1

