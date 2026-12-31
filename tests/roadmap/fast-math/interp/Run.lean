import Air2Lean.Air.Anon
import Air2Lean.Air.Normalize
import Air2Lean.Check
import Air2Lean.FastMath
import Air2Lean.SemGlobals
import Air2Lean.SemUndefPtr
import Air2Lean.UndefFlow

/-! The AIR interpreter against the generated code on the admitted exports of regions.zig and ceil.zig (check.sh): both
run the program that `FastMath.lower` makes. Each row runs one function on both sides from the same memory, once for
each sequence of words of the oracle. Any difference of the result, the error, the memory or the number of words read
fails the run, and so does a function whose result depends on the words, or does not, against its row. -/

open Air2Lean

namespace FastInterp

/-- What a program can see of the memory, and how many words of the oracle it has read. -/
def view (m : Zig.Mem) : List (List Zig.Byte × Nat × String × Bool × Nat) × String × Nat :=
  (m.blocks.toList.map fun b => (b.bytes.toList, b.align, reprStr b.kind, b.live, b.addr), reprStr m.footprint,
    m.arbitraryNext)

/-- The program of the export `dir`, as the translator passes it to the emitter. -/
def program (dir : System.FilePath) : IO Sem.Start := do
  let paths := ((← dir.readDir).filter (·.fileName.endsWith ".json")).qsort (·.fileName < ·.fileName)
  let (names, texts) := Anon.renumberAllWithNames (← paths.mapM (IO.FS.readFile ·.path))
  let funcs ← texts.mapM fun text => IO.ofExcept do
    let f ← normalize (← Raw.parseFile text)
    check f
    pure f
  let funcs := ((names.map (· ++ ".json")).zip funcs).qsort (·.1 < ·.1) |>.map (·.2)
  let funcs ← IO.ofExcept do FastMath.lower (← carryUndefined (← resolveExterns funcs #[] #[] false) (fun _ => false) none)
  let s ← IO.ofExcept (Sem.withGlobals { funcs })
  pure { s with prog := Sem.carryProgram (Sem.undefPtrProgram s.prog) }

/-- One call: the arguments of the interpreter, and the generated code on the same ones. -/
structure Row where
  fn : String
  args : List Sem.Value
  gen : Zig.MemM Sem.Value

/-- Word `k` of the sequence `s`: every third or so is 0, the others have up to 16 bits. -/
def mixed (s k : Nat) : BitVec 64 :=
  let x := (k * k * 2654435761 + (s + 1) * (k + 3) * 40503) % 65536
  if x % 3 == 0 then 0 else .ofNat 64 (x >>> (x % 16))

/-- Sequences of words: none, ones that change only the last bits, ones that give the float below 3 or 7 (`f64`) and
below 1 or 3 (`f32`), and some that change more. `compare` requires that no call reads more words. -/
def oracles : List (Array (BitVec 64)) :=
  [#[], .replicate 512 1, .replicate 512 2, .replicate 512 0x000FFFFFFFFFFFFF, .replicate 512 0x0007FFFFFFFFFFFF,
    .replicate 512 0x00FFFFFF, .replicate 512 0x007FFFFF] ++ (List.range 13).map fun s => ((List.range 512).map (mixed s)).toArray

def f64 (bits : Nat) : Zig.Float .f64 := ⟨BitVec.ofNat _ bits⟩
def f32 (bits : Nat) : Zig.Float .f32 := ⟨BitVec.ofNat _ bits⟩

/-- 1, 3, -7, 0.1, 10^16, -0, 2^31 and NaN. -/
def operands : List (Zig.Float .f64) :=
  [0x3FF0000000000000, 0x4008000000000000, 0xC01C000000000000, 0x3FB999999999999A, 0x4341C37937E08000,
    0x8000000000000000, 0x41E0000000000000, 0x7FF8000000000000].map f64

/-- 1, 2, 3, -7, 0.1, 0 and infinity. -/
def operands32 : List (Zig.Float .f32) :=
  [0x3F800000, 0x40000000, 0x40400000, 0xC0E00000, 0x3DCCCCCD, 0, 0x7F800000].map f32

/-- The program of the export `dir`, whose generated start memory is `mem0`, on the `rows` over the memory that
`start` makes. `fixed`: the functions whose result no word changes, since they use only leaves. -/
def compare (dir : System.FilePath) (mem0 : Array (BitVec 64) → Zig.Mem) {α : Type} (start : Zig.MemM α)
    (rows : α → List Row) (fixed : List String := []) : IO Unit := do
  let s ← program dir
  let some own := s.mem .fresh | throw (IO.userError "the program has an `extern` global")
  unless decide (view own = view (mem0 #[])) do throw (IO.userError "another memory at program start")
  let _ : Sem.Models s.prog := ⟨fun _ _ => StateT.lift Sem.stuck⟩
  let mut bad := 0
  let mut kinds : List String := []
  -- The functions, those with a value on some row, and those whose result some words change.
  let mut seen : List String := []
  let mut valued : List String := []
  let mut changed : List String := []
  let some (.ok (_, _)) := (start.run (mem0 #[])).run | throw (IO.userError "no start memory")
  let count := match (start.run (mem0 #[])).run with | some (.ok (a, _)) => (rows a).length | _ => 0
  for k in List.range count do
    let mut strict : Option Sem.Value := none
    for words in oracles do
      let some (.ok (a, m)) := (start.run (mem0 words)).run | throw (IO.userError "no start memory")
      let some r := (rows a)[k]? | throw (IO.userError "no row")
      let got := ((Sem.run s.prog r.fn r.args).run m).run
      let ok : Bool := match got, (r.gen.run m).run with
        | some (.ok (v, m₁)), some (.ok (w, m₂)) => v == w && decide (view m₁ = view m₂) && m₁.arbitraryNext ≤ 512
        | some (.error e), some (.error e') => reprStr e == reprStr e'
        | _, _ => false
      kinds := (match got with | none => "stuck" | some (.ok _) => "value" | some (.error _) => "error") :: kinds
      unless seen.contains r.fn do seen := r.fn :: seen
      if let some (.ok (v, _)) := got then
        unless valued.contains r.fn do valued := r.fn :: valued
        if words.isEmpty then strict := some v
        else if strict.any (· != v) && !changed.contains r.fn then changed := r.fn :: changed
      unless ok do
        IO.eprintln s!"{r.fn}, row {k}, words {words.toList.take 4}: the interpreter differs from the generated code"
        bad := bad + 1
  IO.println s!"{dir}: {seen.length} functions, {kinds.length} calls: {kinds.count "value"} values, \
    {kinds.count "error"} errors, {kinds.count "stuck"} stuck"
  for f in seen do
    unless valued.contains f do IO.eprintln s!"{f}: no row has a value"; bad := bad + 1
    if changed.contains f == fixed.contains f then
      IO.eprintln s!"{f}: words change a result: {changed.contains f}"; bad := bad + 1
  unless bad == 0 do throw (IO.userError s!"{bad} differences")

/-- The export that the environment variable `name` names. -/
def dirOf (name : String) : IO System.FilePath := do
  let some v ← IO.getEnv name | throw (IO.userError s!"{name} is not set")
  pure v

end FastInterp
