import Air2Lean.Air.Anon
import Air2Lean.Air.Normalize
import Air2Lean.Census
import Air2Lean.Check
import DeviceAsm.Gen
import DeviceEffects.Gen

/-! The AIR interpreter on a declared device (`ProgramEnv.device`) against the generated code, on the committed exports of
device_effects.zig and device_asm.zig (check-device.sh). Each row runs one function on both sides from the same memory,
once for each oracle of the device. Any difference of the result, the error, the trace of device events, the memory or
the steps fails the run, and so does a function outside the interpreter's coverage. -/

open Air2Lean Air2Lean.Sem

namespace DeviceInterp

/-- The program of the export `dir` under the contract of the file `contract`, as the translator passes it on. -/
def program (dir contract : System.FilePath) (only : String → Bool := fun _ => true) : IO Program := do
  let paths := ((← dir.readDir).filter fun e => e.fileName.endsWith ".json" && only e.fileName).qsort (·.fileName < ·.fileName)
  let device ← IO.ofExcept (DeviceContract.parse (← IO.FS.readFile contract))
  let (_, texts) := Anon.renumberAllWithNames (← paths.mapM (IO.FS.readFile ·.path))
  let funcs ← texts.mapM fun text => IO.ofExcept do
    let f ← normalize (← Raw.parseFile text)
    check f (some device)
    pure f
  pure { funcs, device := some device }

/-- One call: the arguments of the interpreter, and the generated code on the same ones. -/
structure Row where
  fn : String
  args : List Value
  gen : Zig.MemM Value

/-- What a program can see of the memory: its blocks, the device events and the steps. -/
def view (m : Zig.Mem) : List (List Zig.Byte × Bool × Nat) × List Zig.DevEvent × Nat :=
  (m.blocks.toList.map fun b => (b.bytes.toList, b.live, b.addr), m.dev.trace, m.ticks)

/-- Answers of a device: none, the number of events so far (so a status register becomes ready), and a mix of the
address, the width and the events. A third event without an answer. -/
def oracles : List Zig.DevState := [
  {},
  { oracle := fun tr _ bits => some (.ofNat bits tr.length), asmOracle := fun tr _ _ bits => some (.ofNat bits (tr.length * 41)) },
  { oracle := fun tr a bits => some (.ofNat bits (a + 77 * tr.length + bits)),
    asmOracle := fun tr t ins bits => some (.ofNat bits (2 ^ 63 - 5 * tr.length + t.length + ins.sum)) },
  { oracle := fun tr _ bits => if tr.length < 2 then some (.ofNat bits (3 * tr.length)) else none
    asmOracle := fun tr _ _ bits => if tr.length < 1 then some 9 else none }]

/-- The program `p` on the `rows` over the memory that `start` makes. -/
def compare (p : Program) {α : Type} (start : Zig.MemM α) (rows : α → List Row) : IO Unit := do
  let _ : Models p := ⟨fun _ _ => StateT.lift Sem.stuck⟩
  let mut bad := 0
  let mut calls := 0
  let mut valued : List String := []
  for f in p.funcs do
    for r in Census.semReasons p f do
      IO.eprintln s!"{f.name}: outside the coverage: {r}"; bad := bad + 1
  for dev in oracles do
    let some (.ok (a, m)) := (start.run { dev }).run | throw (IO.userError "no start memory")
    for (r, k) in (rows a).zipIdx do
      calls := calls + 1
      let got := ((Sem.run p r.fn r.args).run m).run
      let ok : Bool := match got, (r.gen.run m).run with
        | some (.ok (v, m₁)), some (.ok (w, m₂)) => v == w && decide (view m₁ = view m₂)
        | some (.error e), some (.error e') => decide (e = e')
        | _, _ => false
      if got matches some (.ok _) then valued := r.fn :: valued
      unless ok do
        IO.eprintln s!"{r.fn}, row {k}: the interpreter differs from the generated code"; bad := bad + 1
  for f in p.funcs do
    unless valued.contains f.name do IO.eprintln s!"{f.name}: no row has a value"; bad := bad + 1
  IO.println s!"{p.funcs.size} functions, {calls} calls: the interpreter is the generated code"
  unless bad == 0 do throw (IO.userError s!"{bad} differences")

/-- The registers of uart.json, an address that it does not declare, a misaligned one, and a block of the memory. -/
def uarts (own : Zig.Ptr) : List Zig.Ptr := [⟨none, 268435456⟩, ⟨none, 268435460⟩, ⟨none, 4096⟩, ⟨none, 268435458⟩, own]

def unit (x : Zig.MemM Unit) : Zig.MemM Value := do x; pure .void

def uartRows (own : Zig.Ptr) : List Row :=
  (uarts own).flatMap fun u => [
    ⟨"device_effects.clearStatus", [.ptr u], unit (DeviceEffects.clearStatus u)⟩,
    ⟨"device_effects.statusTwice", [.ptr u], .int false 32 <$> DeviceEffects.statusTwice u⟩,
    ⟨"device_effects.putc", [.ptr u, .int false 8 65], unit (DeviceEffects.putc u 65)⟩,
    ⟨"device_effects.sendThenStatus", [.ptr u, .int false 8 200], .int false 32 <$> DeviceEffects.sendThenStatus u 200⟩] ++
    [0, 1, 3, 4].map fun n =>
      ⟨"device_effects.writeAll", [.ptr u, .slice ⟨own, n⟩], unit (DeviceEffects.writeAll u ⟨own, n⟩)⟩

/-- Three bytes. -/
def bytes : Zig.MemM Zig.Ptr := do
  let p ← Zig.alloc .stack 3 1
  for (x, k) in [(7 : BitVec 8), 0, 255].zipIdx do Zig.store 1 (p.elem 1 k) x
  pure p

end DeviceInterp

open DeviceInterp in
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: Interp.lean DIRECTORY")
  let dir : System.FilePath := dir
  compare (← program (dir / "air/0.16.0") (dir / "uart.json") (· != "provenance.json")) bytes uartRows
  -- The other functions of device_asm.zig are no events of the contract.
  compare (← program (dir / "air-asm/0.16.0") (dir / "tsc.json") (· == "device_asm.elapsed.json")) (pure ())
    fun _ => [⟨"device_asm.elapsed", [], .int false 64 <$> DeviceAsm.elapsed⟩]
