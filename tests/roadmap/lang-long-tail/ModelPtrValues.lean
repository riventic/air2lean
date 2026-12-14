import LangLongTail.PtrValues

/-! Pointer values: the translated `ptr_values.zig` against `probe_ptr_values.zig`'s native output.

    lake env lean --run tests/roadmap/lang-long-tail/ModelPtrValues.lean <native output>

(with the compiled `LangLongTail.PtrValues` of a version on `LEAN_PATH`, as `check.sh` does)
prints the probe's lines from the translation and fails unless the native file has exactly these
lines. The lines are address facts of genuine pointers (one place's address equals itself, two
places' differ, a field's and an item's offset) and values read through them; raw addresses are
not compared.

Elaborating this file also checks the classification (`Func.ptrValueAt`, `docs/generated-code.md`
§Memory): every function with a pointer value runs in `Zig.MemM`, also the ones whose pointer is
read from integer bytes, where no parameter, return value or escaping local has one; their
results are not compared (a pointer read from integer bytes, `Zig.Raw.get`). The negative,
`unionIntOnly`, uses only the union's integer field and stays pure (`Zig.Result`). -/

open PtrValues Zig

example : BitVec 64 → MemM (BitVec 64) := addrOfUnion
example : BitVec 64 → MemM (BitVec 64) := addrOfVarUnion
example : BitVec 64 → MemM (BitVec 64) := addrOfOptUnion
example : BitVec 64 → MemM (BitVec 64) := fieldAddrOfUnion
example : BitVec 64 → BitVec 64 → MemM Bool := unionPtrEq
example : BitVec 64 → MemM (BitVec 32) := loadThroughUnion
example : BitVec 64 → MemM Unit := storeThroughUnion
example : BitVec 64 → Result (BitVec 64) := unionIntOnly

def showOutcome {α : Type} (f : α → String) : Except Error α → String
  | .ok v => f v
  | .error e => s!"model-error {repr e}"

def runM {α : Type} (f : α → String) (r : MemM α) : String :=
  match (r.run (mem0 .fresh)).run with
  | some v => showOutcome (fun p => f p.1) v
  | none => "model-none"

def runR {α : Type} (f : α → String) (r : Result α) : String :=
  match r.run with
  | some v => showOutcome f v
  | none => "model-none"

def inputs : List Nat := [0, 1, 7, 0xffffffff]

def modelLines : List String :=
  [s!"selfEqual {runM toString selfEqual}",
   s!"distinctLocals {runM toString distinctLocals}",
   s!"fieldDistance {runM (toString ·.toNat) fieldDistance}"] ++
  inputs.map (fun x => s!"callItemDistance {x} {runM (toString ·.toNat) (callItemDistance (.ofNat 32 x))}") ++
  inputs.map (fun x => s!"unionRoundTrip {x} {runM (toString ·.toNat) (unionRoundTrip (.ofNat 32 x))}") ++
  inputs.map (fun x => s!"unionIntOnly {x} {runR (toString ·.toNat) (unionIntOnly (.ofNat 64 x))}")

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: ModelPtrValues.lean <native output>"; return 2
  let native := (← IO.FS.lines path).toList.filter (· ≠ "")
  if native == modelLines then
    IO.println s!"ptr_values: {modelLines.length} native lines match the model"
    return 0
  IO.eprintln "ptr_values: the native output differs from the model"
  for m in modelLines do
    unless native.contains m do IO.eprintln s!"  model only:  {m}"
  for n in native do
    unless modelLines.contains n do IO.eprintln s!"  native only: {n}"
  return 1
