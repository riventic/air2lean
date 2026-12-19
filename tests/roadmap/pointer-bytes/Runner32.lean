-- Appended to the fresh `PtrBytes32` translation (air-wasm32/<version>, wasm32-freestanding) by
-- check.sh: the 32-bit pointer storage (`Zig.ptrEnc .w32`) reads no pointer from four integer
-- bytes either. expected/wasm32-<version>.txt holds the lines.
open Zig in
/-- A heap block holding the 32-bit `usize` words `xs` as integer bytes. -/
private def words (xs : List Nat) : MemM Ptr := do
  let p ← alloc .heap (4 * xs.length) 4
  for (x, i) in xs.zipIdx do
    store 4 (p.add (4 * i)) (BitVec.ofNat 32 x)
  pure p

open Zig in
private def show' {α : Type} [ToString α] : Option (Except Error α) → String
  | some (.ok v) => toString v
  | some (.error e) => (reprStr e).replace "Zig.Error." ""
  | none => "divergence"

open Zig in
private def outcome {α : Type} [ToString α] (x : MemM α) : String :=
  show' ((x.run {}).run.map (·.map (·.1)))

private def natOf (v : BitVec 32) : Nat := v.toNat

private def line (name : String) (xs : List Nat) (r : String) : IO Unit :=
  IO.println s!"{name} {xs} {r}"

private def cases : List (String × (Zig.Ptr → Zig.MemM (BitVec 32)) × List (List Nat)) :=
  [("probeAlign", PtrBytes32.probeAlign, [[0], [0x1001], [0x1000]]),
   ("one8", PtrBytes32.one8, [[0], [1], [0x1001]]),
   ("one32", PtrBytes32.one32, [[0], [0x1001], [0x1002], [0x1000]]),
   ("many64", PtrBytes32.many64, [[0], [0x1004], [0x1008]]),
   ("sentinel16", PtrBytes32.sentinel16, [[0], [0x1001], [0x1002]]),
   ("slicePtr", PtrBytes32.slicePtr, [[0, 3], [0x1002, 3], [0x1004, 3]]),
   ("structField", PtrBytes32.structField, [[5, 0], [5, 0x1001], [5, 0x1004]]),
   ("arrayItem", PtrBytes32.arrayItem, [[0x1000, 0x1001], [0, 0x1004], [0x1000, 0x1004]]),
   ("optional32", PtrBytes32.optional32, [[0], [0x1001], [0x1004]]),
   ("unionField", PtrBytes32.unionField, [[0], [0x1001], [0x1004]]),
   ("fromBytes", PtrBytes32.fromBytes, [[0], [0x1001], [0x1004]])]

def main : IO Unit := do
  for xs in [[0], [1], [0x1000]] do
    line "probe" xs (outcome (do PtrBytes32.probe (← words xs)))
  for (name, f, inputs) in cases do
    for xs in inputs do
      line name xs (outcome (do natOf <$> f (← words xs)))
  IO.println s!"punned {outcome (do PtrBytes32.punned (← Zig.alloc .heap 4 4))}"
