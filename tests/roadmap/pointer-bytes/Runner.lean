-- Appended to the fresh `PtrBytes` translation (air/<version>, x86_64-linux) by check.sh.
-- Each line: a function, the integer words it reads its pointer from, and the model's outcome
-- (the returned address, or the error). expected/<version>.txt holds the lines: 0.14.1 and
-- 0.15.2 read only the loaded item of `arrayItem`'s array, later versions the whole array.
open Zig in
/-- A heap block holding the `usize` words `xs` as integer bytes. -/
private def words (xs : List Nat) : MemM Ptr := do
  let p ← alloc .heap (8 * xs.length) 8
  for (x, i) in xs.zipIdx do
    store 8 (p.add (8 * i)) (BitVec.ofNat 64 x)
  pure p

open Zig in
private def show' {α : Type} [ToString α] : Option (Except Error α) → String
  | some (.ok v) => toString v
  | some (.error e) => (reprStr e).replace "Zig.Error." ""
  | none => "divergence"

open Zig in
private def outcome {α : Type} [ToString α] (x : MemM α) : String :=
  show' ((x.run {}).run.map (·.map (·.1)))

open Zig in
private def concOutcome {α : Type} [ToString α] (x : ConcM PtrBytes.Tgt α) : String :=
  show' ((Sched.run ⟨.any, .available⟩ PtrBytes.dispatch 100 (fun _ => 0) x {}).run.map (·.map (·.1)))

private def natOf (v : BitVec 64) : Nat := v.toNat

private def line (name : String) (xs : List Nat) (r : String) : IO Unit :=
  IO.println s!"{name} {xs} {r}"

/-- Each function of one pointer read from the words at its argument. -/
private def cases : List (String × (Zig.Ptr → Zig.MemM (BitVec 64)) × List (List Nat)) :=
  [("probeAlign", PtrBytes.probeAlign, [[0], [0x1001], [0x1000]]),
   ("one8", PtrBytes.one8, [[0], [1], [0x1001]]),
   ("one32", PtrBytes.one32, [[0], [0x1001], [0x1002], [0x1000]]),
   ("many64", PtrBytes.many64, [[0], [0x1004], [0x1008]]),
   ("sentinel16", PtrBytes.sentinel16, [[0], [0x1001], [0x1002]]),
   ("slicePtr", PtrBytes.slicePtr, [[0, 3], [0x1002, 3], [0x1004, 3]]),
   ("fnPtr", PtrBytes.fnPtr, [[0], [0x1001], [0x1010]]),
   ("structField", PtrBytes.structField, [[5, 0], [5, 0x1001], [5, 0x1004]]),
   ("arrayItem", PtrBytes.arrayItem, [[0x1000, 0x1001], [0, 0x1004], [0x1000, 0x1004]]),
   ("optional32", PtrBytes.optional32, [[0], [0x1001], [0x1004]]),
   ("allowzero32", PtrBytes.allowzero32, [[0], [0x1001], [0x1004]]),
   ("cPtr32", PtrBytes.cPtr32, [[0], [0x1001], [0x1004]])]

def main : IO Unit := do
  for xs in [[0], [1], [0x1000]] do
    line "probe" xs (outcome (do PtrBytes.probe (← words xs)))
  for (name, f, inputs) in cases do
    for xs in inputs do
      line name xs (outcome (do natOf <$> f (← words xs)))
  for xs in [[0], [0x1001], [0x1004]] do
    line "unionField" xs (outcome (do natOf <$> PtrBytes.unionField (← words xs)))
  for xs in [[0], [0x1001], [0x1004]] do
    line "fromBytes" xs (outcome (do natOf <$> PtrBytes.fromBytes (← words xs)))
  for xs in [[0], [0x1001], [0x1004]] do
    line "atomic32" xs (concOutcome (do natOf <$> PtrBytes.atomic32 (← (words xs : Zig.MemM _))))
  -- A pointer stored and loaded keeps its own bytes: its block and address.
  IO.println s!"roundTrip {outcome (do
    let p ← Zig.alloc .heap 4 4
    pure (decide ((← PtrBytes.roundTrip p).toNat = (← Zig.ptrAddr p).toNat)))}"
