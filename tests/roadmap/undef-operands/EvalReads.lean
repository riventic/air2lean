import UndefArgs.Gen

/-! The roots `reads*` of `args.zig` in the model (`expected-reads.txt`): a callee may read the `undefined`
argument, so it is carried as bytes, and what reads it is `.unspecified`. `UndefArgs.Gen` is the translation of one
export (`test_args.py`). -/

open Zig

/-- The result as its caller reads it. -/
class Row (α : Type) where
  read : α → MemM String

instance : Row (Result (BitVec 32)) := ⟨fun x => StateT.lift do pure (toString (← x).toNat)⟩
instance : Row (Result (Bytes (BitVec 64))) :=
  ⟨fun x => StateT.lift do pure (toString (← (← x).get (BitVec 64) 0).toNat)⟩
/-- A store of the bytes reads none. -/
instance : Row (MemM Unit) := ⟨fun x => do x; pure "null"⟩

def row {α : Type} [Row α] (name : String) (x : α) : IO Unit := do
  let out := match ((Row.read x).run' (UndefArgs.mem0 .fresh)).run with
    | some (.ok v) => v
    | some (.error .unspecified) => "unspecified"
    | some (.error e) => s!"error {repr e}"
    | none => "none"
  IO.println s!"{name} {out}"

def main : IO Unit := do
  row "readsValue" UndefArgs.readsValue
  row "readsIf false" (UndefArgs.readsIf false)
  row "readsIf true" (UndefArgs.readsIf true)
  row "readsLater 0" (UndefArgs.readsLater 0)
  row "readsLater 3" (UndefArgs.readsLater 3)
  row "readsThrough 5" (UndefArgs.readsThrough 5)
  row "readsAddress" UndefArgs.readsAddress
  row "readsStore" UndefArgs.readsStore
