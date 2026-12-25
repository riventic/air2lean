import Global.Gen

/-! The roots of parts.zig, tls.zig or escape.zig in the model, in source order, in the format of
native.zig: `NAME RESULT`. `Global.Gen` is the translation of one source and version; check.sh
appends the `main` that lists its roots. A root whose name starts with `u` reads an `undefined`
part or the number of an error; the memory it leaves is dropped, since native.zig does not run
it. -/

open Zig

/-- A root, pure or over the memory. -/
class Root (α : Type) where
  run : α → Mem → Option (Except Zig.Error (BitVec 32 × Mem))

instance : Root (Result (BitVec 32)) := ⟨fun x m => (do pure (← x, m) : Result _).run⟩
instance : Root (MemM (BitVec 32)) := ⟨fun x m => (StateT.run x m).run⟩

/-- A root by its name. -/
structure Row where
  name : String
  run : Mem → Option (Except Zig.Error (BitVec 32 × Mem))

def Row.of {α : Type} [Root α] (name : String) (x : α) : Row := ⟨name, Root.run x⟩

/-- Print the row of each root of `rows` from the memory `m`. -/
def printRows (rows : List Row) (m : Mem) : IO Unit := do
  let mut m := m
  for r in rows do
    match r.run m with
    | some (.ok (v, m')) =>
      IO.println s!"{r.name} {v.toNat}"
      unless r.name.startsWith "u" do m := m'
    | some (.error e) => IO.println s!"{r.name} error {repr e}"
    | none => IO.println s!"{r.name} none"
