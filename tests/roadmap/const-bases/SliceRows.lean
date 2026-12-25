import Slices.Gen

/-! The roots of slice_fields.zig in the model, in source order and in the format of
slice_native.zig: `NAME VALUE`. `Slices.Gen` is the translation of one version and target;
check.sh appends the `main` that lists its roots. -/

open Zig

/-- Print the row of each root, each in the memory that the one before it leaves. -/
def printRows (rows : List (String × MemM (BitVec 32))) (m : Mem) : IO Unit := do
  let mut m := m
  for (name, x) in rows do
    match (StateT.run x m).run with
    | some (.ok (v, m')) => IO.println s!"{name} {v.toNat}"; m := m'
    | some (.error e) => IO.println s!"{name} error {repr e}"
    | none => IO.println s!"{name} none"
