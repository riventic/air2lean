import Args.Gen

/-! The defined roots of `args.zig` in the model, in the format of `args_native.zig`
(`expected-args.txt`). `Args.Gen` is the translation of one export (`test_args.py`). -/

open Zig

/-- The outcome of a root, pure or over the memory of the program start. -/
class Row (α : Type) where
  show_ : α → String

def outcome : Result (BitVec 32) → String := fun r => match r.run with
  | some (.ok v) => toString v.toNat
  | some (.error e) => s!"error {repr e}"
  | none => "none"

instance : Row (Result (BitVec 32)) := ⟨outcome⟩
instance : Row (MemM (BitVec 32)) := ⟨fun x => outcome (x.run' (Args.mem0 .fresh))⟩

def roots (x : BitVec 32) : List (String × String) := [
  ("argInt", Row.show_ (Args.argInt x)), ("argSigned", Row.show_ (Args.argSigned x)),
  ("argWide", Row.show_ (Args.argWide x)), ("argFloat", Row.show_ (Args.argFloat x)),
  ("argBool", Row.show_ (Args.argBool x)), ("argEnum", Row.show_ (Args.argEnum x)),
  ("argStruct", Row.show_ (Args.argStruct x)), ("argPartial", Row.show_ (Args.argPartial x)),
  ("argPacked", Row.show_ (Args.argPacked x)), ("argOptional", Row.show_ (Args.argOptional x)),
  ("argErrorSet", Row.show_ (Args.argErrorSet x)),
  ("argErrorUnion", Row.show_ (Args.argErrorUnion x)), ("argUnion", Row.show_ (Args.argUnion x)),
  ("argArray", Row.show_ (Args.argArray x)), ("argVector", Row.show_ (Args.argVector x)),
  ("argSlice", Row.show_ (Args.argSlice x)), ("argPointer", Row.show_ (Args.argPointer x)),
  ("argOptPointer", Row.show_ (Args.argOptPointer x)), ("argPassed", Row.show_ (Args.argPassed x)),
  ("argAround", Row.show_ (Args.argAround x)), ("argIndirect", Row.show_ (Args.argIndirect x)),
  ("argIndirectPtr", Row.show_ (Args.argIndirectPtr x))]

/-- The address of an `undefined` pointer is `.illegal`, whatever the oracle: a native
`ReleaseSafe` build may see a different one at each use. -/
def ptrBit (word : BitVec 64) : Option (Except Zig.Error Bool) :=
  ((Args.ptrBit).run' (Args.mem0 .fresh #[word])).run

#guard [0, 4, 0xFFFFFFFFFFFFFFFF].all fun w => match ptrBit w with
  | some (.error .illegal) => true
  | _ => false

def main : IO Unit := do
  let rows := ([0, 5, 4294967294] : List (BitVec 32)).map fun x => (x, roots x)
  for k in [:(roots 0).length] do
    for (x, r) in rows do
      if let some (name, out) := r[k]? then IO.println s!"{name} {x.toNat} {out}"
