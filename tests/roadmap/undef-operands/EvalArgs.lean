import UndefArgs.Gen

/-! The defined roots of `args.zig` in the model, in the format of `args_native.zig`
(`expected-args.txt`). `UndefArgs.Gen` is the translation of one export (`test_args.py`). -/

open Zig

/-- The outcome of a root, pure or over the memory of the program start. -/
class Row (α : Type) where
  show_ : α → String

def outcome : Result (BitVec 32) → String := fun r => match r.run with
  | some (.ok v) => toString v.toNat
  | some (.error e) => s!"error {repr e}"
  | none => "none"

instance : Row (Result (BitVec 32)) := ⟨outcome⟩
/-- The oracle words that an `undefined` value may take. -/
def words : List (BitVec 64) := [0, 4, 0xFFFFFFFFFFFFFFFF]

/-- The outcome for each oracle word, once if they agree. -/
instance : Row (MemM (BitVec 32)) := ⟨fun x =>
  " ".intercalate (words.map fun w => outcome (x.run' (UndefArgs.mem0 .fresh #[w]))).eraseDups⟩

def roots (x : BitVec 32) : List (String × String) := [
  ("argInt", Row.show_ (UndefArgs.argInt x)), ("argSigned", Row.show_ (UndefArgs.argSigned x)),
  ("argWide", Row.show_ (UndefArgs.argWide x)), ("argFloat", Row.show_ (UndefArgs.argFloat x)),
  ("argBool", Row.show_ (UndefArgs.argBool x)), ("argEnum", Row.show_ (UndefArgs.argEnum x)),
  ("argStruct", Row.show_ (UndefArgs.argStruct x)), ("argPartial", Row.show_ (UndefArgs.argPartial x)),
  ("argPacked", Row.show_ (UndefArgs.argPacked x)), ("argOptional", Row.show_ (UndefArgs.argOptional x)),
  ("argErrorSet", Row.show_ (UndefArgs.argErrorSet x)),
  ("argErrorUnion", Row.show_ (UndefArgs.argErrorUnion x)), ("argUnion", Row.show_ (UndefArgs.argUnion x)),
  ("argArray", Row.show_ (UndefArgs.argArray x)), ("argVector", Row.show_ (UndefArgs.argVector x)),
  ("argSlice", Row.show_ (UndefArgs.argSlice x)), ("argPointer", Row.show_ (UndefArgs.argPointer x)),
  ("argOptPointer", Row.show_ (UndefArgs.argOptPointer x)), ("argPassed", Row.show_ (UndefArgs.argPassed x)),
  ("argAround", Row.show_ (UndefArgs.argAround x)), ("argIndirect", Row.show_ (UndefArgs.argIndirect x)),
  ("argIndirectPtr", Row.show_ (UndefArgs.argIndirectPtr x))]

/-- The address of an `undefined` pointer is `.unspecified`, whatever the oracle: a native
`ReleaseSafe` build may see a different one at each use, and goes on. -/
def ptrBit (word : BitVec 64) : Option (Except Zig.Error Bool) :=
  ((UndefArgs.ptrBit).run' (UndefArgs.mem0 .fresh #[word])).run

#guard words.all fun w => match ptrBit w with
  | some (.error .unspecified) => true
  | _ => false

def main : IO Unit := do
  let rows := ([0, 5, 4294967294] : List (BitVec 32)).map fun x => (x, roots x)
  for k in [:(roots 0).length] do
    for (x, r) in rows do
      if let some (name, out) := r[k]? then IO.println s!"{name} {x.toNat} {out}"
