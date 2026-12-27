import UndefValues.Gen

/-!
The roots of values.zig in the model (`expected.txt`): each defined result is the one that `native.zig` prints,
and a root that reads an undefined part is `.unspecified`.
-/

open Zig

/-- The outcome of a root, over the initial memory if it uses memory. -/
class Root (α : Type) where
  run : α → Mem → Option (Except Error (BitVec 32))

instance : Root (Result (BitVec 32)) := ⟨fun x _ => x.run⟩
/-- A root that returns an undefined value untouched: the caller reads it. -/
instance : Root (Result (Bytes (BitVec 32))) := ⟨fun x _ => (x >>= (·.get (BitVec 32) 0)).run⟩
instance : Root (MemM (BitVec 32)) := ⟨fun x m => (x.run' m).run⟩

def rows : List (String × (Mem → Option (Except Error (BitVec 32)))) := [
  ("okStruct", Root.run (UndefValues.okStruct)),
  ("badStruct", Root.run (UndefValues.badStruct)),
  ("okStructOf 7", Root.run (UndefValues.okStructOf 7)),
  ("badStructOf 7", Root.run (UndefValues.badStructOf 7)),
  ("okWhole", Root.run (UndefValues.okWhole)),
  ("badWhole", Root.run (UndefValues.badWhole)),
  ("badScalar", Root.run (UndefValues.badScalar)),
  ("okArray", Root.run (UndefValues.okArray)),
  ("badArray", Root.run (UndefValues.badArray)),
  ("okArrayOf 7", Root.run (UndefValues.okArrayOf 7)),
  ("badArrayOf 7", Root.run (UndefValues.badArrayOf 7)),
  ("okTupleOf 7", Root.run (UndefValues.okTupleOf 7)),
  ("badTupleOf 7", Root.run (UndefValues.badTupleOf 7)),
  ("okNested", Root.run (UndefValues.okNested)),
  ("badNested", Root.run (UndefValues.badNested)),
  ("okNestedOf 7", Root.run (UndefValues.okNestedOf 7)),
  ("badNestedOf 7", Root.run (UndefValues.badNestedOf 7)),
  ("okOptional false", Root.run (UndefValues.okOptional false)),
  ("okOptional true", Root.run (UndefValues.okOptional true)),
  ("badOptional false", Root.run (UndefValues.badOptional false)),
  ("badOptional true", Root.run (UndefValues.badOptional true)),
  ("okOptionalOf false 7", Root.run (UndefValues.okOptionalOf false 7)),
  ("okOptionalOf true 7", Root.run (UndefValues.okOptionalOf true 7)),
  ("badOptionalOf false 7", Root.run (UndefValues.badOptionalOf false 7)),
  ("badOptionalOf true 7", Root.run (UndefValues.badOptionalOf true 7)),
  ("okResult false", Root.run (UndefValues.okResult false)),
  ("okResult true", Root.run (UndefValues.okResult true)),
  ("badResult false", Root.run (UndefValues.badResult false)),
  ("badResult true", Root.run (UndefValues.badResult true)),
  ("okTried false", Root.run (UndefValues.okTried false)),
  ("okTried true", Root.run (UndefValues.okTried true)),
  ("okTriedOf false 7", Root.run (UndefValues.okTriedOf false 7)),
  ("okTriedOf true 7", Root.run (UndefValues.okTriedOf true 7)),
  ("badTriedOf false 7", Root.run (UndefValues.badTriedOf false 7)),
  ("badTriedOf true 7", Root.run (UndefValues.badTriedOf true 7)),
  ("okChoice", Root.run (UndefValues.okChoice)),
  ("badChoice", Root.run (UndefValues.badChoice)),
  ("okChoiceOf 7", Root.run (UndefValues.okChoiceOf 7)),
  ("okRefs", Root.run (UndefValues.okRefs)),
  ("badRefs", Root.run (UndefValues.badRefs)),
  ("okBranch false", Root.run (UndefValues.okBranch false)),
  ("okBranch true", Root.run (UndefValues.okBranch true)),
  ("badBranch false", Root.run (UndefValues.badBranch false)),
  ("badBranch true", Root.run (UndefValues.badBranch true)),
  ("okParam", Root.run (UndefValues.okParam)),
  ("badParam", Root.run (UndefValues.badParam)),
  ("okThrough", Root.run (UndefValues.okThrough)),
  ("badThrough", Root.run (UndefValues.badThrough)),
  ("okCopies", Root.run (UndefValues.okCopies)),
  ("badCopies", Root.run (UndefValues.badCopies)),
  ("okField 7", Root.run (UndefValues.okField 7)),
  ("badField 7", Root.run (UndefValues.badField 7)),
  ("okPointer false", Root.run (UndefValues.okPointer false)),
  ("okPointer true", Root.run (UndefValues.okPointer true)),
  ("badPointer false", Root.run (UndefValues.badPointer false)),
  ("badPointer true", Root.run (UndefValues.badPointer true)),
  ("okPointerArg false", Root.run (UndefValues.okPointerArg false)),
  ("okPointerArg true", Root.run (UndefValues.okPointerArg true)),
  ("badPointerArg", Root.run (UndefValues.badPointerArg)),
  ("okFilled 7", Root.run (UndefValues.okFilled 7)),
  ("badFilled 7", Root.run (UndefValues.badFilled 7))]

def outcome : Option (Except Error (BitVec 32)) → String
  | some (.ok v) => toString v.toNat
  | some (.error .unspecified) => "unspecified"
  | some (.error e) => s!"error {repr e}"
  | none => "none"

def main : IO Unit := do
  for (name, f) in rows do
    IO.println s!"{name} {outcome (f (UndefValues.mem0 .fresh))}"
