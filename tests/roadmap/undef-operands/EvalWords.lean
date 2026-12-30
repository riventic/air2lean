import UndefWords.Gen

/-! The roots of `words.zig` in the model (`expected-words.txt`): which oracle word each `undefined` pointer of an
operand reads, and how many words the root reads. A pointer that read the word `w` has no block and the offset
`-1 - w`. `UndefWords.Gen` is the translation of one export (`test_args.py`). -/

open Zig UndefWords

class Row (α : Type) where
  row : α → List Int

instance : Row Ptr := ⟨fun p => if p.block.isSome then [] else [p.off]⟩
instance : Row Two := ⟨fun t => Row.row t.a ++ Row.row t.b⟩
instance : Row Three := ⟨fun t => Row.row t.a ++ [(t.n.toNat : Int)] ++ Row.row t.b⟩

def row {α : Type} [Row α] (call : String) (x : MemM α) : IO Unit := do
  let out := match (x.run (mem0 .fresh #[10, 20, 30, 40, 50, 60])).run with
    | some (.ok (v, m)) => " ".intercalate ((Row.row v ++ [(m.arbitraryNext : Int)]).map toString)
    | some (.error .unspecified) => "unspecified"
    | some (.error e) => s!"error {repr e}"
    | none => "none"
  IO.println s!"{call} -> {out}"

def main : IO Unit := do
  row "args" args
  row "argsSwapped" argsSwapped
  row "argAfter" argAfter
  row "argBefore" argBefore
  row "argNested" argNested
  row "argMade 9" (argMade 9)
  row "argUnion" argUnion
  row "argUnread" argUnread
  row "argCarried 0" (argCarried 0)
  row "argCarried 1" (argCarried 1)
  row "argIndirect 0" (argIndirect 0)
  row "argIndirect 1" (argIndirect 1)
  row "result" result
  row "resultStruct" resultStruct
  row "blockValue 0" (blockValue 0)
  row "blockValue 1" (blockValue 1)
  row "blockStruct 0" (blockStruct 0)
  row "blockStruct 1" (blockStruct 1)
  row "item 0" (item 0)
  row "item 1" (item 1)
  row "stored" stored
