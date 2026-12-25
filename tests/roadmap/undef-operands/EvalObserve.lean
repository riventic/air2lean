import UndefObserve.Gen
import ZigLean.Sep.Core.Conc

/-! The roots of `observe.zig` in the model: the `real*` roots and `undefCarry` as
`observe_native.zig` prints them (`expected-observe.txt`), and every other `undef*` root
`.unspecified` for every oracle word: its result depends on the address of an `undefined` pointer, on
whether it is null (`Zig.Ptr.isUndef`), or on an undefined item of a local array. -/

open Zig

/-- The outcome of a root over a memory; a function with an atomic operation runs in one thread. -/
class Root (α : Type) where
  run : α → Mem → Option (Except Error Bool)

instance : Root (Result Bool) := ⟨fun x _ => x.run⟩
instance : Root (MemM Bool) := ⟨fun x m => (x.run' m).run⟩
instance {Tgt : Type} : Root (ConcM Tgt Bool) := ⟨fun x m => ((Sched.soloRun 16 x).run' m).run⟩

def pairs : List (String × (Mem → Option (Except Error Bool)) × (Mem → Option (Except Error Bool))) := [
  ("IsSet", Root.run UndefObserve.undefIsSet, Root.run UndefObserve.realIsSet),
  ("IsNull", Root.run UndefObserve.undefIsNull, Root.run UndefObserve.realIsNull),
  ("Unwraps", Root.run UndefObserve.undefUnwraps, Root.run UndefObserve.realUnwraps),
  ("SliceSet", Root.run UndefObserve.undefSliceSet, Root.run UndefObserve.realSliceSet),
  ("SetInMemory", Root.run UndefObserve.undefSetInMemory, Root.run UndefObserve.realSetInMemory),
  ("CIsNull", Root.run UndefObserve.undefCIsNull, Root.run UndefObserve.realCIsNull),
  ("Equal", Root.run UndefObserve.undefEqual, Root.run UndefObserve.realEqual),
  ("OptEqual", Root.run UndefObserve.undefOptEqual, Root.run UndefObserve.realOptEqual),
  ("Below", Root.run UndefObserve.undefBelow, Root.run UndefObserve.realBelow),
  ("AddressBit", Root.run UndefObserve.undefAddressBit, Root.run UndefObserve.realAddressBit),
  ("FieldBit", Root.run UndefObserve.undefFieldBit, Root.run UndefObserve.realFieldBit),
  ("ItemSet", Root.run UndefObserve.undefItemSet, Root.run UndefObserve.realItemSet),
  ("Exchange", Root.run UndefObserve.undefExchange, Root.run UndefObserve.realExchange),
  ("Carry", Root.run UndefObserve.undefCarry, Root.run UndefObserve.realCarry),
  ("ArrayItem", Root.run UndefObserve.undefArrayItem, Root.run UndefObserve.realArrayItem),
  ("ItemOfItem", Root.run UndefObserve.undefItemOfItem, Root.run UndefObserve.realItemOfItem)]

def outcome : Option (Except Error Bool) → String
  | some (.ok v) => toString v
  | some (.error e) => s!"error {repr e}"
  | none => "none"

/-- The outcome for each oracle word that the `undefined` pointer may take, once if they agree. -/
def outcomes (f : Mem → Option (Except Error Bool)) : String :=
  " ".intercalate ([0, 4, 0xFFFFFFFFFFFFFFFF].map fun w =>
    outcome (f (UndefObserve.mem0 .fresh #[w]))).eraseDups

def main : IO Unit := do
  for (name, undef, real) in pairs do
    IO.println s!"undef{name} {outcomes undef}"
    IO.println s!"real{name} {outcomes real}"
