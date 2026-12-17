import TupleMemory.V0_17_1.Gen
import ZigLean.Mem.TupleLaws
/-! `tuple_memory.zig` in the translation of one Zig version's export (`TupleMemory.V0_17_1.Gen`):
kernel-checked results, and `main` prints the lines of `native.zig`'s cases. It is written for
Zig 0.17.1; the modules of 0.14.1, 0.15.2 and 0.16.0 are this one with the version renamed
(`check.sh`, `scripts/fixtures.py instance`): the tuple rule is the same at every version
(`docs/aggregate-casts.md` §Tuples in memory). -/
open Zig TupleMemory.V0_17_1
namespace TupleMemory.V0_17_1.Model

/-- The result of running `f` from the translation's initial memory. -/
def result {α : Type} (f : MemM α) : Option (Except Error α) :=
  ((f.run (mem0 .fresh)).run).map (·.map Prod.fst)

/-! ## The tuple's image: its fields in declaration order -/

/-- `struct { u8, u32, u8 }` stores its `u32` at bytes 4-7 and its last `u8` at byte 8, as an
`extern` struct would (an `auto` struct of the same fields puts the `u32` at 0). -/
theorem byteAt_order :
    result (byteAt 0x11 0x22334455 0x66 0) = some (.ok 0x11) ∧
    result (byteAt 0x11 0x22334455 0x66 4) = some (.ok 0x55) ∧
    result (byteAt 0x11 0x22334455 0x66 7) = some (.ok 0x22) ∧
    result (byteAt 0x11 0x22334455 0x66 8) = some (.ok 0x66) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The dictionary of `struct { u8, u32, u8 }` is lawful by the generic rules, one Boolean check
per field (`Enc.tupleCons_lawful_of`). -/
theorem t3_lawful : @LawfulEnc (BitVec 8 × BitVec 32 × BitVec 8)
    (Enc.tupleCons 0 inferInstance (Enc.tupleCons 4 inferInstance
      (Enc.tupleLast 12 4 8 inferInstance))) :=
  haveI : @LawfulEnc (BitVec 8) (Enc.tupleLast 12 4 8 inferInstance) :=
    Enc.tupleLast_lawful _ (by decide)
  haveI : @LawfulEnc (BitVec 32 × BitVec 8)
      (Enc.tupleCons 4 inferInstance (Enc.tupleLast 12 4 8 inferInstance)) :=
    Enc.tupleCons_lawful_of _ _ (Enc.tupleLast_readsOnly _ (by decide)) (by decide) (by decide)
  Enc.tupleCons_lawful_of _ _
    (Enc.tupleCons_readsOnly _ _ (Enc.tupleLast_readsOnly _ (by decide)) (by decide))
    (by decide) (by decide)

/-! ## The cases -/

theorem storeLoad_ok : result (storeLoad 0x11 0x22334455 0x66) = some (.ok 0x223344cc) := by
  decide +kernel
theorem fieldPtr_ok : result (fieldPtr 0x100) = some (.ok 0x105) := by decide +kernel
theorem byPointer_ok : result (byPointer 0x1234 0x10000) = some (.ok 0x11234) := by decide +kernel
theorem nested_ok : result (nested 1 2 3) = some (.ok 6) := by decide +kernel
theorem zeroBit_ok : result (zeroBit 5 0x300) = some (.ok 0x305) := by decide +kernel
theorem inStruct_ok : result (inStruct 3 100) = some (.ok 0x68) := by decide +kernel
theorem inArray_ok : result (inArray 10 1000) = some (.ok 0x3f5) := by decide +kernel
theorem optional_ok : result (optional 4 50) = some (.ok 0x2e) := by decide +kernel
theorem unionPayload_ok : result (unionPayload 6 70) = some (.ok 0x4c) := by decide +kernel
theorem errPair_ok : result (errPair true 9) = some (.ok 0) ∧ result (errPair false 9) = some (.ok 9) := by
  constructor <;> decide +kernel
theorem sliceField_ok : result (sliceField 2) = some (.ok 0x31) := by decide +kernel

def hexN (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def fmt {n : Nat} : Option (Except Zig.Error (BitVec n)) → String
  | some (.ok v) => hexN v.toNat
  | some (.error e) => s!"error {repr e}"
  | none => "none"

def line {n : Nat} (name : String) (r : Option (Except Zig.Error (BitVec n))) : IO Unit :=
  IO.println s!"{name}: {fmt r}"

def main : IO Unit := do
  line "storeLoad" (result (storeLoad 0x11 0x22334455 0x66))
  for i in [0, 4, 5, 6, 7, 8] do
    line s!"byteAt{i}" (result (byteAt 0x11 0x22334455 0x66 (BitVec.ofNat 64 i)))
  line "fieldPtr" (result (fieldPtr 0x100))
  line "byPointer" (result (byPointer 0x1234 0x10000))
  line "nested" (result (nested 1 2 3))
  line "zeroBit" (result (zeroBit 5 0x300))
  line "inStruct" (result (inStruct 3 100))
  line "inArray" (result (inArray 10 1000))
  line "optional" (result (optional 4 50))
  line "unionPayload" (result (unionPayload 6 70))
  line "errPairFail" (result (errPair true 9))
  line "errPairOk" (result (errPair false 9))
  line "sliceField" (result (sliceField 2))

end TupleMemory.V0_17_1.Model
