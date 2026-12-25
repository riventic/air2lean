import EncExactness.V0_14_1.Expected
import EncExactness.V0_14_1.Gen
import EncExactness.V0_14_1.Opaque
import EncExactness.V0_14_1.UnionPadding

/-! `enc_exactness.zig` and `opaque_bytes.zig` from the translations of one Zig version's exports
(`EncExactness.V0_14_1.Gen` and `EncExactness.V0_14_1.Opaque`): kernel-checked results that hold
at every version, then `main` prints the lines of `native.zig`'s cases (`unspecified` matches any
native value). It is written for Zig 0.17.1; the modules of 0.14.1, 0.15.2 and 0.16.0 are that one
with the version renamed (`check.sh`, `scripts/fixtures.py instance`).

The padded-integer reads are the counterexample of `docs/architecture-audit/enc-exactness.md`:
before the fix the 0.17.1 model read the `u16` `0x0200` as the `i10` `-512`, where native 0.17.1
ReleaseSafe code reads `512` on aarch64 (no `i10` at all: `trunc nsw` poison) and `-512` on
x86_64. The per-version statements are `ZigLean/EndianLemmas.lean`'s `intEncExt_*` and
`EncExactness/Rows.lean`. -/

open Zig EncExactness.V0_14_1

namespace EncExactness.V0_14_1.Model

/-- The result of running `f` from the translation's initial memory. -/
def result {α : Type} (f : MemM α) : Option (Except Error α) :=
  ((f.run (mem0 .fresh)).run).map (·.map Prod.fst)

/-- The result of running the atomic `f` (a thread program) from the translation's initial
memory, on its one thread. -/
def cresult {α : Type} (f : ConcM Tgt α) : Option (Except Error α) :=
  ((Sched.run ⟨.any, .available⟩ dispatch 100000 (fun _ => 0) f (mem0 .fresh)).run).map
    (·.map Prod.fst)

/-- A stored `i24` reads back as stored at every version: the store and the load use one
encoding (`intEncOf` up to 0.16.0, `intEncExt` from 0.17.0). -/
theorem i24RoundTrip_exact : result (i24RoundTrip (-2)) = some (.ok (-2)) := by decide +kernel

/-- The byte of a stored `bool` read as a `u8` is the version's own value (`Expected.boolByte`):
1 from 0.17, no value up to 0.16 (`store i1`: bits 1 to 7 unspecified). -/
theorem boolByte_stored : result (boolByte true) = Expected.boolByte := by decide +kernel

/-- The byte `0x01` of a `u8` store reads as `true` at every version: from 0.17 a `u8` load and
`trunc nuw` define it, up to 0.16 `load i1` reads its bit 0 by premise TRU-07. -/
theorem boolOfU8_one : result (boolOfU8 1) = some (.ok 1) := by decide +kernel

/-- A stored `bool` reads back at every version (up to 0.16 `store i1`, then `load i1`). -/
theorem boolRoundTrip_exact : result (boolRoundTrip true) = some (.ok 1) := by decide +kernel

/-- Bit 0 of an otherwise `undefined` byte, written by a bit-pointer store, is no `bool` at every
version: native ReleaseSafe code of 0.14.1 to 0.16.0 reads the byte `0xaa` as the `bool`
(`expected/`). -/
theorem boolOfBitStore_unspecified : result (boolOfBitStore false) = some (.error .unspecified) := by
  decide +kernel

/-- A memory that holds a vtable (block 0), and an allocator with it and a context pointer. -/
def vtableMem : Mem := Mem.ofGlobals .fresh [(Array.replicate 32 (.int 0), 8, .constGlobal)]
def allocator : Opaque.mem_Allocator := ⟨⟨some 0, 8⟩, ⟨some 0, 0⟩⟩

/-- The `vtable` word of an allocator read as a `u64` is the vtable's address at every version, as
in native code: the allocator is the translated struct of two pointers. (A model handle in its
place has no address, and the read no value: `docs/architecture-audit/model-handle-bytes.md`.) -/
theorem allocatorWord_address :
    ((Opaque.allocatorWord allocator).run vtableMem).run.map (·.map Prod.fst) =
      vtableMem.blocks[0]?.map fun vtable => .ok (BitVec.ofInt 64 vtable.addr) := by
  decide +kernel

/-- A case of `union_padding.zig`: a function with a memory effect, or a pure one where the
version keeps the union in a local. -/
class RunUnion (β : Type) (n : outParam Nat) where
  go : β → Option (Except Error (BitVec n))
instance {n : Nat} : RunUnion (MemM (BitVec n)) n :=
  ⟨fun f => ((f.run (UnionPadding.mem0 .fresh)).run).map (·.map Prod.fst)⟩
instance {n : Nat} : RunUnion (Result (BitVec n)) n := ⟨fun f => f.run⟩

/-- A packed union initialized through its `i24` field and read through its `u24` field: the
version's own value (`Expected.initThenUnsigned24`): no value from 0.17, where the read is poison
(the x86_64 Debug code of 0.17.1's LLVM backend returns `0xffffffff`), `0xffffff` up to 0.16.
Before the fix the 0.17.1 model returned `0xffffff`
(`docs/architecture-audit/enc-exactness.md`, BUG-4). -/
theorem initThenUnsigned24_stored :
    RunUnion.go (UnionPadding.initThenUnsigned24 (-1)) = Expected.initThenUnsigned24 := by
  decide +kernel

/-- The field that was written reads back, and so does the whole union, at every version. -/
theorem sameField24_exact :
    RunUnion.go (UnionPadding.sameField24 (-1)) = some (.ok (-1)) := by decide +kernel
theorem wholeCast24_exact :
    RunUnion.go (UnionPadding.wholeCast24 (-1)) = some (.ok 0xffffff) := by decide +kernel

/-- A field without padding bits has a value at every version. -/
theorem signedThenUnsigned32_exact :
    RunUnion.go (UnionPadding.signedThenUnsigned32 (-1)) = some (.ok 0xffffffff) := by
  decide +kernel

def hexN (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def fmt {n : Nat} : Option (Except Zig.Error (BitVec n)) → String
  | some (.ok v) => hexN v.toNat
  | some (.error .unspecified) => "unspecified"
  | some (.error e) => s!"error {repr e}"
  | none => "none"

def line {n : Nat} (name : String) (r : Option (Except Zig.Error (BitVec n))) : IO Unit :=
  IO.println s!"{name}: {fmt r}"

def main : IO Unit := do
  line "i10ZeroPad" (result (i10ZeroPad 0x0200))
  line "u24SetPad" (result (u24SetPad 0x01000005))
  line "i24ZeroPad" (result (i24ZeroPad 0x00800000))
  line "e24SetPad" (result (e24SetPad 0x01000005))
  line "i10StoreBytes" (result (i10StoreBytes (-1)))
  line "u24StoreBytes" (result (u24StoreBytes 5))
  line "i24RoundTrip" (result (i24RoundTrip (-2)))
  line "boolByte" (result (boolByte true))
  line "boolOfU8Zero" (result (boolOfU8 0))
  line "boolOfU8One" (result (boolOfU8 1))
  line "boolOfAtomicU8" (cresult (boolOfAtomicU8 1))
  line "boolOfMemset" (result (boolOfMemset 1))
  line "boolRoundTrip" (result (boolRoundTrip true))
  line "boolOfAtomicBool" (cresult (boolOfAtomicBool true))
  line "boolOfBitStore" (result (boolOfBitStore false))
  -- Native prints whether the word is 0 (an address otherwise varies with the build).
  let w := ((Opaque.allocatorWord allocator).run vtableMem).run.map (·.map Prod.fst)
  line "allocatorWordIsZero" (w.map (·.map fun v => (if v = 0 then 1 else 0 : BitVec 8)))
  line "signedThenUnsigned7" (RunUnion.go (UnionPadding.signedThenUnsigned7 (-1)))
  line "signedThenUnsigned8" (RunUnion.go (UnionPadding.signedThenUnsigned8 (-1)))
  line "signedThenUnsigned24" (RunUnion.go (UnionPadding.signedThenUnsigned24 (-1)))
  line "unsignedThenSigned24" (RunUnion.go (UnionPadding.unsignedThenSigned24 (0xffffff)))
  line "signedThenUnsigned32" (RunUnion.go (UnionPadding.signedThenUnsigned32 (-1)))
  line "signedThenUnsigned33" (RunUnion.go (UnionPadding.signedThenUnsigned33 (-1)))
  line "initThenUnsigned24" (RunUnion.go (UnionPadding.initThenUnsigned24 (-1)))
  line "sameField24" (RunUnion.go (UnionPadding.sameField24 (-1)))
  line "wholeCast24" (RunUnion.go (UnionPadding.wholeCast24 (-1)))
  line "globalSignedThenUnsigned24" (RunUnion.go (UnionPadding.globalSignedThenUnsigned24 (-1)))
  line "pointerSignedThenUnsigned24" (RunUnion.go (UnionPadding.pointerSignedThenUnsigned24 (-1)))
  line "signedThenEnum" (RunUnion.go (UnionPadding.signedThenEnum (-1)))

end EncExactness.V0_14_1.Model
