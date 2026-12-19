import UnionFieldWrite.V0_17_1.Gen

/-! `union_field_write.zig` from the translation of one Zig version's export
(`UnionFieldWrite.V0_17_1.Gen`): kernel-checked results, then `main` prints the lines of
`native.zig`'s cases (`unspecified` matches any native value). It is written for Zig 0.17.1; the modules of 0.14.1, 0.15.2 and 0.16.0 are
that one with the version renamed (`check.sh`, `scripts/fixtures.py instance`).

The cases are the counterexample of
`docs/architecture-audit/2026-12-17-union-field-write-default.md`: before the fix a write of part
of an `extern` or `packed` union field decoded the whole field, took `default` where the bytes were
no value of its type, and wrote that value's bytes back, so the model derived `0x11` for
`externByte` where native code keeps the bytes (`0x0807060200000011`), and `hi = 0` for
`externPointer` where natively `hi` is the upper half of the address. -/

open Zig UnionFieldWrite.V0_17_1

namespace UnionFieldWrite.V0_17_1.Model

/-- A placement with every block above `2 ^ 32`, as a native stack is: the upper half of an
address is not 0, so `externPointer` tells a kept pointer byte from a zeroed one. -/
def high : Placement := { propose := fun b => some (0x7ffd_0000_0000 + 0x1000 * b) }

/-- The result of running `f` from the translation's initial memory at the placement `σ`. -/
def result {α : Type} (f : MemM α) (σ : Placement := high) : Option (Except Error α) :=
  ((f.run (mem0 σ)).run).map (·.map Prod.fst)

/-! ## The bytes a field write does not cover keep their values -/

/-- Byte 4 is `2`, not a `bool` at `W.flag`: it stays, and so do bytes 5 to 7. -/
theorem externByte_keeps :
    result (externByte 0x0807060202030405 0x11) = some (.ok 0x0807060200000011) := by
  decide +kernel
theorem externPtrField_keeps :
    result (externPtrField 0x0807060202030405 0x11) = some (.ok 0x0807060200000011) := by
  decide +kernel
/-- Two levels down (`u.w.inner.x`), behind a `bool` byte `2`. -/
theorem externNested_keeps :
    result (externNested 0x0807060504030202 0x11) = some (.ok 0x0000001104030202) := by
  decide +kernel
/-- The padding bytes 1 to 3 of the written struct keep their values. -/
theorem externPadding_keeps :
    result (externPadding 0x0807060504030201 0x11) = some (.ok 0x0807060504030211) := by
  decide +kernel
/-- The union as a field of a struct local. -/
theorem inStruct_keeps :
    result (inStruct 0x0807060202030405 0x11) = some (.ok 0x0807060200000011) := by
  decide +kernel
/-- A copy read through a pointer, written in part and stored back. -/
theorem viaCopy_keeps :
    result (viaCopy 0x0807060202030405 0x11) = some (.ok 0x0807060200000011) := by
  decide +kernel
/-- A packed union: the high byte `5`, not an `E`, stays. -/
theorem packedByte_keeps : result (packedByte 0x0500 0x11) = some (.ok 0x0511) := by
  decide +kernel
/-- A packed struct field at bit 8, above an enum field whose bits `5` are not a value. -/
theorem packedBits_keeps : result (packedBits 0x0028 0x11) = some (.ok 0x1128) := by
  decide +kernel

/-- The finding's case: the pointer's upper bytes stay, so `hi` is the upper half of the
address of `x` (`0x7ffd` here) and the result is 0, at this placement and at the fresh one. From
Zig 0.16 the read of `u.w.hi` is a load of those 4 bytes, whose pointer bytes `Zig.load` exposes:
0. Up to 0.15 it loads the whole union and reads `w` from the value (`Zig.Raw.get`), where a
pointer byte read as an integer is `.unspecified` (`intOfBytes`): an over-approximation, never a
wrong value. -/
theorem externPointer_keeps :
    result (externPointer 0x11) = some (.ok 0) ∨
      result (externPointer 0x11) = some (.error .unspecified) := by decide +kernel
theorem externPointer_keeps_fresh :
    result (externPointer 0x11) .fresh = some (.ok 0) ∨
      result (externPointer 0x11) .fresh = some (.error .unspecified) := by decide +kernel

/-- A write to the payload through opaque storage preserves the original error code. -/
theorem errorKept_busy : result (errorKept 0x11) = some (.ok 1) := by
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
  line "externByte" (result (externByte 0x0807060202030405 0x11))
  line "externPtrField" (result (externPtrField 0x0807060202030405 0x11))
  line "externNested" (result (externNested 0x0807060504030202 0x11))
  line "externPadding" (result (externPadding 0x0807060504030201 0x11))
  line "externPointer" (result (externPointer 0x11))
  line "inStruct" (result (inStruct 0x0807060202030405 0x11))
  line "viaCopy" (result (viaCopy 0x0807060202030405 0x11))
  line "packedByte" (result (packedByte 0x0500 0x11))
  line "packedBits" (result (packedBits 0x0028 0x11))
  line "errorKept" (result (errorKept 0x11))

end UnionFieldWrite.V0_17_1.Model
