import PackedCasts.V0_14_1.TupleItems
import PackedCasts.Show

/-! `tuple_items.zig` (Zig 0.14.1, 0.15.2): kernel-checked results, then `main` prints the lines of
`native.zig`'s cases. A tuple item is the exporter's layout (`Zig.Enc.tupleCons`): each field at
its offset, padding undefined. It is written for Zig 0.15.2; the module of 0.14.1 is that one
with the version renamed (`check.sh`, `scripts/fixtures.py instance`). -/

open Zig PackedCasts.V0_14_1.TupleItems PackedCastsShow

namespace PackedCasts.V0_14_1.ModelTuple

def f32 (b : Nat) : Zig.F32 := Zig.Float.ofBits (BitVec.ofNat 32 b)

/-- Byte 1 of each pair is padding: the integer is `.unspecified`. -/
theorem pairsToInt_padding : (pairsToInt #v[(0x11, 0x2233), (0x44, 0x5566)]).run =
    some (.error .unspecified) := by
  decide +kernel
/-- Field 1 of item 1 is at offset 6, not 5: the padding byte is skipped. -/
theorem intToPair11_ok : (intToPair11 0x5566004422330011#64).run = some (.ok 0x5566) := by
  decide +kernel
theorem intToPair00_ok : (intToPair00 0x5566004422330011#64).run = some (.ok 0x11) := by
  decide +kernel
theorem intToWide1_ok :
    (intToWide1 0x12345678000000000000005A0000000000000000#192).run = some (.ok 0x12345678) := by
  decide +kernel
theorem intToWide2_ok :
    (intToWide2 0x12345678000000000000005A0000000000000000#192).run = some (.ok 0x5A) := by
  decide +kernel
/-- A tuple field of a tuple: its bytes in place, no padding. -/
theorem nestedToInt_ok : (nestedToInt #v[((1, 2), 0x0304), ((5, 6), 0x0708)]).run =
    some (.ok 0x0708060503040201#64) := by
  decide +kernel
theorem intToNested_ok : (intToNested 0x0708060503040201#64).run = some (.ok 6) := by
  decide +kernel
theorem onesToInt_ok : (onesToInt #v[0x11223344, 0x55667788]).run =
    some (.ok 0x5566778811223344#64) := by
  decide +kernel
theorem intToOptPair_ok : (intToOptPair 0x0001BEEF0000000000000000#96).run = some (.ok 0xBEEF) := by
  decide +kernel
theorem intToOptPair_null : (intToOptPair 0x0000BEEF0000000000000000#96).run = some (.ok 0xFFFF) := by
  decide +kernel
/-- Item 1's flag byte holds 2 (`Zig.Enc.optionRepr`): `.unspecified`. -/
theorem intToOptPair_badFlag : (intToOptPair 0x0002BEEF0000000000000000#96).run =
    some (.error .unspecified) := by
  decide +kernel
theorem intToHolder_ok : (intToHolder 0x0000CAFE0000000000000000#96).run = some (.ok 0xCAFE) := by
  decide +kernel

def mixed : BitVec 96 := 0x00A500003F80000002000000#96

/-- The packed struct field at offset 10 and the enum field at offset 3 of a mixed tuple. -/
theorem intToMixedHi_ok : (intToMixedHi mixed).run = some (.ok 0xA) := by decide +kernel
theorem intToMixedMode_ok : (intToMixedMode mixed).run = some (.ok .high) := by decide +kernel
/-- Byte 2 (the `bool` field) holds 2: no `bool` has that byte, so reading the item is illegal
(`Zig.Enc Bool`), even for another field. -/
theorem intToMixedMode_badBool :
    (intToMixedMode 0x00A500003F80000002020000#96).run = some (.error .illegal) := by
  decide +kernel

/-- A `u24` field's padding byte (byte 3 of its slot) is undefined: the integer is `.unspecified`. -/
theorem trisToInt_padding : (trisToInt #v[(0x123456, 0x78), (0x9ABCDE, 0xF0)]).run =
    some (.error .unspecified) := by
  decide +kernel
/-- The LLVM backend reads a `u24` field without its padding byte, whatever it holds (0x77 here;
the self-hosted x86_64 backend's model says `.unspecified`: `ModelTupleX64`). -/
theorem intToTri10_padding : (intToTri10 0x0000009A771234560000000000000000#128).run =
    some (.ok 0x123456) := by
  decide +kernel
theorem intToTri11_ok : (intToTri11 0x0000009A771234560000000000000000#128).run =
    some (.ok 0x9A) := by
  decide +kernel
/-- An `i12` field whose four bits above it in its slot are zero: the value. -/
theorem intToOdd10_ok : (intToOdd10 0x005D0ABC00000000#64).run = some (.ok 0xABC) := by
  decide +kernel
/-- Those bits nonzero (3 here; also the sign's extension 0xF): the LLVM backend ignores them
(natively `0xabc`), but the storage encoding of a `uN`/`iN` decodes a partial byte only when its
bits above the integer are zero, so the model says `.unspecified`, which matches any native value
(a conservative over-approximation, as for an `i12` item of an array). -/
theorem intToOdd10_upper : (intToOdd10 0x005D3ABC00000000#64).run = some (.error .unspecified) := by
  decide +kernel

def main : IO Unit := do
  line "tup_pairsToInt" (pairsToInt #v[(0x11, 0x2233), (0x44, 0x5566)])
  line "tup_intToPair11" (intToPair11 0x5566004422330011#64)
  line "tup_intToPair00" (intToPair00 0x5566004422330011#64)
  line "tup_widesToInt" (widesToInt #v[(1, 2, 3), (4, 5, 6)])
  line "tup_intToWide1" (intToWide1 0x12345678000000000000005A0000000000000000#192)
  line "tup_intToWide2" (intToWide2 0x12345678000000000000005A0000000000000000#192)
  line "tup_nestedToInt" (nestedToInt #v[((1, 2), 0x0304), ((5, 6), 0x0708)])
  line "tup_intToNested" (intToNested 0x0708060503040201#64)
  line "tup_mixedToInt"
    (mixedToInt #v[(#v[1, 2], true, .low, f32 0x3F800000, { a := 3, b := 4 }, { lo := 5, hi := 6 })])
  line "tup_intToMixedF" (intToMixedF mixed)
  line "tup_intToMixedHi" (intToMixedHi mixed)
  line "tup_intToMixedMode" (intToMixedMode mixed)
  line "tup_onesToInt" (onesToInt #v[0x11223344, 0x55667788])
  line "tup_intToOne1" (intToOne1 0x5566778811223344#64)
  line "tup_optPairsToInt" (optPairsToInt #v[some (0x11, 0x2233), none])
  line "tup_intToOptPair" (intToOptPair 0x0001BEEF0000000000000000#96)
  line "tup_intToOptPairNull" (intToOptPair 0x0000BEEF0000000000000000#96)
  line "tup_holdersToInt" (holdersToInt #v[{ t := (1, 2), c := 3 }, { t := (4, 5), c := 6 }])
  line "tup_intToHolder" (intToHolder 0x0000CAFE0000000000000000#96)
  line "tup_trisToInt" (trisToInt #v[(0x123456, 0x78), (0x9ABCDE, 0xF0)])
  line "tup_intToTri10" (intToTri10 0x0000009A001234560000000000000000#128)
  line "tup_intToTri11" (intToTri11 0x0000009A001234560000000000000000#128)
  line "tup_intToOdd10" (intToOdd10 0x005D0ABC00000000#64)

end PackedCasts.V0_14_1.ModelTuple
