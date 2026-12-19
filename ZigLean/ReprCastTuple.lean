import ZigLean.ReprCast
import ZigLean.Mem.TupleLaws

/-!
# Representation casts: lawful tuple dictionaries

A tuple's dictionary (`Zig.Enc.tupleCons`/`tupleLast`, `ZigLean/Mem/Tuple.lean`) is lawful by the
generic rules of `ZigLean/Mem/TupleLaws.lean` (`Enc.tupleLast_lawful`, `Enc.tupleCons_lawful`,
the offsets' disjointness by `Enc.tupleLast_ignores` and `Enc.tupleCons_ignores`; the exporter's
ranges are `Air2Lean/Check.lean`'s `checkFieldRanges`). With it `reprCast_roundtrip` applies to
tuple items (`reprCast_tuples_u64`). Proof-only, like `ZigLean/ReprCast.lean`
(`docs/aggregate-casts.md`).
-/

namespace Zig

/-! ## A concrete case -/

/-- The dictionary of `struct { u8, u8, u16 }` at its offsets 0, 1, 2 (4 bytes, no padding). -/
@[instance_reducible] def tupleU8U8U16 : Enc (BitVec 8 × BitVec 8 × BitVec 16) :=
  Enc.tupleCons 0 inferInstance (Enc.tupleCons 1 inferInstance (Enc.tupleLast 4 2 2 inferInstance))

/-- It is lawful by the generic rules: each field inside the tuple, the ranges disjoint. -/
theorem tupleU8U8U16_lawful : @LawfulEnc _ tupleU8U8U16 :=
  haveI : @LawfulEnc (BitVec 16) (Enc.tupleLast 4 2 2 inferInstance) :=
    Enc.tupleLast_lawful _ (by decide)
  haveI : @LawfulEnc _ (Enc.tupleCons 1 inferInstance (Enc.tupleLast 4 2 2 inferInstance) :
      Enc (BitVec 8 × BitVec 16)) :=
    Enc.tupleCons_lawful _ _ (by decide) (Enc.tupleLast_ignores _ (by decide) (by decide))
  Enc.tupleCons_lawful _ _ (by decide)
    (Enc.tupleCons_ignores _ _ (Enc.tupleLast_ignores _ (by decide) (by decide)) (by decide)
      (by decide))

/-- No padding: `[2]struct { u8, u8, u16 } ↔ u64` round-trips (`reprCast_roundtrip`). -/
theorem reprCast_tuples_u64 :
    letI := tupleU8U8U16
    reprCast (BitVec 64) (#v[(0x11, 0x22, 0x4433), (0x55, 0x66, 0x8877)] :
        Vector (BitVec 8 × BitVec 8 × BitVec 16) 2) = pure 0x8877665544332211 ∧
      reprCast (Vector (BitVec 8 × BitVec 8 × BitVec 16) 2) (0x8877665544332211 : BitVec 64) =
        pure #v[(0x11, 0x22, 0x4433), (0x55, 0x66, 0x8877)] :=
  letI := tupleU8U8U16
  haveI := tupleU8U8U16_lawful
  haveI := lawfulEnc_vector (α := BitVec 8 × BitVec 8 × BitVec 16) 2
  haveI := lawfulEnc_bitVec 64
  reprCast_roundtrip (by decide +kernel)

end Zig
