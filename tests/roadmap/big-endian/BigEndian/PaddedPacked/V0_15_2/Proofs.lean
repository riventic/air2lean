import BigEndian.PaddedPacked.V0_15_2.S390x.Gen
import BigEndian.PaddedPacked.V0_15_2.Mips64.Gen
import BigEndian.PaddedPacked.V0_15_2.X64.Gen
import BigEndian.PaddedPacked.V0_15_2.Expected

/-!
# T03: packed types with padding bytes at both byte orders

`padded_packed.zig` translated from its s390x-linux, mips64-linux (big endian) and x86_64-linux
(little endian) exports by one Zig version (`check.sh`). The file of the 0.17.1 translations is
written; the older versions use the same proofs with their own namespaces (`scripts/fixtures.py
instance`). Where the padding of a big-endian value is, and whether a store defines it, is the
version's own (`BigEndian.PaddedPacked.V0_15_2.Expected`, written per version): first and extended
from Zig 0.17, last and undefined before. The round trips for every width are in
`ZigLean/PackedExtLemmas.lean`.

Each defined byte is the one `padded_packed.zig`'s native test expects on that target
(`check.sh --native`). `undef` is a byte that the model leaves undefined: the padding of a value
whose top bit is set (natively `00` or `ff`, by the signedness of the backing integer, which the
export does not record), and at little endian every padding byte.
-/

namespace BigEndian.PaddedPacked.V0_15_2.Proofs

open Zig BigEndian.PaddedPacked.V0_15_2 Expected

/-- What a read of byte `0`, …, `n - 1` gives from the memory `m`. -/
def reads (m : Mem) (n : Nat) (f : BitVec 64 → MemM (BitVec 8)) : List Read :=
  (List.range n).map fun i => ((f (BitVec.ofNat 64 i)).run' m).run

/-- `1.0 : f16`. -/
def one : F16 := ⟨0x3c00⟩

/-- A quiet NaN `f16`. -/
def nan : F16 := ⟨0x7e00⟩

/-! ## s390x-linux (big endian) -/

/-- The value bytes and the padding of `u24`, `u17`, `u40` and `i24` backings. -/
theorem structs_s390x :
    let m := S390x.mem0 .fresh
    reads m 4 (S390x.structByte 0x2bcdef) = image [b 0] [b 0x2b, b 0xcd, b 0xef] ∧
    reads m 4 (S390x.structByte 0xabcdef) = image [undef] [b 0xab, b 0xcd, b 0xef] ∧
    reads m 4 (S390x.structByte17 0x0abcd) = image [b 0] [topByte (b 0), b 0xab, b 0xcd] ∧
    reads m 4 (S390x.structByte17 0x1abcd) = image [undef] [undef, b 0xab, b 0xcd] ∧
    reads m 8 (S390x.structByte40 0x1234567890) =
      image [b 0, b 0, b 0] [b 0x12, b 0x34, b 0x56, b 0x78, b 0x90] ∧
    reads m 4 (S390x.signedByte 0x123456) = image [b 0] [b 0x12, b 0x34, b 0x56] ∧
    reads m 4 (S390x.signedByte 0xfffffe) = image [undef] [b 0xff, b 0xff, b 0xfe] ∧
    reads m 8 (S390x.arrayByte 0x123456 0x654321) =
      image [b 0] [b 0x12, b 0x34, b 0x56] ++ image [b 0] [b 0x65, b 0x43, b 0x21] := by
  decide +kernel

/-- A float field: a NaN's bytes are undefined, the other field's and the padding are not. -/
theorem float_s390x :
    let m := S390x.mem0 .fresh
    reads m 4 (S390x.floatByte { h := one, x := 0x56 }) = image [b 0] [b 0x56, b 0x3c, b 0] ∧
    reads m 4 (S390x.floatByte { h := nan, x := 0x56 }) = image [b 0] [b 0x56, undef, undef] := by
  decide +kernel

/-- A load of stored bytes; a field read and written through its bit-pointer, which keeps the
other field and the padding. -/
theorem fields_s390x :
    let m := S390x.mem0 .fresh
    ((S390x.structFromBytes (bytes 0 0x12 0x34 0x56)).run' m).run = some (.ok 0x123456) ∧
    ((S390x.readField 0x2bcdef : MemM _).run' m).run = some (.ok 0x2bcd) ∧
    reads m 4 (S390x.writeFieldByte 0x2bcdef 0x11) = image [b 0] [b 0x2b, b 0xcd, b 0x11] := by
  decide +kernel

/-- A packed union: the same bytes, and every field at its low bits. -/
theorem unions_s390x :
    let m := S390x.mem0 .fresh
    reads m 4 (S390x.unionByte 0x2bcdef) = image [b 0] [b 0x2b, b 0xcd, b 0xef] ∧
    ((S390x.unionFromBytes (bytes 0 0x12 0x34 0x56)).run' m).run = some (.ok 0x123456) ∧
    ((S390x.unionLow 0x2bcdef : MemM _).run' m).run = some (.ok 0xef) := by
  decide +kernel

/-- Dirty padding (`77`) is never a copy's: natively a union's copy writes its own padding, and an
aggregate's `memcpy` keeps the `77`, which the model does not promise. -/
theorem copies_s390x :
    let m := S390x.mem0 .fresh
    reads m 4 (S390x.unionCopyByte (bytes 0 0x12 0x34 0x56)) =
      image [b 0] [b 0x12, b 0x34, b 0x56] ∧
    reads m 4 (S390x.unionCopyByte (bytes 0x77 0x12 0x34 0x56)) =
      dirtyCopy [b 0x12, b 0x34, b 0x56, undef] ∧
    reads m 4 (S390x.unionCopyByte (bytes 0x77 0x92 0x34 0x56)) =
      image [undef] [b 0x92, b 0x34, b 0x56] ∧
    reads m 8 (S390x.aggregateCopyByte (bytes 0x77 0x12 0x34 0x56 ++ bytes 0 0x65 0x43 0x21)) =
      dirtyCopy [b 0x12, b 0x34, b 0x56, undef, b 0x65, b 0x43, b 0x21, undef] ∧
    reads m 8 (S390x.aggregateCopyByte (bytes 0 0x12 0x34 0x56 ++ bytes 0x77 0xe5 0x43 0x21)) =
      image [b 0] [b 0x12, b 0x34, b 0x56] ++ image [undef] [b 0xe5, b 0x43, b 0x21] := by
  decide +kernel

/-! ## mips64-linux (big endian) -/

theorem structs_mips64 :
    let m := Mips64.mem0 .fresh
    reads m 4 (Mips64.structByte 0x2bcdef) = image [b 0] [b 0x2b, b 0xcd, b 0xef] ∧
    reads m 4 (Mips64.structByte 0xabcdef) = image [undef] [b 0xab, b 0xcd, b 0xef] ∧
    reads m 4 (Mips64.structByte17 0x0abcd) = image [b 0] [topByte (b 0), b 0xab, b 0xcd] ∧
    reads m 4 (Mips64.structByte17 0x1abcd) = image [undef] [undef, b 0xab, b 0xcd] ∧
    reads m 8 (Mips64.structByte40 0x1234567890) =
      image [b 0, b 0, b 0] [b 0x12, b 0x34, b 0x56, b 0x78, b 0x90] ∧
    reads m 4 (Mips64.signedByte 0x123456) = image [b 0] [b 0x12, b 0x34, b 0x56] ∧
    reads m 4 (Mips64.signedByte 0xfffffe) = image [undef] [b 0xff, b 0xff, b 0xfe] ∧
    reads m 8 (Mips64.arrayByte 0x123456 0x654321) =
      image [b 0] [b 0x12, b 0x34, b 0x56] ++ image [b 0] [b 0x65, b 0x43, b 0x21] := by
  decide +kernel

theorem float_mips64 :
    let m := Mips64.mem0 .fresh
    reads m 4 (Mips64.floatByte { h := one, x := 0x56 }) = image [b 0] [b 0x56, b 0x3c, b 0] ∧
    reads m 4 (Mips64.floatByte { h := nan, x := 0x56 }) = image [b 0] [b 0x56, undef, undef] := by
  decide +kernel

theorem fields_mips64 :
    let m := Mips64.mem0 .fresh
    ((Mips64.structFromBytes (bytes 0 0x12 0x34 0x56)).run' m).run = some (.ok 0x123456) ∧
    ((Mips64.readField 0x2bcdef : MemM _).run' m).run = some (.ok 0x2bcd) ∧
    reads m 4 (Mips64.writeFieldByte 0x2bcdef 0x11) = image [b 0] [b 0x2b, b 0xcd, b 0x11] := by
  decide +kernel

theorem unions_mips64 :
    let m := Mips64.mem0 .fresh
    reads m 4 (Mips64.unionByte 0x2bcdef) = image [b 0] [b 0x2b, b 0xcd, b 0xef] ∧
    ((Mips64.unionFromBytes (bytes 0 0x12 0x34 0x56)).run' m).run = some (.ok 0x123456) ∧
    ((Mips64.unionLow 0x2bcdef : MemM _).run' m).run = some (.ok 0xef) := by
  decide +kernel

theorem copies_mips64 :
    let m := Mips64.mem0 .fresh
    reads m 4 (Mips64.unionCopyByte (bytes 0 0x12 0x34 0x56)) =
      image [b 0] [b 0x12, b 0x34, b 0x56] ∧
    reads m 4 (Mips64.unionCopyByte (bytes 0x77 0x12 0x34 0x56)) =
      dirtyCopy [b 0x12, b 0x34, b 0x56, undef] ∧
    reads m 4 (Mips64.unionCopyByte (bytes 0x77 0x92 0x34 0x56)) =
      image [undef] [b 0x92, b 0x34, b 0x56] ∧
    reads m 8 (Mips64.aggregateCopyByte (bytes 0x77 0x12 0x34 0x56 ++ bytes 0 0x65 0x43 0x21)) =
      dirtyCopy [b 0x12, b 0x34, b 0x56, undef, b 0x65, b 0x43, b 0x21, undef] ∧
    reads m 8 (Mips64.aggregateCopyByte (bytes 0 0x12 0x34 0x56 ++ bytes 0x77 0xe5 0x43 0x21)) =
      image [b 0] [b 0x12, b 0x34, b 0x56] ++ image [undef] [b 0xe5, b 0x43, b 0x21] := by
  decide +kernel

/-! ## x86_64-linux (little endian): the value bytes first at every version -/

theorem structs_x64 :
    let m := X64.mem0 .fresh
    reads m 4 (X64.structByte 0x2bcdef) = [b 0xef, b 0xcd, b 0x2b, undef] ∧
    reads m 4 (X64.structByte17 0x0abcd) = [b 0xcd, b 0xab, undef, undef] ∧
    reads m 8 (X64.structByte40 0x1234567890) =
      [b 0x90, b 0x78, b 0x56, b 0x34, b 0x12, undef, undef, undef] ∧
    reads m 4 (X64.signedByte 0xfffffe) = [b 0xfe, b 0xff, b 0xff, undef] ∧
    reads m 8 (X64.arrayByte 0x123456 0x654321) =
      [b 0x56, b 0x34, b 0x12, undef, b 0x21, b 0x43, b 0x65, undef] := by
  decide +kernel

theorem float_x64 :
    let m := X64.mem0 .fresh
    reads m 4 (X64.floatByte { h := one, x := 0x56 }) = [b 0, b 0x3c, b 0x56, undef] ∧
    reads m 4 (X64.floatByte { h := nan, x := 0x56 }) = [undef, undef, b 0x56, undef] := by
  decide +kernel

theorem fields_x64 :
    let m := X64.mem0 .fresh
    ((X64.structFromBytes #v[0x56, 0x34, 0x12, 0]).run' m).run = some (.ok 0x123456) ∧
    ((X64.readField 0x2bcdef : MemM _).run' m).run = some (.ok 0x2bcd) ∧
    reads m 3 (X64.writeFieldByte 0x2bcdef 0x11) = [b 0x11, b 0xcd, b 0x2b] := by
  decide +kernel

theorem unions_x64 :
    let m := X64.mem0 .fresh
    reads m 3 (X64.unionByte 0x2bcdef) = [b 0xef, b 0xcd, b 0x2b] ∧
    ((X64.unionFromBytes #v[0x56, 0x34, 0x12, 0]).run' m).run = some (.ok 0x123456) ∧
    ((X64.unionLow 0x2bcdef : MemM _).run' m).run = some (.ok 0xef) := by
  decide +kernel

theorem copies_x64 :
    let m := X64.mem0 .fresh
    reads m 4 (X64.unionCopyByte #v[0x56, 0x34, 0x12, 0x77]) = [b 0x56, b 0x34, b 0x12, undef] ∧
    reads m 8 (X64.aggregateCopyByte #v[0x56, 0x34, 0x12, 0x77, 0x21, 0x43, 0x65, 0]) =
      [b 0x56, b 0x34, b 0x12, undef, b 0x21, b 0x43, b 0x65, undef] := by
  decide +kernel

end BigEndian.PaddedPacked.V0_15_2.Proofs
