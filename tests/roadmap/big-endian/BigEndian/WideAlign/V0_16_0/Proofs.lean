import BigEndian.WideAlign.V0_16_0.S390x.Gen
import BigEndian.WideAlign.V0_16_0.Mips64.Gen
import BigEndian.WideAlign.V0_16_0.X64.Gen

/-!
# T03: the targets' alignment caps

`wide_align.zig` translated from its s390x-linux, mips64-linux (big endian) and x86_64-linux
(little endian) exports by one Zig version (`check.sh`). The file of the 0.17.1 translations is
written; the files of 0.16.0, 0.15.2 and 0.14.1 are it with that version's names
(`scripts/fixtures.py instance`). s390x aligns integers above 64 bits and `f128` to 8 bytes, and
from Zig 0.17 vectors of 16 bytes or more; mips64 aligns integers to 8 at Zig 0.14.1
(`docs/profiles.md` §Alignment caps). The generated code stores them with the capped encodings
(`Zig.intEncOf .big n (some 8)`, …, `ZigLean/Endian.lean`), and each aggregate below is item 1 of
an array in memory read through a pointer in another function, at the compiler's stride. Each
value is the one `wide_align.zig`'s native test expects on that target (`check.sh --native`).
-/

namespace BigEndian.WideAlign.V0_16_0.Proofs

open Zig BigEndian.WideAlign.V0_16_0

/-! ## The capped layouts -/

/-- `u128` and `f128` keep their size and align to 8; `u136` takes 24 bytes, not 32; a vector
keeps its size. -/
theorem capped_layouts :
    (intEncOf .big 128 (some 8)).size = 16 ∧ (intEncOf .big 128 (some 8)).align = 8 ∧
    (intEncOf .big 136 (some 8)).size = 24 ∧ (intEncOf .big 136).size = 32 ∧
    (floatEncOf .big .f128 (some 8)).align = 8 ∧
    (Vec.packedEncOf .big 3 64 id id (some 8)).size = 32 ∧
    (Vec.packedEncOf .big 3 64 id id (some 8)).align = 8 := by
  decide

def u128v : BitVec 128 := 0x0102030405060708090a0b0c0d0e0f10
def u136v : BitVec 136 := 0x110102030405060708090a0b0c0d0e0f10
def le128 : Vector (BitVec 8) 16 :=
  #v[0x10, 0x0f, 0x0e, 0x0d, 0x0c, 0x0b, 0x0a, 0x09, 0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01]
def be128 : Vector (BitVec 8) 16 := le128.reverse
def le136 : Vector (BitVec 8) 17 := le128 ++ #v[(0x11 : BitVec 8)]
/-- `1.5`: sign 0, exponent `0x3fff`, fraction `0x8000…`. -/
def f15 : F128 := ⟨0x3fff8000000000000000000000000000⟩
def be_f15 : Vector (BitVec 8) 16 := #v[0x3f, 0xff, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def v4 : Vec (BitVec 32) 4 := ⟨#v[1, 2, 3, 4]⟩
def v3 : Vec (BitVec 64) 3 := ⟨#v[1, 0x0102030405060708, 3]⟩

/-! ## s390x-linux (big endian, every cap) -/

theorem caps_s390x :
    ((S390x.u128Bytes u128v).run' (S390x.mem0 .fresh)).run = some (.ok be128) ∧
    ((S390x.i128FromBytes be128).run' (S390x.mem0 .fresh)).run = some (.ok u128v) ∧
    ((S390x.u136Bytes u136v).run' (S390x.mem0 .fresh)).run = some (.ok le136.reverse) ∧
    ((S390x.f128Bytes f15).run' (S390x.mem0 .fresh)).run = some (.ok be_f15) ∧
    ((S390x.externByte8 f15).run' (S390x.mem0 .fresh)).run = some (.ok 0x3f) ∧
    ((S390x.arrayItem u136v).run' (S390x.mem0 .fresh)).run = some (.ok u136v) ∧
    ((S390x.structField 3 u128v).run' (S390x.mem0 .fresh)).run = some (.ok (u128v + 3)) ∧
    ((S390x.optional u128v true).run' (S390x.mem0 .fresh)).run = some (.ok u128v) ∧
    ((S390x.optional u128v false).run' (S390x.mem0 .fresh)).run = some (.ok 7) ∧
    ((S390x.errorUnion u128v true).run' (S390x.mem0 .fresh)).run = some (.ok u128v) ∧
    ((S390x.errorUnion u128v false).run' (S390x.mem0 .fresh)).run = some (.ok 9) ∧
    ((S390x.taggedUnion u136v).run' (S390x.mem0 .fresh)).run = some (.ok u136v) ∧
    ((S390x.packedHi u128v).run' (S390x.mem0 .fresh)).run = some (.ok 0x0102030405060708) ∧
    ((S390x.enumTag u128v).run' (S390x.mem0 .fresh)).run = some (.ok u128v) ∧
    ((S390x.vectorLane v4).run' (S390x.mem0 .fresh)).run = some (.ok 3) ∧
    ((S390x.wideVectorLane v3).run' (S390x.mem0 .fresh)).run = some (.ok 0x0102030405060708) ∧
    ((S390x.vectorField 5 v4).run' (S390x.mem0 .fresh)).run = some (.ok 9) := by
  decide +kernel

def u192x : BitVec 192 := 0x0102030405060708090a0b0c0d0e0f101112131415161718
def u192y : BitVec 192 := 0xa1a2a3a4a5a6a7a8b1b2b3b4b5b6b7b8c1c2c3c4c5c6c7c8

/-- A `u192` fills its 24 bytes under s390x's cap, so `[2]u192` and `@Vector(2, u192)` are at
one byte stride, and their `@bitCast` keeps every lane: from Zig 0.16 `v[1]` is read from the
stored vector at that stride (`Check.lean`'s `byteStridedLane` under the cap), while 0.14/0.15
keep the value without touching memory (a `Zig.Result`, lifted into `Zig.MemM` here so one
statement covers every version). x86_64, and mips64 from 0.15, where a `u192` takes 32 bytes,
do not export the function. -/
theorem u192_lanes_s390x :
    (((S390x.u192Lanes u192x u192y : Zig.MemM (BitVec 192))).run' (S390x.mem0 .fresh)).run =
      some (.ok (u192y - u192x)) := by
  decide +kernel

/-! ## mips64-linux (big endian, integers capped at Zig 0.14.1 only) -/

theorem caps_mips64 :
    ((Mips64.u128Bytes u128v).run' (Mips64.mem0 .fresh)).run = some (.ok be128) ∧
    ((Mips64.i128FromBytes be128).run' (Mips64.mem0 .fresh)).run = some (.ok u128v) ∧
    ((Mips64.u136Bytes u136v).run' (Mips64.mem0 .fresh)).run = some (.ok le136.reverse) ∧
    ((Mips64.f128Bytes f15).run' (Mips64.mem0 .fresh)).run = some (.ok be_f15) ∧
    ((Mips64.externByte8 f15).run' (Mips64.mem0 .fresh)).run = some (.ok 0) ∧
    ((Mips64.arrayItem u136v).run' (Mips64.mem0 .fresh)).run = some (.ok u136v) ∧
    ((Mips64.structField 3 u128v).run' (Mips64.mem0 .fresh)).run = some (.ok (u128v + 3)) ∧
    ((Mips64.optional u128v true).run' (Mips64.mem0 .fresh)).run = some (.ok u128v) ∧
    ((Mips64.optional u128v false).run' (Mips64.mem0 .fresh)).run = some (.ok 7) ∧
    ((Mips64.errorUnion u128v true).run' (Mips64.mem0 .fresh)).run = some (.ok u128v) ∧
    ((Mips64.errorUnion u128v false).run' (Mips64.mem0 .fresh)).run = some (.ok 9) ∧
    ((Mips64.taggedUnion u136v).run' (Mips64.mem0 .fresh)).run = some (.ok u136v) ∧
    ((Mips64.packedHi u128v).run' (Mips64.mem0 .fresh)).run = some (.ok 0x0102030405060708) ∧
    ((Mips64.enumTag u128v).run' (Mips64.mem0 .fresh)).run = some (.ok u128v) ∧
    ((Mips64.vectorLane v4).run' (Mips64.mem0 .fresh)).run = some (.ok 3) ∧
    ((Mips64.wideVectorLane v3).run' (Mips64.mem0 .fresh)).run = some (.ok 0x0102030405060708) ∧
    ((Mips64.vectorField 5 v4).run' (Mips64.mem0 .fresh)).run = some (.ok 9) := by
  decide +kernel

/-! ## x86_64-linux (little endian, no cap) -/

theorem caps_x64 :
    ((X64.u128Bytes u128v).run' (X64.mem0 .fresh)).run = some (.ok le128) ∧
    ((X64.i128FromBytes le128).run' (X64.mem0 .fresh)).run = some (.ok u128v) ∧
    ((X64.u136Bytes u136v).run' (X64.mem0 .fresh)).run = some (.ok le136) ∧
    ((X64.f128Bytes f15).run' (X64.mem0 .fresh)).run = some (.ok be_f15.reverse) ∧
    ((X64.externByte8 f15).run' (X64.mem0 .fresh)).run = some (.ok 0) ∧
    ((X64.arrayItem u136v).run' (X64.mem0 .fresh)).run = some (.ok u136v) ∧
    ((X64.structField 3 u128v).run' (X64.mem0 .fresh)).run = some (.ok (u128v + 3)) ∧
    ((X64.optional u128v true).run' (X64.mem0 .fresh)).run = some (.ok u128v) ∧
    ((X64.optional u128v false).run' (X64.mem0 .fresh)).run = some (.ok 7) ∧
    ((X64.errorUnion u128v true).run' (X64.mem0 .fresh)).run = some (.ok u128v) ∧
    ((X64.errorUnion u128v false).run' (X64.mem0 .fresh)).run = some (.ok 9) ∧
    ((X64.taggedUnion u136v).run' (X64.mem0 .fresh)).run = some (.ok u136v) ∧
    ((X64.packedHi u128v).run' (X64.mem0 .fresh)).run = some (.ok 0x0102030405060708) ∧
    ((X64.enumTag u128v).run' (X64.mem0 .fresh)).run = some (.ok u128v) ∧
    ((X64.vectorLane v4).run' (X64.mem0 .fresh)).run = some (.ok 3) ∧
    ((X64.wideVectorLane v3).run' (X64.mem0 .fresh)).run = some (.ok 0x0102030405060708) ∧
    ((X64.vectorField 5 v4).run' (X64.mem0 .fresh)).run = some (.ok 9) := by
  decide +kernel

end BigEndian.WideAlign.V0_16_0.Proofs
