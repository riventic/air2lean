import BigEndian.AggBytes.V0_17_1.S390x.Gen
import BigEndian.AggBytes.V0_17_1.Mips64.Gen
import BigEndian.AggBytes.V0_17_1.X64.Gen
import BigEndian.AggBytes.V0_17_1.Expected

/-!
# T03: the bytes of aggregates in memory

`agg_bytes.zig` translated from its s390x-linux, mips64-linux (big endian) and x86_64-linux
(little endian) exports by one Zig version (`check.sh`). The file of the 0.17.1 translations is
written; the file of each older version is it with that version's names (`scripts/fixtures.py instance`). An
optional, a tagged union and an auto-layout struct are stored and read back byte by byte, field
by field and as whole values (their encodings `Enc A`, `Enc (Option A)`, `Enc U`): a payload's
bytes are at the target's byte order and at the exported offsets (the auto struct
`{ a: u8, b: u32, c: u16 }` puts `b` at 0, `c` at 4, `a` at 6, stated at those raw offsets), a
flag byte is its own integer, and stored bytes read back as an optional, a union (with its tag)
or the struct. The tag byte differs between versions; its value is the version's own
(`BigEndian.AggBytes.V0_17_1.Expected`, written per version). Each other value is the one
`agg_bytes.zig`'s native test expects on that target (`check.sh --native`).
-/

namespace BigEndian.AggBytes.V0_17_1.Proofs

open Zig BigEndian.AggBytes.V0_17_1

def x32 : BitVec 32 := 0x01020304
def x64 : BitVec 64 := 0x0102030405060708
/-- The big-endian bytes of `x32`, `x64`, `0x0102` and `0x0506`. -/
def be32 : Vector (BitVec 8) 4 := #v[1, 2, 3, 4]
def be64 : Vector (BitVec 8) 8 := #v[1, 2, 3, 4, 5, 6, 7, 8]
def be16 : Vector (BitVec 8) 2 := #v[1, 2]
def beC : Vector (BitVec 8) 2 := #v[5, 6]

/-- A function's result from the fresh memory of each target. -/
def runS {α : Type} (m : MemM α) := (m.run' (S390x.mem0 .fresh)).run
def runM {α : Type} (m : MemM α) := (m.run' (Mips64.mem0 .fresh)).run
def runX {α : Type} (m : MemM α) := (m.run' (X64.mem0 .fresh)).run

/-- The struct of the whole-value cases, and its bytes 0 to 6 at raw offsets (`b`, `c`, `a`;
byte 7 is padding) at big endian, and stored bytes of it with a zero padding byte. -/
def sS : S390x.A := { a := 0x11, b := x32, c := 0x0506 }
def sM : Mips64.A := { a := 0x11, b := x32, c := 0x0506 }
def sX : X64.A := { a := 0x11, b := x32, c := 0x0506 }
def beA : Vector (BitVec 8) 7 := #v[1, 2, 3, 4, 5, 6, 0x11]
def leA : Vector (BitVec 8) 7 := #v[4, 3, 2, 1, 6, 5, 0x11]
def beA8 : Vector (BitVec 8) 8 := #v[1, 2, 3, 4, 5, 6, 0x11, 0]
def leA8 : Vector (BitVec 8) 8 := #v[4, 3, 2, 1, 6, 5, 0x11, 0]

/-! ## s390x-linux (big endian) -/

theorem bytes_s390x :
    (∀ k ∈ List.range 4,
      runS (S390x.optionalByte x32 true (k : BitVec 64)) = some (.ok be32[k]!) ∧
      runS (S390x.unionByte x32 true (k : BitVec 64)) = some (.ok be32[k]!) ∧
      runS (S390x.structByte 0x11 x32 0x0506 1 (k : BitVec 64)) = some (.ok be32[k]!) ∧
      runS (S390x.optionalStructByte 0x11 x32 0x0506 (k : BitVec 64)) = some (.ok be32[k]!)) ∧
    (∀ k ∈ List.range 8, runS (S390x.optional64Byte x64 (k : BitVec 64)) = some (.ok be64[k]!)) ∧
    (∀ k ∈ List.range 2,
      runS (S390x.unionByte 0x0102 false (k : BitVec 64)) = some (.ok be16[k]!) ∧
      runS (S390x.structByte 0x11 x32 0x0506 2 (k : BitVec 64)) = some (.ok beC[k]!)) := by
  decide +kernel

/-- The flag bytes, and stored bytes read back (the tag through `unionFromBytes`: the `u1` tag's
byte is defined whole only from Zig 0.17, which stores it extended; up to 0.16 its padding bits
are undefined and the byte reads `.unspecified`). -/
theorem flags_s390x :
    runS (S390x.structByte 0x11 x32 0x0506 0 0) = some (.ok 0x11) ∧
    runS (S390x.optionalByte x32 true 4) = some (.ok 1) ∧
    runS (S390x.optionalByte x32 false 4) = some (.ok 0) ∧
    runS (S390x.optional64Byte x64 8) = some (.ok 1) ∧
    runS (S390x.optionalStructByte 0x11 x32 0x0506 8) = some (.ok 1) ∧
    runS (S390x.optionalFromBytes 1 2 3 4 1) = some (.ok x32) ∧
    runS (S390x.optionalFromBytes 1 2 3 4 0) = some (.ok 7) ∧
    runS (S390x.unionFromBytes 1 2 3 4 0) = some (.ok x32) ∧
    runS (S390x.unionFromBytes 1 2 3 4 1) = some (.ok 9) := by
  decide +kernel

/-! ## mips64-linux (big endian) -/

theorem bytes_mips64 :
    (∀ k ∈ List.range 4,
      runM (Mips64.optionalByte x32 true (k : BitVec 64)) = some (.ok be32[k]!) ∧
      runM (Mips64.unionByte x32 true (k : BitVec 64)) = some (.ok be32[k]!) ∧
      runM (Mips64.structByte 0x11 x32 0x0506 1 (k : BitVec 64)) = some (.ok be32[k]!) ∧
      runM (Mips64.optionalStructByte 0x11 x32 0x0506 (k : BitVec 64)) = some (.ok be32[k]!)) ∧
    (∀ k ∈ List.range 8, runM (Mips64.optional64Byte x64 (k : BitVec 64)) = some (.ok be64[k]!)) ∧
    (∀ k ∈ List.range 2,
      runM (Mips64.unionByte 0x0102 false (k : BitVec 64)) = some (.ok be16[k]!) ∧
      runM (Mips64.structByte 0x11 x32 0x0506 2 (k : BitVec 64)) = some (.ok beC[k]!)) := by
  decide +kernel

theorem flags_mips64 :
    runM (Mips64.structByte 0x11 x32 0x0506 0 0) = some (.ok 0x11) ∧
    runM (Mips64.optionalByte x32 true 4) = some (.ok 1) ∧
    runM (Mips64.optionalByte x32 false 4) = some (.ok 0) ∧
    runM (Mips64.optional64Byte x64 8) = some (.ok 1) ∧
    runM (Mips64.optionalStructByte 0x11 x32 0x0506 8) = some (.ok 1) ∧
    runM (Mips64.optionalFromBytes 1 2 3 4 1) = some (.ok x32) ∧
    runM (Mips64.optionalFromBytes 1 2 3 4 0) = some (.ok 7) ∧
    runM (Mips64.unionFromBytes 1 2 3 4 0) = some (.ok x32) ∧
    runM (Mips64.unionFromBytes 1 2 3 4 1) = some (.ok 9) := by
  decide +kernel

/-! ## x86_64-linux (little endian): every payload's bytes reversed -/

theorem bytes_x64 :
    (∀ k ∈ List.range 4,
      runX (X64.optionalByte x32 true (k : BitVec 64)) = some (.ok be32.reverse[k]!) ∧
      runX (X64.unionByte x32 true (k : BitVec 64)) = some (.ok be32.reverse[k]!) ∧
      runX (X64.structByte 0x11 x32 0x0506 1 (k : BitVec 64)) = some (.ok be32.reverse[k]!) ∧
      runX (X64.optionalStructByte 0x11 x32 0x0506 (k : BitVec 64)) = some (.ok be32.reverse[k]!)) ∧
    (∀ k ∈ List.range 8, runX (X64.optional64Byte x64 (k : BitVec 64)) = some (.ok be64.reverse[k]!)) ∧
    (∀ k ∈ List.range 2,
      runX (X64.unionByte 0x0102 false (k : BitVec 64)) = some (.ok be16.reverse[k]!) ∧
      runX (X64.structByte 0x11 x32 0x0506 2 (k : BitVec 64)) = some (.ok beC.reverse[k]!)) := by
  decide +kernel

theorem flags_x64 :
    runX (X64.structByte 0x11 x32 0x0506 0 0) = some (.ok 0x11) ∧
    runX (X64.optionalByte x32 true 4) = some (.ok 1) ∧
    runX (X64.optionalByte x32 false 4) = some (.ok 0) ∧
    runX (X64.optional64Byte x64 8) = some (.ok 1) ∧
    runX (X64.optionalStructByte 0x11 x32 0x0506 8) = some (.ok 1) ∧
    runX (X64.optionalFromBytes 4 3 2 1 1) = some (.ok x32) ∧
    runX (X64.optionalFromBytes 4 3 2 1 0) = some (.ok 7) ∧
    runX (X64.unionFromBytes 4 3 2 1 0) = some (.ok x32) ∧
    runX (X64.unionFromBytes 4 3 2 1 1) = some (.ok 9) := by
  decide +kernel

/-! ## Whole values: a struct, an optional of it and a union copied by value, a struct loaded
whole from stored bytes -/

theorem whole_s390x :
    (∀ k ∈ List.range 7,
      runS (S390x.structValueByte sS (k : BitVec 64)) = some (.ok beA[k]!) ∧
      runS (S390x.optionalStructValueByte (some sS) (k : BitVec 64)) = some (.ok beA[k]!)) ∧
    runS (S390x.optionalStructValueByte (some sS) 8) = some (.ok 1) ∧
    (∀ k ∈ List.range 4, runS (S390x.unionValueByte (.a x32) (k : BitVec 64)) = some (.ok be32[k]!)) ∧
    (∀ k ∈ List.range 2, runS (S390x.unionValueByte (.b 0x0102) (k : BitVec 64)) = some (.ok be16[k]!)) ∧
    runS (S390x.structFromBytes beA8 1) = some (.ok x32) ∧
    runS (S390x.structFromBytes beA8 2) = some (.ok 0x0506) ∧
    runS (S390x.structFromBytes beA8 0) = some (.ok 0x11) := by
  decide +kernel

theorem whole_mips64 :
    (∀ k ∈ List.range 7,
      runM (Mips64.structValueByte sM (k : BitVec 64)) = some (.ok beA[k]!) ∧
      runM (Mips64.optionalStructValueByte (some sM) (k : BitVec 64)) = some (.ok beA[k]!)) ∧
    runM (Mips64.optionalStructValueByte (some sM) 8) = some (.ok 1) ∧
    (∀ k ∈ List.range 4, runM (Mips64.unionValueByte (.a x32) (k : BitVec 64)) = some (.ok be32[k]!)) ∧
    (∀ k ∈ List.range 2, runM (Mips64.unionValueByte (.b 0x0102) (k : BitVec 64)) = some (.ok be16[k]!)) ∧
    runM (Mips64.structFromBytes beA8 1) = some (.ok x32) ∧
    runM (Mips64.structFromBytes beA8 2) = some (.ok 0x0506) ∧
    runM (Mips64.structFromBytes beA8 0) = some (.ok 0x11) := by
  decide +kernel

theorem whole_x64 :
    (∀ k ∈ List.range 7,
      runX (X64.structValueByte sX (k : BitVec 64)) = some (.ok leA[k]!) ∧
      runX (X64.optionalStructValueByte (some sX) (k : BitVec 64)) = some (.ok leA[k]!)) ∧
    runX (X64.optionalStructValueByte (some sX) 8) = some (.ok 1) ∧
    (∀ k ∈ List.range 4, runX (X64.unionValueByte (.a x32) (k : BitVec 64)) = some (.ok be32.reverse[k]!)) ∧
    (∀ k ∈ List.range 2, runX (X64.unionValueByte (.b 0x0102) (k : BitVec 64)) = some (.ok be16.reverse[k]!)) ∧
    runX (X64.structFromBytes leA8 1) = some (.ok x32) ∧
    runX (X64.structFromBytes leA8 2) = some (.ok 0x0506) ∧
    runX (X64.structFromBytes leA8 0) = some (.ok 0x11) := by
  decide +kernel

/-! ## The tag byte: the version's own value (`Expected.tagByte`), stored field by field and as a
whole union -/

theorem tags :
    runS (S390x.unionByte x32 true 4) = (Expected.tagByte 0).run ∧
    runS (S390x.unionByte 0x0102 false 4) = (Expected.tagByte 1).run ∧
    runS (S390x.unionValueByte (.a x32) 4) = (Expected.tagByte 0).run ∧
    runS (S390x.unionValueByte (.b 0x0102) 4) = (Expected.tagByte 1).run ∧
    runM (Mips64.unionByte x32 true 4) = (Expected.tagByte 0).run ∧
    runM (Mips64.unionByte 0x0102 false 4) = (Expected.tagByte 1).run ∧
    runM (Mips64.unionValueByte (.a x32) 4) = (Expected.tagByte 0).run ∧
    runM (Mips64.unionValueByte (.b 0x0102) 4) = (Expected.tagByte 1).run ∧
    runX (X64.unionByte x32 true 4) = (Expected.tagByte 0).run ∧
    runX (X64.unionByte 0x0102 false 4) = (Expected.tagByte 1).run ∧
    runX (X64.unionValueByte (.a x32) 4) = (Expected.tagByte 0).run ∧
    runX (X64.unionValueByte (.b 0x0102) 4) = (Expected.tagByte 1).run := by
  decide +kernel

end BigEndian.AggBytes.V0_17_1.Proofs
