import BigEndian.F80.V0_17_1.S390x.Gen
import BigEndian.F80.V0_17_1.Mips64.Gen
import BigEndian.F80.V0_17_1.X64.Gen
import BigEndian.F80.V0_17_1.Expected

/-!
# T03: `f80` in memory

`f80.zig` translated from its s390x-linux, mips64-linux (big endian) and x86_64-linux (little
endian) exports by one Zig version (`check.sh`). The file of the 0.17.1 translations is written;
the files of 0.16.0, 0.15.2 and 0.14.1 are it with that version's names (`scripts/fixtures.py
instance`). Where `long double` is not `f80` the value bytes depend on the version: one `u80` up
to Zig 0.16, the 64-bit mantissa word then the 16-bit sign and exponent word from 0.17
(`Dialect.f80Words`, `Zig.floatEncOf … [8, 2]`). Those bytes are the version's own
(`BigEndian.F80.V0_17_1.Expected`, written per version from the native test), so the byte facts
below fail on the other version's layout; the aggregates read the value back at the compiler's
stride. Each value is the one `f80.zig`'s native test expects on that target (`check.sh
--native`), and `BigEndian.F80.V0_17_1.Diff` prints the model's lines that `check.sh` compares
with the native output.
-/

namespace BigEndian.F80.V0_17_1.Proofs

open Zig BigEndian.F80.V0_17_1

/-- 1.0 + 2^-63: sign 0, exponent `0x3fff`, mantissa `0x8000_0000_0000_0001`. -/
def one : BitVec 80 := 0x3fff8000000000000001
/-- -2.5 * 2^100 with a low mantissa byte: every byte differs. -/
def other : BitVec 80 := 0xc063a1b2c3d4e5f60718
/-- `other` with its sign bit cleared (`-x`, `@abs`). -/
def otherPos : BitVec 80 := 0x4063a1b2c3d4e5f60718
/-- 4.0. -/
def four : BitVec 80 := 0x40018000000000000000
/-- The value bytes at little endian (x86_64, every version: one `u80`). -/
def oneLe : Vector (BitVec 8) 10 := #v[0x01, 0, 0, 0, 0, 0, 0, 0x80, 0xff, 0x3f]
def otherLe : Vector (BitVec 8) 10 := #v[0x18, 0x07, 0xf6, 0xe5, 0xd4, 0xc3, 0xb2, 0xa1, 0x63, 0xc0]
def nanLe : Vector (BitVec 8) 10 := #v[0x03, 0x02, 0x01, 0, 0, 0, 0, 0xc0, 0xff, 0x7f]

/-! ## s390x-linux (big endian, aligned to 8) -/

theorem f80_s390x :
    ((S390x.f80Bytes ⟨one⟩).run' (S390x.mem0 .fresh)).run = some (.ok Expected.oneBe) ∧
    ((S390x.f80Bytes ⟨other⟩).run' (S390x.mem0 .fresh)).run = some (.ok Expected.otherBe) ∧
    ((S390x.f80FromBytes Expected.otherBe).run' (S390x.mem0 .fresh)).run = some (.ok other) ∧
    (S390x.negBits other).run = some (.ok otherPos) ∧
    (S390x.absBits other).run = some (.ok otherPos) ∧
    ((S390x.arrayItem other).run' (S390x.mem0 .fresh)).run = some (.ok other) ∧
    ((S390x.structField 7 other).run' (S390x.mem0 .fresh)).run = some (.ok (other + 7)) ∧
    ((S390x.optional other true).run' (S390x.mem0 .fresh)).run = some (.ok other) ∧
    ((S390x.optional other false).run' (S390x.mem0 .fresh)).run = some (.ok four) := by
  decide +kernel

/-- A NaN constant keeps its bits, in the version's layout: a store, a global's initial value, a field of
one, `@memset`. -/
theorem nan_s390x : ([S390x.nanStore, S390x.nanGlobal, S390x.nanField, S390x.nanMemset].map fun f =>
    (f.run' (S390x.mem0 .fresh)).run) = List.replicate 4 (some (.ok Expected.nanBe)) := by
  decide +kernel

/-! ## mips64-linux (big endian; aligned to 16 at Zig 0.15.2 and 0.16.0, else to 8) -/

theorem f80_mips64 :
    ((Mips64.f80Bytes ⟨one⟩).run' (Mips64.mem0 .fresh)).run = some (.ok Expected.oneBe) ∧
    ((Mips64.f80Bytes ⟨other⟩).run' (Mips64.mem0 .fresh)).run = some (.ok Expected.otherBe) ∧
    ((Mips64.f80FromBytes Expected.otherBe).run' (Mips64.mem0 .fresh)).run = some (.ok other) ∧
    (Mips64.negBits other).run = some (.ok otherPos) ∧
    (Mips64.absBits other).run = some (.ok otherPos) ∧
    ((Mips64.arrayItem other).run' (Mips64.mem0 .fresh)).run = some (.ok other) ∧
    ((Mips64.structField 7 other).run' (Mips64.mem0 .fresh)).run = some (.ok (other + 7)) ∧
    ((Mips64.optional other true).run' (Mips64.mem0 .fresh)).run = some (.ok other) ∧
    ((Mips64.optional other false).run' (Mips64.mem0 .fresh)).run = some (.ok four) := by
  decide +kernel

/-- A NaN constant keeps its bits, in the version's layout: a store, a global's initial value, a field of
one, `@memset`. -/
theorem nan_mips64 : ([Mips64.nanStore, Mips64.nanGlobal, Mips64.nanField, Mips64.nanMemset].map fun f =>
    (f.run' (Mips64.mem0 .fresh)).run) = List.replicate 4 (some (.ok Expected.nanBe)) := by
  decide +kernel

/-! ## x86_64-linux (little endian, `long double` is `f80`) -/

theorem f80_x64 :
    ((X64.f80Bytes ⟨one⟩).run' (X64.mem0 .fresh)).run = some (.ok oneLe) ∧
    ((X64.f80Bytes ⟨other⟩).run' (X64.mem0 .fresh)).run = some (.ok otherLe) ∧
    ((X64.f80FromBytes otherLe).run' (X64.mem0 .fresh)).run = some (.ok other) ∧
    (X64.negBits other).run = some (.ok otherPos) ∧
    (X64.absBits other).run = some (.ok otherPos) ∧
    ((X64.arrayItem other).run' (X64.mem0 .fresh)).run = some (.ok other) ∧
    ((X64.structField 7 other).run' (X64.mem0 .fresh)).run = some (.ok (other + 7)) ∧
    ((X64.optional other true).run' (X64.mem0 .fresh)).run = some (.ok other) ∧
    ((X64.optional other false).run' (X64.mem0 .fresh)).run = some (.ok four) := by
  decide +kernel

/-- A NaN constant keeps its bits, in the version's layout: a store, a global's initial value, a field of
one, `@memset`. -/
theorem nan_x64 : ([X64.nanStore, X64.nanGlobal, X64.nanField, X64.nanMemset].map fun f =>
    (f.run' (X64.mem0 .fresh)).run) = List.replicate 4 (some (.ok nanLe)) := by
  decide +kernel

end BigEndian.F80.V0_17_1.Proofs
