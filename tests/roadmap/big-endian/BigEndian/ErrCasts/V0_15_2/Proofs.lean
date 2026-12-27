import BigEndian.ErrCasts.V0_15_2.S390x.Gen
import BigEndian.ErrCasts.V0_15_2.Mips64.Gen
import BigEndian.ErrCasts.V0_15_2.X64.Gen

/-!
# T03, L07: error storage in a `@bitCast`

`err_casts.zig` translated from its s390x-linux, mips64-linux (big endian) and x86_64-linux (little endian)
exports by one Zig version (`check.sh`). The file of the 0.15.2 translations is written; the file of 0.14.1 is it
with that version's names (`scripts/fixtures.py instance`). An error's code, alone, for an optional error and in
an error union, is an integer of the target's byte order (`Zig.errorCodeEnc`, `Zig.optionalErrorCodeEnc`,
`Zig.errorUnionCodeEnc`). Each value is the one that the native test of `err_casts.zig` expects on that
target (`check.sh --native`).
-/

namespace BigEndian.ErrCasts.V0_15_2.Proofs

open BigEndian.ErrCasts.V0_15_2

theorem casts_s390x :
    (S390x.firstIsHigh #v["A", "B"]).run = some (.ok true) ∧
    (S390x.highIsFirst "B").run = some (.ok true) ∧
    (S390x.highNull "B").run = some (.ok true) ∧
    (S390x.unionHigh 0x1234).run = some (.ok 0x1234) := by
  decide +kernel

theorem casts_mips64 :
    (Mips64.firstIsHigh #v["A", "B"]).run = some (.ok true) ∧
    (Mips64.highIsFirst "B").run = some (.ok true) ∧
    (Mips64.highNull "B").run = some (.ok true) ∧
    (Mips64.unionHigh 0x1234).run = some (.ok 0x1234) := by
  decide +kernel

theorem casts_x86_64 :
    (X64.firstIsHigh #v["A", "B"]).run = some (.ok false) ∧
    (X64.highIsFirst "B").run = some (.ok false) ∧
    (X64.highNull "B").run = some (.ok false) ∧
    (X64.unionHigh 0x1234).run = some (.ok 0) := by
  decide +kernel

end BigEndian.ErrCasts.V0_15_2.Proofs
