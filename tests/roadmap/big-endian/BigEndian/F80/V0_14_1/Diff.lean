import BigEndian.F80.V0_14_1.S390x.Gen
import BigEndian.F80.V0_14_1.Mips64.Gen
import BigEndian.F80.V0_14_1.X64.Gen
import BigEndian.F80.Lines

/-! The lines of `f80_native.zig` from the translations of `f80.zig` by Zig 0.17.1, one `main` per
target (named after its architecture). Written for 0.17.1; the module of every other version is
this one with the version renamed (`check.sh`, `scripts/fixtures.py instance`). -/

open Zig

namespace BigEndian.F80.V0_14_1.Diff

def s390x : IO Unit := BigEndian.F80.Lines.print {
  mem0 := S390x.mem0 .fresh, f80Bytes := S390x.f80Bytes, f80FromBytes := S390x.f80FromBytes,
  f80OfBits := S390x.f80OfBits, negBits := S390x.negBits, absBits := S390x.absBits,
  arrayItem := S390x.arrayItem, structField := S390x.structField, optional := S390x.optional,
  nanStore := S390x.nanStore, nanGlobal := S390x.nanGlobal, nanField := S390x.nanField,
  nanMemset := S390x.nanMemset }

def mips64 : IO Unit := BigEndian.F80.Lines.print {
  mem0 := Mips64.mem0 .fresh, f80Bytes := Mips64.f80Bytes, f80FromBytes := Mips64.f80FromBytes,
  f80OfBits := Mips64.f80OfBits, negBits := Mips64.negBits, absBits := Mips64.absBits,
  arrayItem := Mips64.arrayItem, structField := Mips64.structField, optional := Mips64.optional,
  nanStore := Mips64.nanStore, nanGlobal := Mips64.nanGlobal, nanField := Mips64.nanField,
  nanMemset := Mips64.nanMemset }

def x86_64 : IO Unit := BigEndian.F80.Lines.print {
  mem0 := X64.mem0 .fresh, f80Bytes := X64.f80Bytes, f80FromBytes := X64.f80FromBytes,
  f80OfBits := X64.f80OfBits, negBits := X64.negBits, absBits := X64.absBits,
  arrayItem := X64.arrayItem, structField := X64.structField, optional := X64.optional,
  nanStore := X64.nanStore, nanGlobal := X64.nanGlobal, nanField := X64.nanField,
  nanMemset := X64.nanMemset }

end BigEndian.F80.V0_14_1.Diff
