-- Appended to the fresh std-model Roundtrip translation of `air-roundtrip/0.17.1` by check.sh,
-- before RunnerRoundtrip.lean: the foreign
-- read of the opaque round trip, decided by the kernel on the real translation. Block 0 holds a
-- `?E` (`E = error{Busy, Gone}`) in the encoding the translation stores `State.last` with
-- (`optionalErrorEnc`; RunnerRoundtrip.lean runs the real store), and `peekCode` recovers the erased
-- pointer as a `*const u16` and loads it: the zero code (no error) reads 0, as natively; an error
-- fragment reads `.unspecified`, never a number (`ZigLean/Mem/ForeignBytes.lean`). The designated
-- mutants (mutations.py) bind a `u16` decoder that reads an error fragment as a number at that
-- load; each must break the theorems that state the rule.
namespace Roundtrip.Kernel
open Zig

private def domain : ErrorDomain := ⟨#["Busy", "Gone"], by decide, by decide⟩

/-- Block 0: the two bytes of the optional error `v`, as the program stores it. -/
def memWith (v : Option ErrName) : Mem :=
  Mem.ofGlobals .fresh [((letI : Enc (Option ErrName) := optionalErrorEnc domain; Enc.encode v), 2, .global)]

def peekAt (v : Option ErrName) : Option (Except Error (BitVec 16)) :=
  ((Roundtrip.peekCode (some ⟨some 0, 0⟩)).run (memWith v)).run.map fun r => r.map (·.1)

/-- No error: the zero code, read as the integer 0 (natively 0). -/
theorem peekCode_none : peekAt none = some (.ok 0) := by decide +kernel

/-- An error read as an integer: `.unspecified` (natively the error's number). -/
theorem peekCode_busy_unspecified : peekAt (some "Busy") = some (.error .unspecified) := by
  decide +kernel

theorem peekCode_gone_unspecified : peekAt (some "Gone") = some (.error .unspecified) := by
  decide +kernel

end Roundtrip.Kernel
