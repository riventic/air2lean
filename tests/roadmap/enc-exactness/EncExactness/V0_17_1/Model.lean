import EncExactness.V0_17_1.Expected
import EncExactness.V0_17_1.Gen
import EncExactness.V0_17_1.Opaque

/-! `enc_exactness.zig` and `opaque_bytes.zig` from the translations of one Zig version's exports
(`EncExactness.V0_17_1.Gen` and `EncExactness.V0_17_1.Opaque`): kernel-checked results that hold
at every version, then `main` prints the lines of `native.zig`'s cases (`unspecified` matches any
native value). It is written for Zig 0.17.1; the modules of 0.14.1, 0.15.2 and 0.16.0 are that one
with the version renamed (`check.sh`, `scripts/fixtures.py instance`).

The padded-integer reads are the counterexample of `docs/architecture-audit/enc-exactness.md`:
before the fix the 0.17.1 model read the `u16` `0x0200` as the `i10` `-512`, where native 0.17.1
ReleaseSafe code reads `512` on aarch64 (no `i10` at all: `trunc nsw` poison) and `-512` on
x86_64. The per-version statements are `ZigLean/EndianLemmas.lean`'s `intEncExt_*` and
`EncExactness/Rows.lean`. -/

open Zig EncExactness.V0_17_1

namespace EncExactness.V0_17_1.Model

/-- The result of running `f` from the translation's initial memory. -/
def result {α : Type} (f : MemM α) : Option (Except Error α) :=
  ((f.run (mem0 .fresh)).run).map (·.map Prod.fst)

/-- A stored `i24` reads back as stored at every version: the store and the load use one
encoding (`intEncOf` up to 0.16.0, `intEncExt` from 0.17.0). -/
theorem i24RoundTrip_exact : result (i24RoundTrip (-2)) = some (.ok (-2)) := by decide +kernel

/-- The byte of a stored `bool` read as a `u8` is the version's own value (`Expected.boolByte`):
1 from 0.17, no value up to 0.16 (`store i1`: bits 1 to 7 unspecified). -/
theorem boolByte_stored : result (boolByte true) = Expected.boolByte := by decide +kernel

/-- An allocator's `vtable` word read as a `u64` is no value at every version: the model has no
address there (`Byte.handle`, `docs/architecture-audit/model-handle-bytes.md`). Before the fix it
read 0, where native code reads the address. -/
theorem allocatorWord_unspecified :
    ((Opaque.allocatorWord {}).run (Opaque.mem0 .fresh)).run.map (·.map Prod.fst) =
      some (.error .unspecified) := by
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
  line "i10ZeroPad" (result (i10ZeroPad 0x0200))
  line "u24SetPad" (result (u24SetPad 0x01000005))
  line "i24ZeroPad" (result (i24ZeroPad 0x00800000))
  line "e24SetPad" (result (e24SetPad 0x01000005))
  line "i10StoreBytes" (result (i10StoreBytes (-1)))
  line "u24StoreBytes" (result (u24StoreBytes 5))
  line "i24RoundTrip" (result (i24RoundTrip (-2)))
  line "boolByte" (result (boolByte true))
  -- Native prints whether the word is 0 (an address otherwise varies with the build); the model
  -- once printed 0x1 here.
  let w := ((Opaque.allocatorWord {}).run (Opaque.mem0 .fresh)).run.map (·.map Prod.fst)
  line "allocatorWordIsZero" (w.map (·.map fun v => (if v = 0 then 1 else 0 : BitVec 8)))

end EncExactness.V0_17_1.Model
