import PointerWidth.CChar.V0_16_0.Wasm32.Gen

/-! T02: the model of `c_char.zig` on `c_char_native.zig`'s inputs, one line per case in its
format, from the translation of one export (`PointerWidth.CChar.V0_16_0.Wasm32.Gen`). It is
written for Zig 0.17.1 on wasm32-freestanding; the module of every other version (0.16.0, 0.15.2,
0.14.1) and target (wasm32-wasi, x86_64-linux, aarch64-linux) is this one with the version and
target renamed (`check.sh`, `scripts/fixtures.py instance`). The AIR names no C type: `c_char` is
the exporter's byte, unsigned on aarch64-linux and signed on the others, and the same inputs give
each target's lines. -/

open Zig PointerWidth.CChar.V0_16_0.Wasm32

namespace PointerWidth.CChar.V0_16_0.Wasm32.Lines

/-- The line of `x`: its value (`f` formats it) or the model's outcome. -/
def run {α : Type} (f : α → String) (x : Result α) : String :=
  match x.run with
  | some (.ok v) => f v
  | some (.error e) => s!"error {repr e}"
  | none => "none"

def bv {n : Nat} (v : BitVec n) : String := toString v.toNat
def sbv {n : Nat} (v : BitVec n) : String := toString v.toInt
def bool (b : Bool) : String := if b then "1" else "0"

-- Negative: the checked increment of `maxInt(c_char)` (255 unsigned, 127 signed) is illegal
-- behaviour that the safe build checks: the model's checked add fails with `overflow`, and native
-- ReleaseSafe panics ("integer overflow": `c_char_overflow.zig`, `check.sh --native`).
#guard run bv succMax == "error Zig.Error.overflow"

end PointerWidth.CChar.V0_16_0.Wasm32.Lines

open PointerWidth.CChar.V0_16_0.Wasm32.Lines in
/-- The lines (`lean --run`, `check.sh`). -/
def main : IO Unit := do
  let line (name s : String) : IO Unit := IO.println s!"{name}: {s}"
  line "fromByteLow" (run sbv (fromByte 0x41))
  line "fromByteHigh" (run sbv (fromByte 0xff))
  line "range" (run sbv range)
  line "shr" (run bv (shr 0x80))
  line "lessHigh" (run bool (less 0x7f 0x80))
  line "lessLow" (run bool (less 0x01 0x02))
  line "wrapSucc" (run bv (wrapSucc 0xff))
  line "succ" (run bv (succ 0x7e))
  line "cmpFirst" (run sbv (cmpFirst 0xe9 0x61))
