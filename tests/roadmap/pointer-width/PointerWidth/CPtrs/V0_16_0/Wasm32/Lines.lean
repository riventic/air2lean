import PointerWidth.CPtrs.V0_16_0.Wasm32.Gen

/-! T02: the model of `cptrs.zig` on `cptrs_native.zig`'s inputs, one line per case in its
format, from the translation of one export (`PointerWidth.CPtrs.V0_16_0.Wasm32.Gen`). It is
written for Zig 0.17.1 on wasm32-freestanding; the module of every other version (0.16.0, 0.15.2,
0.14.1) and target (wasm32-wasi, x86_64-linux) is this one with the version and target renamed
(`check.sh`, `scripts/fixtures.py instance`). Each case runs from the translation's initial
memory. The inputs are width-generic (`BitVec.allOnes _`: `maxInt(usize)` of the target). -/

open Zig PointerWidth.CPtrs.V0_16_0.Wasm32

namespace PointerWidth.CPtrs.V0_16_0.Wasm32.Lines

/-- The line of `x` run from `mem0`: its value (`f` formats it) or the model's outcome. -/
def run {α : Type} (f : α → String) (x : MemM α) : String :=
  match (x.run' (mem0 .fresh)).run with
  | some (.ok v) => f v
  | some (.error e) => s!"error {repr e}"
  | none => "none"

def bv {n : Nat} (v : BitVec n) : String := toString v.toNat
def bool (b : Bool) : String := if b then "1" else "0"

-- Negative: a C or `allowzero` pointer made from a misaligned address is illegal behaviour that
-- the safe build checks: the model panics, as native ReleaseSafe does ("incorrect alignment":
-- `cptrs_misaligned.zig`, `check.sh --native`).
#guard run bool (cWordIsNull 2) == "error Zig.Error.panic"
#guard run bv (azAddr 2) == "error Zig.Error.panic"

end PointerWidth.CPtrs.V0_16_0.Wasm32.Lines

open PointerWidth.CPtrs.V0_16_0.Wasm32.Lines in
/-- The lines (`lean --run`, `check.sh`). -/
def main : IO Unit := do
  let line (name s : String) : IO Unit := IO.println s!"{name}: {s}"
  line "cIsNullZero" (run bool (cIsNull 0))
  line "cIsNullTop" (run bool (cIsNull (BitVec.allOnes _)))
  line "cWordIsNullZero" (run bool (cWordIsNull 0))
  line "cWordIsNullTop" (run bool (cWordIsNull (BitVec.allOnes _ - 3)))
  line "cAddDiff" (run bv (cAddDiff 3))
  line "cAddDiffEnd" (run bv (cAddDiff 4))
  line "cSubDiff" (run bv (cSubDiff 3))
  line "cSubDiffZero" (run bv (cSubDiff 0))
  line "cCompareEq" (run bv (cCompare 0x20 0x20))
  line "cCompareLt" (run bv (cCompare 0x10 (BitVec.allOnes _)))
  line "cCompareNull" (run bv (cCompare 0x10 0))
  line "azAddrZero" (run bv (azAddr 0))
  line "azAddrTop" (run bv (azAddr (BitVec.allOnes _ - 3)))
  line "azManyItem" (run bv (azManyItem 2))
  line "cToOptionalNull" (run bv (cToOptional 0))
  line "cToOptional" (run bv (cToOptional (BitVec.allOnes _ - 1)))
  line "cFromOptionalNull" (run bv (cFromOptional false 0x40))
  line "cFromOptional" (run bv (cFromOptional true (BitVec.allOnes _)))
  line "optAddrNull" (run bv (optAddr false 0x40))
  line "optAddr" (run bv (optAddr true (BitVec.allOnes _ - 1)))
  line "cDeref" (run bv (cDeref 0xfffffffe))
  line "cUnwrap" (run bv (cUnwrap 0xffff))
  line "cStoredNull" (run bv (cStored 0))
  line "cStoredTop" (run bv (cStored (BitVec.allOnes _)))
  line "cArrayDeref" (run bv (cArrayDeref 2))
  line "cArrayDerefZero" (run bv (cArrayDeref 0))
  line "cZeroedIsNull" (run bool cZeroedIsNull)
  line "azStoredZero" (run bv (azStored 0))
  line "azStoredTop" (run bv (azStored (BitVec.allOnes _ - 3)))
  line "azSliceStoredZero" (run bv (azSliceStored 0 9))
  line "azSliceStored" (run bv (azSliceStored 0x40 5))
