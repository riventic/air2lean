import PointerWidth.Vectors.V0_14_1.Wasm32.Gen

/-! T02: the model of `vectors.zig` on `vectors_native.zig`'s inputs, one line per case in its
format, from the translation of one export (`PointerWidth.Vectors.V0_14_1.Wasm32.Gen`). It is
written for Zig 0.17.1 on wasm32-freestanding; the module of every other version (0.16.0, 0.15.2,
0.14.1) and target (wasm32-wasi, x86_64-linux) is this one with the version and target renamed
(`check.sh`, `scripts/fixtures.py instance`). Each case runs from the translation's initial
memory. The inputs are width-generic (`BitVec.allOnes _`: `maxInt(usize)` of the target,
`BitVec.intMin _`: `minInt(isize)`). -/

open Zig PointerWidth.Vectors.V0_14_1.Wasm32

namespace PointerWidth.Vectors.V0_14_1.Wasm32.Lines

/-- The line of `x` run from `mem0`: its value (`f` formats it) or the model's outcome. -/
def run {α : Type} (f : α → String) (x : MemM α) : String :=
  match (x.run' (mem0 .fresh)).run with
  | some (.ok v) => f v
  | some (.error e) => s!"error {repr e}"
  | none => "none"

def bv {n : Nat} (v : BitVec n) : String := toString v.toNat
def sbv {n : Nat} (v : BitVec n) : String := toString v.toInt

end PointerWidth.Vectors.V0_14_1.Wasm32.Lines

open PointerWidth.Vectors.V0_14_1.Wasm32.Lines in
/-- The lines (`lean --run`, `check.sh`). -/
def main : IO Unit := do
  let line (name s : String) : IO Unit := IO.println s!"{name}: {s}"
  line "usizeLanes" (run bv (usizeLanes 0x11223344 0x55667788))
  line "usizeLanesTop" (run bv (usizeLanes (BitVec.allOnes _) 7))
  line "isizeNeg" (run sbv (isizeNeg 5 (BitVec.intMin _)))
  line "isizeNegOne" (run sbv (isizeNeg 0 (BitVec.allOnes _)))
  line "u9Image" (run bv (u9Image 0x1ff 0x100 0xab))
  line "u24Load" (run bv (u24Load 0x123456789abc))
  line "boolFlip" (run bv (boolFlip 0x8001))
  line "boolFlipSet" (run bv (boolFlip 0xffff))
  line "u9Put" (run bv (u9Put 0x155 0x0aa))
  line "afterUsize" (run bv (afterUsize (BitVec.allOnes _) 0xfffe))
  line "u8x3Pair" (run bv (u8x3Pair 0x11 0xee))
  line "f32Lane" (run bv (f32Lane (Zig.Float.ofBits (0x3fc00000 : BitVec 32))))
