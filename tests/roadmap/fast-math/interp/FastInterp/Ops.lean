import FastInterp.Run
import FastInterp.Gen.Ops
import FastInterp.Gen.Dot

/-! `regions.ops`: every flagged operation, on scalars and on vectors, and the loop `regions.dot` (Run.lean). -/

namespace FastInterp.Ops

open Air2Lean.Sem (Value)

def flt {fmt : Zig.FloatFmt} (x : Zig.MemM (Zig.Float fmt)) : Zig.MemM Value := .float fmt <$> x

/-- Two arrays of four `f32`, and two of three `f64`. -/
def start : Zig.MemM (Zig.Ptr × Zig.Ptr × Zig.Ptr × Zig.Ptr) := do
  let array {fmt : Zig.FloatFmt} [Zig.Enc (Zig.Float fmt)] (size : Nat) (xs : List (Zig.Float fmt)) : Zig.MemM Zig.Ptr := do
    let p ← Zig.alloc .stack (size * xs.length) size
    for (x, k) in xs.zipIdx do Zig.store size (p.elem size k) x
    pure p
  -- 1, 0.1, -3, 0.5 and 3, 7, 0.1, -2.
  let a ← array 4 ([0x3F800000, 0x3DCCCCCD, 0xC0400000, 0x3F000000].map f32)
  let b ← array 4 ([0x40400000, 0x40E00000, 0x3DCCCCCD, 0xC0000000].map f32)
  let x ← array 8 ([0x4341C37937E08000, 0x3FF0000000000000, 0xC341C37937E08000].map f64)
  let y ← array 8 ([0x3FF0000000000000, 0x3FB999999999999A, 0x3FF0000000000000].map f64)
  pure (a, b, x, y)

def rows : Zig.Ptr × Zig.Ptr × Zig.Ptr × Zig.Ptr → List Row := fun (p, q, _, _) =>
  let pairs := operands.flatMap fun a => operands.map fun b => (a, b)
  let pairs32 := operands32.flatMap fun a => operands32.map fun b => (a, b)
  (pairs.map fun (a, b) => ⟨"regions.ops.arith", [.float .f64 a, .float .f64 b, .float .f64 (f64 0x4008000000000000)],
      flt (Gen.Ops.arith a b (f64 0x4008000000000000))⟩) ++
  (pairs32.map fun (a, b) => ⟨"regions.ops.rounded", [.float .f32 a, .float .f32 b], flt (Gen.Ops.rounded a b)⟩) ++
  (pairs32.map fun (a, b) => ⟨"regions.ops.floored", [.float .f32 a, .float .f32 b], flt (Gen.Ops.floored a b)⟩) ++
  (pairs.map fun (a, b) => ⟨"regions.ops.remainder", [.float .f64 a, .float .f64 b], flt (Gen.Ops.remainder a b)⟩) ++
  (pairs.map fun (a, b) => ⟨"regions.ops.modulus", [.float .f64 a, .float .f64 b], flt (Gen.Ops.modulus a b)⟩) ++
  (pairs.map fun (a, b) => ⟨"regions.ops.compares", [.float .f64 a, .float .f64 b],
      .int false 8 <$> Gen.Ops.compares a b⟩) ++
  (pairs.map fun (a, b) => ⟨"regions.ops.unchecked", [.float .f64 a, .float .f64 b],
      .int true 32 <$> Gen.Ops.unchecked a b⟩) ++
  ([p, q].map fun r => ⟨"regions.ops.lanes", [.ptr r], flt (Gen.Ops.lanes r)⟩) ++
  ([0, 1, 3].map fun n => ⟨"regions.ops.wider", [.ptr p, .ptr q, .int false 64 n], flt (Gen.Ops.wider p q n)⟩)

def dot : Zig.Ptr × Zig.Ptr × Zig.Ptr × Zig.Ptr → List Row := fun (_, _, x, y) =>
  -- The last length is one more than the arrays have.
  [0, 1, 2, 3, 4].map fun n =>
    ⟨"regions.dot.run", [.ptr x, .ptr y, .int false 64 n], flt (Gen.Dot.run x y n)⟩

def main : IO Unit := do
  compare (← dirOf "FAST_OPS") (Gen.Ops.mem0 .fresh) start rows ["regions.ops.compares"]
  compare (← dirOf "FAST_DOT") (Gen.Dot.mem0 .fresh) start dot

end FastInterp.Ops
