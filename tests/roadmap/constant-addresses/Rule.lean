import ZigLean.Mem.Basic

/-! The placement rule of read-only globals (`Mem.sharedPlace?`, SEM-07) on a start memory of two globals, computed by
the kernel, and the statements that it refutes: two constants may have one address, and need not. mutants.py runs this
file over mutants of `ZigLean/Mem/Basic.lean`. -/

namespace ConstantAddresses

open Zig

/-- The distance of the two globals of `gs` when the placement proposes `A` and `A + d`. -/
def distance (d : Nat) (a b : Array Byte × Nat × BlockKind) : Int :=
  let m := Mem.ofGlobals { propose := fun k => some (65536 + k * d) } [a, b]
  match m.blocks.toList with
  | [a, b] => b.addr - a.addr
  | _ => -1

def bytes (xs : List (BitVec 8)) : Array Byte := (xs.map .int).toArray

/-- Two equal constants, at one address and not. -/
theorem equal_shared : distance 0 (bytes [1, 2], 1, .constGlobal) (bytes [1, 2], 1, .constGlobal) = 0 := by decide +kernel

theorem equal_apart : distance 64 (bytes [1, 2], 1, .constGlobal) (bytes [1, 2], 1, .constGlobal) = 64 := by decide +kernel

/-- A constant that is the tail of another. -/
theorem tail_shared : distance 1 (bytes [1, 2], 1, .constGlobal) (bytes [2], 1, .constGlobal) = 1 := by decide +kernel

/-- A byte that differs in the overlap. -/
theorem differing_apart : 2 ≤ distance 0 (bytes [1, 2], 1, .constGlobal) (bytes [1, 3], 1, .constGlobal) := by decide +kernel

theorem shifted_apart : 2 ≤ distance 1 (bytes [1, 2], 1, .constGlobal) (bytes [1], 1, .constGlobal) := by decide +kernel

/-- A writable global on a constant, a constant on a writable global, and two writable ones, of equal bytes. -/
theorem writable_second_apart : 2 ≤ distance 0 (bytes [1, 2], 1, .constGlobal) (bytes [1, 2], 1, .global) := by decide +kernel

theorem writable_first_apart : 2 ≤ distance 0 (bytes [1, 2], 1, .global) (bytes [1, 2], 1, .constGlobal) := by decide +kernel

theorem writable_both_apart : 2 ≤ distance 0 (bytes [1, 2], 1, .global) (bytes [1, 2], 1, .global) := by decide +kernel

/-- A later block is clear of every live one, although its bytes agree: a stack block proposed at the constant. -/
theorem later_apart :
    (Mem.ofGlobals { propose := fun _ => some 65536 } [(bytes [1, 2], 1, .constGlobal)]).newAddr 2 1 ≠ 65536 := by decide +kernel

end ConstantAddresses
