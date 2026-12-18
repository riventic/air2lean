import ZigLean.Sep.Full.Slice

/-!
# Growth of a full u32 list

Only the growth request on a full list matters to append. The code may take the current
capacity and the requested length, or just the requested length. On a full list they differ
by one. A case must prove the exact result of its translated function on those inputs.
-/

namespace Lists.Append

open Zig Zig.Full

structure Growth where
  growTo : Nat → Nat
  bound : ∀ n, growTo n ≤ n + n / 2 + 32

namespace Growth

/-- A saturating growth step from a base no larger than the requested length. -/
def fromBase (base : Nat → Nat) (hle : ∀ n, base n ≤ n) : Growth where
  growTo n := Min.min (base n + (base n / 2 + 32)) (2 ^ 64 - 1)
  bound n := by have := hle n; omega

def fromCapacity := fromBase (fun n => n - 1) (by intro n; omega)
def fromLength := fromBase id (fun _ => Nat.le_refl _)

/-- The source of the request is always the generated code. The capacity argument is
unused for implementations that compute the result from the new length alone. -/
structure Code extends Growth where
  call : BitVec 64 → BitVec 64 → Zig.Result (BitVec 64)
  run : ∀ c n : BitVec 64, n.toNat = c.toNat + 1 →
    call c n = pure (BitVec.ofNat 64 (growTo n.toNat))

theorem bump_safe (x : BitVec 64) : ¬ (x / 2#64).uaddOverflow 32#64 = true := by
  have hd : (x / 2#64).toNat = x.toNat / 2 := by simp [BitVec.toNat_udiv]
  simp only [BitVec.uaddOverflow, hd]; have := x.isLt; simp; omega

theorem step_value (x : BitVec 64) :
    (Zig.addSat false x (x / 2#64 + 32#64)).toNat =
      Min.min (x.toNat + (x.toNat / 2 + 32)) (2 ^ 64 - 1) := by
  have := x.isLt
  rw [addSat_false, BitVec.toNat_add, BitVec.toNat_udiv]; simp; omega

end Growth
end Lists.Append
