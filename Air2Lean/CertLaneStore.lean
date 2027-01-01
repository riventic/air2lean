import Air2Lean.CertPlace

/-!
# Stores to a lane known at run time, in certificates

Zig 0.14.1 and 0.15.2 store `v[i] = x` through a pointer to a vector as one instruction, `vector_store_elem`. The
interpreter checks the index and then stores into the place of the lane (`Sem.laneAt?`), the one that a pointer to that
lane names, so the rules of places apply (`Air2Lean/CertPlace.lean`). The generated code calls `Zig.storeLaneAt`,
`Zig.storeLaneAtOf` or `Zig.storeCellAt`, each of which is that check and that store: for every lane type, number of
lanes, byte order and width of an index.
-/

namespace Air2Lean.Sem.Cert

open Zig (MemM)

theorem checkLane {m : Nat} {lanes : Nat} (h : lanes < 2 ^ 64) (hm : m ≤ 64) (i : BitVec m) (k : MemM Unit) :
    (if i.toNat < lanes then k else throw .illegal) =
      (do Zig.checkIndex (BitVec.ofNat 64 lanes) (i.setWidth 64); k) := by
  have hi : (i.setWidth 64).toNat = i.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide) hm))
  have hl : (BitVec.ofNat 64 lanes).toNat = lanes := Nat.mod_eq_of_lt h
  unfold Zig.checkIndex
  rw [hi, hl]
  split <;> rfl

section
variable {α : Type} {w : Nat} [Zig.Packed α w] {lanes : Nat} (h : lanes < 2 ^ 64) (host align : Nat) (p : Zig.Ptr) (v : α)
include h

/-- A lane in the bits of the vector's integer, little-endian; the index has the width of a pointer. -/
theorem storeLaneAt_checked {m : Nat} (hm : m ≤ 64) (i : BitVec m) :
    Zig.storeLaneAt lanes host align p i v = (do
      Zig.checkIndex (BitVec.ofNat 64 lanes) (i.setWidth 64)
      Zig.storeLane host align ((i.setWidth 64).toNat * w) p v) := by
  rw [← checkLane h hm, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide) hm))]
  rfl

/-- `storeLaneAt_checked` at a byte order. -/
theorem storeLaneAtOf_checked (o : Zig.ByteOrder) (i : BitVec 64) :
    Zig.storeLaneAtOf o lanes host align p i v = (do
      Zig.checkIndex (BitVec.ofNat 64 lanes) i
      Zig.storeLaneOf o host align (Zig.laneBitOf o lanes w i.toNat) p v) := by
  have := checkLane h (Nat.le_refl 64) i (Zig.storeLaneOf o host align (Zig.laneBitOf o lanes w i.toNat) p v)
  rwa [BitVec.setWidth_eq] at this

end

/-- A lane in its own cell, `size` bytes after the one before. -/
theorem storeCellAt_checked {α : Type} [Zig.Enc α] {lanes : Nat} (h : lanes < 2 ^ 64) (size align : Nat) (p : Zig.Ptr)
    (i : BitVec 64) (v : α) :
    Zig.storeCellAt lanes size align p i v = (do
      Zig.checkIndex (BitVec.ofNat 64 lanes) i
      Zig.store align (p.elem size i) v) := by
  have := checkLane h (Nat.le_refl 64) i (Zig.store align (p.elem size i) v)
  rwa [BitVec.setWidth_eq] at this

/-- The interpreter's store into the cell of lane `k`, at the pointer to item `k`. -/
theorem storePlace_cell (f : Func) (env : Env) (c : TyId) (size a : Nat) (q : Zig.Ptr) (v : Val) (exact : Bool)
    (k : BitVec 64) : storePlace f env (.cell c (k.toNat * size)) (Nat.gcd a size) q v exact =
      storeAs f env (q.elem size k) (Nat.gcd a size) v exact := by
  have hg : Nat.gcd (Nat.gcd a size) (k.toNat * size) = Nat.gcd a size :=
    Nat.gcd_eq_left (Nat.dvd_trans (Nat.gcd_dvd_right a size) (Nat.dvd_mul_left size k.toNat))
  have hq : q.add ((k.toNat * size : Nat) : Int) = q.elem size k := by
    unfold Zig.Ptr.elem
    rw [Nat.mul_comm]; congr 1
  show storeAs f env (q.add ((k.toNat * size : Nat) : Int)) (Nat.gcd (Nat.gcd a size) (k.toNat * size)) v exact = _
  rw [hg, hq]

end Air2Lean.Sem.Cert
