import ZigLean.Sep.Full.AutoAll

/-!
# The checked integer divisions, remainders, negations and shifts (`ZigLean/Sep/Full/IntSteps.lean`)

Each operation of both signednesses at a width of its own is one `fsym` step whose result the
postcondition states; a premise the facts do not give (a zero divisor, `minInt / -1`, a count at
the width, an inexact quotient or shift) is not assumed away. The generated client is
`tests/roadmap/zig017/divceil/DivCeil/Proof.lean`.
-/

namespace SepAuto.IntSteps

open Zig Zig.Full FAssn

/-! ## Unsigned -/

example (a b : BitVec 32) (h : b.toNat ≠ 0) :
    FTotalTriple emp (StateT.lift (Zig.mod false a b) : MemM (BitVec 32))
      (fun r => ⟪r.toNat = a.toNat % b.toNat⟫) := by fsym

example (a b : BitVec 16) (h : b ≠ 0) :
    FTotalTriple emp (StateT.lift (Zig.divFloor false a b) : MemM (BitVec 16))
      (fun r => ⟪r.toNat = a.toNat / b.toNat⟫) := by fsym

example (a b : BitVec 32) (h : 0 < b.toNat) :
    FTotalTriple emp (StateT.lift (Zig.divCeil false a b) : MemM (BitVec 32))
      (fun r => ⟪r.toNat = (a.toNat + b.toNat - 1) / b.toNat⟫) := by fsym

example (a : BitVec 8) (h : a.toNat = 0) :
    FTotalTriple emp (StateT.lift (Zig.neg false a) : MemM (BitVec 8)) (fun r => ⟪r.toNat = 0⟫) := by
  fsym

example (a : BitVec 24) (b : BitVec 5) (h : b.toNat < 24) :
    FTotalTriple emp (StateT.lift (Zig.shlChk a b) : MemM (BitVec 24))
      (fun r => ⟪r.toNat = a.toNat * 2 ^ b.toNat % 2 ^ 24⟫) := by fsym

example (a : BitVec 24) (b : BitVec 5) (h : b.toNat < 24) :
    FTotalTriple emp (StateT.lift (Zig.shrChk false a b) : MemM (BitVec 24))
      (fun r => ⟪r.toNat = a.toNat / 2 ^ b.toNat⟫) := by fsym

example (a : BitVec 32) (b : BitVec 5) (h : a.toNat * 2 ^ b.toNat < 2 ^ 32) :
    FTotalTriple emp (StateT.lift (Zig.shlExact false a b) : MemM (BitVec 32))
      (fun r => ⟪r.toNat = a.toNat * 2 ^ b.toNat⟫) := by fsym

example (a : BitVec 32) (b : BitVec 5) (h : a.toNat % 2 ^ b.toNat = 0) :
    FTotalTriple emp (StateT.lift (Zig.shrExact false a b) : MemM (BitVec 32))
      (fun r => ⟪r.toNat = a.toNat / 2 ^ b.toNat⟫) := by fsym

/-! ## Signed -/

example (a b : BitVec 32) (h0 : b ≠ 0) (h : a.sdivOverflow b = false) :
    FTotalTriple emp (StateT.lift (Zig.divTrunc true a b) : MemM (BitVec 32))
      (fun r => ⟪r = a.sdiv b⟫) := by fsym

/-- `minInt / -1` is refuted by a guard in values (Sema's `a != minInt or b != -1`). -/
example (a b : BitVec 16) (h0 : b ≠ 0) (h : a.toNat ≠ 2 ^ 15 ∨ b.toNat ≠ 2 ^ 16 - 1) :
    FTotalTriple emp (StateT.lift (Zig.divFloor true a b) : MemM (BitVec 16))
      (fun r => ⟪r = BitVec.ofInt 16 (Int.fdiv a.toInt b.toInt)⟫) := by fsym

example (a b : BitVec 8) (h0 : b ≠ 0) (h : a.sdivOverflow b = false) :
    FTotalTriple emp (StateT.lift (Zig.divCeil true a b) : MemM (BitVec 8))
      (fun r => ⟪r = BitVec.ofInt 8 (-Int.fdiv (-a.toInt) b.toInt)⟫) := by fsym

example (a b : BitVec 32) (h0 : b ≠ 0) (h : a.sdivOverflow b = false) (hx : a.sdiv b * b = a) :
    FTotalTriple emp (StateT.lift (Zig.divExact true a b) : MemM (BitVec 32))
      (fun r => ⟪r = a.sdiv b⟫) := by fsym

example (a b : BitVec 32) (h0 : b ≠ 0) (h : b.toNat ≠ 2 ^ 32 - 1) :
    FTotalTriple emp (StateT.lift (Zig.rem true a b) : MemM (BitVec 32))
      (fun r => ⟪r = a.srem b⟫) := by fsym

example (a b : BitVec 64) (h0 : b ≠ 0) (h : a.toNat ≠ 2 ^ 63) :
    FTotalTriple emp (StateT.lift (Zig.mod true a b) : MemM (BitVec 64))
      (fun r => ⟪r = a.smod b⟫) := by fsym

example (a : BitVec 32) (h : (0 : BitVec 32).ssubOverflow a = false) :
    FTotalTriple emp (StateT.lift (Zig.neg true a) : MemM (BitVec 32)) (fun r => ⟪r = -a⟫) := by
  fsym

/-! ## Premises that are not assumed away -/

/-- A divisor that may be zero. -/
example (a b : BitVec 32) : True := by
  fail_if_success
    have : FTotalTriple emp (StateT.lift (Zig.mod false a b) : MemM (BitVec 32))
        (fun r => ⟪r.toNat = a.toNat % b.toNat⟫) := by fsym
  trivial

/-- `minInt / -1` not excluded. -/
example (a b : BitVec 32) (h0 : b ≠ 0) : True := by
  fail_if_success
    have : FTotalTriple emp (StateT.lift (Zig.divTrunc true a b) : MemM (BitVec 32))
        (fun r => ⟪r = a.sdiv b⟫) := by fsym
  trivial

/-- A shift that may drop a set bit. -/
example (a : BitVec 32) (b : BitVec 5) : True := by
  fail_if_success
    have : FTotalTriple emp (StateT.lift (Zig.shlExact false a b) : MemM (BitVec 32))
        (fun r => ⟪r.toNat = a.toNat * 2 ^ b.toNat⟫) := by fsym
  trivial

end SepAuto.IntSteps
