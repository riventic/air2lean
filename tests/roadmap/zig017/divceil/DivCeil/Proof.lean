import DivCeil.Gen
import ZigLean.Sep.Full.AutoAll

/-!
# `@divCeil` of the compiler-exported fixture, walked by `fsym`

The generated functions of `divceil.zig` (Zig 0.17.1, `DivCeil/Gen.lean`, which `check.sh`
regenerates byte for byte and runs against the native build) are proved total with their exact
results. `fsym` walks Sema's guards (the divisor is not zero; `minInt / -1` for a signed type) and
the `div_ceil` instruction by the library's step rules (`ZigLean/Sep/Full/IntSteps.lean`), for
every width of the fixture (`u8`, `u32`, `u64`, `i8`, `i13`, `i32`, `i64`), with no lemma of its
own. A signed function's premise is the model's own overflow condition (`a.sdivOverflow b =
false`: not `minInt / -1`).

The theorems are about the model, which `check.sh` compares with the native function on its
inputs. Two mutants are rejected: a floored quotient for the rounded-up one, and a dropped
divisor premise.
-/

namespace DivCeil

open Zig Zig.Full FAssn

theorem divCeilU8_total (a b : BitVec 8) (hb : b ≠ 0) :
    FTotalTriple emp (StateT.lift (divCeilU8 a b) : MemM (BitVec 8))
      (fun r => ⟪r.toNat = (a.toNat + b.toNat - 1) / b.toNat⟫) := by
  fsym

theorem divCeilU32_total (a b : BitVec 32) (hb : b ≠ 0) :
    FTotalTriple emp (StateT.lift (divCeilU32 a b) : MemM (BitVec 32))
      (fun r => ⟪r.toNat = (a.toNat + b.toNat - 1) / b.toNat⟫) := by
  fsym

theorem divCeilU64_total (a b : BitVec 64) (hb : b ≠ 0) :
    FTotalTriple emp (StateT.lift (divCeilU64 a b) : MemM (BitVec 64))
      (fun r => ⟪r.toNat = (a.toNat + b.toNat - 1) / b.toNat⟫) := by
  fsym

theorem divCeilI8_total (a b : BitVec 8) (hb : b ≠ 0) (hov : a.sdivOverflow b = false) :
    FTotalTriple emp (StateT.lift (divCeilI8 a b) : MemM (BitVec 8))
      (fun r => ⟪r = BitVec.ofInt 8 (-Int.fdiv (-a.toInt) b.toInt)⟫) := by
  fsym

theorem divCeilI13_total (a b : BitVec 13) (hb : b ≠ 0) (hov : a.sdivOverflow b = false) :
    FTotalTriple emp (StateT.lift (divCeilI13 a b) : MemM (BitVec 13))
      (fun r => ⟪r = BitVec.ofInt 13 (-Int.fdiv (-a.toInt) b.toInt)⟫) := by
  fsym

theorem divCeilI32_total (a b : BitVec 32) (hb : b ≠ 0) (hov : a.sdivOverflow b = false) :
    FTotalTriple emp (StateT.lift (divCeilI32 a b) : MemM (BitVec 32))
      (fun r => ⟪r = BitVec.ofInt 32 (-Int.fdiv (-a.toInt) b.toInt)⟫) := by
  fsym

theorem divCeilI64_total (a b : BitVec 64) (hb : b ≠ 0) (hov : a.sdivOverflow b = false) :
    FTotalTriple emp (StateT.lift (divCeilI64 a b) : MemM (BitVec 64))
      (fun r => ⟪r = BitVec.ofInt 64 (-Int.fdiv (-a.toInt) b.toInt)⟫) := by
  fsym

/-! ## Mutants -/

/-- The floored quotient is not `@divCeil`'s result. -/
example (a b : BitVec 32) (hb : b ≠ 0) : True := by
  fail_if_success
    have : FTotalTriple emp (StateT.lift (divCeilU32 a b) : MemM (BitVec 32))
        (fun r => ⟪r.toNat = a.toNat / b.toNat⟫) := by fsym
  trivial

/-- Without the divisor premise the walk does not refute the divide-by-zero panic. -/
example (a b : BitVec 32) : True := by
  fail_if_success
    have : FTotalTriple emp (StateT.lift (divCeilU32 a b) : MemM (BitVec 32))
        (fun r => ⟪r.toNat = (a.toNat + b.toNat - 1) / b.toNat⟫) := by fsym
  trivial

end DivCeil

-- Only the standard axioms: no `sorryAx`, no `native_decide` (`Lean.ofReduceBool`).
/-- info: 'DivCeil.divCeilI64_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DivCeil.divCeilI64_total
