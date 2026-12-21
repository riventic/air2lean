import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.AutoPrim

/-!
# `fsym` on the primitive `Result` commands (`AutoRules.lean`, `AutoPrim.lean`)

One step rule per command, whatever the runtime-safety flag: unsigned `*` (`mul_step`, its
value as `r.toNat`, from which the closing solver also gets the word equation), signed `+`, `-`,
`*` (`add_signed_step`, `sub_signed_step`, `mul_signed_step`), an array item
(`index_step`), the payload and the error of an error union (`unwrapPayload_step`,
`unwrapErr_step`), and a caller's `Result` contract as a step rule (`result_step`). The rejected
attempts show that a step whose condition may fail (an overflow, an index past the end, an error
union that holds an error) is not taken. The last section: a generated non-exhaustive enum's
`@enumFromInt`, equations of a generated structure, an `if` decided by the facts and a product of
widened words, each with a rejected attempt.
-/

namespace SepAuto.Prim

open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto

/-- A checked unsigned `*` that does not overflow: the product's value. -/
theorem mul_fits (P : FAssn) (a b : BitVec 16) (h : a.toNat * b.toNat < 2 ^ 16) :
    FTotalTriple P (StateT.lift (Zig.mul false a b) : MemM (BitVec 16))
      (fun r => ⟪r.toNat = a.toNat * b.toNat⟫ ⋆ P) := by
  fsym

/-- … plain (`safe := false`), and the word equation of the product follows from its value. -/
theorem mul_plain_eq (P : FAssn) (a b : BitVec 16) (h : a.toNat * b.toNat < 2 ^ 16) :
    FTotalTriple P (StateT.lift (Zig.mul false a b false) : MemM (BitVec 16))
      (fun r => ⟪r = a * b⟫ ⋆ P) := by
  fsym

/-- A narrowing `@intCast` in range, stated as a word equation. -/
theorem intCast_eq (P : FAssn) (a : BitVec 64) (h : a.toNat < 256) :
    FTotalTriple P (StateT.lift (Zig.intCast false false 8 a) : MemM (BitVec 8))
      (fun r => ⟪r = BitVec.ofInt 8 (Zig.val false a)⟫ ⋆ P) := by
  fsym

/-- Signed `+`, `-`, `*` without signed overflow, checked or plain. -/
theorem add_signed (P : FAssn) (a b : BitVec 32) (h : a.saddOverflow b = false) :
    FTotalTriple P (StateT.lift (Zig.add true a b) : MemM (BitVec 32)) (fun r => ⟪r = a + b⟫ ⋆ P) := by
  fsym

theorem sub_signed_plain (P : FAssn) (a b : BitVec 32) (h : a.ssubOverflow b = false) :
    FTotalTriple P (StateT.lift (Zig.sub true a b false) : MemM (BitVec 32))
      (fun r => ⟪r = a - b⟫ ⋆ P) := by
  fsym

theorem mul_signed (P : FAssn) (a b : BitVec 32) (h : a.smulOverflow b = false) :
    FTotalTriple P (StateT.lift (Zig.mul true a b) : MemM (BitVec 32)) (fun r => ⟪r = a * b⟫ ⋆ P) := by
  fsym

/-- An array item at an index below the size. -/
theorem index_lt (P : FAssn) (a : Array (BitVec 8)) (i : usize) (h : i.toNat < a.size) :
    FTotalTriple P (StateT.lift (Zig.index a i) : MemM (BitVec 8))
      (fun r => ⟪r = a[i.toNat]⟫ ⋆ P) := by
  fsym

/-- The payload and the error of an error union. -/
theorem unwrapPayload_ok (P : FAssn) (e : Except ErrName (BitVec 8)) (h : Zig.isNonErr e = true) :
    FTotalTriple P (StateT.lift (Zig.unwrapPayload e) : MemM (BitVec 8)) (fun r => ⟪e = .ok r⟫ ⋆ P) := by
  fsym

theorem unwrapErr_error (P : FAssn) (e : Except ErrName (BitVec 8)) (h : Zig.isErr e = true) :
    FTotalTriple P (StateT.lift (Zig.unwrapErr e) : MemM ErrName) (fun r => ⟪e = .error r⟫ ⋆ P) := by
  fsym

/-- A function of `Result` code with a proved contract, called from memory code. -/
@[irreducible] def succ (a : BitVec 8) : Result (BitVec 8) := Zig.add false a 1

theorem succ_contract (a : BitVec 8) :
    a.toNat < 255 → ∃ v, succ a = pure v ∧ v.toNat = a.toNat + 1 := fun h => by
  unfold succ
  exact ⟨a + 1, Auto.add_ok (by simp; omega), by rw [BitVec.toNat_add_of_lt (by simp; omega)]; simp⟩

/-- The contract as a step rule (`fsym [result_step c]`): its precondition is a side goal. -/
theorem succ_twice (P : FAssn) (a : BitVec 8) (h : a.toNat < 200) :
    FTotalTriple P (do
        let b ← (StateT.lift (succ a) : MemM (BitVec 8))
        StateT.lift (succ b))
      (fun r => ⟪r.toNat = a.toNat + 2⟫ ⋆ P) := by
  fsym [result_step (succ_contract _)]

set_option linter.unusedVariables false

/-- A signed `+` that may overflow: no step. -/
example (P : FAssn) (a b : BitVec 32) : True := by
  fail_if_success
    have : FTotalTriple P (StateT.lift (Zig.add true a b) : MemM (BitVec 32))
        (fun r => ⟪r = a + b⟫ ⋆ P) := by
      fsym
  trivial

/-- An index that may be past the end: no step. -/
example (P : FAssn) (a : Array (BitVec 8)) (i : usize) (h : i.toNat ≤ a.size) : True := by
  fail_if_success
    have : FTotalTriple P (StateT.lift (Zig.index a i) : MemM (BitVec 8))
        (fun r => ⟪r = a.getD i.toNat 0⟫ ⋆ P) := by
      fsym
  trivial

/-- An error union that may hold an error has no payload step. -/
example (P : FAssn) (e : Except ErrName (BitVec 8)) : True := by
  fail_if_success
    have : FTotalTriple P (StateT.lift (Zig.unwrapPayload e) : MemM (BitVec 8))
        (fun r => ⟪e = .ok r⟫ ⋆ P) := by
      fsym
  trivial

/-- A product that may overflow: no step. -/
example (P : FAssn) (a b : BitVec 16) : True := by
  fail_if_success
    have : FTotalTriple P (StateT.lift (Zig.mul false a b) : MemM (BitVec 16))
        (fun r => ⟪r.toNat = a.toNat * b.toNat⟫ ⋆ P) := by
      fsym
  trivial

/-! ## Generated enums, structures and products (ledger #variants-specs-fsym)

A non-exhaustive enum as the translator writes it: a structure of its bits, its named values,
and its `ofInt?`, a range test (`Air2Lean/Emit.lean`). -/

structure Code where
  bits : BitVec 8
  deriving DecidableEq

def Code.ok : Code := ⟨(0 : BitVec 8)⟩
def Code.warn : Code := ⟨(1 : BitVec 8)⟩

def Code.ofInt? (v : Int) : Option Code :=
  if 0 ≤ v ∧ v ≤ 255 then Option.some ⟨BitVec.ofInt 8 v⟩ else Option.none

/-- The same layout with a narrower range (a 4-bit tag in a byte): a byte above 15 is unnamed. -/
def Code4.ofInt? (v : Int) : Option Code :=
  if 0 ≤ v ∧ v ≤ 15 then Option.some ⟨BitVec.ofInt 8 v⟩ else Option.none

/-- `@enumFromInt` of a byte into a non-exhaustive enum of a byte: its `ofInt?` unfolded
(`unfoldEnumOfUser`), the range test decided; the value is the structure of the byte. -/
theorem enumOf_nonexhaustive (P : FAssn) (x : BitVec 8) :
    FTotalTriple P (StateT.lift (Zig.enumOf (Code.ofInt? (Zig.val false x))) : MemM Code)
      (fun c => ⟪c = ⟨x⟩⟫ ⋆ P) := by
  fsym

/-- A byte that may be out of the range: the unnamed value's panic is not refuted. -/
example (P : FAssn) (x : BitVec 8) : True := by
  fail_if_success
    have : FTotalTriple P (StateT.lift (Zig.enumOf (Code4.ofInt? (Zig.val false x))) : MemM Code)
        (fun c => ⟪c = ⟨x⟩⟫ ⋆ P) := by
      fsym
  trivial

/-- An equation of a generated structure's values is the equations of their fields
(`reduceUserStructEq`: `⟨x⟩ = Code.ok` is `x = 0`), and an `if` that the facts decide takes its
case (`ite_eq_left`, `ite_eq_right`). -/
theorem struct_eq_cases (P : FAssn) (x : BitVec 8) :
    FTotalTriple P
      (StateT.lift (if (⟨x⟩ : Code) == Code.ok then pure (0 : BitVec 8)
        else if (⟨x⟩ : Code) == Code.warn then pure 1 else pure 2) : MemM (BitVec 8))
      (fun r => ⟪r = if x = 0 then 0 else if x = 1 then 1 else 2⟫ ⋆ P) := by
  fsym

/-- … and not a wrong case. -/
example (P : FAssn) (x : BitVec 8) : True := by
  fail_if_success
    have : FTotalTriple P
        (StateT.lift (if (⟨x⟩ : Code) == Code.ok then pure (0 : BitVec 8) else pure 2) :
          MemM (BitVec 8))
        (fun r => ⟪r = if x = 1 then 0 else 2⟫ ⋆ P) := by
      fsym
  trivial

/-- A product of two widened words (`@intCast` to `u64`): the product of their values, which a
fact bounds (`atomCongr` on the product, `varProducts`). -/
theorem widened_product (P : FAssn) (w h : BitVec 32) (hf : w.toNat * h.toNat < 2 ^ 64) :
    FTotalTriple P
      (do let a ← StateT.lift (Zig.intCast false false 64 w (safe := false))
          let b ← StateT.lift (Zig.intCast false false 64 h (safe := false))
          StateT.lift (Zig.mul false a b) : MemM (BitVec 64))
      (fun r => ⟪r.toNat = w.toNat * h.toNat⟫ ⋆ P) := by
  fsym

/-- … without the bound, no step. -/
example (P : FAssn) (w h : BitVec 32) : True := by
  fail_if_success
    have : FTotalTriple P
        (do let a ← StateT.lift (Zig.intCast false false 64 w (safe := false))
            let b ← StateT.lift (Zig.intCast false false 64 h (safe := false))
            StateT.lift (Zig.mul false a b) : MemM (BitVec 64))
        (fun r => ⟪r.toNat = w.toNat * h.toNat⟫ ⋆ P) := by
      fsym
  trivial

end SepAuto.Prim
