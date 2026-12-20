import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.Witness

/-!
# Error outcomes (`FErrTriple`, `ZigLean/Sep/Full/ErrTriple.lean`, engine-ledger #error-outcome-case)

`fsym` walks an error claim `FErrTriple (· = e) P c (fun _ => ⟪False⟫)` as any other goal: a
`throw e'` ends a branch when the goal's predicate allows `e'`, a return must be unreachable (its
postcondition is `False`), and the commands that throw are steps by their rules (a store into a
`const` global, a failing index check). A claim with returns and errors (`get3_spec`) is walked
branch by branch. The rejected claims: a function that returns where the claim says it throws
(`fail_if_success`, and refuted in the kernel: `get3_ok_refuted`), a wrong error (`illegal` for
`outOfBounds`: `get3_wrong_refuted`), a store into owned bytes claimed `.illegal`, and an index in
range claimed out of bounds. `FErrTriple (fun _ => False)` is `FTotalTriple` (`noErr_total`).
-/

namespace SepAuto.Errors

open Zig Zig.Full Zig.Full.FAssn

/-- An array of three items behind a bounds check, as generated code checks it. -/
def get3 (i : BitVec 64) : MemM (BitVec 32) := do
  if Zig.lt false i (3 : BitVec 64) then pure 7 else throw .outOfBounds

/-- An index past the array panics with `outOfBounds`. -/
theorem get3_oob (i : BitVec 64) (h : 3 ≤ i.toNat) :
    FErrTriple (· = .outOfBounds) emp (get3 i) (fun _ => ⟪False⟫) := by
  fsym

/-- Every index: a return of 7, or `outOfBounds` (both branches walked). -/
theorem get3_spec (i : BitVec 64) :
    FErrTriple (· = .outOfBounds) emp (get3 i) (fun r => ⟪r = 7⟫) := by
  fsym

set_option linter.unusedVariables false in
/-- An index in range returns: the error claim is not proved. -/
example (i : BitVec 64) (h : i.toNat < 3) : True := by
  fail_if_success
    have : FErrTriple (· = .outOfBounds) emp (get3 i) (fun _ => ⟪False⟫) := by fsym
  trivial

set_option linter.unusedVariables false in
/-- A wrong error: the bounds check throws `outOfBounds`, not `illegal`. -/
example (i : BitVec 64) (h : 3 ≤ i.toNat) : True := by
  fail_if_success
    have : FErrTriple (· = .illegal) emp (get3 i) (fun _ => ⟪False⟫) := by fsym
  trivial

/-- The same two claims refuted in the kernel, from one memory that holds `emp`. -/
theorem get3_ok_refuted : ¬ FErrTriple (· = .outOfBounds) emp (get3 0) (fun _ => ⟪False⟫) := by
  intro ht
  obtain ⟨m, r, rF, hh, hp, hs, -⟩ := Witness.FAdmit.of_emp
  obtain ⟨e, -, he⟩ := ht.run_err hh hp hs
  have hr : (get3 0).run m = pure (7, m) := rfl
  rw [hr] at he
  cases he

theorem get3_wrong_refuted : ¬ FErrTriple (· = .illegal) emp (get3 3) (fun _ => ⟪False⟫) := by
  intro ht
  obtain ⟨m, r, rF, hh, hp, hs, -⟩ := Witness.FAdmit.of_emp
  obtain ⟨e, rfl, he⟩ := ht.run_err hh hp hs
  have hr : (get3 3).run m = throw .outOfBounds := rfl
  rw [hr] at he
  cases he

/-- A load, then a check of the loaded value: the error after a step of a total rule. -/
def loadNonzero (p : Ptr) : MemM (BitVec 32) := do
  let x ← Zig.load (BitVec 32) 4 p
  if x = 0 then throw .divByZero else pure x

theorem loadNonzero_zero (p : Ptr) :
    FErrTriple (· = .divByZero) (up (pts p 4 (0 : BitVec 32))) (loadNonzero p)
      (fun _ => ⟪False⟫) := by
  fsym

/-- A store into a read-only typed value (a `const` global): `.illegal`. -/
theorem store_const_illegal (p : Ptr) (x : BitVec 32) :
    FErrTriple (· = .illegal) (cpts p 4 (5 : BitVec 32)) (Zig.store 4 p x) (fun _ => ⟪False⟫) := by
  fsym

set_option linter.unusedVariables false in
/-- A store into owned bytes is no error. -/
example (p : Ptr) (x : BitVec 32) : True := by
  fail_if_success
    have : FErrTriple (· = .illegal) (up (pts p 4 (5 : BitVec 32))) (Zig.store 4 p x)
      (fun _ => ⟪False⟫) := by fsym
  trivial

/-- An index check that fails: `.illegal`. -/
theorem checkIndex_illegal (i : BitVec 64) (h : 3 ≤ i.toNat) :
    FErrTriple (· = .illegal) emp (checkIndex (3 : BitVec 64) i) (fun _ => ⟪False⟫) := by
  fsym

set_option linter.unusedVariables false in
/-- An index in range passes the check. -/
example (i : BitVec 64) (h : i.toNat < 3) : True := by
  fail_if_success
    have : FErrTriple (· = .illegal) emp (checkIndex (3 : BitVec 64) i) (fun _ => ⟪False⟫) := by
      fsym
  trivial

/-- No error allowed is total correctness. -/
theorem noErr_total (i : BitVec 64) (h : i.toNat < 3) :
    FTotalTriple emp (get3 i) (fun r => ⟪r = 7⟫) :=
  FErrTriple.toTotal (by fsym)

end SepAuto.Errors
