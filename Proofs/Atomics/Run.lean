import ZigLean.Mem.Basic

/-!
# Readers of a run of `examples/atomics`, for statements about one schedule

The readers of the concrete runs of `Proofs/Atomics/Proofs.lean` and
`Proofs/Atomics/ProofsCases.lean`: they name no translation, so each translation's statements use
the same ones.
-/

open Zig

/-- The value of a run of a function `!u32`, for a statement about it. -/
def okVal (r : Result (Except ErrName (BitVec 32) × Mem)) : Option Nat :=
  match r.run with
  | some (.ok (.ok v, _)) => some v.toNat
  | _ => none

/-- The schedule that takes the choices `cs`, then option 0. -/
def sched (cs : List Nat) : Nat → Nat := fun i => cs.getD i 0
