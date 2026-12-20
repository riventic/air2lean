import ZigLean.Conc.RunResult

/-!
# Readers of a run of `examples/atomics`, for statements about one schedule

The schedule of the concrete runs of `Proofs/Atomics/Proofs.lean` and
`Proofs/Atomics/ProofsCases.lean`; they read a run with `Zig.Witness.okVal`. Neither names a
translation, so each translation's statements use the same ones.
-/

/-- The schedule that takes the choices `cs`, then option 0. -/
def sched (cs : List Nat) : Nat → Nat := fun i => cs.getD i 0
