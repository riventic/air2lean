import ZigLean.Float.Format
import ZigLean.Float.Value
import ZigLean.Float.Round
import ZigLean.Float.Ops
import ZigLean.Float.TargetOps
import ZigLean.Float.CompilerRt
import ZigLean.Float.Routes

/-!
# Float model

The executable IEEE-754 model: formats (`Format.lean`), values and decoding (`Value.lean`),
rounding (`Round.lean`), operations (`Ops.lean`), those of one target (`TargetOps.lean`), the
`compiler-rt`-semantics opt-in (`CompilerRt.lean`; `docs/floats.md`), an operation with several
native routes (`Routes.lean`). Not re-exported here:
* `Float/Libm.lean` (transcendentals): extern-backed and uninterpreted. Import it directly.
* The lemma library (`Float/Lemmas.lean`, `Float/RoundTrip.lean`, and what imports them, as
  `Float/Error.lean` and `Float/FastLemmas.lean`): proofs import `ZigLean.Float.RoundTrip`. The
  allowed-results relation for target variation (`Float/Allowed.lean`) is part of it. Generated code
  imports only the model, so a lemma about the
  rounding internals cannot break the build of the differential test under
  `scripts/mutate.sh` (d). `Float/Lemmas.lean` is in the theory floor (`assurance/runtime-root.json`):
  preflight rejects an import that makes the runtime root reach it.
-/
