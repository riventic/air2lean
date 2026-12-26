-- air2lean AIR semantics certificate (docs/air-semantics.md). Generated; do not edit.
import Air2Lean.Sem
import Air2Lean.SemLocals
import Proofs.Floats.Gen

set_option linter.unusedSimpArgs false

namespace Floats.AirCert

open Air2Lean Air2Lean.Sem

/-! Certified: (none)

Outside the certificate fragment:

* `floats.celsius`: a parameter that is not an integer, bool, enum, error, plain pointer, slice or struct of these
* `floats.clamp`: a parameter that is not an integer, bool, enum, error, plain pointer, slice or struct of these
* `floats.dot`: a slice parameter whose items are not integers, `bool` or structs of these
* `floats.fitness`: a parameter that is not an integer, bool, enum, error, plain pointer, slice or struct of these
* `floats.hypot2`: a parameter that is not an integer, bool, enum, error, plain pointer, slice or struct of these
* `floats.isNan`: a parameter that is not an integer, bool, enum, error, plain pointer, slice or struct of these
* `floats.lerp`: a parameter that is not an integer, bool, enum, error, plain pointer, slice or struct of these

The Canon rewrites that fired on each function (`Raw.canonicalizeTraced`); a certificate
is over the canonical AIR, so they are trusted (docs/air-semantics.md §Canonicalization).
A rewrite is not listed where its actual input and output are natively bound (TRU-02) to a
generic theorem (`CanonCertificate.bound`, whose theorems docs/air-semantics.md
§Canonicalization lists); that binding is per function, and the program-level renaming
stays trusted:

* `floats.celsius` trusted-Canon: none
* `floats.clamp` trusted-Canon: none
* `floats.dot` trusted-Canon: none
* `floats.fitness` trusted-Canon: none
* `floats.hypot2` trusted-Canon: none
* `floats.isNan` trusted-Canon: none
* `floats.lerp` trusted-Canon: none
-/

end Floats.AirCert
