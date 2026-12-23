-- air2lean AIR semantics certificate (docs/air-semantics.md). Generated; do not edit.
import Air2Lean.Sem
import Proofs.Floats.Gen

set_option linter.unusedSimpArgs false

namespace Floats.AirCert

open Air2Lean Air2Lean.Sem

/-! Certified: (none)

Outside the certificate fragment:

* `floats.celsius`: a parameter that is not an integer, bool, enum, error, plain pointer or slice
* `floats.clamp`: a parameter that is not an integer, bool, enum, error, plain pointer or slice
* `floats.dot`: a slice parameter whose items are not integers or `bool`
* `floats.fitness`: a parameter that is not an integer, bool, enum, error, plain pointer or slice
* `floats.hypot2`: a parameter that is not an integer, bool, enum, error, plain pointer or slice
* `floats.isNan`: a parameter that is not an integer, bool, enum, error, plain pointer or slice
* `floats.lerp`: a parameter that is not an integer, bool, enum, error, plain pointer or slice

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
