-- air2lean AIR semantics certificate (docs/air-semantics.md). Generated; do not edit.
import Air2Lean.Sem
import Air2Lean.SemLocals
import Proofs.Variants.Gen

set_option linter.unusedSimpArgs false

namespace Variants.AirCert

open Air2Lean Air2Lean.Sem

/-! Certified: (none)

Outside the certificate fragment:

* `variants.area`: a parameter that is not an integer, float, bool, vector, enum, error, plain pointer, slice or struct of these
* `variants.codeOf`: inst 1: a non-integer result
* `variants.isRound`: a parameter that is not an integer, float, bool, vector, enum, error, plain pointer, slice or struct of these
* `variants.isUrgent`: inst 1: a comparison of values that are no integers, floats or pointers
* `variants.lightOf`: inst 1: a non-integer result
* `variants.next`: inst 2: a switch on a non-integer
* `variants.prioValue`: inst 1: an access through a pointer outside the fragment
* `variants.radius`: a parameter that is not an integer, float, bool, vector, enum, error, plain pointer, slice or struct of these
* `variants.scale`: a parameter that is not an integer, float, bool, vector, enum, error, plain pointer, slice or struct of these
* `variants.severity`: inst 2: a switch on a non-integer
* `variants.totalArea`: a slice parameter whose items are not integers, `bool` or structs of these
* `variants.advance`: calls `variants.next`, which is outside the fragment

The Canon rewrites that fired on each function (`Raw.canonicalizeTraced`); a certificate
is over the canonical AIR, so they are trusted (docs/air-semantics.md §Canonicalization).
A rewrite is not listed where its actual input and output are natively bound (TRU-02) to a
generic theorem (`CanonCertificate.bound`, whose theorems docs/air-semantics.md
§Canonicalization lists); that binding is per function, and the program-level renaming
stays trusted:

* `variants.advance` trusted-Canon: none
* `variants.area` trusted-Canon: none
* `variants.codeOf` trusted-Canon: none
* `variants.isRound` trusted-Canon: none
* `variants.isUrgent` trusted-Canon: none
* `variants.lightOf` trusted-Canon: none
* `variants.next` trusted-Canon: none
* `variants.prioValue` trusted-Canon: none
* `variants.radius` trusted-Canon: none
* `variants.scale` trusted-Canon: none
* `variants.severity` trusted-Canon: none
* `variants.totalArea` trusted-Canon: none
-/

end Variants.AirCert
