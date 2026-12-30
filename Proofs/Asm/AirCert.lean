-- air2lean AIR semantics certificate (docs/air-semantics.md). Generated; do not edit.
import Air2Lean.Sem
import Air2Lean.SemLocals
import Air2Lean.PolicyTable
import Air2Lean.CertCallees
import Air2Lean.CertAnswers
import Proofs.Asm.Gen

set_option linter.unusedSimpArgs false

namespace Asm.AirCert

open Air2Lean Air2Lean.Sem

/-! Certified: (none)

Outside the certificate fragment:

* `asm.bswap32`: inst 1: an instruction outside the fragment: `asm`
* `asm.divmod`: inst 4: an instruction outside the fragment: `asm`
* `asm.lzcnt64`: inst 1: an instruction outside the fragment: `asm`
* `asm.popcnt64`: inst 1: an instruction outside the fragment: `asm`

The Canon rewrites that fired on each function (`Raw.canonicalizeTraced`); a certificate
is over the canonical AIR, so they are trusted (docs/air-semantics.md §Canonicalization), but not
by a theorem about an exported function (`_raw`).
A rewrite is not listed where its actual input and output are natively bound (TRU-02) to a
generic theorem (`CanonCertificate.bound`, whose theorems docs/air-semantics.md
§Canonicalization lists); that binding is per function, and the program-level renaming
stays trusted:

* `asm.bswap32` trusted-Canon: none
* `asm.divmod` trusted-Canon: none
* `asm.lzcnt64` trusted-Canon: none
* `asm.popcnt64` trusted-Canon: none
-/

end Asm.AirCert
