-- air2lean AIR semantics certificate (docs/air-semantics.md). Generated; do not edit.
import Air2Lean.Sem
import Proofs.Atomics.Gen

set_option linter.unusedSimpArgs false

namespace Atomics.AirCert

open Air2Lean Air2Lean.Sem

/-! Certified: (none)

Outside the certificate fragment:

* `atomic.Value(u32).init`: a return type that is not an integer, bool, enum, error, plain pointer, slice or void, or an optional or error union of one
* `atomics.mpRelAcq`: a concurrent function (`Zig.ConcM`)
* `atomics.mpRelaxed`: a concurrent function (`Zig.ConcM`)
* `atomics.mpWriter`: a concurrent function (`Zig.ConcM`)
* `atomics.mpWriterRelaxed`: a concurrent function (`Zig.ConcM`)
* `atomics.push`: a concurrent function (`Zig.ConcM`)
* `atomics.sb`: a concurrent function (`Zig.ConcM`)
* `atomics.sbRelaxed`: a concurrent function (`Zig.ConcM`)
* `atomics.stackPush`: a concurrent function (`Zig.ConcM`)
* `atomics.twoPlusTwoW`: a concurrent function (`Zig.ConcM`)
* `atomics.ww`: a concurrent function (`Zig.ConcM`)

The Canon rewrites that fired on each function (`Raw.canonicalizeTraced`); a certificate
is over the canonical AIR, so they are trusted (docs/air-semantics.md §Canonicalization).
A rewrite is not listed where its actual input and output are natively bound (TRU-02) to a
generic theorem (`CanonCertificate.bound`, whose theorems docs/air-semantics.md
§Canonicalization lists); that binding is per function, and the program-level renaming
stays trusted:

* `atomic.Value(u32).init` trusted-Canon: none
* `atomics.mpRelAcq` trusted-Canon: forwardReadOnlyCopies
* `atomics.mpRelaxed` trusted-Canon: forwardReadOnlyCopies
* `atomics.mpWriter` trusted-Canon: forwardReadOnlyCopies
* `atomics.mpWriterRelaxed` trusted-Canon: forwardReadOnlyCopies
* `atomics.push` trusted-Canon: forwardReadOnlyCopies
* `atomics.sb` trusted-Canon: forwardReadOnlyCopies
* `atomics.sbRelaxed` trusted-Canon: forwardReadOnlyCopies
* `atomics.stackPush` trusted-Canon: forwardReadOnlyCopies
* `atomics.twoPlusTwoW` trusted-Canon: forwardReadOnlyCopies
* `atomics.ww` trusted-Canon: forwardReadOnlyCopies

The rewrites below are bound only up to `≼` (`CanonCertificate.boundRel`). A run that
is neither stuck nor illegal before the rewrite has the same outcome after it. A claim
of no illegal behaviour must still treat these rewrites as trusted.

* `atomics.stackPush` ub-refined-Canon: itemReads
-/

end Atomics.AirCert
