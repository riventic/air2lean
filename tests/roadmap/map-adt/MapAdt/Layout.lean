import ZigLean

/-!
# The `bool` encoding of the translation

`Direct` keeps its flags in a `[]bool`. How a `bool` is stored is the dialect's
(`Dialect.intPadding`): Zig 0.17.1 stores the byte (`store i8` of the zero extension, the
registered `Enc Bool`), Zig 0.16.0 and older bit 0 alone (`store i1`, `Zig.boolEncLoose`: bits 1
to 7 unspecified). The translation's loads and stores of a `bool` take that dictionary, and so
does the representation predicate `direct` (`MapAdt/Direct.lean`): one proof text for every
version's translation. This file is the retained 0.17.1 translation's; `check.sh` replaces it in
the check tree of each older version by the same file with `Zig.boolEncLoose`. A wrong choice
does not prove anything false: the walk of the translation then fails.
-/

namespace MapAdt

/-- The `bool` dictionary of the translation's loads and stores (Zig 0.17.1: `store i8`). -/
abbrev flagEnc : Zig.Enc Bool := inferInstance

end MapAdt
