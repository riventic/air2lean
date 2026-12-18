import ZigLean

/-! The model's values of `agg_bytes.zig` at Zig 0.15.2 where they differ between versions,
written for this version (not an instance: `BigEndian.AggBytes.V0_15_2.Proofs`, stated once for
every version, names them by its version). Up to Zig 0.16 a store leaves a `u1` tag's padding
bits unspecified (`Zig.intEncOf`), so the tag byte of `U` reads `.unspecified` in the model;
natively it reads the tag (an over-approximation: `docs/profiles.md`). -/

namespace BigEndian.AggBytes.V0_15_2.Expected

/-- The byte of `U`'s tag (whichever tag). -/
def tagByte (_ : BitVec 8) : Zig.Result (BitVec 8) := throw .unspecified

end BigEndian.AggBytes.V0_15_2.Expected
