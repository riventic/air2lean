import ZigLean

/-! The model's values of `agg_bytes.zig` at Zig 0.17.1 where they differ between versions,
written for this version (not an instance: `BigEndian.AggBytes.V0_17_1.Proofs`, stated once for
every version, names them by its version). Zig 0.17 stores a `u1` tag extended to its byte
(`Zig.intEncExt`), so the tag byte of `U` reads as the tag, as natively. -/

namespace BigEndian.AggBytes.V0_17_1.Expected

/-- The byte of `U`'s tag `t`. -/
def tagByte (t : BitVec 8) : Zig.Result (BitVec 8) := pure t

end BigEndian.AggBytes.V0_17_1.Expected
