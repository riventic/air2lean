import ZigLean

/-! The model's values of `enc_exactness.zig` at Zig V0_14_1 where they differ between versions,
written for this version (not an instance: `EncExactness.V0_14_1.Model`, stated once for every
version, names them by its version). Up to 0.16 Zig's LLVM backend stores a `bool` with
`store i1`, which leaves bits 1 to 7 unspecified (`Zig.boolEncLoose`,
`docs/architecture-audit/enc-exactness.md`, row `bool`): the byte read as a `u8` is no value. -/

namespace EncExactness.V0_14_1.Expected

/-- The `u8` read of the byte that a store of the `bool` `true` leaves. -/
def boolByte : Option (Except Zig.Error (BitVec 8)) := some (.error .unspecified)

/-- The `u24` read of a packed union whose `i24` field was initialized to `-1`
is the 24 value bits up to 0.16: a load ignores the padding. -/
def initThenUnsigned24 : Option (Except Zig.Error (BitVec 32)) := some (.ok 0xffffff)

end EncExactness.V0_14_1.Expected
