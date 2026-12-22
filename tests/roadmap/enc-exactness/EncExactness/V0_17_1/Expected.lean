import ZigLean

/-! The model's values of `enc_exactness.zig` at Zig 0.17.1 where they differ between versions,
written for this version (not an instance: `EncExactness.V0_17_1.Model`, stated once for every
version, names them by its version). Zig 0.17 stores a `bool` as its zero extension to a byte
(`store i8`), so the byte read as a `u8` is the `bool`'s value. -/

namespace EncExactness.V0_17_1.Expected

/-- The `u8` read of the byte that a store of the `bool` `true` leaves. -/
def boolByte : Option (Except Zig.Error (BitVec 8)) := some (.ok 1)

/-- The `u24` read of a packed union whose `i24` field was initialized to `-1`
has no value from 0.17: the field's padding is its own sign extension, and the `u24` load is
poison. -/
def initThenUnsigned24 : Option (Except Zig.Error (BitVec 32)) := some (.error .unspecified)

end EncExactness.V0_17_1.Expected
