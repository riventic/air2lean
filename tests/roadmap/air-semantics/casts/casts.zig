//! `@bitCast` from and to packed structs (`Sem.packedBitCast`, `Air2Lean/CertPackedCast.lean`): one function per text
//! that the translator writes for the cast and kind of the other type. Exported at both byte orders and both
//! pointer widths (exports.json); `test_lean.py`'s `check_casts` elaborates the certificates. `casts017.zig` has the
//! casts of enums, which only Zig 0.17 allows.

const Kind = enum(u3) { low, mid, high };

const P = packed struct(u24) { flag: bool, kind: Kind, count: u9, rest: u11 };
const Q = packed struct(u24) { low: i12, high: u12 };
/// With bits that a NaN leaves undetermined.
const R = packed struct(u32) { ratio: f16, low: u4, high: u12 };
const B = packed struct(u1) { bit: u1 };
const Outer = packed struct(u32) { x: u8, in: P };
const Choice = packed struct(u24) { rest: u16, last: packed union { count: u8, delta: i8 } };

// To an integer: `Zig.Packed.toBits`, and `Zig.Packed.toBits?` with a float field.
pub fn toUnsigned(v: P) u24 {
    return @bitCast(v);
}
pub fn toSigned(v: Q) i24 {
    return @bitCast(v);
}
pub fn nestedToInt(v: Outer) u32 {
    return @bitCast(v);
}
pub fn ratioToInt(v: R) u32 {
    return @bitCast(v);
}

// From an integer: `Zig.Packed.ofBits?`; the bits of a tag without a name are illegal behaviour.
pub fn fromUnsigned(x: u24) Q {
    return @bitCast(x);
}
pub fn fromSigned(x: i24) Q {
    return @bitCast(x);
}
pub fn kindFromInt(x: u24) P {
    return @bitCast(x);
}
pub fn nestedFromInt(x: u32) Outer {
    return @bitCast(x);
}
pub fn ratioFromInt(x: u32) R {
    return @bitCast(x);
}

// Between a packed struct and another type with bits of its own: `Zig.Packed.bitCast`.
pub fn packedToPacked(v: P) Q {
    return @bitCast(v);
}
pub fn packedToKind(v: Q) P {
    return @bitCast(v);
}
pub fn ratioToFloat(v: R) f32 {
    return @bitCast(v);
}
/// A NaN has no determined bits.
pub fn floatToRatio(x: f32) R {
    return @bitCast(x);
}
pub fn toBool(v: B) bool {
    return @bitCast(v);
}
pub fn fromBool(v: bool) B {
    return @bitCast(v);
}

/// Through memory, and back.
pub fn bump(p: *P) void {
    const bits: u24 = @bitCast(p.*);
    p.* = @bitCast(bits +% 16);
}

/// Not certified: the bits of an array and of a packed union have no rule.
pub fn toBytes(v: R) [4]u8 {
    return @bitCast(v);
}
pub fn fromChoice(v: Choice) u24 {
    return @bitCast(v);
}

comptime {
    _ = &toUnsigned;
    _ = &toSigned;
    _ = &nestedToInt;
    _ = &ratioToInt;
    _ = &fromUnsigned;
    _ = &fromSigned;
    _ = &kindFromInt;
    _ = &nestedFromInt;
    _ = &ratioFromInt;
    _ = &packedToPacked;
    _ = &packedToKind;
    _ = &ratioToFloat;
    _ = &floatToRatio;
    _ = &toBool;
    _ = &fromBool;
    _ = &bump;
    _ = &toBytes;
    _ = &fromChoice;
}
