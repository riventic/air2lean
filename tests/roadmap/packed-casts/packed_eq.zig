//! L08: `==` and `!=` on packed structs (Zig 0.14.1, 0.15.2, 0.16.0, 0.17.1) compare their backing
//! integers. The model compares their bits (`Zig.Packed.eq?`): a field's undetermined bits (a
//! NaN's, an undefined bit of a packed union) make the comparison `.unspecified`, since native
//! code compares the NaN's actual bits, which Zig leaves open. `packed_eq016.zig` has the 0.16+
//! cases (a packed union compared, a `switch` on a packed struct).
/// A float field below an integer one.
pub const F = packed struct(u40) { f: f32, a: u8 };
pub const U = packed union { i: u32, h: f32 };
/// A packed-union field.
pub const W = packed struct(u40) { u: U, a: u8 };
/// No undetermined bits: an integer, an enum and a nested packed struct.
pub const Mode = enum(u2) { off, low, high };
pub const In = packed struct(u6) { b: u4, m: Mode };
pub const I = packed struct(u16) { a: u10, in: In };

/// Equal float fields.
pub fn eqFloat(x: f32) bool {
    const a: F = .{ .f = x, .a = 1 };
    const b: F = .{ .f = 1.5, .a = 1 };
    return a == b;
}

/// +0 and -0 are equal floats but differ in their bits.
pub fn eqZeros(x: f32) bool {
    const a: F = .{ .f = x, .a = 1 };
    const b: F = .{ .f = -x, .a = 1 };
    return a == b;
}

/// A NaN made by an operation, compared with the bits of the model's canonical NaN. x86_64 makes
/// `0xffc00000` in every build mode, so native code says `false`; the model has no bits for it.
pub fn eqNan(x: f32) bool {
    const a: F = .{ .f = x / x, .a = 1 };
    const b: F = .{ .f = @bitCast(@as(u32, 0x7fc00000)), .a = 1 };
    return a == b;
}

/// `!=` of the same values.
pub fn neNan(x: f32) bool {
    const a: F = .{ .f = x / x, .a = 1 };
    const b: F = .{ .f = @bitCast(@as(u32, 0x7fc00000)), .a = 1 };
    return a != b;
}

/// A NaN and its negation in a packed-union field: their bits differ in the sign.
pub fn eqUnionNegNan(x: f32) bool {
    const n = x / x;
    const a: W = .{ .u = .{ .h = n }, .a = 1 };
    const b: W = .{ .u = .{ .h = -n }, .a = 1 };
    return a == b;
}

/// A packed-union field with determined bits, written through two different fields.
pub fn eqUnionViews(x: u32) bool {
    const a: W = .{ .u = .{ .i = x }, .a = 1 };
    const b: W = .{ .u = .{ .h = 1.0 }, .a = 1 };
    return a == b;
}

/// No undetermined bits.
pub fn eqInt(a: I, b: I) bool {
    return a == b;
}

comptime {
    _ = &eqFloat;
    _ = &eqZeros;
    _ = &eqNan;
    _ = &neNan;
    _ = &eqUnionNegNan;
    _ = &eqUnionViews;
    _ = &eqInt;
}
