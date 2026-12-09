//! L08: packed-union constants as operands (Zig 0.16.0 and 0.17.1). Zig 0.16 keeps a packed
//! union value as its backing integer and the export prints it as `@bitCast(@as(T, k))`, or on
//! 0.17 with an explicit backing integer as `@fromBackingInt(k)` (`Json.lean`'s
//! `parsePackedUnionLit`). The model's constant is `Zig.Packed.ofBits` of those bits.
pub const U = packed union { i: u16, j: i16 };
/// An explicit unsigned backing integer: `@fromBackingInt` on 0.17.
pub const UE = packed union(u16) { i: u16, j: i16 };
/// An explicit signed backing integer of 12 bits: `@as(i12, k)` on 0.16, a negative
/// `@fromBackingInt(k)` on 0.17; two bytes with four padding bits.
pub const US = packed union(i12) { i: u12, j: i12 };
/// 128 bits.
pub const UW = packed union { x: u128, y: i128 };
/// A float field: the constant's bits are the float's.
pub const UF = packed union { i: u32, f: f32 };
/// Three bits in one byte.
pub const U3 = packed union { a: u3, b: i3 };

pub fn eqConst(a: U) bool {
    return a == U{ .i = 0x123 };
}

pub fn neConstNeg(a: U) bool {
    return a != U{ .j = -2 };
}

pub fn eqExplicit(a: UE) bool {
    return a == UE{ .j = -2 };
}

pub fn eqSigned(a: US) bool {
    return a == US{ .j = -5 };
}

pub fn eqSignedPos(a: US) bool {
    return a == US{ .i = 0x7ff };
}

pub fn eqWide(a: UW) bool {
    return a == UW{ .y = -1 };
}

pub fn eqFloatConst(a: UF) bool {
    return a == UF{ .f = 1.5 };
}

pub fn eqNarrow(a: U3) bool {
    return a == U3{ .b = -1 };
}

/// `switch` items that are packed-union constants.
pub fn switchUnion(a: U) u8 {
    return switch (a) {
        U{ .i = 1 } => 1,
        U{ .j = -1 } => 2,
        else => 0,
    };
}

noinline fn takeU(u: U) u16 {
    return u.i;
}

/// A call argument.
pub fn passConst() u16 {
    return takeU(.{ .j = -0x1234 });
}

comptime {
    _ = &eqConst;
    _ = &neConstNeg;
    _ = &eqExplicit;
    _ = &eqSigned;
    _ = &eqSignedPos;
    _ = &eqWide;
    _ = &eqFloatConst;
    _ = &eqNarrow;
    _ = &switchUnion;
    _ = &passConst;
}
