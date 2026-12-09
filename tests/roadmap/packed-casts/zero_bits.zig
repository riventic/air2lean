//! L08: zero-bit fields of aggregate constants (Zig 0.15.2, 0.16.0, 0.17.1). A `u0`, `void`,
//! `enum(u0)` or `[n]u0` field has one value and no bits. The export writes such a field of a
//! constant as `undef` (a packed struct's on 0.15.2, an ordinary struct's on every version from
//! 0.15.2); it is the field's one value, not an undefined part (`Json.lean`'s `zeroBitVal?`).
//! (0.14.1 writes these fields as `0`, but its AIR for such a literal keeps a dead field pointer
//! into a non-pointer value or a reference to an instruction it dropped: the translator rejects
//! it, and `scripts/validate-air.py` rejects the export, so 0.14.1 is not exported: README.md
//! §Scope.)
pub const Z = packed struct { a: u4, z: u0, b: u4 };
pub const ZD = packed struct { a: u4, z: u0 = 0, b: u4 };
pub const ZV = packed struct { z: u0, a: u8 };
pub const ZN = packed struct { a: u4, inner: packed struct { z: u0, c: u4 } };
pub const ZE = enum(u0) { only };
pub const SE = packed struct { a: u4, e: ZE, b: u4 };
pub const S = struct { a: u8, z: u0, b: u16 };
pub const E = extern struct { a: u8, z: void, b: u16 };
pub const ZA = struct { a: u8, zs: [3]u0 };

pub fn zeroField() u8 {
    const z: Z = .{ .a = 3, .z = 0, .b = 9 };
    var q = z;
    _ = &q;
    return @bitCast(q);
}

pub fn zeroDefault() u8 {
    const z: ZD = .{ .a = 5, .b = 6 };
    var q = z;
    _ = &q;
    return @bitCast(q);
}

pub fn zeroFirst() u8 {
    const z: ZV = .{ .z = 0, .a = 0xa7 };
    var q = z;
    _ = &q;
    return @bitCast(q);
}

pub fn zeroNested() u8 {
    const z: ZN = .{ .a = 0xc, .inner = .{ .z = 0, .c = 0x3 } };
    var q = z;
    _ = &q;
    return @bitCast(q);
}

pub fn zeroEnum() u8 {
    const z: SE = .{ .a = 1, .e = .only, .b = 0xf };
    var q = z;
    _ = &q;
    return @bitCast(q);
}

pub fn zeroStruct() u16 {
    const s: S = .{ .a = 7, .z = 0, .b = 0x1234 };
    var q = s;
    _ = &q;
    return q.b +% q.a;
}

pub fn zeroExtern() u16 {
    const s: E = .{ .a = 7, .z = {}, .b = 0x1234 };
    var q = s;
    _ = &q;
    return q.b +% q.a;
}

pub fn zeroArray() u8 {
    const s: ZA = .{ .a = 9, .zs = .{ 0, 0, 0 } };
    var q = s;
    _ = &q;
    return q.a +% q.zs[1];
}

comptime {
    _ = &zeroField;
    _ = &zeroDefault;
    _ = &zeroFirst;
    _ = &zeroNested;
    _ = &zeroEnum;
    _ = &zeroStruct;
    _ = &zeroExtern;
    _ = &zeroArray;
}
