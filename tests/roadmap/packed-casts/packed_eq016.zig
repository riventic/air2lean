//! L08: `==` on packed unions and `switch` on packed structs (Zig 0.16.0 and 0.17.1; compile errors
//! before). The model compares bits (`Zig.Packed.eq?`), as in `packed_eq.zig`. A packed union's
//! bits are its backing integer's, not the padding bits of its bytes.
pub const U = packed union { i: u32, h: f32 };
/// A 12-bit union in two bytes: four padding bits.
pub const P = packed union { i: u12, j: i12 };
pub const F = packed struct(u40) { f: f32, a: u8 };

var word: u16 = 0;

/// A NaN and its negation: their bits differ in the sign.
pub fn eqUnionNegNan(x: f32) bool {
    const n = x / x;
    const a: U = .{ .h = n };
    const b: U = .{ .h = -n };
    return a == b;
}

/// Two views with the same bits. (Both runtime values: a packed-union constant operand is
/// rejected, README.md §Scope.)
pub fn eqUnionViews(x: u32, y: f32) bool {
    const a: U = .{ .i = x };
    const b: U = .{ .h = y };
    return a == b;
}

/// Memory whose padding bits are set, read as `P`, against a value with the same 12 bits.
pub fn eqPadding(x: u12) bool {
    word = 0xF123;
    const p: *const P = @ptrCast(&word);
    const a = p.*;
    const b: P = .{ .i = x };
    return a == b;
}

/// A `switch` on a packed struct with a NaN field: the case is the model's canonical NaN bits.
pub fn switchNan(x: f32) u8 {
    const r: F = .{ .f = x / x, .a = 1 };
    return switch (r) {
        .{ .f = @as(f32, @bitCast(@as(u32, 0x7fc00000))), .a = 1 } => 1,
        else => 0,
    };
}

/// A `switch` on a packed struct with determined bits.
pub fn switchFloat(x: f32) u8 {
    const r: F = .{ .f = x, .a = 1 };
    return switch (r) {
        .{ .f = 1.5, .a = 1 } => 1,
        .{ .f = 2.5, .a = 1 } => 2,
        else => 0,
    };
}

comptime {
    _ = &eqUnionNegNan;
    _ = &eqUnionViews;
    _ = &eqPadding;
    _ = &switchNan;
    _ = &switchFloat;
}
