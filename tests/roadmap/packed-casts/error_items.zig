//! L07: Zig 0.14.1 and 0.15.2 check only the outer types of a `@bitCast`, so an array of error
//! storage is a memory reinterpretation: each error is the error integer (`u16`) holding its code
//! in the compilation's numbering, 0 for no error (`ZigLean/Mem/ErrRepr.lean`). Covered: error
//! sets (`anyerror` too), `?E` (no flag: null is code 0), `E!T` (the code and the payload at the
//! compiler's offsets; `E!void` is its code alone) with an integer or an `auto` struct payload,
//! `?(E!T)` (a flag after the error union), nested arrays. Natively the cast checks no code: code
//! 0 in an error set, a code without an error and the code of an error outside the item's set
//! go on as a corrupt value (`==` is false); the model says `.unspecified` there. A function
//! returns no code: the codes differ between compilations (`native.zig` builds its inputs from
//! its own codes, the model from the exported numbering). Zig 0.16.0 and 0.17.1 reject these
//! casts (`compile-errors/`).
pub const E = error{ A, B };
pub const F = error{ C, D };
pub const S = struct { a: u16, b: u8 };

/// 1 for `A`, 2 for `B`, 0 for anything else (a corrupt value too: no `switch`, which panics on
/// one).
fn ix(e: anyerror) u8 {
    return if (e == error.A) 1 else if (e == error.B) 2 else if (e == error.C) 3 else if (e == error.D) 4 else 0;
}

/// Puts `C` and `D` into the numbering (an error outside `E`).
pub fn other(x: u8) F!u8 {
    if (x == 0) return error.C;
    if (x == 1) return error.D;
    return x;
}

pub fn errorsToInt(a: [2]E) u32 {
    return @bitCast(a);
}
/// `ix` of item 0, then of item 1 in the high nibble.
pub fn intToErrors(x: u32) u8 {
    const a: [2]E = @bitCast(x);
    return ix(a[0]) | ix(a[1]) << 4;
}
pub fn anyErrorsToInt(a: [2]anyerror) u32 {
    return @bitCast(a);
}
pub fn intToAnyErrors(x: u32) u8 {
    const a: [2]anyerror = @bitCast(x);
    return ix(a[0]) | ix(a[1]) << 4;
}
/// `?E`: null is code 0.
pub fn optErrorsToInt(a: [2]?E) u32 {
    return @bitCast(a);
}
/// As `intToErrors`, 0xf for null.
pub fn intToOptErrors(x: u32) u8 {
    const a: [2]?E = @bitCast(x);
    var n: u8 = 0;
    for (a, 0..) |o, i| n |= (if (o) |e| ix(e) else 0xf) << @intCast(4 * i);
    return n;
}
/// `E!void`: the code alone.
pub fn voidUnionsToInt(a: [2]E!void) u32 {
    return @bitCast(a);
}
/// As `intToErrors`, 0xf for a success.
pub fn intToVoidUnions(x: u32) u8 {
    const a: [2]E!void = @bitCast(x);
    var n: u8 = 0;
    for (a, 0..) |r, i| n |= (if (r) 0xf else |e| ix(e)) << @intCast(4 * i);
    return n;
}
/// `E!u16`: the payload at 0, the code at 2; an error's payload bytes are undefined.
pub fn errorUnionsToInt(a: [2]E!u16) u64 {
    return @bitCast(a);
}
/// Item 1's payload, or 0x10000 + `ix` of its error.
pub fn intToErrorUnions(x: u64) u32 {
    const a: [2]E!u16 = @bitCast(x);
    return if (a[1]) |v| v else |e| 0x10000 + @as(u32, ix(e));
}
/// `E!S` (an `auto` struct payload): the payload at 0, the code at 4, six bytes.
pub fn intToStructUnions(x: u96) u32 {
    const a: [2]E!S = @bitCast(x);
    return if (a[1]) |v| v.a +% @as(u16, v.b) else |e| 0x10000 + @as(u32, ix(e));
}
/// `?(E!u8)`: the error union's four bytes, the flag at 4, a padding byte. Item 1: 0x300 null,
/// 0x100 + `ix` an error, else the payload.
pub fn intToOptErrorUnions(x: u96) u16 {
    const a: [2]?(E!u8) = @bitCast(x);
    const r = a[1] orelse return 0x300;
    return if (r) |v| v else |e| 0x100 + @as(u16, ix(e));
}
/// Errors as items of a nested array.
pub fn gridToInt(a: [2][2]E) u64 {
    return @bitCast(a);
}
/// `ix` of `a[1][0]`.
pub fn intToGrid(x: u64) u8 {
    const a: [2][2]E = @bitCast(x);
    return ix(a[1][0]);
}
comptime {
    _ = &other;
    _ = &errorsToInt;
    _ = &intToErrors;
    _ = &anyErrorsToInt;
    _ = &intToAnyErrors;
    _ = &optErrorsToInt;
    _ = &intToOptErrors;
    _ = &voidUnionsToInt;
    _ = &intToVoidUnions;
    _ = &errorUnionsToInt;
    _ = &intToErrorUnions;
    _ = &intToStructUnions;
    _ = &intToOptErrorUnions;
    _ = &gridToInt;
    _ = &intToGrid;
}
