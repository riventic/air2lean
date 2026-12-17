//! L07: Zig 0.14.1 and 0.15.2 check only the outer types of a `@bitCast`. An `auto` struct below
//! an array item is decoded by the cast's own encodings field by field (`Zig.Enc.record` over the
//! compiler's field offsets, which reorder the fields), as a tuple is (`tuple_fields.zig`), so a
//! struct field may be whatever an item may be: error storage (the error integer holding its code
//! in the compilation's numbering, `error_items.zig`), a non-pointer optional (its flag byte after
//! the payload, `opt_items.zig`), a tuple, an `auto` struct or a tagged union. Covered: an error
//! set, `anyerror`, `?E`, `E!u8` and `?(E!u8)` as struct fields, `?u8`, a tuple holding an error
//! or an optional, a nested struct holding an error, a tagged union beside an error; a struct
//! holding an error as a tuple field, an optional payload and an error union payload; a tagged
//! union whose payload is an `auto` struct. A tagged union's payload is decoded by the union's own
//! encoding: error storage or an optional there stays outside (`reject_items.zig`). The codes
//! differ between compilations: `native.zig` builds its inputs from its own codes and maps
//! results back (`ix`, `ixs`), as `ModelStructFields.lean` does with the exported numbering. Zig
//! 0.16.0 and 0.17.1 reject these casts (`compile-errors/`).
pub const E = error{ A, B };
pub const F = error{ C, D };
/// The compiler orders the fields by alignment: `e` at 0, `a` at 2, `b` at 3.
pub const SE = struct { a: u8, e: E, b: u8 };
pub const SAny = struct { x: u16, e: anyerror };
pub const SOptE = struct { o: ?E, x: u16 };
pub const SUnion = struct { a: u8, u: E!u8 };
pub const SOptUnion = struct { o: ?(E!u8), x: u16 };
pub const SOpt = struct { o: ?u8, b: u8 };
pub const STuple = struct { t: struct { E, u8, u8 } };
pub const STupleOpt = struct { t: struct { ?u8, u8 } };
pub const Inner = struct { e: F, y: u16 };
pub const SNested = struct { x: u16, s: Inner };
pub const InnerPair = struct { Inner, u16 };
pub const U = union(enum) { a: u8, b: u16 };
pub const SWithUnion = struct { u: U, e: E };
pub const UStruct = union(enum) { s: struct { a: u16, b: u8 }, x: u8 };

/// 1 to 4 for `A` to `D`, 0 for anything else (a corrupt value too: no `switch`, which panics on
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

/// An error set field.
pub fn errStructsToInt(a: [2]SE) u64 {
    return @bitCast(a);
}
/// `ix` of item 0's error, item 1's in the next nibble, item 1's `b` above.
pub fn intToErrStructs(x: u64) u16 {
    const a: [2]SE = @bitCast(x);
    return ix(a[0].e) | @as(u16, ix(a[1].e)) << 4 | @as(u16, a[1].b) << 8;
}
/// An `anyerror` field: every error of the numbering.
pub fn intToAnyStructs(x: u64) u32 {
    const a: [2]SAny = @bitCast(x);
    return ix(a[0].e) | @as(u32, ix(a[1].e)) << 4 | @as(u32, a[1].x) << 16;
}
/// A `?E` field: no flag, null is code 0. Item 1's error as `ix`, 0xf for null.
pub fn intToOptErrStructs(x: u64) u8 {
    const a: [2]SOptE = @bitCast(x);
    return if (a[1].o) |e| ix(e) else 0xf;
}
/// An `E!u8` field. Item 1's payload, or 0x100 + `ix` of its error; its `a` above.
pub fn intToUnionStructs(x: u96) u32 {
    const a: [2]SUnion = @bitCast(x);
    const v: u32 = if (a[1].u) |v| v else |e| 0x100 + @as(u32, ix(e));
    return v | @as(u32, a[1].a) << 16;
}
/// A `?(E!u8)` field. Item 1: 0x300 null, 0x100 + `ix` an error, else the payload.
pub fn intToOptUnionStructs(x: u128) u16 {
    const a: [2]SOptUnion = @bitCast(x);
    const r = a[1].o orelse return 0x300;
    return if (r) |v| v else |e| 0x100 + @as(u16, ix(e));
}
/// A `?u8` field: the payload, the flag, then `b`.
pub fn optStructsToInt(a: [2]SOpt) u48 {
    return @bitCast(a);
}
/// Item 1's optional, 0xff for null, and its `b` above.
pub fn intToOptStructs(x: u48) u16 {
    const a: [2]SOpt = @bitCast(x);
    return (a[1].o orelse 0xff) | @as(u16, a[1].b) << 8;
}
/// A tuple field holding an error.
pub fn intToTupleStructs(x: u64) u16 {
    const a: [2]STuple = @bitCast(x);
    return ix(a[0].t[0]) | @as(u16, ix(a[1].t[0])) << 4 | @as(u16, a[1].t[2]) << 8;
}
/// A tuple field holding an optional.
pub fn intToTupleOptStructs(x: u48) u16 {
    const a: [2]STupleOpt = @bitCast(x);
    return (a[1].t[0] orelse 0xff) | @as(u16, a[1].t[1]) << 8;
}
/// A nested `auto` struct holding an error of `F`.
pub fn nestedStructsToInt(a: [2]SNested) u96 {
    return @bitCast(a);
}
pub fn intToNestedStructs(x: u96) u32 {
    const a: [2]SNested = @bitCast(x);
    return ix(a[0].s.e) | @as(u32, ix(a[1].s.e)) << 4 | @as(u32, a[1].s.y) << 8 | @as(u32, a[1].x & 0xff) << 24;
}
/// A tagged union field (its own encoding) beside an error. Item 1's payload, `ix` of its error at bit 16.
pub fn intToWithUnionStructs(x: u96) u32 {
    const a: [2]SWithUnion = @bitCast(x);
    const v: u32 = switch (a[1].u) {
        .a => |b| b,
        .b => |h| h,
    };
    return v | @as(u32, ix(a[1].e)) << 16;
}
/// A tagged union item whose payload is an `auto` struct (the union's own encoding).
pub fn intToStructUnions(x: u96) u16 {
    const a: [2]UStruct = @bitCast(x);
    return switch (a[1]) {
        .s => |s| s.a +% s.b,
        .x => |b| b,
    };
}
/// A struct holding an error as a tuple field.
pub fn intToStructTuples(x: u96) u32 {
    const a: [2]InnerPair = @bitCast(x);
    return ix(a[1][0].e) | @as(u32, a[1][0].y) << 8 | @as(u32, a[1][1] & 0xff) << 24;
}
/// A struct holding an error as an optional payload. Item 1: 0x300 null.
pub fn intToOptStructItems(x: u96) u32 {
    const a: [2]?Inner = @bitCast(x);
    const t = a[1] orelse return 0x300;
    return ix(t.e) | @as(u32, t.y) << 8;
}
/// A struct holding an error of `F` as an error union's payload. Item 1: 0x10000 + `ix` of its
/// error, else `ix` of the payload's error and its `y` above.
pub fn intToUnionStructItems(x: u96) u32 {
    const a: [2]E!Inner = @bitCast(x);
    const t = a[1] catch |e| return 0x10000 + @as(u32, ix(e));
    return ix(t.e) | @as(u32, t.y) << 8;
}
comptime {
    _ = &other;
    _ = &errStructsToInt;
    _ = &intToErrStructs;
    _ = &intToAnyStructs;
    _ = &intToOptErrStructs;
    _ = &intToUnionStructs;
    _ = &intToOptUnionStructs;
    _ = &optStructsToInt;
    _ = &intToOptStructs;
    _ = &intToTupleStructs;
    _ = &intToTupleOptStructs;
    _ = &nestedStructsToInt;
    _ = &intToNestedStructs;
    _ = &intToWithUnionStructs;
    _ = &intToStructUnions;
    _ = &intToStructTuples;
    _ = &intToOptStructItems;
    _ = &intToUnionStructItems;
}
