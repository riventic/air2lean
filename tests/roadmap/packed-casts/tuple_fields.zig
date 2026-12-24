//! L07: Zig 0.14.1 and 0.15.2 check only the outer types of a `@bitCast`. A tuple below an array
//! item is decoded by the cast's own encodings field by field (`tuple_items.zig`), so a tuple
//! field may be whatever an item may be: error storage (the error integer holding its code in the
//! compilation's numbering, `error_items.zig`), a non-pointer optional (its flag byte after the
//! payload, `opt_items.zig`), an `auto` struct or a tagged union (the compiler's layout,
//! `auto_items.zig`). Covered: an error set, `anyerror`, `?E`, `E!u8` and `?(E!u8)` as tuple
//! fields, `?u8`, an `auto` struct and a tagged union as tuple fields, a tuple field of a tuple,
//! an optional tuple and an error union of a tuple, each holding an error. A comptime field has no
//! storage: the item is its runtime fields. A struct or union field
//! below a tuple stays outside (`reject_items.zig`). The codes differ between compilations:
//! `native.zig` builds its inputs from its own codes and maps results back (`ix`, `ixs`), as
//! `ModelTupleFields.lean` does with the exported numbering. Zig 0.16.0 and 0.17.1 reject these
//! casts (`compile-errors/`).
pub const E = error{ A, B };
pub const F = error{ C, D };
pub const S = struct { a: u16 };
pub const U = union(enum) { a: u8, b: u16 };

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

/// `struct { E, u8, u8 }`: the code at 0, the bytes at 2 and 3 (no padding).
pub fn errFieldsToInt(a: [2]struct { E, u8, u8 }) u64 {
    return @bitCast(a);
}
/// `ix` of item 0's error, item 1's in the next nibble, item 1's last byte above.
pub fn intToErrFields(x: u64) u16 {
    const a: [2]struct { E, u8, u8 } = @bitCast(x);
    return ix(a[0][0]) | @as(u16, ix(a[1][0])) << 4 | @as(u16, a[1][2]) << 8;
}
/// `struct { u16, anyerror }`: every error of the numbering, the code at 2.
pub fn anyFieldsToInt(a: [2]struct { u16, anyerror }) u64 {
    return @bitCast(a);
}
pub fn intToAnyFields(x: u64) u32 {
    const a: [2]struct { u16, anyerror } = @bitCast(x);
    return ix(a[0][1]) | @as(u32, ix(a[1][1])) << 4 | @as(u32, a[1][0]) << 16;
}
/// `struct { ?E, u16 }`: no flag, null is code 0. Item 1's error as `ix`, 0xf for null.
pub fn intToOptErrFields(x: u64) u8 {
    const a: [2]struct { ?E, u16 } = @bitCast(x);
    return if (a[1][0]) |e| ix(e) else 0xf;
}
/// `struct { u8, E!u8 }`: the error union after a padding byte. Item 1's payload, or 0x100 +
/// `ix` of its error.
pub fn intToUnionFields(x: u96) u16 {
    const a: [2]struct { u8, E!u8 } = @bitCast(x);
    return if (a[1][1]) |v| v else |e| 0x100 + @as(u16, ix(e));
}
/// `struct { ?(E!u8), u16 }`: the error union, its flag, a padding byte. Item 1: 0x300 null,
/// 0x100 + `ix` an error, else the payload.
pub fn intToOptUnionFields(x: u128) u16 {
    const a: [2]struct { ?(E!u8), u16 } = @bitCast(x);
    const r = a[1][0] orelse return 0x300;
    return if (r) |v| v else |e| 0x100 + @as(u16, ix(e));
}
/// `struct { ?u8, u8 }`: the payload, the flag, then the second field (no padding).
pub fn optFieldsToInt(a: [2]struct { ?u8, u8 }) u48 {
    return @bitCast(a);
}
/// Item 1's optional, 0xff for null, and its second field above.
pub fn intToOptFields(x: u48) u16 {
    const a: [2]struct { ?u8, u8 } = @bitCast(x);
    return (a[1][0] orelse 0xff) | @as(u16, a[1][1]) << 8;
}
/// `struct { S, u8 }`: an `auto` struct field, then a byte and a padding byte.
pub fn intToAutoFields(x: u64) u16 {
    const a: [2]struct { S, u8 } = @bitCast(x);
    return a[1][0].a +% a[1][1];
}
/// `struct { U, u8 }`: a tagged union field (the payload, its tag), then a byte and a padding
/// byte. Item 1's payload, plus its byte.
pub fn intToTaggedFields(x: u96) u16 {
    const a: [2]struct { U, u8 } = @bitCast(x);
    const v: u16 = switch (a[1][0]) {
        .a => |b| b,
        .b => |h| h,
    };
    return v +% a[1][1];
}
/// `struct { struct { E, u16 } }`: a tuple field of a tuple holding an error.
pub fn nestedToInt(a: [2]struct { struct { E, u16 } }) u64 {
    return @bitCast(a);
}
pub fn intToNested(x: u64) u8 {
    const a: [2]struct { struct { E, u16 } } = @bitCast(x);
    return ix(a[0][0][0]) | ix(a[1][0][0]) << 4;
}
/// `?struct { E, u16 }`: the tuple, then the flag and a padding byte. Item 1: 0x300 null, else
/// `ix` of its error and its second field above.
pub fn intToOptTuples(x: u96) u32 {
    const a: [2]?struct { E, u16 } = @bitCast(x);
    const t = a[1] orelse return 0x300;
    return ix(t[0]) | @as(u32, t[1]) << 8;
}
/// `E!struct { F, u16 }`: an error union whose payload tuple holds an error of `F`. Item 1:
/// 0x10000 + `ix` of its error, else `ix` of the payload's error and its second field above.
pub fn intToUnionTuples(x: u96) u32 {
    const a: [2]E!struct { F, u16 } = @bitCast(x);
    const t = a[1] catch |e| return 0x10000 + @as(u32, ix(e));
    return ix(t[0]) | @as(u32, t[1]) << 8;
}
/// `struct { comptime u8 = 5, u16 }`: two bytes, the `u16`.
pub fn comptimeFieldToInt(a: [2]struct { comptime u8 = 5, u16 }) u32 {
    return @bitCast(a);
}
/// Item 1's runtime field and the comptime one.
pub fn intToComptimeField(x: u32) u32 {
    const a: [2]struct { comptime u8 = 5, u16 } = @bitCast(x);
    return a[1][1] | @as(u32, a[1][0]) << 16;
}
comptime {
    _ = &other;
    _ = &errFieldsToInt;
    _ = &intToErrFields;
    _ = &anyFieldsToInt;
    _ = &intToAnyFields;
    _ = &intToOptErrFields;
    _ = &intToUnionFields;
    _ = &intToOptUnionFields;
    _ = &optFieldsToInt;
    _ = &intToOptFields;
    _ = &intToAutoFields;
    _ = &intToTaggedFields;
    _ = &nestedToInt;
    _ = &intToNested;
    _ = &intToOptTuples;
    _ = &intToUnionTuples;
    _ = &comptimeFieldToInt;
    _ = &intToComptimeField;
}
