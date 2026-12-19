//! L07: Zig 0.14.1 and 0.15.2 check only the outer types of a `@bitCast`. A tagged union below an
//! array item is decoded by the cast's own encodings (`Zig.Enc.tagged`: its tag, then the active
//! field's payload, both at the compiler's offsets), as a tuple and an `auto` struct are
//! (`tuple_fields.zig`, `struct_fields.zig`), so a payload may be whatever an item may be: error
//! storage (the error integer holding its code in the compilation's numbering, `error_items.zig`)
//! or a non-pointer optional (its flag byte after the payload, `opt_items.zig`). Covered: an error
//! set, `anyerror`, `?E`, `E!u8`, `?(E!u8)` and `?u8` as payloads (beside a `void` field), an
//! `auto` struct holding an error as a payload, and a union holding an error as an `auto` struct's
//! and a tuple's field. Unions with a `u16` tag (`TE`, `TO`, `TS`) have the tag at 0 and no
//! padding, so their memory images are defined; the others have the payload first. This file's
//! only casts holding error storage are those below a union's payload: the exporter writes the
//! error table for them (`holdsErrors` in `zig-patch/air-json/json.zig`). The codes differ between
//! compilations: `native.zig` builds its inputs from its own codes and maps results back (`ix`,
//! `ixs`), as `ModelUnionPayloads.lean` does with the exported numbering. Zig 0.16.0 and 0.17.1
//! reject these casts (`compile-errors/`).
pub const E = error{ A, B };
pub const F = error{ C, D };
pub const TE = enum(u16) { e, x };
/// The tag at 0, the code (`e`) or the integer (`x`) at 2.
pub const UE = union(TE) { e: E, x: u16 };
pub const TO = enum(u16) { o, x, n };
/// The tag at 0, the payload at 2 (`?u8`: the byte, then the flag), none for `n`.
pub const UO = union(TO) { o: ?u8, x: u16, n: void };
pub const Inner = struct { e: F, y: u16 };
pub const TS = enum(u16) { s, z };
/// The tag at 0, the struct (or `z`) at 2.
pub const US = union(TS) { s: Inner, z: u16 };
pub const SU = struct { v: UE, x: u16 };
pub const TU = struct { UE, u16 };
/// The payload at 0, the tag at 2.
pub const UAny = union(enum) { e: anyerror, x: u16 };
pub const UOptE = union(enum) { o: ?E, x: u16 };
/// The payload (the code at 0, the byte at 2) at 0, the tag at 4.
pub const UErr = union(enum) { u: E!u8, x: u8 };
/// The payload (`E!u8`, then the flag at 4) at 0, the tag at 6.
pub const UOptErr = union(enum) { o: ?(E!u8), x: u8 };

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

/// An error set payload.
pub fn unionErrToInt(a: [2]UE) u64 {
    return @bitCast(a);
}
/// Each item: 0x100 + `ix` of its error, or its integer; item 1's above.
pub fn intToErrUnions(x: u64) u32 {
    const a: [2]UE = @bitCast(x);
    const r0: u32 = switch (a[0]) {
        .e => |e| 0x100 | @as(u32, ix(e)),
        .x => |v| v,
    };
    const r1: u32 = switch (a[1]) {
        .e => |e| 0x100 | @as(u32, ix(e)),
        .x => |v| v,
    };
    return r0 | r1 << 16;
}
/// An `anyerror` payload: every error of the numbering. Item 0's integer, item 1's `ix` above.
pub fn intToAnyUnions(x: u64) u32 {
    const a: [2]UAny = @bitCast(x);
    const r0: u32 = switch (a[0]) {
        .e => |e| ix(e),
        .x => |v| v,
    };
    const r1: u32 = switch (a[1]) {
        .e => |e| ix(e),
        .x => |v| v,
    };
    return r0 | r1 << 16;
}
/// A `?E` payload: no flag, null is code 0. Item 1: `ix`, 0xf for null, 0xee for `x`.
pub fn intToOptErrUnions(x: u64) u8 {
    const a: [2]UOptE = @bitCast(x);
    return switch (a[1]) {
        .o => |o| if (o) |e| ix(e) else 0xf,
        .x => 0xee,
    };
}
/// An `E!u8` payload. Item 1: the byte, 0x100 + `ix` of the error, 0x200 + `x`.
pub fn intToErrPayloadUnions(x: u96) u32 {
    const a: [2]UErr = @bitCast(x);
    return switch (a[1]) {
        .u => |r| if (r) |v| v else |e| 0x100 + @as(u32, ix(e)),
        .x => |v| 0x200 + @as(u32, v),
    };
}
/// A `?(E!u8)` payload. Item 1: 0x300 null, 0x100 + `ix` an error, the byte, 0x400 + `x`.
pub fn intToOptErrPayloadUnions(x: u128) u16 {
    const a: [2]UOptErr = @bitCast(x);
    return switch (a[1]) {
        .o => |o| if (o) |r| (if (r) |v| v else |e| 0x100 + @as(u16, ix(e))) else 0x300,
        .x => |v| 0x400 + @as(u16, v),
    };
}
/// A `?u8` payload beside a `void` field.
pub fn unionOptToInt(a: [2]UO) u64 {
    return @bitCast(a);
}
/// Item 1: the byte, 0xff for null; 0x10000 + `x`; 0x20000 for `n`.
pub fn intToOptUnions(x: u64) u32 {
    const a: [2]UO = @bitCast(x);
    return switch (a[1]) {
        .o => |o| o orelse 0xff,
        .x => |v| 0x10000 + @as(u32, v),
        .n => 0x20000,
    };
}
/// An `auto` struct holding an error of `F` as a payload.
pub fn unionStructErrToInt(a: [2]US) u96 {
    return @bitCast(a);
}
/// Item 1: `ix` of the struct's error, its `y` above; 0x1000000 + `z`.
pub fn intToStructErrUnions(x: u96) u32 {
    const a: [2]US = @bitCast(x);
    return switch (a[1]) {
        .s => |s| ix(s.e) | @as(u32, s.y) << 8,
        .z => |v| 0x1000000 + @as(u32, v),
    };
}
/// A union holding an error as an `auto` struct item's field.
pub fn structUnionErrToInt(a: [2]SU) u96 {
    return @bitCast(a);
}
/// Item 1: 0x100 + `ix` of its union's error, or the union's integer; its `x` above.
pub fn intToStructUnionFields(x: u96) u32 {
    const a: [2]SU = @bitCast(x);
    const r: u32 = switch (a[1].v) {
        .e => |e| 0x100 | @as(u32, ix(e)),
        .x => |v| v,
    };
    return r | @as(u32, a[1].x) << 16;
}
/// A union holding an error as a tuple item's field.
pub fn tupleUnionErrToInt(a: [2]TU) u96 {
    return @bitCast(a);
}
/// Item 1: 0x100 + `ix` of its union's error, or the union's integer; its second field above.
pub fn intToTupleUnionFields(x: u96) u32 {
    const a: [2]TU = @bitCast(x);
    const r: u32 = switch (a[1][0]) {
        .e => |e| 0x100 | @as(u32, ix(e)),
        .x => |v| v,
    };
    return r | @as(u32, a[1][1]) << 16;
}
comptime {
    _ = &other;
    _ = &unionErrToInt;
    _ = &intToErrUnions;
    _ = &intToAnyUnions;
    _ = &intToOptErrUnions;
    _ = &intToErrPayloadUnions;
    _ = &intToOptErrPayloadUnions;
    _ = &unionOptToInt;
    _ = &intToOptUnions;
    _ = &unionStructErrToInt;
    _ = &intToStructErrUnions;
    _ = &structUnionErrToInt;
    _ = &intToStructUnionFields;
    _ = &tupleUnionErrToInt;
    _ = &intToTupleUnionFields;
}
