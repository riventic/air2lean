//! L07: Zig 0.14.1 and 0.15.2 check only the outer types of a `@bitCast`, so an array of tuples
//! (and of optionals of tuples) is a memory reinterpretation with the compiler's tuple layout:
//! each field at its offset, padding undefined. Zig 0.16.0 and 0.17.1 reject these casts
//! (`compile-errors/array_of_tuples.zig`).
pub const Pair = struct { u8, u16 };
/// Padding between and after the fields: 12 bytes.
pub const Wide = struct { u8, u32, u8 };
/// A tuple field in a tuple: the inner one is one component.
pub const Nested = struct { struct { u8, u8 }, u16 };
pub const Mode = enum(u8) { off, low, high };
pub const Ext = extern struct { a: u8, b: u8 };
pub const Bits = packed struct(u8) { lo: u4, hi: u4 };
/// Arrays, `bool`, an enum, a float, `extern` and packed structs as fields.
pub const Mixed = struct { [2]u8, bool, Mode, f32, Ext, Bits };
pub const One = struct { u32 };
/// A tuple as a field of an `auto` struct item.
pub const Holder = struct { t: Pair, c: u8 };
/// Integer fields with padding bits: a `u24` in its 4-byte slot (one padding byte) and an `i12`
/// in its 2-byte slot (four bits above it). How a load reads them is the backend's
/// (`Dialect.intPadding`): LLVM ignores them, the self-hosted x86_64 backend reads them as part
/// of the value (`air/<version>/tuple_items_x64`, `ModelTupleX64.lean`).
pub const Tri = struct { u24, u8 };
pub const Odd = struct { i12, u8 };

pub fn pairsToInt(a: [2]Pair) u64 {
    return @bitCast(a);
}

/// Field 1 of item 1 of the pairs made from `x`.
pub fn intToPair11(x: u64) u16 {
    const a: [2]Pair = @bitCast(x);
    return a[1][1];
}

/// Field 0 of item 0: its padding byte (offset 1) is not read.
pub fn intToPair00(x: u64) u8 {
    const a: [2]Pair = @bitCast(x);
    return a[0][0];
}

/// The padding bytes of `Wide` are undefined: the integer is `.unspecified` in the model.
pub fn widesToInt(a: [2]Wide) u192 {
    return @bitCast(a);
}

pub fn intToWide1(x: u192) u32 {
    const a: [2]Wide = @bitCast(x);
    return a[1][1];
}

pub fn intToWide2(x: u192) u8 {
    const a: [2]Wide = @bitCast(x);
    return a[0][2];
}

pub fn nestedToInt(a: [2]Nested) u64 {
    return @bitCast(a);
}

pub fn intToNested(x: u64) u8 {
    const a: [2]Nested = @bitCast(x);
    return a[1][0][1];
}

pub fn mixedToInt(a: [1]Mixed) u96 {
    return @bitCast(a);
}

pub fn intToMixedF(x: u96) f32 {
    const a: [1]Mixed = @bitCast(x);
    return a[0][3];
}

pub fn intToMixedHi(x: u96) u4 {
    const a: [1]Mixed = @bitCast(x);
    return a[0][5].hi;
}

pub fn intToMixedMode(x: u96) Mode {
    const a: [1]Mixed = @bitCast(x);
    return a[0][2];
}

pub fn onesToInt(a: [2]One) u64 {
    return @bitCast(a);
}

pub fn intToOne1(x: u64) u32 {
    const a: [2]One = @bitCast(x);
    return a[1][0];
}

pub fn optPairsToInt(a: [2]?Pair) u96 {
    return @bitCast(a);
}

/// Field 1 of item 1, or 0xFFFF for null.
pub fn intToOptPair(x: u96) u16 {
    const a: [2]?Pair = @bitCast(x);
    return if (a[1]) |p| p[1] else 0xFFFF;
}

pub fn holdersToInt(a: [2]Holder) u96 {
    return @bitCast(a);
}

pub fn intToHolder(x: u96) u16 {
    const a: [2]Holder = @bitCast(x);
    return a[1].t[1];
}

/// The `u24` fields' padding bytes are undefined: the integer is `.unspecified` in the model.
pub fn trisToInt(a: [2]Tri) u128 {
    return @bitCast(a);
}

/// Field 0 of item 1 (bytes 8-10); byte 11 is its padding.
pub fn intToTri10(x: u128) u24 {
    const a: [2]Tri = @bitCast(x);
    return a[1][0];
}

pub fn intToTri11(x: u128) u8 {
    const a: [2]Tri = @bitCast(x);
    return a[1][1];
}

/// Field 0 of item 1 (bytes 4-5, the low 12 bits).
pub fn intToOdd10(x: u64) i12 {
    const a: [2]Odd = @bitCast(x);
    return a[1][0];
}

comptime {
    _ = &trisToInt;
    _ = &intToTri10;
    _ = &intToTri11;
    _ = &intToOdd10;
    _ = &pairsToInt;
    _ = &intToPair11;
    _ = &intToPair00;
    _ = &widesToInt;
    _ = &intToWide1;
    _ = &intToWide2;
    _ = &nestedToInt;
    _ = &intToNested;
    _ = &mixedToInt;
    _ = &intToMixedF;
    _ = &intToMixedHi;
    _ = &intToMixedMode;
    _ = &onesToInt;
    _ = &intToOne1;
    _ = &optPairsToInt;
    _ = &intToOptPair;
    _ = &holdersToInt;
    _ = &intToHolder;
}
