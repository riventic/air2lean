//! L07, rejected: array items that Zig 0.14.1 and 0.15.2 accept in a `@bitCast` because Sema
//! checks only the outer types there (Zig 0.16.0 and 0.17.1: compile errors, `compile-errors/`),
//! and that the model does not reinterpret:
//!   * an optional pointer (pointer bytes carry provenance). Other optionals are memory
//!     reinterpretations (`opt_items.zig`), and so is error storage (`error_items.zig`);
//!   * a tuple field that an `auto` struct item's field could not be either: an optional, an
//!     `auto` struct, error storage (the container's encoding stores errors symbolically). Other
//!     tuples are memory reinterpretations (`tuple_items.zig`).
//! Each function is translated alone and must be rejected with its diagnostic (`check.sh`,
//! `reject/expected.txt`).
pub const E = error{ A, B };
pub const S = struct { a: u16 };

pub fn optPtrsToInt(a: [2]?*u8) u128 {
    return @bitCast(a);
}

pub fn intToOptPtrs(x: u128) bool {
    const a: [2]?*u8 = @bitCast(x);
    return a[1] == null;
}

pub fn tupleOptFieldToInt(a: [2]struct { ?u8, u8 }) u48 {
    return @bitCast(a);
}

pub fn tupleAutoFieldToInt(a: [2]struct { S, u8 }) u64 {
    return @bitCast(a);
}

pub fn tupleErrFieldToInt(a: [2]struct { E, u8 }) u64 {
    return @bitCast(a);
}

comptime {
    _ = &optPtrsToInt;
    _ = &intToOptPtrs;
    _ = &tupleOptFieldToInt;
    _ = &tupleAutoFieldToInt;
    _ = &tupleErrFieldToInt;
}
