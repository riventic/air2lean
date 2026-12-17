//! L07, rejected: array items that Zig 0.14.1 and 0.15.2 accept in a `@bitCast` because Sema
//! checks only the outer types there (Zig 0.16.0 and 0.17.1: compile errors, `compile-errors/`),
//! and that the model does not reinterpret:
//!   * an optional pointer (pointer bytes carry provenance). Other optionals are memory
//!     reinterpretations (`opt_items.zig`), and so is error storage (`error_items.zig`);
//!   * an optional or error storage in a field of a struct or union, also below a tuple: the
//!     container's own encoding decodes it (errors symbolically, an optional's flag by the core
//!     rule), not the cast's. A tuple's own fields are the cast's (`tuple_fields.zig`);
//!   * a tuple with a comptime field (no runtime storage, rejected where the AIR file is read).
//! Each function is translated alone and must be rejected with its diagnostic (`check.sh`,
//! `reject/expected.txt`).
pub const E = error{ A, B };
pub const V = union(enum) { e: E, x: u8 };

pub fn optPtrsToInt(a: [2]?*u8) u128 {
    return @bitCast(a);
}

pub fn intToOptPtrs(x: u128) bool {
    const a: [2]?*u8 = @bitCast(x);
    return a[1] == null;
}

/// A tuple holding an error in an `auto` struct item's field.
pub fn autoTupleErrToInt(a: [2]struct { t: struct { E, u8, u8 } }) u64 {
    return @bitCast(a);
}

/// A tuple holding an optional in an `auto` struct item's field.
pub fn autoTupleOptToInt(a: [2]struct { t: struct { ?u8, u8 } }) u48 {
    return @bitCast(a);
}

/// A tagged union field of a tuple item holding an error.
pub fn tupleUnionErrToInt(a: [2]struct { V, u16 }) u96 {
    return @bitCast(a);
}

/// A tuple item with a comptime field, which has no runtime storage.
pub fn comptimeFieldToInt(a: [2]struct { comptime u8 = 5, u16 }) u32 {
    return @bitCast(a);
}

comptime {
    _ = &comptimeFieldToInt;
    _ = &optPtrsToInt;
    _ = &intToOptPtrs;
    _ = &autoTupleErrToInt;
    _ = &autoTupleOptToInt;
    _ = &tupleUnionErrToInt;
}
