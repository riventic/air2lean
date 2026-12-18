//! L07, rejected: array items that Zig 0.14.1 and 0.15.2 accept in a `@bitCast` because Sema
//! checks only the outer types there (Zig 0.16.0 and 0.17.1: compile errors, `compile-errors/`),
//! and that the model does not reinterpret:
//!   * an optional pointer (pointer bytes carry provenance), also in a struct field. Other
//!     optionals are memory reinterpretations (`opt_items.zig`), and so is error storage
//!     (`error_items.zig`);
//!   * an optional or error storage in a tagged union's payload, at any depth (also as a field
//!     of a struct or tuple item, or in a struct below the payload): the union's own encoding
//!     decodes it (errors symbolically, an optional's flag by the core rule), not the cast's. A
//!     tuple's and an `auto` struct's fields are the cast's (`tuple_fields.zig`,
//!     `struct_fields.zig`);
//!   * a tuple with a comptime field (no runtime storage, rejected where the AIR file is read).
//! Each function is translated alone and must be rejected with its diagnostic (`check.sh`,
//! `reject/expected.txt`).
pub const E = error{ A, B };
pub const V = union(enum) { e: E, x: u8 };
pub const W = union(enum) { o: ?u8, x: u8 };

pub fn optPtrsToInt(a: [2]?*u8) u128 {
    return @bitCast(a);
}

pub fn intToOptPtrs(x: u128) bool {
    const a: [2]?*u8 = @bitCast(x);
    return a[1] == null;
}

/// An optional pointer in an `auto` struct item's field.
pub fn structOptPtrToInt(a: [2]struct { p: ?*u8, x: u64 }) u256 {
    return @bitCast(a);
}

/// An error in a tagged union item's payload.
pub fn unionErrToInt(a: [2]V) u64 {
    return @bitCast(a);
}

/// An optional in a tagged union item's payload.
pub fn unionOptToInt(a: [2]W) u48 {
    return @bitCast(a);
}

/// A tagged union field of an `auto` struct item holding an error.
pub fn structUnionErrToInt(a: [2]struct { v: V, x: u16 }) u96 {
    return @bitCast(a);
}

/// An error in an `auto` struct below a tagged union item's payload.
pub fn unionStructErrToInt(a: [2]union(enum) { s: struct { e: E, y: u8 }, z: u8 }) u96 {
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
    _ = &structOptPtrToInt;
    _ = &unionErrToInt;
    _ = &unionOptToInt;
    _ = &structUnionErrToInt;
    _ = &unionStructErrToInt;
    _ = &tupleUnionErrToInt;
}
