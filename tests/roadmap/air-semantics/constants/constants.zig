//! Constants with pointers and slices in them as operands (`Air2Lean/CertConst.lean`): an error union's or an
//! optional's payload, at every position of an operand. `test_lean.py`'s `check_constants` elaborates the certificates.

const E = error{ Bad, Other };
const Pair = struct { a: u32, b: u32 };
const Row = struct { name: *const u32, next: ?*const u32, result: anyerror!*const u32 };

const table = [_]u32{ 7, 8, 9 };
const other: u32 = 11;

/// A comptime address, as `std.mem.Allocator` gives for an allocation without bytes.
const no_bytes: [*]u8 = @ptrFromInt(16);

/// A returned payload: an address, a pointer into a global, and a value without pointers.
pub fn noBytes(n: u32) E![*]u8 {
    if (n == 0) return no_bytes;
    return error.Bad;
}
pub fn entry(n: u32) E!*const u32 {
    if (n > 1) return error.Other;
    return if (n == 0) &table[1] else &other;
}
pub fn pair(n: u32) E!Pair {
    if (n == 0) return .{ .a = 1, .b = 2 };
    return error.Bad;
}
/// The payload's own payload.
pub fn maybe(n: u32) E!?*const u32 {
    if (n == 0) return null;
    if (n == 1) return &table[2];
    return error.Bad;
}
/// An error set without names.
pub fn inferred(n: u32) anyerror!*const u32 {
    if (n == 0) return error.Bad;
    return &table[0];
}
pub fn optional(n: u32) ?*const u32 {
    return if (n == 0) &table[1] else null;
}

fn use(r: anyerror!*const u32) u32 {
    const p = r catch return 0;
    return p.*;
}
/// The argument of a call.
pub fn pass() u32 {
    return use(&table[1]);
}
/// The value of a block.
pub fn choose(n: u32) u32 {
    const r: anyerror!*const u32 = blk: {
        if (n == 0) break :blk &table[1];
        if (n == 1) break :blk error.Bad;
        break :blk &other;
    };
    const p = r catch return 1;
    return p.*;
}
/// Stored in memory.
pub fn store(p: *anyerror!*const u32) void {
    p.* = &table[2];
}
pub fn storeOptional(p: *?*const u32) void {
    p.* = &table[2];
}
/// A field, and the items of an array.
pub fn row(next: *const u32) Row {
    return .{ .name = next, .next = &table[1], .result = &other };
}
pub fn both() [2]*const u32 {
    return .{ &table[0], &other };
}

/// Not certified: a store of an error of a declared set.
pub fn storeDeclared(p: *E!*const u32) void {
    p.* = &table[2];
}

comptime {
    _ = &noBytes;
    _ = &entry;
    _ = &pair;
    _ = &maybe;
    _ = &inferred;
    _ = &optional;
    _ = &pass;
    _ = &choose;
    _ = &store;
    _ = &storeOptional;
    _ = &row;
    _ = &both;
    _ = &storeDeclared;
}
