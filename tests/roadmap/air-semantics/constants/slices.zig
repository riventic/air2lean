//! Slice constants as operands, alone and in an error union, an optional or a struct, and arrays of pointers and of
//! slices (`Air2Lean/CertConst.lean`), at 64-bit pointers: a slice and an item of an array in memory have no rule at a
//! 32-bit target. `test_lean.py`'s `check_constants` elaborates the certificates.

const E = error{ Bad, Other };
const Name = struct { text: []const u8, id: u32 };

const no_bytes: [*]u8 = @ptrFromInt(16);

pub fn text() []const u8 {
    return "slice";
}
/// No item, at a comptime address.
pub fn noItems(n: u32) E![]u8 {
    if (n == 0) return no_bytes[0..0];
    return error.Bad;
}
pub fn name(n: u32) anyerror![]const u8 {
    if (n == 0) return "zero";
    if (n == 1) return "one";
    return error.Other;
}
pub fn maybe(n: u32) ?[]const u8 {
    return if (n == 0) "zero" else null;
}
pub fn named(n: u32) E!Name {
    if (n == 0) return .{ .text = "zero", .id = 0 };
    return error.Bad;
}
fn size(r: anyerror![]const u8) usize {
    const s = r catch return 0;
    return s.len;
}
pub fn pass() usize {
    return size("four");
}
pub fn store(p: *[]const u8) void {
    p.* = "stored";
}
pub fn storeUnion(p: *anyerror![]const u8) void {
    p.* = "stored";
}
/// The items of an array.
pub fn both() [2][]const u8 {
    return .{ "one", "three" };
}
const numbers = [_]u32{ 7, 8 };
pub fn pointers() [2]*const u32 {
    return .{ &numbers[1], &numbers[0] };
}

/// Not certified: the payload is partly `undefined`, which is no value.
pub fn partly(p: *anyerror!Name) void {
    p.* = Name{ .text = "x", .id = undefined };
}

comptime {
    _ = &text;
    _ = &noItems;
    _ = &name;
    _ = &maybe;
    _ = &named;
    _ = &pass;
    _ = &store;
    _ = &storeUnion;
    _ = &both;
    _ = &pointers;
    _ = &partly;
}
