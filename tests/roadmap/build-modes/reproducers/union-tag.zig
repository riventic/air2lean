//! A union whose tag has padding bits (`u2`), read from bytes that no store of the union wrote.
//! What the tag load makes of the padding depends on the backend, as for any integer with padding bits
//! (docs/architecture-audit/enc-exactness.md §Union tags). `stage2_rules.py` checks which functions the translator rejects
//! where no rule states it (`Check.checkPaddedStorage`); `main` prints what the compiled program
//! computes; the audit records it.
const std = @import("std");

const U = union(enum) { a: u8, b: u8, c: u8, d: u8 };
const Full = union(enum(u8)) { a: u8, b: u8, c: u8, d: u8 };
const S = struct { u: U, x: u32 };

/// The field that the tag names, by the integer of the tag.
pub noinline fn direct(p: *const U) u32 {
    return @intFromEnum(p.*);
}

/// The same by a `switch`: a tag of 2 bits has these four values only.
pub noinline fn switched(p: *const U) u32 {
    return switch (p.*) {
        .a => 10,
        .b => 11,
        .c => 12,
        .d => 13,
    };
}

pub noinline fn inStruct(p: *const S) u32 {
    return @intFromEnum(p.u);
}

pub noinline fn inArray(p: *const [2]U) u32 {
    return @intFromEnum(p[1]);
}

pub noinline fn inOptional(p: *const ?U) u32 {
    return if (p.*) |u| @intFromEnum(u) else 9;
}

pub noinline fn inErrorUnion(p: *const (error{Bad}!U)) u32 {
    return if (p.*) |u| @intFromEnum(u) else |_| 9;
}

/// A local union is in memory too.
pub noinline fn inLocal(x: u8) u32 {
    const u: U = if (x < 5) .{ .a = x } else .{ .c = x };
    return switch (u) {
        .a, .b => |v| v,
        .c, .d => 7,
    };
}

/// A tag that fills its byte has no padding.
pub noinline fn okFull(p: *const Full) u32 {
    return @intFromEnum(p.*);
}

/// A union outside memory has no padding.
pub noinline fn okValue(u: U) u32 {
    return @intFromEnum(u);
}

/// A union whose bytes, its tag's too, are all `byte`.
fn ofByte(bytes: *align(4) [2]u8, byte: u8) *const U {
    const v: *volatile [2]u8 = bytes;
    v.* = .{ byte, byte };
    return @ptrCast(bytes);
}

pub fn main() void {
    var bytes: [2]u8 align(4) = undefined;
    var s: S = .{ .u = .{ .b = 1 }, .x = 2 };
    var a: [2]U = .{ .{ .a = 1 }, .{ .d = 2 } };
    var o: ?U = .{ .c = 3 };
    var e: error{Bad}!U = .{ .b = 3 };
    var f: Full = .{ .d = 1 };
    std.debug.print("stored: {d} {d} {d} {d} {d} {d} {d}\n", .{ inStruct(&s), inArray(&a), inOptional(&o), inErrorUnion(&e), inLocal(9), okFull(&f), okValue(a[1]) });
    for ([_]u8{ 0x00, 0x02, 0xfc, 0x06, 0xff }) |byte|
        std.debug.print("tag byte 0x{x:0>2}: direct 0x{x}\n", .{ byte, direct(ofByte(&bytes, byte)) });
    // Last: a safe build may stop at a tag that no field has.
    for ([_]u8{ 0x02, 0x06, 0xfc }) |byte|
        std.debug.print("tag byte 0x{x:0>2}: switched {d}\n", .{ byte, switched(ofByte(&bytes, byte)) });
}
