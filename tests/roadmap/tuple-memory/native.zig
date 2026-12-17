//! Prints each case of `tuple_memory.zig` as one line `name: value` on stderr (hex);
//! `Model.lean` prints the model's lines for the same cases. The operands are volatile loads, so
//! the compiler cannot fold the stores and loads away. Run by `check.sh --native`.
const std = @import("std");
const tm = @import("tuple_memory.zig");

var v8a: u8 = 0x11;
var v8b: u8 = 0x66;
var v32: u32 = 0x22334455;

fn ld(comptime T: type, x: T) T {
    var cell: T = x;
    return @as(*volatile T, &cell).*;
}

fn hex(name: []const u8, v: anytype) void {
    std.debug.print("{s}: 0x{x}\n", .{ name, v });
}

fn byteLine(comptime i: usize) void {
    hex(std.fmt.comptimePrint("byteAt{d}", .{i}), tm.byteAt(ld(u8, v8a), ld(u32, v32), ld(u8, v8b), ld(usize, i)));
}

pub fn main() void {
    hex("storeLoad", tm.storeLoad(ld(u8, v8a), ld(u32, v32), ld(u8, v8b)));
    byteLine(0);
    byteLine(4);
    byteLine(5);
    byteLine(6);
    byteLine(7);
    byteLine(8);
    hex("fieldPtr", tm.fieldPtr(ld(u32, 0x100)));
    hex("byPointer", tm.byPointer(ld(u16, 0x1234), ld(u64, 0x10000)));
    hex("nested", tm.nested(ld(u8, 1), ld(u16, 2), ld(u64, 3)));
    hex("inStruct", tm.inStruct(ld(u16, 3), ld(u32, 100)));
    hex("inArray", tm.inArray(ld(u16, 10), ld(u64, 1000)));
    hex("optional", tm.optional(ld(u16, 4), ld(u64, 50)));
    hex("unionPayload", tm.unionPayload(ld(u16, 6), ld(u64, 70)));
    hex("errPairFail", tm.errPair(ld(bool, true), ld(usize, 9)));
    hex("errPairOk", tm.errPair(ld(bool, false), ld(usize, 9)));
    hex("sliceField", tm.sliceField(ld(usize, 2)));
}
