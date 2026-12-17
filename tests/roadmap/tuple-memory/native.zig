//! Prints each case of `tuple_memory.zig` as one line `name: value` on stderr (hex);
//! `Model.lean` prints the model's lines for the same cases. Run by `check.sh --native`.
const std = @import("std");
const tm = @import("tuple_memory.zig");

fn hex(name: []const u8, v: anytype) void {
    std.debug.print("{s}: 0x{x}\n", .{ name, v });
}

fn byteLine(comptime i: usize) void {
    hex(std.fmt.comptimePrint("byteAt{d}", .{i}), tm.byteAt(0x11, 0x22334455, 0x66, i));
}

pub fn main() void {
    hex("storeLoad", tm.storeLoad(0x11, 0x22334455, 0x66));
    byteLine(0);
    byteLine(4);
    byteLine(5);
    byteLine(6);
    byteLine(7);
    byteLine(8);
    hex("fieldPtr", tm.fieldPtr(0x100));
    hex("byPointer", tm.byPointer(0x1234, 0x10000));
    hex("nested", tm.nested(1, 2, 3));
    hex("zeroBit", tm.zeroBit(5, 0x300));
    hex("inStruct", tm.inStruct(3, 100));
    hex("inArray", tm.inArray(10, 1000));
    hex("optional", tm.optional(4, 50));
    hex("unionPayload", tm.unionPayload(6, 70));
    hex("errPairFail", tm.errPair(true, 9));
    hex("errPairOk", tm.errPair(false, 9));
    hex("sliceField", tm.sliceField(2));
}
