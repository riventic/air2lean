//! Prints each case of `tuple_memory.zig` and `tuple_fields.zig` as one line `name: value` on stderr (hex);
//! `Model.lean` prints the model's lines for the same cases. The operands are volatile loads, so
//! the compiler cannot fold the stores and loads away. Run by `check.sh --native`.
const std = @import("std");
const tm = @import("tuple_memory.zig");
const tf = @import("tuple_fields.zig");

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
    inline for (.{ 0, 4, 5, 6, 7, 8 }) |i| byteLine(i);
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
    hex("comptimeTuple", tf.comptimeTuple(ld(u8, 0x11), ld(u16, 0x2233)));
    hex("comptimeByteAt0", tf.comptimeByteAt(ld(u8, 0x11), ld(u16, 0x2233), ld(usize, 0)));
    hex("comptimeByteAt2", tf.comptimeByteAt(ld(u8, 0x11), ld(u16, 0x2233), ld(usize, 2)));
    hex("comptimeByteAt3", tf.comptimeByteAt(ld(u8, 0x11), ld(u16, 0x2233), ld(usize, 3)));
    hex("comptimeFieldPtr", tf.comptimeFieldPtr(ld(u16, 0x100)));
    hex("comptimeStruct", tf.comptimeStruct(ld(u8, 0x11), ld(u16, 0x2233)));
    hex("comptimeParent", tf.comptimeParent(ld(u8, 0x11), ld(u16, 0x2233)));
    hex("comptimeMixed", tf.comptimeMixed(ld(u16, 4)));
    hex("comptimeArray0", tf.comptimeArray(ld(usize, 0), ld(u16, 9)));
    hex("comptimeArray1", tf.comptimeArray(ld(usize, 1), ld(u16, 9)));
    hex("comptimeOptional", tf.comptimeOptional(ld(u8, 0x11), ld(u16, 0x2233)));
    hex("literal", tf.literal(ld(u32, 0x20)));
    hex("coerceUnionOk", tf.coerceUnion(ld(u32, 4)));
    hex("coerceUnionOdd", tf.coerceUnion(ld(u32, 3)));
    hex("coerceUnionBig", tf.coerceUnion(ld(u32, 102)));
    hex("coerceOptionalNull", tf.coerceOptional(ld(u32, 4)));
    hex("coerceOptionalOdd", tf.coerceOptional(ld(u32, 3)));
    hex("coercePayloadOk", tf.coercePayload(ld(usize, 3)));
    hex("coercePayloadErr", tf.coercePayload(ld(usize, 5)));
    hex("coerceTupleOk", tf.coerceTuple(ld(u32, 4)));
    hex("coerceTupleErr", tf.coerceTuple(ld(u32, 3)));
}
