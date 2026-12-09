//! Prints each case of `cptrs.zig` as `name: value` (decimal) on stderr, in the order of
//! `PointerWidth/CPtrs/*/*/Lines.lean`. Run natively (x86_64-linux) and under Node's WASI
//! (wasm32-wasi).
const std = @import("std");
const c = @import("cptrs.zig");

pub fn main() void {
    const p = std.debug.print;
    const max = std.math.maxInt(usize);
    p("cIsNullZero: {d}\n", .{@intFromBool(c.cIsNull(0))});
    p("cIsNullTop: {d}\n", .{@intFromBool(c.cIsNull(max))});
    p("cWordIsNullZero: {d}\n", .{@intFromBool(c.cWordIsNull(0))});
    p("cWordIsNullTop: {d}\n", .{@intFromBool(c.cWordIsNull(max - 3))});
    p("cAddDiff: {d}\n", .{c.cAddDiff(3)});
    p("cAddDiffEnd: {d}\n", .{c.cAddDiff(4)});
    p("cSubDiff: {d}\n", .{c.cSubDiff(3)});
    p("cSubDiffZero: {d}\n", .{c.cSubDiff(0)});
    p("cCompareEq: {d}\n", .{c.cCompare(0x20, 0x20)});
    p("cCompareLt: {d}\n", .{c.cCompare(0x10, max)});
    p("cCompareNull: {d}\n", .{c.cCompare(0x10, 0)});
    p("azAddrZero: {d}\n", .{c.azAddr(0)});
    p("azAddrTop: {d}\n", .{c.azAddr(max - 3)});
    p("azManyItem: {d}\n", .{c.azManyItem(2)});
    p("cToOptionalNull: {d}\n", .{c.cToOptional(0)});
    p("cToOptional: {d}\n", .{c.cToOptional(max - 1)});
    p("cFromOptionalNull: {d}\n", .{c.cFromOptional(false, 0x40)});
    p("cFromOptional: {d}\n", .{c.cFromOptional(true, max)});
    p("optAddrNull: {d}\n", .{c.optAddr(false, 0x40)});
    p("optAddr: {d}\n", .{c.optAddr(true, max - 1)});
    p("cDeref: {d}\n", .{c.cDeref(0xffff_fffe)});
    p("cUnwrap: {d}\n", .{c.cUnwrap(0xffff)});
}
