//! Prints each case of `atomics.zig` as `name: value` (decimal) on stderr, in the order of
//! `PointerWidth/Atomics/*/*/Diff.lean`. Run natively (x86_64-linux) and under Node's WASI
//! (wasm32-wasi).
const std = @import("std");
const a = @import("atomics.zig");

pub fn main() void {
    const p = std.debug.print;
    const max = std.math.maxInt(usize);
    p("usizeAdd: {d}\n", .{a.usizeAdd(0xFFFF_FFFF, 2)});
    p("usizeAddTop: {d}\n", .{a.usizeAdd(max, 3)});
    p("usizeSub: {d}\n", .{a.usizeSub(1, 2)});
    p("isizeMaxMin: {d}\n", .{a.isizeMaxMin(-1, 0x7FFF_FFFF, -0x8000_0000)});
    p("usizeCas: {d}\n", .{a.usizeCas(5, max)});
    p("usizeCasWeak: {d}\n", .{a.usizeCasWeak(max, 0)});
    p("usizeBytes: {d}\n", .{a.usizeBytes(0x1234_5678)});
    p("valueFetch: {d}\n", .{a.valueFetch(max, 2)});
    p("u8Nand: {d}\n", .{a.u8Nand(0xF0, 0x3C)});
    p("u16Bits: {d}\n", .{a.u16Bits(0x1234, 0xFF00)});
    p("u32MaxXchg: {d}\n", .{a.u32MaxXchg(0x8000_0001, 0x7FFF_FFFF)});
    p("i32Min: {d}\n", .{a.i32Min(5, -7)});
    p("enumOps: {d}\n", .{a.enumOps()});
    p("boolOps: {d}\n", .{a.boolOps(true)});
    p("packedOps: {d}\n", .{a.packedOps(0xA, 0x5C3)});
}
