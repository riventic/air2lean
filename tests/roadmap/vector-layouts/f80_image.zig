//! L09: the whole memory image of `@Vector(n, f80)` for n = 1..5 and of `[n]f80` beside it,
//! before and after a store through a lane pointer `&v[i]` (the first and the last lane). The
//! storage is filled with a5 first and the value is written through a volatile pointer, so a byte
//! the store does not write prints as a5 (the style of tests/roadmap/aarch64-abi/image.zig).
//! One line each: `image <name> <size> <align> <bytes>`. Lane `i` holds `(i + 1)` with the sign
//! `(-1)^i`; a lane store writes 0.5. The records are in `f80/<version>/<target>-<mode>.txt`.
const std = @import("std");
const builtin = @import("builtin");

fn print(comptime T: type, comptime name: []const u8, storage: *const T) void {
    const bytes: *const volatile [@sizeOf(T)]u8 = @ptrCast(storage);
    std.debug.print("image {s} {d} {d}", .{ name, @sizeOf(T), @alignOf(T) });
    for (bytes) |b| std.debug.print(" {x:0>2}", .{b});
    std.debug.print("\n", .{});
}

fn fill(comptime T: type, storage: *T) void {
    const bytes: *volatile [@sizeOf(T)]u8 = @ptrCast(storage);
    for (bytes) |*b| b.* = 0xa5;
}

fn show(comptime T: type, comptime name: []const u8, value: T) void {
    var storage: T = undefined;
    fill(T, &storage);
    const p: *volatile T = &storage;
    p.* = value;
    print(T, name, &storage);
}

/// The vector of `lanes`, then 0.5 stored through `&v[lane]`.
fn showLane(comptime n: comptime_int, lanes: [n]f80, comptime lane: usize) void {
    const V = @Vector(n, f80);
    var storage: V = undefined;
    fill(V, &storage);
    const p: *volatile V = &storage;
    p.* = lanes;
    const q = &storage[lane];
    q.* = 0.5;
    print(V, std.fmt.comptimePrint("f80x{d}[{d}]", .{ n, lane }), &storage);
}

fn lanesOf(comptime n: comptime_int) [n]f80 {
    var a: [n]f80 = undefined;
    for (&a, 0..) |*x, i| {
        const magnitude: f80 = @floatFromInt(i + 1);
        x.* = if (i % 2 == 0) magnitude else -magnitude;
    }
    return a;
}

pub fn main() void {
    std.debug.print("meta zig {s}\nmeta target {s}-{s}\nmeta mode {s}\n", .{ builtin.zig_version_string,
        @tagName(builtin.cpu.arch), @tagName(builtin.os.tag), @tagName(builtin.mode) });
    show(f80, "f80", 1.0);
    inline for (1..6) |n| {
        const lanes = lanesOf(n);
        show([n]f80, std.fmt.comptimePrint("f80array{d}", .{n}), lanes);
        show(@Vector(n, f80), std.fmt.comptimePrint("f80x{d}", .{n}), lanes);
        showLane(n, lanes, 0);
        if (n > 1) showLane(n, lanes, n - 1);
    }
}
