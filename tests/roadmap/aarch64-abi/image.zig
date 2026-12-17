//! T04: the whole memory image of the float types whose layout changed in Zig 0.17 on aarch64
//! (`f80`, `f128`, the `f80x2` vector), padding bytes included. `probe.zig` and L09's
//! `vector-layouts/probe.zig` print a padding byte as `--`, so they do not show where the bytes
//! of a value sit inside its ABI size (the second lane of `f80x2` at 0.17.1). Each value is
//! stored through a volatile pointer into storage filled with `a5` first, so a byte the store
//! does not write prints as `a5`. One `image <name> <size> <align> <bytes>` line each.
const std = @import("std");

fn show(comptime name: []const u8, comptime T: type, value: T) void {
    var storage: T = undefined;
    const bytes: *volatile [@sizeOf(T)]u8 = @ptrCast(&storage);
    for (bytes) |*b| b.* = 0xa5;
    const p: *volatile T = &storage;
    p.* = value;
    std.debug.print("image {s} {d} {d}", .{ name, @sizeOf(T), @alignOf(T) });
    for (bytes) |b| std.debug.print(" {x:0>2}", .{b});
    std.debug.print("\n", .{});
}

/// A lane store through `&v[lane]` into a vector already in memory.
fn showLane(comptime name: []const u8, comptime N: comptime_int, comptime T: type, lanes: [N]T,
    comptime lane: usize, new: T) void {
    const V = @Vector(N, T);
    var storage: V = undefined;
    const bytes: *volatile [@sizeOf(V)]u8 = @ptrCast(&storage);
    for (bytes) |*b| b.* = 0xa5;
    const p: *volatile V = &storage;
    p.* = lanes;
    const q = &storage[lane];
    q.* = new;
    std.debug.print("image {s}[{d}] {d} {d}", .{ name, lane, @sizeOf(V), @alignOf(V) });
    for (bytes) |b| std.debug.print(" {x:0>2}", .{b});
    std.debug.print("\n", .{});
}

pub fn main() void {
    const builtin = @import("builtin");
    std.debug.print("meta zig {s}\nmeta os {s}\nmeta cpu {s}\n", .{ builtin.zig_version_string,
        @tagName(builtin.os.tag), builtin.cpu.model.name });
    show("f80", f80, 1.0);
    show("f80neg", f80, -2.0);
    show("f128", f128, 1.0);
    show("c_longdouble", c_longdouble, 1.0);
    show("f80array2", [2]f80, .{ 1.0, -2.0 });
    show("f80x2", @Vector(2, f80), .{ 1.0, -2.0 });
    showLane("f80x2", 2, f80, .{ 1.0, -2.0 }, 1, 0.5);
    show("f128x2", @Vector(2, f128), .{ 1.0, -2.0 });
    // A struct whose `f80` field the 0.17 alignment moves (`extern` admits no `f80` at 0.17.1):
    // its size, alignment and the field's offset.
    const S = struct { a: u8, f: f80 };
    std.debug.print("struct u8,f80 {d} {d} {d}\n", .{ @sizeOf(S), @alignOf(S), @offsetOf(S, "f") });
}
