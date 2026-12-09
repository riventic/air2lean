const std = @import("std");

/// M04, `check.sh --native VERSION`: the stored bytes of the sentinel buffers of integers with
/// padding bits that `kinds.zig` keeps (`Buf`: `make`, `append`, `resize`), natively. Each line is
/// one item's bytes, each byte as its 8 bits (most significant first); the model's lines
/// (`Interfaces/KindsPadBytes.lean`) have `?` for a bit the model leaves undefined.
fn Buf(comptime T: type, comptime z: T) type {
    return struct {
        fn make(a: std.mem.Allocator, n: usize) ![:z]T {
            return a.allocSentinel(T, n, z);
        }
        fn append(a: std.mem.Allocator, s: [:z]T, c: T) ![:z]T {
            const g = try a.realloc(s.ptr[0 .. s.len + 1], s.len + 2);
            g[s.len] = c;
            g[s.len + 1] = z;
            return g[0 .. s.len + 1 :z];
        }
        fn resize(a: std.mem.Allocator, s: [:z]T, n: usize) ![:z]T {
            const g = try a.realloc(s.ptr[0 .. s.len + 1], n + 1);
            g[n] = z;
            return g[0..n :z];
        }
    };
}

fn item(name: []const u8, comptime T: type, p: [*]const T, i: usize) void {
    const bytes: [*]const u8 = @ptrCast(p);
    std.debug.print("{s}:", .{name});
    for (bytes[i * @sizeOf(T) .. (i + 1) * @sizeOf(T)]) |b| std.debug.print(" {b:0>8}", .{b});
    std.debug.print("\n", .{});
}

fn run(a: std.mem.Allocator, comptime T: type, comptime label: []const u8, comptime z: T, c: T) !void {
    const B = Buf(T, z);
    const s = try B.make(a, 1);
    item(label ++ " make sentinel", T, s.ptr, 1);
    const t = try B.append(a, s, c);
    item(label ++ " append item", T, t.ptr, 1);
    item(label ++ " append sentinel", T, t.ptr, 2);
    const r = try B.resize(a, t, 3);
    item(label ++ " resize sentinel", T, r.ptr, 3);
}

pub fn main() !void {
    var buf: [1024]u8 align(16) = undefined;
    var fba = std.heap.FixedBufferAllocator.init(&buf);
    const a = fba.allocator();
    // The sentinels have the top value bit set, the appended items have it clear: zero and sign
    // extension differ from each other, and from a padding left alone.
    try run(a, u7, "u7", std.math.maxInt(u7), 0x15);
    try run(a, u24, "u24", std.math.maxInt(u24), 0x123456);
    try run(a, i48, "i48", -1, 0x123456789a);
}
