const std = @import("std");
const slots = @import("slots.zig");

pub fn main() void {
    std.debug.print("slots", .{});
    for ([_]usize{ 0, 1, 2, 4, 5, std.math.maxInt(usize) }) |n|
        std.debug.print(" {d}", .{slots.slots_client(5, n)});
    std.debug.print("\nvalues", .{});
    for ([_]u8{ 0, 1, 127, 254, 255 }) |v|
        std.debug.print(" {d}", .{slots.slots_client(v, 1)});
    // Which slot each request gets: the one that came back last, else the first one that was never used.
    var memory: [4]slots.Slot = undefined;
    var pool = slots.Pool.init(&memory);
    const a = pool.allocator();
    const p = a.alloc(u8, 4) catch unreachable;
    const q = a.alloc(u8, 16) catch unreachable;
    a.free(p);
    const r = a.alloc(u8, 9) catch unreachable;
    const s = a.alloc(u8, 1) catch unreachable;
    std.debug.print("\noffsets", .{});
    for ([_][*]u8{ p.ptr, q.ptr, r.ptr, s.ptr }) |g|
        std.debug.print(" {d}", .{@intFromPtr(g) - @intFromPtr(&memory)});
    // No slot fits these: the pool stays as it was.
    const big = if (a.alloc(u8, 17)) |_| false else |_| true;
    const wide = a.rawAlloc(1, .@"16", @returnAddress()) == null;
    std.debug.print("\nrefused {} {} {d}\n", .{ big, wide, pool.cut });
}
