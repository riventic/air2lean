const std = @import("std");
const pools = @import("pools.zig");

/// The client's results over each number of slots and over the pools without a state.
pub fn main() void {
    std.debug.print("slots", .{});
    for ([_]usize{ 0, 1, 2, 3 }) |n| {
        const r = pools.pools_client(5, n);
        std.debug.print(" {d}/{d}", .{ @as(u32, @truncate(r)), r >> 32 });
    }
    std.debug.print("\nrefused {d}\n", .{pools.pools_refused(5)});
}
