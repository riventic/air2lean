const std = @import("std");
const wrappers = @import("wrappers.zig");

/// `client/peak` for each cap and each value.
pub fn main() void {
    std.debug.print("caps", .{});
    for ([_]usize{ 0, 3, 4, 7, 8, 12, 32, std.math.maxInt(usize) }) |cap| show(wrappers.wrappers_client(5, cap));
    std.debug.print("\nvalues", .{});
    for ([_]u8{ 0, 1, 127, 254, 255 }) |v| show(wrappers.wrappers_client(v, 8));
    std.debug.print("\n", .{});
}

fn show(r: u64) void {
    std.debug.print(" {d}/{d}", .{ @as(u32, @truncate(r)), r >> 32 });
}
