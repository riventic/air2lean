const std = @import("std");
const budget = @import("budget.zig");

pub fn main() void {
    std.debug.print("limits", .{});
    for ([_]usize{ 0, 3, 4, 7, 8, 9, 32, std.math.maxInt(usize) }) |limit|
        std.debug.print(" {d}", .{budget.budget_client(5, limit)});
    std.debug.print("\nvalues", .{});
    for ([_]u8{ 0, 1, 127, 254, 255 }) |v|
        std.debug.print(" {d}", .{budget.budget_client(v, 8)});
    // The child refuses 40 of its 32 bytes: the charge is taken off again.
    var bytes: [32]u8 = undefined;
    var fba = std.heap.FixedBufferAllocator.init(&bytes);
    var b = budget.Budget.init(fba.allocator(), 64);
    const refused = if (b.allocator().alloc(u8, 40)) |_| false else |_| true;
    std.debug.print("\nrefused {} {d}\n", .{ refused, b.used });
}
