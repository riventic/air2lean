//! Native reference for ExternAbi/OrderEval.lean: the defined cases of `order.c`'s entry points
//! (`order.zig`), compiled by stock Zig 0.17.1 with `-lc -target x86_64-linux-musl` (Zig's libc)
//! and run on x86_64-linux. The null comparator is not run.
const std = @import("std");
const p = @import("order.zig");

pub fn main() void {
    for (0..2) |k| {
        std.debug.print("sort_case {d}:", .{k});
        for (0..7) |n| std.debug.print(" {d}", .{p.sort_case(@intCast(k), @intCast(n))});
        std.debug.print("\n", .{});
    }
    std.debug.print("count_case:", .{});
    for (0..5) |n| std.debug.print(" {d}", .{p.count_case(@intCast(n))});
    std.debug.print("\nfind_case, 5 items:", .{});
    for (0..11) |key| std.debug.print(" {d}", .{p.find_case(@intCast(key), 5)});
    std.debug.print("\nfind_case, key 1:", .{});
    for (0..6) |n| std.debug.print(" {d}", .{p.find_case(1, @intCast(n))});
    std.debug.print("\n", .{});
}
