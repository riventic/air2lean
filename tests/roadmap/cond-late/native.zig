//! C14: `late` run natively over std's `Io.Threaded` (check.sh --native), alone and with other copies of
//! it at the same time, so that the threads meet in different orders. native.txt is the output.

const std = @import("std");
const cond_late = @import("cond_late.zig");

fn runs(io: std.Io, n: usize, bad: *std.atomic.Value(u32)) void {
    for (0..n) |_| {
        const v = cond_late.late(io) catch 0;
        if (v != 7) _ = bad.fetchAdd(1, .monotonic);
    }
}

fn check(name: []const u8, bad: u32) void {
    std.debug.print("{s}: {s}\n", .{ name, if (bad == 0) "yes" else "NO" });
}

pub fn main() !void {
    var threaded: std.Io.Threaded = .init(std.heap.page_allocator, .{});
    defer threaded.deinit();
    const io = threaded.io();
    var bad: std.atomic.Value(u32) = .init(0);
    runs(io, 2000, &bad);
    check("the result is 7, 2000 runs one after the other", bad.load(.monotonic));

    bad.store(0, .monotonic);
    var threads: [32]std.Thread = undefined;
    for (&threads) |*t| t.* = try std.Thread.spawn(.{}, runs, .{ io, 100, &bad });
    for (threads) |t| t.join();
    check("the result is 7, 100 runs in each of 32 threads at once", bad.load(.monotonic));
}
