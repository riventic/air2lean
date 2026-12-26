//! C08 native check: the `Io.Threaded` of stock Zig 0.16.0 and 0.17.1 gives the outcomes that the model and
//! the proofs allow, with assigned tasks and with every task run eagerly in the caller.
const std = @import("std");
const source = @import("futures_source");

fn check(io: std.Io) !void {
    for ([_]u32{ 0, 1, 7, 65536, 0xffffffff }) |x| {
        try std.testing.expectEqual(x *% x, source.awaitValue(io, x));
        try std.testing.expectEqual(x *% x +% x *% x, source.awaitTwice(io, x));
        try std.testing.expectEqual(x *% x -% 9, source.awaitPair(io, x, 3));
        try std.testing.expectEqual(x, source.awaitOwned(io, x));
        if (source.cancelValue(io, x)) |v| {
            try std.testing.expectEqual(x +% 1, v);
        } else |err| {
            try std.testing.expectEqual(error.Canceled, err);
        }
    }
    try std.testing.expectError(error.Zero, source.awaitError(io, 0));
    try std.testing.expectEqual(@as(u32, 4), try source.awaitError(io, 5));
}

// Long enough that the consumer below usually waits for it.
fn slowSquare(x: u32) u32 {
    for (0..20_000) |_| std.atomic.spinLoopHint();
    return x *% x;
}

fn awaitInto(io: std.Io, f: *std.Io.Future(u32), out: *u32) void {
    out.* = f.await(io);
}

fn cancelInto(io: std.Io, f: *std.Io.Future(u32), out: *u32) void {
    out.* = f.cancel(io);
}

// A thread that did not start the task consumes its future (`foreignAwait_ok`, THR-11). The starting
// thread then reads the stored result.
fn checkForeign(io: std.Io) !void {
    inline for (.{ awaitInto, cancelInto }) |consume| {
        for (0..200) |i| {
            const x: u32 = @intCast(i);
            var out: u32 = undefined;
            var f = io.async(slowSquare, .{x});
            const t = try std.Thread.spawn(.{}, consume, .{ io, &f, &out });
            t.join();
            try std.testing.expectEqual(x *% x, out);
            try std.testing.expectEqual(null, f.any_future);
            try std.testing.expectEqual(x *% x, f.await(io));
        }
    }
}

test "assigned futures" {
    var threaded: std.Io.Threaded = .init(std.heap.page_allocator, .{});
    defer threaded.deinit();
    try check(threaded.io());
    try checkForeign(threaded.io());
}

test "eager futures (async limit zero)" {
    var eager: std.Io.Threaded = .init(std.heap.page_allocator, .{ .async_limit = .nothing });
    defer eager.deinit();
    try check(eager.io());
    try checkForeign(eager.io());
}
