//! T02 rejections: the thread, futex and `Io` calls that the 32-bit pointer model does not have
//! (premise ORD-06 covers wasm32 only without threads). Exported for wasm32-wasi (exports.json):
//! `std.Thread` calls by Zig 0.15.2 and 0.14.1 with the CPU feature `atomics` and
//! `-fno-single-threaded` (the std of 0.17.1 and 0.16.0 does not compile in that configuration),
//! `std.Io` calls by 0.17.1 and 0.16.0 for the default CPU.
const std = @import("std");
const builtin = @import("builtin");

fn work(x: *u32) void {
    x.* = 1;
}

const thread_calls = struct {
    pub fn spawnOne(x: *u32) !std.Thread {
        return std.Thread.spawn(.{}, work, .{x});
    }
    pub fn joinOne(t: std.Thread) void {
        t.join();
    }
    pub fn wait(p: *const std.atomic.Value(u32)) void {
        std.Thread.Futex.wait(p, 0);
    }
    pub fn wake(p: *const std.atomic.Value(u32)) void {
        std.Thread.Futex.wake(p, 1);
    }
};

const io_calls = struct {
    pub fn wait(io: std.Io, p: *const u32) void {
        io.futexWaitUncancelable(u32, p, 0);
    }
    pub fn wake(io: std.Io, p: *const u32) void {
        io.futexWake(u32, p, 1);
    }
    pub fn group(io: std.Io, g: *std.Io.Group, x: *u32) void {
        // `async` and `await` are keywords in Zig 0.14.1.
        g.@"async"(io, work, .{x});
    }
    pub fn future(io: std.Io, x: *u32) void {
        var f = io.@"async"(work, .{x});
        f.@"await"(io);
    }
};

comptime {
    if (!builtin.single_threaded) {
        _ = &thread_calls.spawnOne;
        _ = &thread_calls.joinOne;
        _ = &thread_calls.wait;
        _ = &thread_calls.wake;
    } else {
        _ = &io_calls.wait;
        _ = &io_calls.wake;
        _ = &io_calls.group;
        _ = &io_calls.future;
    }
}
