//! Native witnesses for `Schedules.lean`: each client runs a bounded number of times on
//! `std.Io.Threaded` and its set of results is counted. The model without the scheduling points
//! excluded 0 for `cancelResult`, 1 for `cancelOrder` and 7 for `awaitForwards`.
//!
//!     zig run -OReleaseSafe tests/roadmap/cancellation/native.zig
//!
//! A result that a run does not show is no refutation: the schedule is the operating system's.
const std = @import("std");
const Io = std.Io;

const runs = 100_000;

fn isCanceled(io: Io) bool {
    io.checkCancel() catch return true;
    return false;
}

/// Stores 7 only if its cancelation point returns `error.Canceled`.
fn canceledTo7(io: Io, r: *u32) void {
    if (isCanceled(io)) r.* = 7;
}

fn cancelResult(io: Io) !u32 {
    var r: u32 = 0;
    var g: Io.Group = .init;
    try g.concurrent(io, canceledTo7, .{ io, &r });
    g.cancel(io);
    return r;
}

const Flag = std.atomic.Value(u32);
/// Turns that a task waits for a flag before it gives up, so that every run ends.
const patience = 2_000;

fn seen(x: *Flag) bool {
    for (0..patience) |_| {
        if (x.load(.acquire) == 1) return true;
        std.atomic.spinLoopHint();
    }
    return false;
}

/// Sets `x` once its cancelation request is there.
fn raise(io: Io, x: *Flag) void {
    for (0..patience) |_| {
        if (isCanceled(io)) return x.store(1, .release);
        std.atomic.spinLoopHint();
    }
}

/// Stores 1 if it passes a cancelation point after another task of the group was canceled.
fn passAfter(io: Io, x: *Flag, r: *u32) void {
    if (seen(x) and !isCanceled(io)) r.* = 1;
}

/// Tasks between the two of `cancelOrder`: std's walk over its threads takes longer, no more.
const fillers = 12;

fn filler(io: Io) void {
    for (0..patience) |_| if (isCanceled(io)) return else std.atomic.spinLoopHint();
}

fn cancelOrder(io: Io) !u32 {
    var r: u32 = 0;
    var x: Flag = .init(0);
    var g: Io.Group = .init;
    try g.concurrent(io, raise, .{ io, &x });
    for (0..fillers) |_| try g.concurrent(io, filler, .{io});
    try g.concurrent(io, passAfter, .{ io, &x, &r });
    g.cancel(io);
    return r;
}

/// Stores 7 if a cancelation request reaches it within its patience.
fn pointsTo7(io: Io, r: *u32) void {
    for (0..patience) |_| {
        if (isCanceled(io)) {
            r.* = 7;
            return;
        }
        std.atomic.spinLoopHint();
    }
}

/// Sets `x`, then awaits its group.
fn awaiter(io: Io, x: *Flag, r: *u32) void {
    var g: Io.Group = .init;
    g.concurrent(io, pointsTo7, .{ io, r }) catch return;
    x.store(1, .release);
    g.await(io) catch {};
}

/// Cancels `awaiter` only after it has seen `x`.
fn awaitForwards(io: Io) !u32 {
    var r: u32 = 0;
    var x: Flag = .init(0);
    var g: Io.Group = .init;
    try g.concurrent(io, awaiter, .{ io, &x, &r });
    if (seen(&x)) g.cancel(io) else try g.await(io);
    return r;
}

fn count(io: Io, name: []const u8, client: *const fn (Io) anyerror!u32) !void {
    var results: [8]usize = @splat(0);
    for (0..runs) |_| results[try client(io)] += 1;
    std.debug.print("{s}:", .{name});
    for (results, 0..) |n, v| if (n != 0) std.debug.print(" {d} x{d}", .{ v, n });
    std.debug.print("\n", .{});
}

pub fn main(init: std.process.Init) !void {
    var threaded: Io.Threaded = .init(init.gpa, .{});
    defer threaded.deinit();
    const io = threaded.io();
    try count(io, "cancelResult", cancelResult);
    try count(io, "cancelOrder", cancelOrder);
    try count(io, "awaitForwards", awaitForwards);
}
