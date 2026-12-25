//! Native witnesses for the value of an `Io.Group` (`Schedules.lean`, `values`): one client per run.
//!
//!     zig build-exe -OReleaseSafe tests/roadmap/cancellation/values.zig
//!     ./values CLIENT
//!
//! `copy-idle`, `copy-used`, `reset-between` and `zeros` are correct and print `ok` (the model
//! rejects `zeros`: the bytes of `Io.Group.init` are opaque). `integer` and `copy-busy` wait for tasks that
//! never leave the group, `undefined` stops at an assertion of the await, and `reset-running` and
//! `copy-stale` at the one at the end of a task.
const std = @import("std");
const Io = std.Io;

const Flag = std.atomic.Value(u32);

fn waitFor(x: *Flag) void {
    while (x.load(.acquire) == 0) std.atomic.spinLoopHint();
}

/// Longer than any correct client needs.
fn pause() void {
    var spins: usize = 0;
    while (spins < 1_000_000_000) : (spins += 1) std.atomic.spinLoopHint();
}

/// Ends a client that waits forever.
fn watchdog() void {
    pause();
    std.debug.print("hangs\n", .{});
    std.process.exit(2);
}

fn bump(r: *u32) void {
    r.* += 1;
}

fn use(g: *Io.Group, io: Io, r: *u32) !void {
    try g.concurrent(io, bump, .{r});
    try g.await(io);
}

fn setThenWait(x: *Flag, y: *Flag) void {
    x.store(1, .release);
    waitFor(y);
}

const Client = enum {
    undefined,
    integer,
    zeros,
    @"copy-idle",
    @"copy-used",
    @"copy-busy",
    @"copy-stale",
    @"reset-between",
    @"reset-running",
};

fn run(client: Client, io: Io) !u32 {
    var r: u32 = 0;
    var g: Io.Group = .init;
    switch (client) {
        .undefined => {
            g = undefined;
            try g.await(io);
        },
        .integer => {
            @as(*[2]u64, @ptrCast(&g)).* = .{ 1, 0 };
            try g.await(io);
        },
        .zeros => {
            @as(*[2]u64, @ptrCast(&g)).* = .{ 0, 0 };
            try use(&g, io, &r);
        },
        .@"copy-idle", .@"copy-used" => {
            if (client == .@"copy-used") try use(&g, io, &r);
            var h = g;
            try use(&h, io, &r);
            try use(&g, io, &r);
        },
        .@"copy-busy" => {
            var x: Flag = .init(0);
            try g.concurrent(io, waitFor, .{&x});
            var h = g;
            x.store(1, .release);
            try h.await(io);
        },
        .@"copy-stale" => {
            var x: Flag = .init(0);
            var x2: Flag = .init(0);
            var y: Flag = .init(0);
            try g.concurrent(io, setThenWait, .{ &x, &y });
            waitFor(&x);
            const h = g;
            try g.concurrent(io, setThenWait, .{ &x2, &y });
            waitFor(&x2);
            g = h;
            y.store(1, .release);
            try g.await(io);
            pause();
        },
        .@"reset-between" => for (0..2) |_| {
            try use(&g, io, &r);
            g = .init;
        },
        .@"reset-running" => {
            var x: Flag = .init(0);
            var y: Flag = .init(0);
            try g.concurrent(io, setThenWait, .{ &x, &y });
            waitFor(&x);
            g = .init;
            y.store(1, .release);
            pause();
        },
    }
    return r;
}

pub fn main(init: std.process.Init) !void {
    var threaded: Io.Threaded = .init(init.gpa, .{});
    defer threaded.deinit();
    var args = init.minimal.args.iterate();
    _ = args.skip();
    const client = std.meta.stringToEnum(Client, args.next() orelse "") orelse return error.UnknownClient;
    (try std.Thread.spawn(.{}, watchdog, .{})).detach();
    std.debug.print("ok {d}\n", .{try run(client, threaded.io())});
}
