//! Native witnesses for the awaiter of an `Io.Group` (`Schedules.lean`, `awaiters`): one client per run.
//!
//!     zig build-exe -OReleaseSafe tests/roadmap/cancellation/awaiters.zig
//!     ./awaiters CLIENT
//!
//! `empty` and `again` are correct and print `ok`. Every other client stops at an assertion of std
//! (`late-add` and `late-add-cancel` may crash before one). The clients that use `ended` race with the end of
//! the first call, so they try many times: one that prints `ok` is no refutation.
const std = @import("std");
const Io = std.Io;

const Flag = std.atomic.Value(u32);
const runs = 100_000;

fn waitFor(x: *Flag) void {
    while (x.load(.acquire) == 0) std.atomic.spinLoopHint();
}

/// Longer than the other thread needs to reach its futex wait.
fn settle() void {
    var spins: usize = 0;
    while (spins < 50_000_000) : (spins += 1) std.atomic.spinLoopHint();
}

const How = enum { @"await", cancel };

fn finish(how: How, g: *Io.Group, io: Io) void {
    switch (how) {
        .@"await" => g.await(io) catch {},
        .cancel => g.cancel(io),
    }
}

/// `main` finishes the group while its task runs; another thread does too.
fn both(io: Io, first: How, second: How) !void {
    var go: Flag = .init(0);
    var g: Io.Group = .init;
    try g.concurrent(io, waitFor, .{&go});
    const b = try std.Thread.spawn(.{}, struct {
        fn run(how: How, group: *Io.Group, io2: Io, flag: *Flag) void {
            settle();
            finish(how, group, io2);
            flag.store(1, .release);
        }
    }.run, .{ second, &g, io, &go });
    finish(first, &g, io);
    b.join();
}

/// A task awaits its own group while `main` does.
fn inside(io: Io) !void {
    var g: Io.Group = .init;
    try g.concurrent(io, struct {
        fn run(group: *Io.Group, io2: Io) void {
            settle();
            group.await(io2) catch {};
        }
    }.run, .{ &g, io });
    try g.await(io);
}

fn raise(x: *Flag) void {
    x.store(1, .release);
}

/// The other thread comes when the only task is at its end: `second` finishes the group, or adds
/// a task to it (`null`).
fn ended(io: Io, first: How, second: ?How) !void {
    for (0..runs) |_| {
        var x: Flag = .init(0);
        var y: Flag = .init(0);
        var g: Io.Group = .init;
        const b = try std.Thread.spawn(.{}, struct {
            fn run(how: ?How, group: *Io.Group, io2: Io, seen: *Flag, unused: *Flag) void {
                waitFor(seen);
                if (how) |h| finish(h, group, io2) else group.concurrent(io2, raise, .{unused}) catch {};
            }
        }.run, .{ second, &g, io, &x, &y });
        try g.concurrent(io, raise, .{&x});
        finish(first, &g, io);
        b.join();
        g.cancel(io);
    }
}

/// Two threads finish a group without a task at the same time.
fn empty(io: Io) !void {
    for (0..1000) |_| {
        var g: Io.Group = .init;
        const b = try std.Thread.spawn(.{}, finish, .{ .cancel, &g, io });
        finish(.@"await", &g, io);
        b.join();
    }
}

/// Another await and another task after a finished await and cancel.
fn again(io: Io) !void {
    for (0..1000) |_| {
        var x: Flag = .init(0);
        var g: Io.Group = .init;
        for ([_]How{ .@"await", .cancel, .@"await" }) |how| {
            try g.concurrent(io, raise, .{&x});
            finish(how, &g, io);
            finish(how, &g, io);
        }
    }
}

pub fn main(init: std.process.Init) !void {
    var threaded: Io.Threaded = .init(init.gpa, .{});
    defer threaded.deinit();
    const io = threaded.io();
    var args = init.minimal.args.iterate();
    _ = args.skip();
    const Client = enum {
        @"await-await",
        @"await-cancel",
        @"cancel-await",
        @"cancel-cancel",
        inside,
        ended,
        @"ended-cancel",
        @"late-add",
        @"late-add-cancel",
        empty,
        again,
    };
    try switch (std.meta.stringToEnum(Client, args.next() orelse "") orelse return error.UnknownClient) {
        .@"await-await" => both(io, .@"await", .@"await"),
        .@"await-cancel" => both(io, .@"await", .cancel),
        .@"cancel-await" => both(io, .cancel, .@"await"),
        .@"cancel-cancel" => both(io, .cancel, .cancel),
        .inside => inside(io),
        .ended => ended(io, .@"await", .@"await"),
        .@"ended-cancel" => ended(io, .cancel, .cancel),
        .@"late-add" => ended(io, .@"await", null),
        .@"late-add-cancel" => ended(io, .cancel, null),
        .empty => empty(io),
        .again => again(io),
    };
    std.debug.print("ok\n", .{});
}
