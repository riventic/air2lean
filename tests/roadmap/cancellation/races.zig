//! Native witnesses for the accesses of `Io.Group` to the group's bytes (`Schedules.lean`, `races`): one
//! client per run, under ThreadSanitizer.
//!
//!     zig build-exe -fsanitize-thread -lc tests/roadmap/cancellation/races.zig
//!     ./races FIRST SECOND ORDER
//!
//! `main` uses a group (`FIRST`), then sets a flag; another thread sees the flag and uses the same group
//! (`SECOND`). With `ORDER` = `monotonic` the flag gives no happens-before edge, so the plain
//! accesses of the two uses race; with `release` they do not, and the run prints `ok` alone.
//!
//!     ./races unawaited
//!
//! `main` reads the group once it has seen the last thing that its task does, and exits without an await:
//! the read races with the task's `fetchSub`.
const std = @import("std");
const Io = std.Io;

const Flag = std.atomic.Value(u32);

/// `concurrent` leaves a task in the group; `none` finishes a group without one.
const Use = enum { @"await", cancel, concurrent, none, reset, read };

fn idle() void {}

fn use(how: Use, g: *Io.Group, io: Io) !void {
    switch (how) {
        .@"await" => {
            try g.concurrent(io, idle, .{});
            try g.await(io);
        },
        .cancel => {
            try g.concurrent(io, idle, .{});
            g.cancel(io);
        },
        .concurrent => try g.concurrent(io, idle, .{}),
        .none => try g.await(io),
        .reset => g.* = .init,
        .read => std.mem.doNotOptimizeAway(@as(*volatile [16]u8, @ptrCast(g)).*[3]),
    }
}

fn client(first: Use, second: Use, comptime relaxed: bool, io: Io) !void {
    var flag: Flag = .init(0);
    var g: Io.Group = .init;
    const b = try std.Thread.spawn(.{}, struct {
        fn run(how: Use, group: *Io.Group, io2: Io, x: *Flag) void {
            while (x.load(if (relaxed) .monotonic else .acquire) == 0) std.atomic.spinLoopHint();
            use(how, group, io2) catch unreachable;
        }
    }.run, .{ second, &g, io, &flag });
    try use(first, &g, io);
    flag.store(1, if (relaxed) .monotonic else .release);
    b.join();
    try g.await(io);
}

fn raise(x: *Flag) void {
    x.store(1, .release);
}

fn unawaited(io: Io) !noreturn {
    var flag: Flag = .init(0);
    var g: Io.Group = .init;
    try g.concurrent(io, raise, .{&flag});
    while (flag.load(.acquire) == 0) std.atomic.spinLoopHint();
    try use(.read, &g, io);
    var spins: usize = 0;
    while (spins < 10_000_000) : (spins += 1) std.atomic.spinLoopHint();
    std.process.exit(0);
}

pub fn main(init: std.process.Init) !void {
    var threaded: Io.Threaded = .init(init.gpa, .{});
    defer threaded.deinit();
    const io = threaded.io();
    var args = init.minimal.args.iterate();
    _ = args.skip();
    const name = args.next() orelse "";
    if (std.mem.eql(u8, name, "unawaited")) try unawaited(io);
    const first = std.meta.stringToEnum(Use, name) orelse return error.UnknownUse;
    const second = std.meta.stringToEnum(Use, args.next() orelse "") orelse return error.UnknownUse;
    const order = std.meta.stringToEnum(enum { monotonic, release }, args.next() orelse "") orelse
        return error.UnknownOrder;
    switch (order) {
        .monotonic => try client(first, second, true, io),
        .release => try client(first, second, false, io),
    }
    std.debug.print("ok\n", .{});
}
