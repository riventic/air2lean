//! std's `Io.Threaded` behind the futex slots of `std.Io` (check.sh), and closed programs over it.
//! The slots: the implementations that its vtable holds in `futexWaitUncancelable`, `futexWait` and
//! `futexWake`, reached through std's own wrappers.
const std = @import("std");
const Io = std.Io;

pub fn wait(t: *Io.Threaded, p: *const u32, e: u32) void {
    t.io().futexWaitUncancelable(u32, p, e);
}

pub fn waitCancelable(t: *Io.Threaded, p: *const u32, e: u32) Io.Cancelable!void {
    return t.io().futexWait(u32, p, e);
}

pub fn wake(t: *Io.Threaded, p: *const u32, n: u32) void {
    t.io().futexWake(u32, p, n);
}

const Counter = struct {
    io: Io,
    m: Io.Mutex = .init,
    n: u32 = 0,
};

fn work(c: *Counter) void {
    for (0..2) |_| {
        c.m.lockUncancelable(c.io);
        defer c.m.unlock(c.io);
        c.n += 1;
    }
}

/// `mutexCounter` of `examples/sync`: two threads add 2 each to a counter under an `Io.Mutex`.
pub fn mutexCounter(io: Io) !u32 {
    var c: Counter = .{ .io = io };
    const t = try std.Thread.spawn(.{}, work, .{&c});
    work(&c);
    t.join();
    return c.n;
}

/// The storage of an `Io.Threaded`. The futex slots read no field of it, so the program sets none.
/// It is words because the translator rejects a global `Io.Threaded` (README.md, "Limits").
const Storage = [@divExact(@sizeOf(Io.Threaded), @sizeOf(u64))]u64;
var storage: Storage = undefined;

fn threadedOf(words: *Storage) *Io.Threaded {
    return @ptrCast(words);
}

/// The same program on std's own `Io.Threaded`, so that no `Io` is left open.
pub fn threadedCounter() !u32 {
    return mutexCounter(threadedOf(&storage).io());
}

const Box = struct {
    m: Io.Mutex = .init,
    ev: Io.Event = .unset,
    v: u32 = 0,
};

/// Adds 3 to the value, then sets the event.
fn add(b: *Box, io: Io) void {
    b.m.lockUncancelable(io);
    b.v += 3;
    b.m.unlock(io);
    b.ev.set(io);
}

/// The value after the event of the current round. A cancelation request can end the first wait.
fn next(b: *Box, io: Io) u32 {
    b.ev.wait(io) catch b.ev.waitUncancelable(io);
    std.debug.assert(b.ev.isSet());
    b.m.lockUncancelable(io);
    defer b.m.unlock(io);
    return b.v;
}

/// `twice` of `tests/roadmap/event-reuse` with cancelable waits: two rounds of one `Io.Event`.
pub fn twice(io: Io) !u32 {
    var b: Box = .{};
    const t = try std.Thread.spawn(.{}, add, .{ &b, io });
    const x = next(&b, io);
    b.ev.reset();
    std.debug.assert(!b.ev.isSet());
    const u = std.Thread.spawn(.{}, add, .{ &b, io }) catch |e| {
        t.join();
        return e;
    };
    const y = next(&b, io);
    t.join();
    u.join();
    return 10 * x + y;
}

/// The same program on std's own `Io.Threaded`.
pub fn threadedTwice() !u32 {
    return twice(threadedOf(&storage).io());
}

const Parcel = struct {
    m: Io.Mutex = .init,
    c: Io.Condition = .init,
    done: Io.Event = .unset,
    v: u32 = 0,
    ready: bool = false,
};

/// Stores the value and wakes the receiver, with `broadcast` when `all`, else with `signal`.
fn producer(b: *Parcel, io: Io, all: bool) void {
    b.m.lockUncancelable(io);
    b.v = 7;
    b.ready = true;
    b.m.unlock(io);
    if (all) b.c.broadcast(io) else b.c.signal(io);
    b.done.set(io);
}

/// The producer's value, or `error.Canceled` when a wait for it was canceled.
fn receive(b: *Parcel, io: Io) Io.Cancelable!u32 {
    b.m.lockUncancelable(io);
    defer b.m.unlock(io);
    while (!b.ready) try b.c.wait(io, &b.m);
    return b.v;
}

/// The producer's value.
fn receiveUncancelable(b: *Parcel, io: Io) u32 {
    b.m.lockUncancelable(io);
    defer b.m.unlock(io);
    while (!b.ready) b.c.waitUncancelable(io, &b.m);
    return b.v;
}

/// `handoff` of `tests/roadmap/cond-cancel`: a canceled receiver waits again, without cancelation.
pub fn handoff(io: Io, all: bool) !u32 {
    var b: Parcel = .{};
    const t = try std.Thread.spawn(.{}, producer, .{ &b, io, all });
    const v = receive(&b, io) catch receiveUncancelable(&b, io);
    b.done.waitUncancelable(io);
    t.join();
    return v;
}

/// The same program on std's own `Io.Threaded`.
pub fn threadedHandoff(all: bool) !u32 {
    return handoff(threadedOf(&storage).io(), all);
}

/// `next`, whose first wait can also time out.
fn nextTimed(b: *Box, io: Io, timeout: Io.Timeout) u32 {
    b.ev.waitTimeout(io, timeout) catch b.ev.waitUncancelable(io);
    std.debug.assert(b.ev.isSet());
    b.m.lockUncancelable(io);
    defer b.m.unlock(io);
    return b.v;
}

/// `twiceTimed` of `tests/roadmap/event-reuse`: `twice` with waits that have a timeout.
pub fn twiceTimed(io: Io, timeout: Io.Timeout) !u32 {
    var b: Box = .{};
    const t = try std.Thread.spawn(.{}, add, .{ &b, io });
    const x = nextTimed(&b, io, timeout);
    b.ev.reset();
    std.debug.assert(!b.ev.isSet());
    const u = std.Thread.spawn(.{}, add, .{ &b, io }) catch |e| {
        t.join();
        return e;
    };
    const y = nextTimed(&b, io, timeout);
    t.join();
    u.join();
    return 10 * x + y;
}

/// A millisecond of the clock that does not go back.
const millisecond: Io.Timeout = .{ .duration = .{ .raw = .fromMilliseconds(1), .clock = .awake } };

/// The same program on std's own `Io.Threaded`, its futex and its clock.
pub fn threadedTwiceTimed() !u32 {
    return twiceTimed(threadedOf(&storage).io(), millisecond);
}

/// `receive`, whose wait can also time out.
fn receiveTimed(b: *Parcel, io: Io, timeout: Io.Timeout) Io.Condition.WaitTimeoutError!u32 {
    b.m.lockUncancelable(io);
    defer b.m.unlock(io);
    while (!b.ready) try b.c.waitTimeout(io, &b.m, timeout);
    return b.v;
}

/// `handoff` of `tests/roadmap/cond-timeout`: a receiver whose wait ended with an error waits again,
/// without a timeout.
pub fn handoffTimed(io: Io, all: bool, timeout: Io.Timeout) !u32 {
    var b: Parcel = .{};
    const t = try std.Thread.spawn(.{}, producer, .{ &b, io, all });
    const v = receiveTimed(&b, io, timeout) catch receiveUncancelable(&b, io);
    b.done.waitUncancelable(io);
    t.join();
    return v;
}

/// The same program on std's own `Io.Threaded`, its futex and its clock.
pub fn threadedHandoffTimed(all: bool) !u32 {
    return handoffTimed(threadedOf(&storage).io(), all, millisecond);
}

comptime {
    _ = &wait;
    _ = &waitCancelable;
    _ = &wake;
    _ = &threadedCounter;
    _ = &threadedTwice;
    _ = &threadedHandoff;
    _ = &threadedTwiceTimed;
    // 0.16.0's condition has no wait with a timeout.
    if (@hasDecl(Io.Condition, "waitTimeout")) _ = &threadedHandoffTimed;
}
