//! Calls of every row of the thread model that `std.Io` has (`Air2Lean/StdModels.lean`), one function per
//! shape: the futex waits and the wake, the tasks of an `Io.Group`, its await and cancel, a cancelation
//! point. Each certificate step is one instance of `Sem.RowCall.run_eq` (docs/air-semantics.md
//! §Concurrent functions).
const std = @import("std");
const Io = std.Io;

const State = enum(u32) { free, held, contended };
const Open = enum(i32) { start = -1, stop, _ };

fn put(p: *u32, v: u32) void {
    @atomicStore(u32, p, v, .release);
}

fn raise(p: *u32) void {
    _ = @atomicRmw(u32, p, .Add, 1, .monotonic);
}

fn putAndWake(io: Io, p: *u32, v: u32) void {
    @atomicStore(u32, p, v, .release);
    io.futexWake(u32, p, 1);
}

fn idle() void {}

/// The value of an earlier load is the one the wait expects; the wait can end in `error.Canceled`.
pub fn waitChange(io: Io, p: *u32, old: u32) Io.Cancelable!u32 {
    var now = @atomicLoad(u32, p, .acquire);
    while (now == old) {
        try io.futexWait(u32, p, old);
        now = @atomicLoad(u32, p, .acquire);
    }
    return now;
}

/// A constant expected value, and no cancelation.
pub fn waitSet(io: Io, p: *u32) void {
    while (@atomicLoad(u32, p, .acquire) == 0) io.futexWaitUncancelable(u32, p, 0);
}

/// The word of a wait has any 32-bit integer or enum type.
pub fn waitSigned(io: Io, p: *i32, v: i32) void {
    io.futexWaitUncancelable(i32, p, v);
}

pub fn waitState(io: Io, p: *const State, s: State) Io.Cancelable!void {
    try io.futexWait(State, p, s);
}

pub fn waitOpen(io: Io, p: *const Open, s: Open) void {
    io.futexWaitUncancelable(Open, p, s);
}

pub fn wakeAll(io: Io, p: *u32, n: u32) void {
    @atomicStore(u32, p, 1, .release);
    io.futexWake(u32, p, n);
}

/// A thread of its own and a wait for its wake.
pub fn handOver(io: Io, p: *u32, v: u32) !u32 {
    const h = try std.Thread.spawn(.{}, putAndWake, .{ io, p, v });
    while (@atomicLoad(u32, p, .acquire) == 0) io.futexWaitUncancelable(u32, p, 0);
    h.join();
    return p.*;
}

/// Two tasks: each has a thread, runs in the caller, or is deferred to the await.
pub fn twoTasks(io: Io, g: *Io.Group, p: *u32, v: u32) Io.Cancelable!void {
    g.async(io, put, .{ p, v });
    g.async(io, raise, .{p});
    try g.await(io);
}

/// A task per turn of a loop.
pub fn manyTasks(io: Io, g: *Io.Group, p: *u32, n: u32) Io.Cancelable!void {
    var i: u32 = 0;
    while (i < n) : (i += 1) g.async(io, raise, .{p});
    try g.await(io);
}

/// `put` is a task here and in `both` a thread as well: two targets.
pub fn concurrentTask(io: Io, g: *Io.Group, p: *u32, v: u32) !void {
    try g.concurrent(io, put, .{ p, v });
    try g.concurrent(io, idle, .{});
    g.cancel(io);
}

pub fn both(io: Io, g: *Io.Group, p: *u32, v: u32) !void {
    const h = try std.Thread.spawn(.{}, put, .{ p, v });
    g.async(io, putAndWake, .{ io, p, v });
    h.join();
    g.cancel(io);
}

pub fn canceled(io: Io) bool {
    io.checkCancel() catch return true;
    return false;
}

const Job = struct { at: *u32, weight: u32 };

fn give(j: Job) void {
    j.at.* = j.weight;
}

/// A task with a captured struct: no certificate, of the worker only.
pub fn giveTask(io: Io, g: *Io.Group, j: Job) void {
    g.async(io, give, .{j});
}

/// A word of 32 bits that is neither an integer nor an enum: no certificate.
const Pair = packed struct { lo: u16, hi: u16 };

pub fn waitPair(io: Io, p: *const Pair, v: *const Pair) void {
    io.futexWaitUncancelable(Pair, p, v.*);
}

comptime {
    _ = &waitChange;
    _ = &waitSet;
    _ = &waitSigned;
    _ = &waitState;
    _ = &waitOpen;
    _ = &wakeAll;
    _ = &canceled;
    // No threads of std on the big-endian target of the fixture.
    if (@import("builtin").cpu.arch.endian() == .little) {
        _ = &handOver;
        _ = &twoTasks;
        _ = &manyTasks;
        _ = &concurrentTask;
        _ = &both;
        _ = &giveTask;
        _ = &waitPair;
    }
}
