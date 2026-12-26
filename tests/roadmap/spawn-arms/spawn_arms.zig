//! Spawns of every shape of the AIR interpreter's fragment (`Sem.SpawnTargets`), one function each: no
//! captured value, several, two threads at once, a worker with a sync op, a worker that spawns itself, a
//! detached thread. Their certificates are equations of trees and of dispatchers
//! (docs/air-semantics.md §Concurrent functions).
const Thread = @import("std").Thread;

fn idle() void {}

fn put(p: *u32, v: u32, on: bool) void {
    if (on) p.* = v;
}

fn publish(p: *u32, v: u32) void {
    @atomicStore(u32, p, v, .release);
}

fn raise(p: *u32, v: u32) void {
    _ = @atomicRmw(u32, p, .Add, v, .monotonic);
}

/// A worker without a captured value, started twice.
pub fn idleTwice() !void {
    const a = try Thread.spawn(.{}, idle, .{});
    a.join();
    const b = try Thread.spawn(.{}, idle, .{});
    b.join();
}

/// Three captured values of three types.
pub fn putIn(p: *u32, v: u32, on: bool) !u32 {
    const h = try Thread.spawn(.{}, put, .{ p, v, on });
    h.join();
    return p.*;
}

/// Two threads that run at the same time, of two workers that differ in nothing but their body.
pub fn both(p: *u32, v: u32) !void {
    const args = .{ p, v };
    const a = try Thread.spawn(.{}, publish, args);
    const b = try Thread.spawn(.{}, raise, args);
    a.join();
    b.join();
}

/// A worker with a sync op, and an error handled here.
pub fn publishIn(p: *u32, v: u32) bool {
    const h = Thread.spawn(.{}, publish, .{ p, v }) catch return false;
    h.join();
    return @atomicLoad(u32, p, .acquire) == v;
}

/// A worker that spawns itself: a chain of threads, each joined by the one before.
pub fn relay(n: *u32) void {
    if (n.* == 0) return;
    n.* -= 1;
    const h = Thread.spawn(.{}, relay, .{n}) catch return;
    h.join();
}

/// The thread runs on without a handle.
pub fn leave(p: *u32, v: u32) !void {
    const h = try Thread.spawn(.{}, publish, .{ p, v });
    h.detach();
}

const Job = struct { at: *u32, weight: u32 };

fn give(j: Job) void {
    j.at.* = j.weight;
}

/// A captured struct: no certificate, of the worker only.
pub fn giveIn(j: Job) !void {
    const h = try Thread.spawn(.{}, give, .{j});
    h.join();
}

comptime {
    _ = &giveIn;
    _ = &putIn;
    _ = &both;
    _ = &publishIn;
    _ = &relay;
    // Before 0.16.0 the translator rejects a detached thread of std's LinuxThreadImpl (`Air2Lean/StdModels.lean`,
    // `detachClearTid`) and the constant `.{}` as the export of those versions prints it.
    if (@import("builtin").zig_version.minor >= 16) {
        _ = &idleTwice;
        _ = &leave;
    }
}
