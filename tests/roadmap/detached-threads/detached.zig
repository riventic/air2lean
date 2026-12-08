//! C07: detached threads on real compiler output (`tests/roadmap/detached-threads/README.md`).
const std = @import("std");
const Thread = std.Thread;

/// Written only by the detached worker of `detachGlobal`.
var slot: u32 = 0;

fn writeSlot(p: *u32, v: u32) void {
    p.* = v;
}

fn readLocal(p: *const u32) void {
    std.mem.doNotOptimizeAway(p.*);
}

fn idle() void {}

/// The worker owns `slot` (nobody else touches it after the spawn) and is detached: `main` ends
/// without a join, whatever the worker has done.
pub export fn detachGlobal() u32 {
    const w = Thread.spawn(.{}, writeSlot, .{ &slot, @as(u32, 42) }) catch return 0;
    w.detach();
    return 7;
}

/// The worker captures a stack local of this frame: it may read it after the frame's exit.
pub export fn detachStack() u32 {
    var x: u32 = 5;
    const w = Thread.spawn(.{}, readLocal, .{&x}) catch return 0;
    w.detach();
    return 7;
}

/// `detach` consumes the handle: the join is undefined behaviour.
pub export fn joinAfterDetach() u32 {
    const w = Thread.spawn(.{}, idle, .{}) catch return 0;
    w.detach();
    w.join();
    return 7;
}
