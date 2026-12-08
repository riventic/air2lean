//! C07: detached threads on real compiler output (`tests/roadmap/detached-threads/README.md`).
const std = @import("std");
const Thread = std.Thread;

/// Written only by the detached worker of `detachGlobal`.
var slot: u32 = 0;
/// Written only by the detached reader of `detachStack`.
var sink: u32 = 0;

fn writeSlot(p: *u32, v: u32) void {
    p.* = v;
}

fn readLocal(p: *const u32, out: *u32) void {
    out.* = p.*;
}

/// The worker owns `slot` (nobody else touches it after the spawn) and is detached: `main` ends
/// without a join, whatever the worker has done.
pub export fn detachGlobal(v: u32) u32 {
    const w = Thread.spawn(.{}, writeSlot, .{ &slot, v }) catch return 0;
    w.detach();
    return 7;
}

/// The worker captures a stack local of this frame: it may read it after the frame's exit.
pub export fn detachStack(v: u32) u32 {
    var x: u32 = v;
    const w = Thread.spawn(.{}, readLocal, .{ &x, &sink }) catch return 0;
    w.detach();
    return 7;
}

/// `detach` consumes the handle: the join is undefined behaviour.
pub export fn joinAfterDetach(v: u32) u32 {
    const w = Thread.spawn(.{}, writeSlot, .{ &slot, v }) catch return 0;
    w.detach();
    w.join();
    return 7;
}
