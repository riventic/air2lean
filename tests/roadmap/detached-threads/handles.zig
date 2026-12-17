//! C07: a join handle that moves (`tests/roadmap/detached-threads/README.md`, "Handle moves").
//! Every export is valid Zig: each handle is joined exactly once, by a thread that holds it, and
//! `slot` is read only after the joins. Natively each returns `v` (`native_handles.zig`).
const std = @import("std");
const Thread = std.Thread;

/// Written by the worker; read after the joins.
var slot: u32 = 0;
/// A handle in shared memory.
var shared: Thread = undefined;

fn writeSlot(v: u32) void {
    slot = v;
}

/// Joins the handle that it receives by value.
fn joinArg(t: Thread) void {
    t.join();
}

/// Joins the handle in `shared` (`v` keeps the argument tuple non-empty: 0.15.2 and 0.14.1
/// reject an empty one).
fn joinShared(v: u32) void {
    _ = v;
    shared.join();
}

/// Spawns the worker and returns its handle to the caller, on the same thread.
fn spawnWriter(v: u32) !Thread {
    return Thread.spawn(.{}, writeSlot, .{v});
}

/// A by-value spawn argument: `main` spawns the worker, then a joiner that receives the
/// worker's handle and joins it; `main` joins the joiner.
pub export fn joinByArg(v: u32) u32 {
    const w = Thread.spawn(.{}, writeSlot, .{v}) catch return 0;
    const j = Thread.spawn(.{}, joinArg, .{w}) catch {
        w.join();
        return 0;
    };
    j.join();
    return slot;
}

/// A store into shared memory: `main` stores the worker's handle in `shared`, then spawns a
/// joiner that joins it from there; `main` joins the joiner.
pub export fn joinByShared(v: u32) u32 {
    shared = Thread.spawn(.{}, writeSlot, .{v}) catch return 0;
    const j = Thread.spawn(.{}, joinShared, .{v}) catch {
        shared.join();
        return 0;
    };
    j.join();
    return slot;
}

/// A return: the handle comes back from `spawnWriter` and the same thread joins it.
pub export fn joinReturned(v: u32) u32 {
    const w = spawnWriter(v) catch return 0;
    w.join();
    return slot;
}
