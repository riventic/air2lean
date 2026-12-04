//! The bytes of a `std.Io.Future(T)` (check.sh; the `Io.async` model is qualified for Zig 0.16.0):
//! the rows of docs/architecture-audit/2026-11-26-std-model-handles.md. `any_future` is the
//! model's runtime record, natively `Io.Threaded`'s (null for a task that ran in the caller), so
//! its word is a model handle: every view of it but the future's own is `.unspecified` in the
//! model, never the record's address. std_handles.zig has the typed uses (`f.any_future`).
const std = @import("std");
const Io = std.Io;

fn square(x: u32) u32 {
    return x *% x;
}

// (b) (c) `any_future`'s bytes as an integer: natively null if the task ran inline.
pub fn futBytes(io: Io, x: u32) usize {
    var f = io.async(square, .{x});
    const r = @as(*const usize, @ptrCast(&f)).*;
    _ = f.await(io);
    return r;
}

pub fn futPending(io: Io, x: u32) bool {
    var f = io.async(square, .{x});
    const a = @as(*const usize, @ptrCast(&f)).*;
    _ = f.await(io);
    return a != 0;
}

// (a) The record behind `any_future`, without naming `Io.AnyFuture`: in the model `a + 8` is
// where the task stores its result.
pub fn futRecord(io: Io, x: u32) u64 {
    var f = io.async(square, .{x});
    const a = @as(*const usize, @ptrCast(&f)).*;
    const w = if (a != 0) @as(*const u64, @ptrFromInt(a + 8)).* else 0;
    _ = f.await(io);
    return w;
}

const FW = struct { n: u64, f: Io.Future(u32) };

// From a neighbouring field, by pointer arithmetic.
pub fn futSibling(io: Io, x: u32) u64 {
    var w: FW = .{ .n = 1, .f = undefined };
    w.f = io.async(square, .{x});
    const p: [*]u64 = @ptrCast(&w.n);
    const s = p[1];
    _ = w.f.await(io);
    return s;
}

// Control: the future's API only.
pub fn control(io: Io, x: u32) u32 {
    var f = io.async(square, .{x});
    return f.await(io);
}

// Control: a future inside a user struct, next to a field that the program reads.
pub fn controlNested(io: Io, x: u32) u64 {
    var w: FW = .{ .n = 1, .f = undefined };
    w.f = io.async(square, .{x});
    return w.f.await(io) + w.n;
}

comptime {
    _ = &futBytes;
    _ = &futPending;
    _ = &futRecord;
    _ = &futSibling;
    _ = &control;
    _ = &controlNested;
}
