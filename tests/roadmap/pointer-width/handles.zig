//! T02: a `std.Thread` handle in memory under both pointer widths. The handle is one pointer
//! (`WasiThreadImpl.thread: *WasiThread`, `LinuxThreadImpl.thread: *ThreadCompletion`, or a
//! `pthread_t`): 4 bytes on wasm32-wasi, 8 on x86_64. No function here starts, joins or detaches
//! a thread; those calls are thread_calls.zig. Exported for wasm32-wasi and x86_64-linux
//! (exports.json), and for wasm32-freestanding, whose handle has no bytes (`UnsupportedImpl`) and
//! is rejected.
const std = @import("std");

/// `done` follows the handle: offset 4 (wasm32) or 8 (x86_64).
pub const Job = struct { thread: std.Thread, done: u32 };

pub fn put(j: *Job, t: std.Thread) void {
    j.thread = t;
}

pub fn handleOf(j: *const Job) std.Thread {
    return j.thread;
}

pub fn doneOf(j: *const Job) u32 {
    return j.done;
}

/// The flag byte of `?std.Thread` follows the handle.
pub fn take(slot: *?std.Thread) ?std.Thread {
    const t = slot.*;
    slot.* = null;
    return t;
}

/// The stride of a handle array is the handle's size.
pub fn swap(ts: *[2]std.Thread) void {
    const t = ts[0];
    ts[0] = ts[1];
    ts[1] = t;
}

pub fn nth(ts: *const [2]std.Thread, i: usize) std.Thread {
    return ts[i];
}

comptime {
    _ = &put;
    _ = &handleOf;
    _ = &doneOf;
    _ = &take;
    _ = &swap;
    _ = &nth;
}

// The layouts that the model checks, evaluated by the compiler for the target. A target without
// threads has an empty handle.
const supported = @sizeOf(std.Thread) != 0;
comptime {
    if (supported) {
        std.debug.assert(@sizeOf(std.Thread) == @sizeOf(usize) and @alignOf(std.Thread) == @alignOf(usize));
        std.debug.assert(@sizeOf(?std.Thread) == 2 * @sizeOf(usize));
        std.debug.assert(@offsetOf(Job, "thread") == 0 and @offsetOf(Job, "done") == @sizeOf(usize));
        std.debug.assert(@sizeOf(Job) == 2 * @sizeOf(usize) and @alignOf(Job) == @alignOf(usize));
    }
}

// Two handles made of pointer bytes (never joined): each access moves exactly its own word.
test "handles" {
    if (!supported) return error.SkipZigTest;
    const a = 0x1000;
    const b = 0x2000;
    var words = [2]usize{ a, b };
    const ts: *[2]std.Thread = @ptrCast(&words);
    swap(ts);
    try std.testing.expectEqual([2]usize{ b, a }, words);

    const second = nth(ts, 1);
    try std.testing.expectEqual(@as(usize, a), @as(*const usize, @ptrCast(&second)).*);

    var j: Job = .{ .thread = ts[0], .done = 7 };
    put(&j, second);
    const got = handleOf(&j);
    try std.testing.expectEqual(@as(usize, a), @as(*const usize, @ptrCast(&got)).*);
    try std.testing.expectEqual(@as(u32, 7), doneOf(&j));

    var slot: ?std.Thread = second;
    const taken = take(&slot).?;
    try std.testing.expectEqual(@as(usize, a), @as(*const usize, @ptrCast(&taken)).*);
    try std.testing.expect(slot == null);
}
