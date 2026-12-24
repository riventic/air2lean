//! The futex slots of std's `Io.Threaded` (check.sh): the implementations that its vtable holds in
//! `futexWaitUncancelable`, `futexWait` and `futexWake`, reached through std's own wrappers. Only
//! the slot functions and what they call are exported.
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

comptime {
    _ = &wait;
    _ = &waitCancelable;
    _ = &wake;
}
