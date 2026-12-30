//! Calls of the macOS rows of the OS model in certificates, as `oslinux.zig` has the Linux ones.
const std = @import("std");
const c = std.c;
const posix = std.posix;
const minor = @import("builtin").zig_version.minor;
const Page = [*]align(std.heap.page_size_min) u8;
const Block = []align(std.heap.page_size_min) u8;

const prot = if (minor < 16) posix.PROT.READ | posix.PROT.WRITE else posix.PROT{ .READ = true, .WRITE = true };

pub fn map(n: usize) ?Block {
    return posix.mmap(null, n, prot, .{ .TYPE = .PRIVATE, .ANONYMOUS = true }, -1, 0) catch null;
}

pub fn mapWith(hint: ?Page, n: usize, flags: c.MAP) ?Block {
    return posix.mmap(hint, n, prot, flags, -1, 0) catch null;
}

pub fn unmap(q: Block) void {
    posix.munmap(q);
}

/// The thread's `errno` cell.
pub fn errno() c_int {
    return c._errno().*;
}

pub fn yield() c_int {
    return c.sched_yield();
}

pub fn clock(t: *c.timespec) c_int {
    return c.clock_gettime(.MONOTONIC, t);
}

pub fn clockWith(id: c.clockid_t, t: *c.timespec) c_int {
    return c.clock_gettime(id, t);
}

pub fn wait2(p: ?*const anyopaque, v: u64, ns: u64) c_int {
    return c.__ulock_wait2(.{ .op = .COMPARE_AND_WAIT, .NO_ERRNO = true }, p, v, ns, 0);
}

pub fn waitWith(op: c.UL, p: ?*const anyopaque, v: u64, us: u32) c_int {
    return c.__ulock_wait(op, p, v, us);
}

pub fn wake(p: ?*const anyopaque) c_int {
    return c.__ulock_wake(.{ .op = .COMPARE_AND_WAIT, .NO_ERRNO = true, .WAKE_ALL = true }, p, 0);
}

pub fn wakeWith(op: c.UL, p: ?*const anyopaque, v: u64) c_int {
    return c.__ulock_wake(op, p, v);
}

pub fn lock(l: *c.os_unfair_lock) void {
    c.os_unfair_lock_lock(l);
}

pub fn unlock(l: *c.os_unfair_lock) void {
    c.os_unfair_lock_unlock(l);
}

pub fn tryLock(l: *c.os_unfair_lock) bool {
    return c.os_unfair_lock_trylock(l);
}

comptime {
    _ = &map;
    _ = &mapWith;
    _ = &unmap;
    _ = &errno;
    _ = &yield;
    _ = &clock;
    _ = &clockWith;
    _ = &wait2;
    _ = &waitWith;
    _ = &wake;
    _ = &wakeWith;
    _ = &lock;
    _ = &unlock;
    _ = &tryLock;
}
