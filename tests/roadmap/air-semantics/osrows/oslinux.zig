//! Calls of the Linux rows of the OS model in certificates (`Air2Lean/CertOs.lean`): a function per row, its flags
//! constant and computed. `os_certificates.py` elaborates the certificates.
const std = @import("std");
const linux = std.os.linux;
const posix = std.posix;
const minor = @import("builtin").zig_version.minor;
const Page = [*]align(std.heap.page_size_min) u8;
const Block = []align(std.heap.page_size_min) u8;
/// Zig 0.14's futex calls take the operation as an integer.
const Op = if (minor < 15) u32 else linux.FUTEX_OP;

const prot = if (minor < 16) posix.PROT.READ | posix.PROT.WRITE else posix.PROT{ .READ = true, .WRITE = true };

pub fn map(n: usize) ?Block {
    return posix.mmap(null, n, prot, .{ .TYPE = .PRIVATE, .ANONYMOUS = true }, -1, 0) catch null;
}

pub fn mapWith(hint: ?Page, n: usize, flags: linux.MAP) ?Block {
    return posix.mmap(hint, n, prot, flags, -1, 0) catch null;
}

pub fn unmap(q: Block) void {
    posix.munmap(q);
}

pub fn remap(p: Page, old: usize, new: usize) ?Block {
    return posix.mremap(p, old, new, .{ .MAYMOVE = true }, null) catch null;
}

pub fn remapWith(p: Page, old: usize, new: usize, flags: linux.MREMAP, to: ?Page) ?Block {
    return posix.mremap(p, old, new, flags, to) catch null;
}

/// A mapping in a concurrent function stops first.
pub fn yieldThenMap(n: usize) ?Block {
    if (linux.sched_yield() != 0) return null;
    return posix.mmap(null, n, prot, .{ .TYPE = .PRIVATE, .ANONYMOUS = true }, -1, 0) catch null;
}

pub fn clock(t: *linux.timespec) usize {
    return linux.clock_gettime(.MONOTONIC, t);
}

pub fn clockWith(id: linux.clockid_t, t: *linux.timespec) usize {
    return linux.clock_gettime(id, t);
}

fn tick(t: *linux.timespec) void {
    _ = linux.clock_gettime(.REALTIME, t);
}

/// A thread that reads the OS environment.
pub fn ticker(t: *linux.timespec) bool {
    const thread = std.Thread.spawn(.{}, tick, .{t}) catch return false;
    thread.join();
    return true;
}

fn waitOp(p: *const u32, op: Op, v: u32, timeout: ?*const linux.timespec) usize {
    return if (minor < 15) linux.futex_wait(@ptrCast(p), op, @bitCast(v), timeout) else linux.futex_4arg(p, op, v, timeout);
}

fn wakeOp(p: *const u32, op: Op, n: u32) usize {
    return if (minor < 15) linux.futex_wake(@ptrCast(p), op, @bitCast(n)) else linux.futex_3arg(p, op, n);
}

/// The caller computes the operation.
pub fn waitWith(p: *const u32, op: Op, v: u32, timeout: ?*const linux.timespec) usize {
    return waitOp(p, op, v, timeout);
}

pub fn wakeWith(p: *const u32, op: Op, n: u32) usize {
    return wakeOp(p, op, n);
}

pub fn wait(p: *const u32, v: u32) usize {
    if (minor < 15) return linux.futex_wait(@ptrCast(p), 128, @bitCast(v), null);
    return linux.futex_4arg(p, .{ .cmd = .WAIT, .private = true }, v, null);
}

pub fn wake(p: *const u32) usize {
    if (minor < 15) return linux.futex_wake(@ptrCast(p), 129, 1);
    return linux.futex_3arg(p, .{ .cmd = .WAKE, .private = true }, 1);
}

comptime {
    // A big-endian target has an OS model for the futex calls only.
    if (@import("builtin").cpu.arch.endian() == .little) {
        _ = &map;
        _ = &mapWith;
        _ = &unmap;
        _ = &remap;
        _ = &remapWith;
        _ = &yieldThenMap;
        _ = &clock;
        _ = &clockWith;
        _ = &ticker;
    }
    _ = &waitWith;
    _ = &wakeWith;
    _ = &wait;
    _ = &wake;
}
