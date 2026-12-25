//! Clients whose threads share the host's state through registry models (premise EXT-04):
//! `Host.lean` runs their translation under every schedule. The descriptor's bytes are 1, 2, 3, …,
//! so a byte says how many reads came before its own.
const std = @import("std");
const linux = std.os.linux;

const Flag = std.atomic.Value(u32);
const Read = *const fn (i32, [*]u8, usize) usize;

/// The next byte of `fd`.
fn next(fd: i32) u32 {
    var b: [1]u8 = .{0};
    _ = linux.read(fd, &b, 1);
    return b[0];
}

/// The next byte of `fd`, read through a function pointer.
fn nextBy(read: Read, fd: i32) u32 {
    var b: [1]u8 = .{0};
    _ = read(fd, &b, 1);
    return b[0];
}

/// Sets the flag, then reads by a direct call.
fn direct(x: *Flag, fd: i32) void {
    x.store(1, .release);
    _ = next(fd);
}

/// Sets the flag, then reads through a function pointer.
fn indirect(x: *Flag, fd: i32, read: Read) void {
    x.store(1, .release);
    _ = nextBy(read, fd);
}

/// `main`'s part: 0 if it did not see the flag, else the byte it reads: 1 before the worker's read,
/// 2 after it.
fn attempt(x: *Flag, fd: i32) u32 {
    return if (x.load(.acquire) == 1) next(fd) else 0;
}

pub export fn host_direct(fd: i32) u32 {
    var x: Flag = .init(0);
    const t = std.Thread.spawn(.{}, direct, .{ &x, fd }) catch return 4;
    const r = attempt(&x, fd);
    t.join();
    return r;
}

pub export fn host_indirect(fd: i32) u32 {
    var x: Flag = .init(0);
    // A runtime value: `Thread.spawn`'s argument tuple has no comptime field in the subset.
    var read: Read = &linux.read;
    _ = &read;
    const t = std.Thread.spawn(.{}, indirect, .{ &x, fd, read }) catch return 4;
    const r = attempt(&x, fd);
    t.join();
    return r;
}

/// The spawn target itself has no sync op.
fn twice(fd: i32) void {
    _ = next(fd);
    _ = next(fd);
}

/// The byte that `main` reads beside two reads of the worker. 2 needs a turn of `main` between them.
pub export fn host_twice(fd: i32) u32 {
    const t = std.Thread.spawn(.{}, twice, .{fd}) catch return 4;
    const r = next(fd);
    t.join();
    return r;
}

/// How often `fd` was read: a request that changes nothing.
extern fn ext_reads(fd: i32) callconv(.c) u32;

/// Reads once it sees the flag.
fn after(x: *Flag, fd: i32) void {
    if (x.load(.acquire) == 1) _ = next(fd);
}

/// Sets the flag, then asks. 1 needs a turn of the worker between the two.
pub export fn host_query(fd: i32) u32 {
    var x: Flag = .init(0);
    const t = std.Thread.spawn(.{}, after, .{ &x, fd }) catch return 4;
    x.store(1, .release);
    const r = ext_reads(fd);
    t.join();
    return r;
}
