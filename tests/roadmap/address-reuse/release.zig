//! Clients whose worker frees through a function without a sync op of its own: `Release.lean`
//! runs their translation under every schedule. There is room for one page
//! (`Mem.allocPolicy`), so whether `main`'s `mmap` succeeds says whether the worker's `munmap`
//! came first.
const std = @import("std");

const page = 4096;
const Block = []align(page) u8;
const Flag = std.atomic.Value(u32);

fn map() ?Block {
    return std.posix.mmap(null, page, .{ .READ = true, .WRITE = true }, .{ .TYPE = .PRIVATE, .ANONYMOUS = true }, -1, 0) catch null;
}

/// Only unmaps.
fn unmap(q: Block) void {
    std.posix.munmap(q);
}

/// Sets the flag, then frees by a direct call.
fn direct(x: *Flag, q: Block) void {
    x.store(1, .release);
    unmap(q);
}

/// An interface of the program: only the pointer in `table` reaches `unmap` here.
const Table = struct { unmap: *const fn (Block) void };
const table: Table = .{ .unmap = &unmap };

/// Sets the flag, then frees through a function pointer.
fn indirect(x: *Flag, q: Block, t: *const Table) void {
    x.store(1, .release);
    t.unmap(q);
}

/// Sets the flag, then frees through the vtable of `std.heap.page_allocator`.
fn allocator(x: *Flag, q: Block) void {
    x.store(1, .release);
    std.heap.page_allocator.rawFree(q, .fromByteUnits(page), 0);
}

/// `main`'s part: 0 if it did not see the flag, 1 if it saw it and there was no room, 2 if there was.
fn attempt(x: *Flag) u32 {
    if (x.load(.acquire) != 1) return 0;
    return if (map() == null) 1 else 2;
}

pub export fn release_direct() u32 {
    const q = map() orelse return 3;
    var x: Flag = .init(0);
    const t = std.Thread.spawn(.{}, direct, .{ &x, q }) catch return 4;
    const r = attempt(&x);
    t.join();
    return r;
}

pub export fn release_indirect() u32 {
    const q = map() orelse return 3;
    var x: Flag = .init(0);
    // A runtime value: `Thread.spawn`'s argument tuple has no comptime field in the subset.
    var i: *const Table = &table;
    _ = &i;
    const t = std.Thread.spawn(.{}, indirect, .{ &x, q, i }) catch return 4;
    const r = attempt(&x);
    t.join();
    return r;
}

pub export fn release_allocator() u32 {
    const q = map() orelse return 3;
    var x: Flag = .init(0);
    const t = std.Thread.spawn(.{}, allocator, .{ &x, q }) catch return 4;
    const r = attempt(&x);
    t.join();
    return r;
}

/// The spawn target itself has no sync op.
fn both(p: Block, q: Block) void {
    unmap(p);
    unmap(q);
}

/// There is room for two pages, and the worker frees two. Bit 0: `main`'s first `mmap` had room,
/// bit 1: its second one. 1 needs a turn of `main` between the worker's two frees.
pub export fn release_both() u32 {
    const p = map() orelse return 4;
    const q = map() orelse return 4;
    const t = std.Thread.spawn(.{}, both, .{ p, q }) catch return 5;
    const first: u32 = if (map() == null) 0 else 1;
    const second: u32 = if (map() == null) 0 else 2;
    t.join();
    return first | second;
}
