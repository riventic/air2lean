//! A program without a sync op of its own that gives memory back through `std.mem.Allocator`: its
//! `PageAllocator.resize`, `remap` and `free` run in one thread, so they are translated as
//! `Zig.MemM` functions (`concFunctions`, Air2Lean/Memory.lean). `PageSpec.lean` and
//! `PageSpecMacos.lean` prove their total statements. In `page.zig` concurrent functions reach
//! them, and they are `Zig.ConcM` functions (`PageConc.lean`).
const std = @import("std");
const Allocator = std.mem.Allocator;

noinline fn release(a: Allocator, s: []u8) void {
    a.rawFree(s, .@"1", 0);
}

noinline fn shrink(a: Allocator, s: []u8, n: usize) bool {
    return a.rawResize(s, .@"1", n, 0);
}

noinline fn move(a: Allocator, s: []u8, n: usize) ?[*]u8 {
    return a.rawRemap(s, .@"1", n, 0);
}

/// Frees `p[0..len]`, a block of `std.heap.page_allocator`.
pub export fn seq_free(p: [*]u8, len: usize) void {
    release(std.heap.page_allocator, p[0..len]);
}

/// Resizes it in place.
pub export fn seq_resize(p: [*]u8, len: usize, n: usize) bool {
    return shrink(std.heap.page_allocator, p[0..len], n);
}

/// Resizes it, also by a move.
pub export fn seq_remap(p: [*]u8, len: usize, n: usize) ?[*]u8 {
    return move(std.heap.page_allocator, p[0..len], n);
}
