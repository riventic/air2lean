//! The environment of the open lists translation in the differential test (tests/diff/Diff.lean
//! `runLists`): the harness's `TestAllocator` (test_allocator.zig), translated with the page
//! allocator behind it (`--allocator-model translated`, tests/diff/ListsEnvironment.lean).
//!
//! `alloc`, `remap` and `free` call the vtable entry they are given, so the translation's own
//! dispatch finds the function of a pointer. `init` and `live` are what tests/diff/lists/harness.zig
//! does with a `TestAllocator` before and after the call.

const std = @import("std");
const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;
const TestAllocator = @import("test_allocator.zig").TestAllocator;

pub fn init(
    self: *TestAllocator,
    fail_at: ?usize,
    failures: []const usize,
    request_cap: usize,
    oracle: []const TestAllocator.OracleRule,
    budget: ?usize,
) Allocator {
    self.* = .{
        .fail_at = fail_at,
        .failures = failures,
        .request_cap = request_cap,
        .oracle = oracle,
        .budget = budget,
    };
    return self.allocator();
}

pub fn live(self: *const TestAllocator) usize {
    return self.live.items.len;
}

pub fn alloc(
    f: *const fn (*anyopaque, usize, Alignment, usize) ?[*]u8,
    ctx: *anyopaque,
    len: usize,
    alignment: Alignment,
    ret_addr: usize,
) ?[*]u8 {
    return f(ctx, len, alignment, ret_addr);
}

pub fn remap(
    f: *const fn (*anyopaque, []u8, Alignment, usize, usize) ?[*]u8,
    ctx: *anyopaque,
    memory: []u8,
    alignment: Alignment,
    new_len: usize,
    ret_addr: usize,
) ?[*]u8 {
    return f(ctx, memory, alignment, new_len, ret_addr);
}

pub fn free(
    f: *const fn (*anyopaque, []u8, Alignment, usize) void,
    ctx: *anyopaque,
    memory: []u8,
    alignment: Alignment,
    ret_addr: usize,
) void {
    f(ctx, memory, alignment, ret_addr);
}

comptime {
    _ = &init;
    _ = &live;
    _ = &alloc;
    _ = &remap;
    _ = &free;
}
