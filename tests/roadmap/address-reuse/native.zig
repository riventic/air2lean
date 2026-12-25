//! Native witness for `Schedules.lean`: the client `reuse` for `mmap`/`munmap` and
//! `malloc`/`free`, a bounded number of rounds. The model without a stop before the allocation
//! excluded "same address" for both.
//!
//!     zig run -OReleaseFast -lc tests/roadmap/address-reuse/native.zig
//!
//! A result that a run does not show is no refutation: the schedule is the operating system's.
const std = @import("std");

const runs = 50_000;
/// Turns that `main` waits for the flag before it gives up, so that every round ends.
const patience = 2_000;
const Flag = std.atomic.Value(u32);

fn seen(x: *Flag) bool {
    for (0..patience) |_| {
        if (x.load(.acquire) == 1) return true;
        std.atomic.spinLoopHint();
    }
    return false;
}

const Mmap = struct {
    const Block = []align(std.heap.page_size_min) u8;
    fn alloc() !Block {
        return std.posix.mmap(null, std.heap.page_size_min, .{ .READ = true, .WRITE = true }, .{ .TYPE = .PRIVATE, .ANONYMOUS = true }, -1, 0);
    }
    fn free(b: Block) void {
        std.posix.munmap(b);
    }
    fn address(b: Block) usize {
        return @intFromPtr(b.ptr);
    }
};

const Malloc = struct {
    const Block = *anyopaque;
    fn alloc() !Block {
        return std.c.malloc(8) orelse error.OutOfMemory;
    }
    fn free(b: Block) void {
        std.c.free(b);
    }
    fn address(b: Block) usize {
        return @intFromPtr(b);
    }
};

fn worker(comptime H: type, x: *Flag, q: usize, same: *bool) void {
    x.store(1, .release);
    const p = H.alloc() catch return;
    same.* = H.address(p) == q;
    H.free(p);
}

/// Counts the rounds in which `main` saw the flag: `other` and `same` address.
fn reuse(comptime H: type, name: []const u8) !void {
    var other: usize = 0;
    var same: usize = 0;
    for (0..runs) |_| {
        var x: Flag = .init(0);
        var r = false;
        const q = try H.alloc();
        const t = try std.Thread.spawn(.{}, worker, .{ H, &x, H.address(q), &r });
        const s = seen(&x);
        H.free(q);
        t.join();
        if (s and r) same += 1;
        if (s and !r) other += 1;
    }
    std.debug.print("{s}: other address {d}, same address {d}\n", .{ name, other, same });
}

pub fn main() !void {
    try reuse(Mmap, "mmap");
    try reuse(Malloc, "malloc");
}
