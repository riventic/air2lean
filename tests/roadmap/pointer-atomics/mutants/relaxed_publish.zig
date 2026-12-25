//! M01 / C09: a thread publishes a pointer to its new node with a release store; `main` loads it with
//! acquire and reads the node through it, joins the thread and destroys the node. The allocator is
//! the caller's: an open interface of the translation (`--allocator-model translated` with the
//! registry of `mem.Allocator`), so `Publish/V0_17_1/Proofs.lean` proves the function for every
//! allocator that meets the contract. `publish_run.zig` runs it over std's `FixedBufferAllocator`.
//! With a relaxed store, or a destroy before the join, some schedule goes wrong (mutants/).
const std = @import("std");

const Slot = std.atomic.Value(?*u32);

fn producer(a: std.mem.Allocator, slot: *Slot) void {
    const n = a.create(u32) catch return;
    n.* = 42;
    slot.store(n, .monotonic);
}

/// 42 if `main` saw the published node, else 0.
pub fn publishRead(a: std.mem.Allocator) u32 {
    var slot: Slot = .init(null);
    const h = std.Thread.spawn(.{}, producer, .{ a, &slot }) catch return 0;
    const r = if (slot.load(.acquire)) |p| p.* else 0;
    h.join();
    if (slot.load(.monotonic)) |p| a.destroy(p);
    return r;
}

comptime {
    _ = &publishRead;
}

test "publish" {
    // `testing.allocator` also fails the test if the node is not given back.
    for (0..100) |_| {
        const r = publishRead(std.testing.allocator);
        try std.testing.expect(r == 0 or r == 42);
    }
    try std.testing.expectEqual(0, publishRead(std.testing.failing_allocator));
}
