//! Architecture audit (models, area 5): the two properties in which the hand-written allocator
//! model differed from real std allocators (docs/architecture-audit/models.md, D-ALLOC-ALIAS and
//! D-ALLOC-REMAP). Each probe is a client of an arbitrary `std.mem.Allocator`, run over concrete
//! std allocators. `check.sh` translates the probes with those allocators' own code and requires
//! the native results.
const std = @import("std");

/// Caller-visible memory that backs a FixedBufferAllocator.
var arena_bytes: [16]u8 = [_]u8{0} ** 16;

/// D-ALLOC-ALIAS: an allocator that hands out caller-visible memory shows the client's write
/// there (42); one with memory of its own leaves `arena_bytes` alone (0).
fn alias(a: std.mem.Allocator) !u8 {
    arena_bytes[0] = 0;
    const p = try a.create(u8);
    p.* = 42;
    const seen = arena_bytes[0];
    a.destroy(p);
    return seen;
}

/// D-ALLOC-REMAP: 1 when `remap` shrinks a one-page `[]u32` in place.
fn remap(a: std.mem.Allocator) !u32 {
    const s = try a.alloc(u32, 1024);
    if (a.remap(s, 512)) |t| {
        a.free(t);
        return 1;
    }
    a.free(s);
    return 0;
}

pub fn aliasFixedBuffer() !u8 {
    var fba = std.heap.FixedBufferAllocator.init(&arena_bytes);
    return alias(fba.allocator());
}

pub fn aliasPage() !u8 {
    return alias(std.heap.page_allocator);
}

pub fn remapFixedBuffer() !u32 {
    var fba = std.heap.FixedBufferAllocator.init(&arena_bytes);
    return remap(fba.allocator());
}

pub fn remapPage() !u32 {
    return remap(std.heap.page_allocator);
}

pub fn remapArena() !u32 {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    return remap(arena.allocator());
}

comptime {
    _ = &aliasFixedBuffer;
    _ = &aliasPage;
    _ = &remapFixedBuffer;
    _ = &remapPage;
    _ = &remapArena;
}
