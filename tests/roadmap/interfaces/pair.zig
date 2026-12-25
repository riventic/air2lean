//! A struct without padding, from `create` to `destroy`, through any allocator: every byte of its
//! grant is in a field, so nothing of the grant is left beside the fields but the allocator's own
//! facts (docs/interfaces.md, `FAllocInv.fieldsRest`).

const std = @import("std");

pub const Pair = struct { a: u32, b: u32 };

/// A new pair.
pub fn make(al: std.mem.Allocator, x: u32, y: u32) !*Pair {
    const p = try al.create(Pair);
    p.* = .{ .a = x, .b = y };
    return p;
}

/// Uses the fields only.
pub fn swap(p: *Pair) void {
    const t = p.a;
    p.a = p.b;
    p.b = t;
}

/// The pair's second field; its memory goes back.
pub fn take(al: std.mem.Allocator, p: *Pair) u32 {
    const r = p.b;
    al.destroy(p);
    return r;
}

/// The whole life of a pair.
pub fn first(al: std.mem.Allocator, x: u32, y: u32) !u32 {
    const p = try make(al, x, y);
    swap(p);
    return take(al, p);
}

comptime {
    _ = &make;
    _ = &swap;
    _ = &take;
    _ = &first;
}
