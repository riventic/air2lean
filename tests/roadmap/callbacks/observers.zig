//! P09 fixture: loops over items that call through a function pointer with a contract, in the
//! shapes that the invariant of a replayed loop covers (`Callbacks/ObserverProofs.lean`), and two
//! that it refuses.

/// A callback implemented outside the program: bound to a registry contract (E02).
extern fn ext_visit(ctx: *u32, x: u32) callconv(.c) bool;

pub const Visitor = *const fn (*u32, u32) callconv(.c) bool;

/// A vtable: one function-pointer field.
pub const Ops = struct { visit: Visitor };

fn sumVisit(ctx: *u32, x: u32) callconv(.c) bool {
    ctx.* +%= x;
    return true;
}

const ext_ops: Ops = .{ .visit = &ext_visit };
const sum_ops: Ops = .{ .visit = &sumVisit };

/// The exit carries the place at which the callback asked to stop.
pub fn firstRefused(xs: []const u32, ctx: *u32, cb: Visitor) usize {
    for (xs, 0..) |x, i| {
        if (!cb(ctx, x)) return i;
    }
    return xs.len;
}

/// Two calls in an iteration, each with an exit at its answer.
pub fn both(xs: []const u32, ys: []const u32, ctx: *u32, cb: Visitor) bool {
    var i: usize = 0;
    while (i < xs.len) : (i += 1) {
        if (!cb(ctx, xs[i])) return false;
        if (!cb(ctx, ys[i])) return false;
    }
    return true;
}

/// The function pointer is loaded again at every item.
pub fn reloaded(ops: *const Ops, xs: []const u32, ctx: *u32) bool {
    for (xs) |x| {
        if (!ops.visit(ctx, x)) return false;
    }
    return true;
}

/// The answer is ignored: refused for a callback that may ask to stop.
pub fn ignores(xs: []const u32, ctx: *u32, cb: Visitor) void {
    for (xs) |x| {
        _ = cb(ctx, x);
    }
}

/// The loop writes a block of its own: refused, no contract allows that write.
pub fn counts(xs: []const u32, ctx: *u32, cb: Visitor, seen: *u32) bool {
    for (xs) |x| {
        seen.* +%= 1;
        if (!cb(ctx, x)) return false;
    }
    return true;
}

/// Each vtable's callback is a target of the calls above.
pub fn overBoth(xs: []const u32, ctx: *u32) bool {
    return reloaded(&ext_ops, xs, ctx) and reloaded(&sum_ops, xs, ctx);
}

comptime {
    _ = &firstRefused;
    _ = &both;
    _ = &reloaded;
    _ = &ignores;
    _ = &counts;
    _ = &overBoth;
}
