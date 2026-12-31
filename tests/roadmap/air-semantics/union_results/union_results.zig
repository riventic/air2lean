//! Tagged unions that a called function gives, alone and in an optional or error union, and those that are the payload
//! of another value (`Air2Lean/SemDefined.lean`). `union_certificates.py` elaborates the certificates.
const std = @import("std");

const E = error{ Bad, Other };
const Side = union(enum) { left: u32, right: u32, none };
const Pair = struct { a: u16, b: u16 };
const Event = union(enum) { count: u64, pair: Pair, code: E, none };
const Outer = union(enum) { side: Side, id: u16 };
const Deep = union(enum) { outer: Outer, some: ?Side, tried: anyerror!Side, no };
const Held = struct { id: u32, side: Side };

// The callees.
pub noinline fn make(v: u32) Side {
    return if (v > 7) .{ .left = v } else .none;
}
pub noinline fn pick(a: Side, b: Side, second: bool) Side {
    return if (second) b else a;
}
pub noinline fn maybe(v: u32) ?Side {
    return if (v == 0) null else .{ .right = v };
}
pub noinline fn tried(v: u32) E!Side {
    if (v == 0) return error.Bad;
    return .{ .left = v };
}
pub noinline fn both(v: u32) E!?Side {
    if (v == 0) return error.Other;
    return if (v == 1) null else .{ .left = v };
}
pub noinline fn event(v: u64) Event {
    return switch (v & 3) {
        0 => .{ .count = v },
        1 => .{ .pair = .{ .a = 1, .b = 2 } },
        2 => .{ .code = error.Bad },
        else => .none,
    };
}
pub noinline fn outer(v: u32) Outer {
    return if (v > 9) .{ .side = make(v) } else .{ .id = 3 };
}
pub noinline fn held(v: u32) Held {
    return .{ .id = v, .side = make(v) };
}
/// In memory.
pub noinline fn loaded(p: *const Side) Side {
    return p.*;
}
pub noinline fn stored(p: *u32, v: u32) Side {
    p.* = v;
    return .{ .right = v };
}
/// Through another call.
pub noinline fn again(p: *const Side, v: u32) Side {
    return pick(loaded(p), make(v), v > 3);
}
/// With a stop.
pub noinline fn shared(p: *std.atomic.Value(u32)) Side {
    const v = p.load(.acquire);
    return if (v == 0) .none else .{ .left = v };
}
pub noinline fn sharedMaybe(p: *std.atomic.Value(u32)) ?Side {
    const v = p.load(.acquire);
    return if (v == 0) null else .{ .left = v };
}

fn value(s: Side) u32 {
    return switch (s) {
        .left => |v| v,
        .right => |v| v +% 1,
        .none => 0,
    };
}

// The callers.
pub fn useMake(v: u32) u32 {
    return switch (make(v)) {
        .left => |x| x,
        .right => 1,
        .none => 2,
    };
}
pub fn passOn(v: u32) u32 {
    return value(pick(make(v), .{ .right = v }, v > 100));
}
pub fn useMaybe(v: u32) u32 {
    const s = maybe(v) orelse return 5;
    return switch (s) {
        .left => |x| x,
        .right => |x| x +% 2,
        .none => 2,
    };
}
pub fn useTried(v: u32) E!u32 {
    const s = try tried(v);
    return if (s == .left) s.left else 0;
}
pub fn caught(v: u32) u32 {
    const s = tried(v) catch Side{ .right = 4 };
    return value(s);
}
pub fn useBoth(v: u32) E!u32 {
    const s = (try both(v)) orelse return 9;
    return value(s);
}
pub fn useEvent(v: u64) u64 {
    return switch (event(v)) {
        .count => |c| c,
        .pair => |p| p.a,
        .code => 1,
        .none => 0,
    };
}
pub fn useOuter(v: u32) u32 {
    return switch (outer(v)) {
        .side => |s| value(s),
        .id => |i| i,
    };
}
pub fn useHeld(v: u32) u32 {
    const h = held(v);
    return value(h.side) +% h.id;
}
pub fn useLoaded(p: *const Side, q: *u32) u32 {
    const s = loaded(p);
    const t = stored(q, 8);
    return value(s) +% value(t);
}
pub fn useAgain(p: *const Side) u32 {
    return value(again(p, 4));
}
pub fn store(p: *Side, v: u32) void {
    p.* = make(v);
}
/// The payload of a payload.
pub fn deep(d: Deep) u32 {
    return switch (d) {
        .outer => |o| switch (o) {
            .side => |s| value(s),
            .id => |i| i,
        },
        .some => |s| value(s orelse return 6),
        .tried => |s| value(s catch return 7),
        .no => 0,
    };
}
/// Called in a loop.
pub fn looped(n: u32) u32 {
    var sum: u32 = 0;
    var i: u32 = 0;
    while (i < n) : (i += 1) {
        switch (make(i)) {
            .left => |v| sum +%= v,
            else => sum +%= 1,
        }
    }
    return sum;
}
/// An item of an array behind a pointer.
pub fn itemAt(p: *const [3]Side, i: usize) u32 {
    return value(p[i]);
}
pub fn itemOf(s: []const Side, p: *u32) u32 {
    p.* = 1;
    return value(s[0]);
}
/// Concurrent callers.
pub fn useShared(p: *std.atomic.Value(u32)) u32 {
    return switch (shared(p)) {
        .left => |v| v,
        else => 0,
    };
}
pub fn useSharedMaybe(p: *std.atomic.Value(u32), q: *const Side) u32 {
    const s = sharedMaybe(p) orelse loaded(q);
    p.store(1, .release);
    return if (s == .left) s.left else value(make(4));
}

// Outside.
/// The result of a loop.
pub noinline fn found(n: u32) Side {
    var i: u32 = 0;
    while (i < n) : (i += 1) if (i & 5 == 4) return .{ .left = i };
    return .none;
}
pub fn useFound(n: u32) bool {
    return found(n) == .left;
}
/// A call of itself.
pub noinline fn down(n: u32) Side {
    if (n == 0) return .none;
    return switch (down(n - 1)) {
        .none => .{ .left = n },
        else => |s| s,
    };
}
pub fn useDown(n: u32) bool {
    return down(n) == .left;
}

comptime {
    _ = &make;
    _ = &pick;
    _ = &maybe;
    _ = &tried;
    _ = &both;
    _ = &event;
    _ = &outer;
    _ = &held;
    _ = &loaded;
    _ = &stored;
    _ = &again;
    _ = &shared;
    _ = &sharedMaybe;
    _ = &useMake;
    _ = &passOn;
    _ = &useMaybe;
    _ = &useTried;
    _ = &caught;
    _ = &useBoth;
    _ = &useEvent;
    _ = &useOuter;
    _ = &useHeld;
    _ = &useLoaded;
    _ = &useAgain;
    _ = &store;
    _ = &deep;
    _ = &looped;
    _ = &itemAt;
    _ = &itemOf;
    _ = &useShared;
    _ = &useSharedMaybe;
    _ = &found;
    _ = &useFound;
    _ = &down;
    _ = &useDown;
}
