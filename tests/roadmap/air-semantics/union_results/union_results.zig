//! Tagged unions that a called function gives, alone and in an optional or error union, and those that are the payload
//! of another value (`Air2Lean/SemDefined.lean`). `union_certificates.py` elaborates the certificates.
const std = @import("std");

const E = error{ Bad, Other };
const Side = union(enum) { left: u32, right: u32, none };
const Pair = struct { a: u16, b: u16 };
const Event = union(enum) { count: u64, pair: Pair, none };
const Outer = union(enum) { side: Side, id: u16 };
const Deep = union(enum) { outer: Outer, some: ?Side, tried: anyerror!Side, no };
const Held = struct { id: u32, side: Side };

// The callees. A union that a function makes in its result location is a local in memory for one side only
// (`placed`), so these make it as a value first.
pub noinline fn make(v: u32) Side {
    const a = Side{ .left = v };
    const b: Side = .none;
    return pick(a, b, v < 7);
}
pub noinline fn pick(a: Side, b: Side, second: bool) Side {
    return if (second) b else a;
}
pub noinline fn maybe(v: u32) ?Side {
    const s = Side{ .right = v };
    if (v == 0) return null;
    return s;
}
pub noinline fn tried(v: u32) E!Side {
    const s = Side{ .left = v };
    if (v == 0) return error.Bad;
    return s;
}
pub noinline fn both(v: u32) E!?Side {
    const s: ?Side = Side{ .left = v };
    if (v == 0) return error.Other;
    if (v == 1) return null;
    return s;
}
pub noinline fn event(v: u64) Event {
    const a = Event{ .count = v };
    const b = Event{ .pair = .{ .a = 1, .b = 2 } };
    return if (v & 1 == 0) a else b;
}
pub noinline fn outer(v: u32) Outer {
    const a = Outer{ .side = make(v) };
    const b = Outer{ .id = 3 };
    return if (v > 9) a else b;
}
pub noinline fn held(v: u32) Held {
    const s = make(v);
    const h = Held{ .id = v, .side = s };
    return h;
}
/// In memory.
pub noinline fn loaded(p: *const Side) Side {
    return p.*;
}
pub noinline fn stored(p: *u32, v: u32) Side {
    p.* = v;
    const s = Side{ .right = v };
    return s;
}
/// Through another call.
pub noinline fn again(p: *const Side, v: u32) Side {
    return pick(loaded(p), make(v), v > 3);
}
/// With a stop.
pub noinline fn shared(p: *std.atomic.Value(u32)) Side {
    const s = Side{ .left = p.load(.acquire) };
    return s;
}
pub noinline fn sharedMaybe(p: *std.atomic.Value(u32)) ?Side {
    const v = p.load(.acquire);
    const s = Side{ .left = v };
    if (v == 0) return null;
    return s;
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
/// Without memory, the items are a view: with a loop, with a call that gets the slice, and recursive.
pub noinline fn total(s: []const Side) u32 {
    var sum: u32 = 0;
    for (s) |x| sum +%= if (x == .left) x.left else 1;
    return sum;
}
pub fn twice(s: []const Side) u32 {
    return if (s.len == 0) 0 else total(s) +% @intFromBool(s[0] == .right);
}
pub noinline fn from(s: []const Side, i: usize) u32 {
    return if (i >= s.len) 0 else switch (s[i]) {
        .left, .right => |v| v,
        .none => from(s, i +% 1),
    };
}
/// The items as arguments: with a loop, and recursive.
pub fn summed(s: []const Side) u32 {
    var sum: u32 = 0;
    for (s) |x| sum +%= value(x);
    return sum;
}
pub noinline fn search(s: []const Side, i: usize) u32 {
    return if (i >= s.len) 0 else if (value(s[i]) != 0) value(s[i]) else search(s, i +% 1);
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
/// A callee with a loop.
pub noinline fn found(n: u32) Side {
    var i: u32 = 0;
    while (i & 5 != 4) i +%= n;
    const s = Side{ .left = i };
    return s;
}
pub fn useFound(n: u32) bool {
    return found(n) == .left;
}
/// A call of itself.
pub noinline fn down(n: u32) Side {
    const s = Side{ .left = n };
    if (n < 2) return s;
    return down(n - 2);
}
/// A callee with a slice parameter.
pub noinline fn sized(s: []const u32) Side {
    const r = Side{ .left = s[0] };
    return r;
}
pub fn useSized(s: []const u32) bool {
    return sized(s) == .left;
}
/// A union made in the result location.
pub noinline fn placed(v: u32) Side {
    return if (v > 7) .{ .left = v } else .none;
}
/// The state of a loop.
pub fn turned(n: u32) bool {
    var s = make(n);
    var i: u32 = 0;
    while (i < n) : (i += 1) s = pick(s, .none, i > 3);
    return s == .none;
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
    _ = &total;
    _ = &twice;
    _ = &from;
    _ = &summed;
    _ = &search;
    _ = &useShared;
    _ = &useSharedMaybe;
    _ = &found;
    _ = &useFound;
    _ = &down;
    _ = &sized;
    _ = &useSized;
    _ = &placed;
    _ = &turned;
    _ = &useDown;
}
