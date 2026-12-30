//! Calls of an environment's functions with every kind of value (V02, docs/air-semantics.md): the vtable's function
//! types are open (`registry.json`), so a certificate holds for every environment.

const std = @import("std");

const Pair = struct { a: u32, b: u16 };
const Mode = enum(u8) { off, on, auto };
const Flags = packed struct(u16) { low: u5, set: bool, high: u10 };
const Err = error{ Closed, Full };
const Nested = struct { event: Event, mode: Mode };
const Event = union(enum) { none, count: u32, pair: Pair };

pub const VTable = struct {
    pair: *const fn (*anyopaque, Pair) Pair,
    maybe: *const fn (*anyopaque, ?u32) ?u32,
    fallible: *const fn (*anyopaque, u32) Err!u32,
    check: *const fn (*anyopaque, Mode) Err!void,
    any: *const fn (*anyopaque, Flags) anyerror!Mode,
    slice: *const fn (*anyopaque, []const u8, [2]u16) []const u8,
    event: *const fn (*anyopaque, Event) bool,
    nested: *const fn (*anyopaque, Nested) ?Pair,
    report: *const fn (*anyopaque, Err, anyerror) void,
    scalars: *const fn (*anyopaque, f64, bool, ?*u32, @Vector(4, u16)) ?*u32,
    join: *const fn (*anyopaque, std.Thread) void,
};

fn pair(ctx: *anyopaque, t: *const VTable, p: Pair) Pair {
    return t.pair(ctx, p);
}
fn field(ctx: *anyopaque, t: *const VTable, x: u32) u16 {
    return t.pair(ctx, .{ .a = x, .b = 7 }).b;
}
fn maybe(ctx: *anyopaque, t: *const VTable, x: ?u32) u32 {
    return t.maybe(ctx, x) orelse 9;
}
fn fallible(ctx: *anyopaque, t: *const VTable, x: u32) Err!u32 {
    return try t.fallible(ctx, x) ^ 1;
}
fn check(ctx: *anyopaque, t: *const VTable, m: Mode) Err!void {
    return t.check(ctx, m);
}
fn checked(ctx: *anyopaque, t: *const VTable) bool {
    t.check(ctx, .auto) catch return false;
    return true;
}
fn any(ctx: *anyopaque, t: *const VTable, f: Flags) anyerror!Mode {
    return t.any(ctx, f);
}
fn slice(ctx: *anyopaque, t: *const VTable, s: []const u8, a: [2]u16) usize {
    return t.slice(ctx, s, a).len;
}
fn event(ctx: *anyopaque, t: *const VTable, e: Event) bool {
    return t.event(ctx, e);
}
fn count(ctx: *anyopaque, t: *const VTable, n: u32) bool {
    return t.event(ctx, .{ .count = n });
}
fn nested(ctx: *anyopaque, t: *const VTable, n: Nested) ?Pair {
    return t.nested(ctx, n);
}
fn report(ctx: *anyopaque, t: *const VTable, e: Err, a: anyerror) void {
    t.report(ctx, e, a);
}
fn scalars(ctx: *anyopaque, t: *const VTable, x: f64, b: bool, p: ?*u32, v: @Vector(4, u16)) bool {
    return t.scalars(ctx, x, b, p, v) != null;
}
fn join(ctx: *anyopaque, t: *const VTable, h: std.Thread) void {
    t.join(ctx, h);
}

comptime {
    _ = &pair;
    _ = &field;
    _ = &maybe;
    _ = &fallible;
    _ = &check;
    _ = &checked;
    _ = &any;
    // A slice parameter is outside the certificates of a 32-bit target, and so is then every function here: the
    // environment can call each of them.
    if (@sizeOf(usize) == 8) _ = &slice;
    _ = &event;
    _ = &count;
    _ = &nested;
    _ = &report;
    _ = &scalars;
    // No threads at the 32-bit target, `wasm32-freestanding`.
    if (@sizeOf(usize) == 8) _ = &join;
}
