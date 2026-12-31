//! Spawns that capture values with parts, one function per shape: a struct as a whole and one made at the spawn,
//! nested structs, optionals, error unions, slices, arrays, enums, packed structs, tagged unions, and tasks of
//! `Io.Group` and `Io.async`. The certificates have one rule for all of them (`Air2Lean/CertSpawn.lean`).
const std = @import("std");
const Thread = std.Thread;
const Io = std.Io;

const Job = struct { at: *u32, weight: u32 };

fn give(j: Job) void {
    j.at.* = j.weight;
}

/// The struct as the caller got it.
pub fn whole(j: Job) !void {
    const h = try Thread.spawn(.{}, give, .{j});
    h.join();
}

/// A struct made at the spawn.
pub fn made(p: *u32, v: u32) !void {
    const h = try Thread.spawn(.{}, give, .{Job{ .at = p, .weight = v +% 1 }});
    h.join();
}

/// One of two structs.
pub fn chosen(j: Job, p: *u32, own: bool) !void {
    const h = try Thread.spawn(.{}, give, .{if (own) j else Job{ .at = p, .weight = 7 }});
    h.join();
}

/// Two threads with two structs, the second read from memory.
pub fn both(j: Job, q: *const Job) !void {
    const a = try Thread.spawn(.{}, give, .{j});
    const b = try Thread.spawn(.{}, give, .{q.*});
    a.join();
    b.join();
}

/// A thread per turn of a loop.
pub fn many(j: Job, n: u32) !void {
    var i: u32 = 0;
    while (i < n) : (i += 1) {
        const h = try Thread.spawn(.{}, give, .{Job{ .at = j.at, .weight = i }});
        h.join();
    }
}

const Mode = enum(u8) { set, add, off };
const Flags = packed struct { on: bool, bits: u7 };
/// Structs in structs, with pointers at every depth, and a field of each kind.
const Order = struct { job: Job, back: struct { to: *u32, mode: Mode }, flags: Flags, limit: ?u32, parts: [2]u16 };

fn fill(o: Order, times: u32) void {
    if (!o.flags.on) return;
    o.back.to.* = switch (o.back.mode) {
        .set => o.job.weight,
        .add => o.job.weight +% times,
        .off => o.limit orelse o.parts[1],
    };
}

pub fn nested(o: Order, times: u32) !void {
    const h = try Thread.spawn(.{}, fill, .{ o, times });
    h.join();
}

pub fn nestedMade(j: Job, p: *u32, v: u32) !void {
    const h = try Thread.spawn(.{}, fill, .{ Order{
        .job = j,
        .back = .{ .to = p, .mode = .add },
        .flags = .{ .on = true, .bits = 3 },
        .limit = v,
        .parts = .{ 1, 2 },
    }, v });
    h.join();
}

fn maybe(p: ?*u32, j: ?Job, v: ?u32) void {
    if (p) |q| q.* = v orelse 0;
    if (j) |k| @atomicStore(u32, k.at, k.weight, .release);
}

/// The exact types of the worker's parameters, which the translator asks for.
inline fn maybeArgs(p: ?*u32, j: ?Job, v: ?u32) struct { ?*u32, ?Job, ?u32 } {
    return .{ p, j, v };
}

/// Optionals of a pointer, a struct and an integer.
pub fn optional(p: ?*u32, j: ?Job, v: ?u32) !void {
    const h = try Thread.spawn(.{}, maybe, .{ p, j, v });
    h.join();
}

pub fn optionalMade(j: Job, v: u32) !void {
    const h = try Thread.spawn(.{}, maybe, maybeArgs(j.at, j, v));
    h.join();
    const g = try Thread.spawn(.{}, maybe, maybeArgs(null, null, v));
    g.join();
}

fn settle(r: anyerror!u32, p: *u32) void {
    p.* = r catch 0;
}

/// An error union, of a value or of an error.
pub fn failed(r: anyerror!u32, p: *u32) !void {
    const h = try Thread.spawn(.{}, settle, .{ r, p });
    h.join();
}

const Span = struct { items: []u8, first: u8 };

fn mark(s: Span) void {
    if (s.items.len > 0) s.items[0] = s.first;
}

/// A slice in a struct.
pub fn span(items: []u8, v: u8) !void {
    const h = try Thread.spawn(.{}, mark, .{Span{ .items = items, .first = v }});
    h.join();
}

const Shape = union(enum) { none, size: u32, at: *u32 };
const Drawn = struct { shape: Shape, out: *u32 };

fn draw(s: Shape, p: *u32) void {
    switch (s) {
        .none => {},
        .size => |n| p.* = n,
        .at => |q| p.* = q.*,
    }
}

fn drawIn(d: Drawn) void {
    draw(d.shape, d.out);
}

/// A tagged union, alone and in a struct.
pub fn shape(s: Shape, p: *u32) !void {
    const h = try Thread.spawn(.{}, draw, .{ s, p });
    h.join();
}

pub fn shapeMade(v: u32, p: *u32) !void {
    const h = try Thread.spawn(.{}, draw, .{ Shape{ .size = v }, p });
    h.join();
}

pub fn shapeIn(d: Drawn) !void {
    const h = try Thread.spawn(.{}, drawIn, .{d});
    h.join();
}

/// A worker with a struct that spawns itself.
pub fn relay(j: Job) void {
    if (j.weight == 0) return;
    const h = Thread.spawn(.{}, relay, .{Job{ .at = j.at, .weight = j.weight - 1 }}) catch return;
    h.join();
    j.at.* +%= 1;
}

const has_group = @import("builtin").zig_version.minor >= 16;

/// Tasks of a group, which the caller can run itself.
pub fn task(io: Io, g: *Io.Group, j: Job, p: *u32) void {
    g.@"async"(io, give, .{j});
    g.@"async"(io, give, .{Job{ .at = p, .weight = 2 }});
}

pub fn taskShape(io: Io, g: *Io.Group, s: Shape, p: *u32) void {
    g.@"async"(io, draw, .{ s, p });
}

fn load(j: Job) u32 {
    return j.at.* +% j.weight;
}

fn sizeOf(s: Shape, d: u32) u32 {
    return switch (s) {
        .none => d,
        .size => |n| n,
        .at => |q| q.*,
    };
}

pub fn future(io: Io, j: Job) u32 {
    var f = io.@"async"(load, .{j});
    return f.@"await"(io);
}

pub fn futureMade(io: Io, p: *u32, v: u32) u32 {
    var f = io.@"async"(load, .{Job{ .at = p, .weight = v }});
    return f.@"await"(io);
}

pub fn futureShape(io: Io, s: Shape, v: u32) u32 {
    var f = io.@"async"(sizeOf, .{ s, v });
    return f.@"await"(io);
}

comptime {
    _ = &whole;
    _ = &made;
    _ = &chosen;
    _ = &both;
    _ = &many;
    _ = &nested;
    _ = &nestedMade;
    _ = &optional;
    _ = &optionalMade;
    _ = &failed;
    _ = &span;
    _ = &shape;
    _ = &shapeMade;
    _ = &shapeIn;
    _ = &relay;
    // `std.Io` has groups and futures since 0.16.0.
    if (has_group) {
        _ = &task;
        _ = &taskShape;
        _ = &future;
        _ = &futureMade;
        _ = &futureShape;
    }
}
