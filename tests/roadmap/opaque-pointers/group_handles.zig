//! The bytes of a `std.Io.Group` (check.sh; `Io` is Zig 0.16.0 and later): the rows of
//! docs/architecture-audit/2026-11-26-std-model-handles.md. The hand-written model keeps a
//! group's tasks outside the group and never writes it; natively `Io.Threaded` stores its record
//! in `token` and uses `state`. So the group is a model handle (`Zig.IoGroup`): a field of its
//! value is rejected, and every other view of its bytes is `.unspecified` in the model, never a
//! value. The controls use the group through its API only.
const std = @import("std");
const Io = std.Io;

fn task(out: *u32) void {
    out.* = 7;
}

// (b) The null test of `token`: natively `true` while a task is pending.
pub fn hasToken(io: Io) bool {
    var out: u32 = 0;
    var g: Io.Group = .init;
    g.async(io, task, .{&out});
    const p = g.token.load(.monotonic) != null;
    g.await(io) catch {};
    return p;
}

// (c) The integer of `token`: natively an address.
pub fn tokenInt(io: Io) usize {
    var out: u32 = 0;
    var g: Io.Group = .init;
    g.async(io, task, .{&out});
    const p = @intFromPtr(g.token.load(.monotonic));
    g.await(io) catch {};
    return p +% 1;
}

// (a) A dereference of `token`: natively the first word of `Io.Threaded`'s record.
pub fn peekGroup(io: Io) u64 {
    var out: u32 = 0;
    var g: Io.Group = .init;
    g.async(io, task, .{&out});
    const t = g.token.load(.monotonic);
    const w = @as(*u64, @ptrCast(@alignCast(t.?))).*;
    g.await(io) catch {};
    return w;
}

// `state: usize`: natively the implementation's word.
pub fn stateWord(io: Io) usize {
    var out: u32 = 0;
    var g: Io.Group = .init;
    g.async(io, task, .{&out});
    const s = g.state;
    g.await(io) catch {};
    return s;
}

// A field of a copy of the group: a field of the handle's value.
pub fn copyField(io: Io) usize {
    var out: u32 = 0;
    var g: Io.Group = .init;
    g.async(io, task, .{&out});
    const g2 = g;
    g.await(io) catch {};
    return g2.state;
}

// A pointer cast of the group.
pub fn castWords(io: Io) usize {
    var out: u32 = 0;
    var g: Io.Group = .init;
    g.async(io, task, .{&out});
    const s = @as(*const [2]usize, @ptrCast(&g))[0];
    g.await(io) catch {};
    return s;
}

// Through `*anyopaque`.
pub fn viaOpaque(io: Io) usize {
    var out: u32 = 0;
    var g: Io.Group = .init;
    g.async(io, task, .{&out});
    const o: *anyopaque = &g;
    const s = @as(*const usize, @ptrCast(@alignCast(o))).*;
    g.await(io) catch {};
    return s;
}

// The group's bytes (`std.mem.asBytes(&g)` is this cast).
pub fn asBytes(io: Io) u8 {
    var out: u32 = 0;
    var g: Io.Group = .init;
    g.async(io, task, .{&out});
    const s = @as(*const [@sizeOf(Io.Group)]u8, @ptrCast(&g))[0];
    g.await(io) catch {};
    return s;
}

// Through the group's address as an integer.
pub fn viaInt(io: Io) usize {
    var out: u32 = 0;
    var g: Io.Group = .init;
    g.async(io, task, .{&out});
    const s = @as(*const usize, @ptrFromInt(@intFromPtr(&g))).*;
    g.await(io) catch {};
    return s;
}

const W = struct { n: u64, g: Io.Group };

// From a neighbouring field, by pointer arithmetic: neither the field nor the type is named.
pub fn sibling(io: Io) u64 {
    var out: u32 = 0;
    var w: W = .{ .n = 1, .g = .init };
    w.g.async(io, task, .{&out});
    const p: [*]u64 = @ptrCast(&w.n);
    const s = p[1];
    w.g.await(io) catch {};
    return s;
}

// From a neighbouring field, through its address.
pub fn siblingInt(io: Io) u64 {
    var out: u32 = 0;
    var w: W = .{ .n = 1, .g = .init };
    w.g.async(io, task, .{&out});
    const s = @as(*const u64, @ptrFromInt(@intFromPtr(&w.n) + 8)).*;
    w.g.await(io) catch {};
    return s;
}

const busy: Io.Group = .{ .token = .init(null), .state = 1 };

// A constant of the group other than `Io.Group.init`.
pub fn otherConstant(io: Io) u32 {
    var out: u32 = 0;
    var g: Io.Group = busy;
    g.async(io, task, .{&out});
    g.await(io) catch {};
    return out;
}

// Control: the group's API only.
pub fn control(io: Io) u32 {
    var out: u32 = 0;
    var g: Io.Group = .init;
    g.async(io, task, .{&out});
    g.await(io) catch {};
    return out;
}

const Holder = struct { n: u32, g: Io.Group };

// Control: a group inside a user struct, next to a field that the program reads.
pub fn controlNested(io: Io) u32 {
    var out: u32 = 0;
    var h: Holder = .{ .n = 3, .g = .init };
    h.g.async(io, task, .{&out});
    h.g.await(io) catch {};
    return out + h.n;
}

fn run(g: *Io.Group, io: Io, out: *u32) void {
    g.async(io, task, .{out});
}

// Control: the group passed on to a user function.
pub fn controlPass(io: Io) u32 {
    var out: u32 = 0;
    var g: Io.Group = .init;
    run(&g, io, &out);
    g.await(io) catch {};
    return out;
}

var shared: Io.Group = .init;

// Control: a group that is a global (`Io.Group.init` as a global's initializer).
pub fn controlGlobal(io: Io) u32 {
    var out: u32 = 0;
    shared.async(io, task, .{&out});
    shared.await(io) catch {};
    return out;
}

comptime {
    _ = &controlGlobal;
    _ = &hasToken;
    _ = &tokenInt;
    _ = &peekGroup;
    _ = &stateWord;
    _ = &copyField;
    _ = &castWords;
    _ = &viaOpaque;
    _ = &asBytes;
    _ = &viaInt;
    _ = &sibling;
    _ = &siblingInt;
    _ = &otherConstant;
    _ = &control;
    _ = &controlNested;
    _ = &controlPass;
}
