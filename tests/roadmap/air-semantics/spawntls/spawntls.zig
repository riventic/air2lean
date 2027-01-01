//! Children of every kind in a program with a `threadlocal` global: each makes its own instance first
//! (`Sem.threadStorage`). The tasks of `std.Io` do not use it, as the translator demands (docs/generated-code.md).
//! `plain` and `captured` are also names of the certificates' library, which must not mean the functions here. spawn_certificates.py checks the certificates.
const std = @import("std");
const Thread = std.Thread;
const Io = std.Io;

threadlocal var count: u32 = 5;

const Job = struct { at: *u32, weight: u32 };
const Shape = union(enum) { none, size: u32 };

fn bump(p: *u32, v: u32) void {
    count +%= v;
    p.* = count;
}

fn give(j: Job) void {
    bump(j.at, j.weight);
}

fn draw(s: Shape, p: *u32) void {
    switch (s) {
        .none => {},
        .size => |n| bump(p, n),
    }
}

pub fn plain(p: *u32, v: u32) !void {
    const h = try Thread.spawn(.{}, bump, .{ p, v });
    h.join();
}

pub fn captured(j: Job) !void {
    const h = try Thread.spawn(.{}, give, .{j});
    h.join();
}

pub fn shape(s: Shape, p: *u32) !void {
    const h = try Thread.spawn(.{}, draw, .{ s, p });
    h.join();
}

fn put(j: Job) void {
    j.at.* = j.weight;
}

fn putShape(s: Shape, p: *u32) void {
    switch (s) {
        .none => {},
        .size => |n| p.* = n,
    }
}

pub fn task(io: Io, g: *Io.Group, j: Job, s: Shape) void {
    g.@"async"(io, put, .{j});
    g.@"async"(io, putShape, .{ s, j.at });
}

fn next(j: Job) u32 {
    return j.weight +% 1;
}

fn sizeOf(s: Shape, d: u32) u32 {
    return switch (s) {
        .none => d,
        .size => |n| n,
    };
}

pub fn future(io: Io, j: Job) u32 {
    var f = io.@"async"(next, .{j});
    return f.@"await"(io);
}

pub fn futureShape(io: Io, s: Shape, v: u32) u32 {
    var f = io.@"async"(sizeOf, .{ s, v });
    return f.@"await"(io);
}

comptime {
    _ = &plain;
    _ = &captured;
    _ = &shape;
    // `std.Io` has groups and futures since 0.16.0.
    if (@import("builtin").zig_version.minor >= 16) {
        _ = &task;
        _ = &future;
        _ = &futureShape;
    }
}
