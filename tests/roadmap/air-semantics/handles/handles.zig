//! Model handles in memory and in other values (`Air2Lean/SemHandle.lean`): a `std.Thread`, a `std.Io` and a
//! `std.Io.Group`. `type_certificates.py` elaborates the certificates.

const std = @import("std");
const Io = std.Io;

const Held = struct { io: Io, count: u32 };
const Worker = struct { thread: std.Thread, id: u8 };

pub fn load(p: *const Io) Io {
    return p.*;
}

pub fn store(p: *Io, io: Io) void {
    p.* = io;
}

pub fn held(io: Io, n: u32) Held {
    return .{ .io = io, .count = n };
}

pub fn loadHeld(p: *const Held) Held {
    return p.*;
}

pub fn ioOf(h: Held) Io {
    return h.io;
}

pub fn loadThread(p: *const std.Thread) std.Thread {
    return p.*;
}

pub fn worker(t: std.Thread, id: u8) Worker {
    return .{ .thread = t, .id = id };
}

pub fn storeWorker(p: *Worker, w: Worker) void {
    p.* = w;
}

pub fn group(p: *Io.Group) void {
    p.* = .init;
}

comptime {
    _ = &load;
    _ = &store;
    _ = &held;
    _ = &loadHeld;
    _ = &ioOf;
    _ = &loadThread;
    _ = &worker;
    _ = &storeWorker;
    _ = &group;
}
