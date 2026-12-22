//! Two nested `std.Io.Mutex`es with a lock order (ledger #two-lock-product): `a` protects `x` and
//! `b` protects `y`; a thread takes `b` alone or while it holds `a`, never `a` while it holds `b`.

const std = @import("std");
const Io = std.Io;

const Pair = struct {
    io: Io,
    a: Io.Mutex = .init,
    x: u32 = 0,
    b: Io.Mutex = .init,
    y: u32 = 0,
};

/// `b` nested in `a`.
fn both(p: *Pair) void {
    p.a.lockUncancelable(p.io);
    p.x += 1;
    p.b.lockUncancelable(p.io);
    p.y += 1;
    p.b.unlock(p.io);
    p.a.unlock(p.io);
}

/// `b` alone.
fn inner(p: *Pair) void {
    p.b.lockUncancelable(p.io);
    p.a.lockUncancelable(p.io);
    p.y += 1;
    p.a.unlock(p.io);
    p.b.unlock(p.io);
}

fn work(p: *Pair) void {
    both(p);
    inner(p);
}

/// Both counters under both locks.
fn read(p: *Pair) u32 {
    p.a.lockUncancelable(p.io);
    const x = p.x;
    p.b.lockUncancelable(p.io);
    const y = p.y;
    p.b.unlock(p.io);
    p.a.unlock(p.io);
    return 10 * x + y;
}

/// Two threads: each adds 1 to `x` and 2 to `y`. Always 24.
pub fn twoLocks(io: Io) !u32 {
    var p: Pair = .{ .io = io };
    const t = try std.Thread.spawn(.{}, work, .{&p});
    work(&p);
    t.join();
    return read(&p);
}

comptime {
    _ = &twoLocks;
}
