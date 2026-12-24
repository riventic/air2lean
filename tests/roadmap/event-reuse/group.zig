//! C14: a `Thread.WaitGroup` used twice, with `reset` and `isDone` (README.md).

const std = @import("std");

const Tally = struct {
    wg: std.Thread.WaitGroup = .{},
    m: std.Thread.Mutex = .{},
    v: u32 = 0,
};

fn task(s: *Tally) void {
    s.m.lock();
    s.v += 1;
    s.m.unlock();
    s.wg.finish();
}

/// Waits for one task, resets the group and waits for another one.
pub fn twice() !u32 {
    var s: Tally = .{};
    s.wg.startMany(1);
    const t = try std.Thread.spawn(.{}, task, .{&s});
    s.wg.wait();
    s.wg.reset();
    std.debug.assert(s.wg.isDone());
    std.debug.assert(!s.wg.event.isSet());
    s.wg.startMany(1);
    const u = std.Thread.spawn(.{}, task, .{&s}) catch |e| {
        t.join();
        return e;
    };
    s.wg.wait();
    t.join();
    u.join();
    return s.v;
}

comptime {
    _ = &twice;
}
