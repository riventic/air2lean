//! C14: `Thread.ResetEvent.timedWait` and `std.time.Timer` of the older std (README.md).

const std = @import("std");

const Box = struct {
    e: std.Thread.ResetEvent = .{},
};

fn setter(s: *Box) void {
    s.e.set();
}

/// Waits for the task's set for at most `ns` nanoseconds: 1 for a wait that returned, and 2 more if the
/// event is set after it.
pub fn once(ns: u64) !u32 {
    var s: Box = .{};
    const t = try std.Thread.spawn(.{}, setter, .{&s});
    var r: u32 = 1;
    s.e.timedWait(ns) catch {
        r = 0;
    };
    if (s.e.isSet()) r += 2;
    t.join();
    return r;
}

/// The wait without a timeout, which the event's contract has too: the event is set.
pub fn untimed() void {
    var s: Box = .{};
    s.e.set();
    s.e.wait();
}

/// The nanoseconds between two reads of the clock, modulo 2^32.
pub fn measure() !u32 {
    var t = try std.time.Timer.start();
    return @truncate(t.read());
}

comptime {
    _ = &once;
    _ = &untimed;
    _ = &measure;
}
