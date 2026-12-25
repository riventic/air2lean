//! C14: `event_timed.zig` and a wait that nobody ends, run natively (check.sh --native). Each line is an
//! outcome that the model has too (`EventTimed/Runs.lean`); native.txt is the output.

const std = @import("std");
const event_timed = @import("event_timed.zig");

fn check(name: []const u8, ok: bool) void {
    std.debug.print("{s}: {s}\n", .{ name, if (ok) "yes" else "NO" });
}

pub fn main() !void {
    var ok = true;
    for (0..200) |_| ok = ok and try event_timed.once(60 * std.time.ns_per_s) == 3;
    check("the wait returns with the event set, 200 times", ok);
    ok = true;
    for (0..200) |_| switch (try event_timed.once(0)) {
        0, 2, 3 => {},
        else => ok = false,
    };
    check("no time left: a timeout, or a return with the event set, 200 times", ok);

    var e: std.Thread.ResetEvent = .{};
    var timer = try std.time.Timer.start();
    const ns = 20 * std.time.ns_per_ms;
    const timeout = if (e.timedWait(ns)) |_| false else |err| err == error.Timeout;
    check("nobody sets the event: error.Timeout, and not before the time", timeout and timer.read() >= ns);

    event_timed.untimed();
    check("the wait without a timeout returns", true);
    check("the timer's two reads are less than a second apart", try event_timed.measure() < std.time.ns_per_s);
}
