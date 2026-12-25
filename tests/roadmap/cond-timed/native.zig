//! C14: `cond_timed.zig`, and a wait that nobody ends, run natively (check.sh --native). Each line is an
//! outcome that the model has too (`CondTimed/Runs.lean`, `Client.lean`); native.txt is the output.
const std = @import("std");
const cond_timed = @import("cond_timed.zig");

fn check(name: []const u8, ok: bool) void {
    std.debug.print("{s}: {s}\n", .{ name, if (ok) "yes" else "NO" });
}

pub fn main() !void {
    for ([_]u64{ 60 * std.time.ns_per_s, 0, 1000 }) |ns| {
        var ok = true;
        for (0..200) |i| ok = ok and try cond_timed.handoff(i % 2 == 0, ns) == 7;
        std.debug.print("a timeout of {d} ns: ", .{ns});
        check("the hand-off gives 7, 200 times", ok);
    }

    var m: std.Thread.Mutex = .{};
    var c: std.Thread.Condition = .{};
    var timer = try std.time.Timer.start();
    const ns = 20 * std.time.ns_per_ms;
    m.lock();
    const timeout = if (c.timedWait(&m, ns)) |_| false else |err| err == error.Timeout;
    check("nobody signals: error.Timeout, and not before its time", timeout and timer.read() >= ns);
    check("the mutex is held after the timeout", !m.tryLock());
    m.unlock();
    check("and is free after its unlock", m.tryLock());
    m.unlock();
}
