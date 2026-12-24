# Draft upstream bug: `Io.Event.waitTimeout` starts its duration again after each early return (Zig 0.17.1)

Status: draft, not filed. In 0.17.1. 0.16.0 has no loop there: it returns `error.Timeout` after
the first futex wait that ends with the event not set, also when that wait ended early. Target:
ziglang/zig (`lib/std/Io.zig`, `Event.waitTimeout`).

`waitTimeout` turns its timeout into a deadline, but gives the futex wait the timeout it was called
with:

```zig
const deadline = timeout.toDeadline(io);

while (true) {
    try io.futexWaitTimeout(Event, event, .waiting, timeout);
    switch (@atomicLoad(Event, event, .acquire)) {
        .unset => unreachable, // `reset` called before pending `wait` returned
        .waiting => {
            const remaining = deadline.toDurationFromNow(io) orelse continue;
            if (remaining.raw.nanoseconds <= 0) return error.Timeout;
        },
        .is_set => return,
    }
}
```

With a `Timeout.duration`, a futex wait that ends early (a spurious wake-up, a wake at the same
address meant for something else) is followed by one that lasts the whole duration again. A
`Timeout.deadline` is not affected.

## Reproducer

One thread wakes the event's futex once, 900 ms into a wait of 1000 ms, and never sets the event.

```zig
const std = @import("std");
const Io = std.Io;

/// Wakes the event's futex once, 900 ms after the start, without setting the event.
fn waker(io: Io, event: *Io.Event) void {
    io.sleep(.fromMilliseconds(900), .awake) catch return;
    io.futexWake(Io.Event, event, 1);
}

fn run(io: Io, wake: bool) !void {
    var event: Io.Event = .unset;
    const start = Io.Clock.awake.now(io);
    const t: ?std.Thread = if (wake) try std.Thread.spawn(.{}, waker, .{ io, &event }) else null;
    const r = event.waitTimeout(io, .{ .duration = .{ .raw = .fromMilliseconds(1000), .clock = .awake } });
    const ms = @divTrunc(start.durationTo(Io.Clock.awake.now(io)).nanoseconds, std.time.ns_per_ms);
    if (t) |th| th.join();
    std.debug.print("wake={} result={any} after {d} ms\n", .{ wake, r, ms });
}

pub fn main(init: std.process.Init) !void {
    try run(init.io, false);
    try run(init.io, true);
}
```

Observed on aarch64-macos with stock 0.17.1: `error.Timeout` after 1002 ms without the wake, after
1913 ms with it.

Expected: about 1000 ms in both runs. `io.futexWaitTimeout(Event, event, .waiting, deadline)`
gives this; `Condition.waitTimeout` already does so.

## How bad

The clock is read after each return, so the call ends at the first return after the deadline. The
last wait starts before the deadline, so the whole takes less than twice the duration (and the
scheduler's delay), however many early returns there are. `waitTimeout` never misses a set.

## In air2lean

`EventTimedImpl` (`ZigLean/Sep/Sync/EventTimed.lean`) says nothing of when a timeout comes, only
that one comes from an expired timeout, so the code meets it.
