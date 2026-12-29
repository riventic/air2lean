//! Labelled switches (`loop_switch_br`, `switch_dispatch`) in certificates (`Air2Lean/SemDispatch.lean`,
//! `Air2Lean/SemSelector.lean`): one function per kind of selector and per place of a dispatch.
//! `loop_certificates.py` elaborates the certificates. `shape` has none: a loop over a tagged union.

const State = enum(u8) { start, item, stop };
const Fault = error{ Late, Lost };

/// In a loop: a prong leaves to the loop around the switch.
pub fn rows(n: u32) u32 {
    var total: u32 = 0;
    var i: u32 = 0;
    outer: while (i < n) {
        i += 1;
        sw: switch (i % 5) {
            0 => continue :sw 2,
            1 => continue :outer,
            2, 3 => total +%= i,
            else => break :outer,
        }
        total +%= 1;
    }
    return total;
}

/// A loop in a prong, which dispatches the switch around it.
pub fn drain(n: u32) u32 {
    var left = n;
    var sum: u32 = 0;
    sw: switch (State.start) {
        .start => while (true) {
            if (left == 0) continue :sw .stop;
            left -= 1;
            sum +%= left;
            if (sum > 100) continue :sw .item;
        },
        .item => {
            sum -%= 100;
            continue :sw .start;
        },
        .stop => return sum,
    }
}

/// Three switches in each other: the inner ones dispatch each of the outer ones. Signed ranges.
pub fn nest(a: i8) i32 {
    var sum: i32 = 0;
    first: switch (a) {
        -128...-1 => |k| {
            sum -%= 1;
            continue :first k +% 64;
        },
        0...9 => second: switch (State.start) {
            .start => third: switch (@as(u2, 1)) {
                0 => continue :second .item,
                1 => {
                    sum +%= 2;
                    continue :third 3;
                },
                2 => continue :first 100,
                3 => continue :third if (sum > 3) 2 else 0,
            },
            .item => {
                sum +%= 5;
                continue :second .start;
            },
            .stop => {},
        },
        else => return sum,
    }
    return -1;
}

/// Two switches after each other: the second one runs first in the second round of the loop.
pub fn twice(n: u8) u8 {
    var i = n;
    while (i > 0) {
        i -= 1;
        one: switch (i) {
            3 => continue :one 1,
            else => {},
        }
        two: switch (i & 1) {
            1 => continue :two 0,
            else => {},
        }
    }
    return i;
}

pub fn flag(b: bool) u8 {
    sw: switch (b) {
        true => continue :sw false,
        false => return 1,
    }
}

pub fn fault(late: bool) u8 {
    sw: switch (if (late) @as(Fault, error.Late) else error.Lost) {
        error.Late => continue :sw error.Lost,
        error.Lost => return 1,
    }
}

noinline fn next(k: u8) u8 {
    return if (k > 7) k - 7 else 0;
}

/// Another function gives the next selector.
pub fn called(n: u8) u32 {
    var steps: u32 = 0;
    sw: switch (n) {
        0 => return steps,
        else => |k| {
            steps +%= 1;
            continue :sw next(k);
        },
    }
}

/// The effect of the rounds is in memory.
pub fn stored(p: *u32, n: u32) void {
    sw: switch (n) {
        0 => {},
        else => |k| {
            p.* +%= k;
            continue :sw k - 1;
        },
    }
}

noinline fn bump(p: *u32) u32 {
    p.* +%= 1;
    return p.*;
}

/// Calls and memory.
pub fn bumped(p: *u32) u32 {
    sw: switch (bump(p)) {
        0...9 => continue :sw bump(p),
        else => |k| return k,
    }
}

/// A sync operation in each round.
pub fn wait(p: *const u32) u32 {
    sw: switch (@atomicLoad(u32, p, .acquire)) {
        0 => continue :sw @atomicLoad(u32, p, .acquire),
        else => |k| return k,
    }
}

const Shape = union(enum) { square: u32, circle: u8, none };

/// The tag of a union, without a payload.
pub fn kind(n: u32) u32 {
    sw: switch (Shape{ .square = n }) {
        .square => continue :sw .none,
        .circle => return n,
        .none => return 0,
    }
}

/// A tagged union with payloads: a local in a loop.
pub fn shape(n: u32) u32 {
    sw: switch (Shape{ .square = n }) {
        .square => |k| continue :sw if (k > 9) .{ .circle = 7 } else .none,
        .circle => |k| return k,
        .none => return 0,
    }
}

comptime {
    _ = &rows;
    _ = &drain;
    _ = &nest;
    _ = &twice;
    _ = &flag;
    _ = &fault;
    _ = &called;
    _ = &stored;
    _ = &bumped;
    _ = &wait;
    _ = &kind;
    _ = &shape;
}
