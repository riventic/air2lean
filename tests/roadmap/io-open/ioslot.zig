//! `std.Io` as an open interface (docs/interfaces.md, "std.Io"): a client of any `Io`, a toy
//! implementation of the program, and a call through a slot without a library contract.
const std = @import("std");
const Io = std.Io;

/// A client of every `Io`: a die roll from one byte of `io.random` (the vtable's `random` slot).
pub fn roll(io: Io) u8 {
    var b: [1]u8 = undefined;
    io.random(&b);
    return b[0] % 6 + 1;
}

/// A toy implementation: a counter generator in its userdata, which fills each request with its
/// next state and steps it for each clock read. Its vtable is `Io.failing`'s with `random` and
/// `now` replaced; the other slots hold std's
/// failing functions, which the program cuts at the interface boundary (no library contract, no
/// AIR).
pub const Toy = struct {
    state: u8,

    fn random(userdata: ?*anyopaque, buffer: []u8) void {
        const t: *Toy = @ptrCast(@alignCast(userdata.?));
        t.state = t.state *% 5 +% 1;
        @memset(buffer, t.state);
    }

    fn now(userdata: ?*anyopaque, _: Io.Clock) Io.Timestamp {
        const t: *Toy = @ptrCast(@alignCast(userdata.?));
        t.state +%= 1;
        return .{ .nanoseconds = t.state };
    }

    const vtable: Io.VTable = v: {
        var vt = Io.failing.vtable.*;
        vt.random = random;
        vt.now = now;
        break :v vt;
    };

    pub fn io(t: *Toy) Io {
        return .{ .userdata = t, .vtable = &vtable };
    }
};

/// The client over the toy.
pub fn rollToy(t: *Toy) u8 {
    return roll(t.io());
}

/// A client of every `Io`'s clock (the `now` slot).
pub fn clock(io: Io) i96 {
    return io.vtable.now(io.userdata, .awake).nanoseconds;
}

/// The client over the toy.
pub fn clockToy(t: *Toy) i96 {
    return clock(t.io());
}

/// A `now` function outside the contract: it reads one clock only.
pub fn awakeOnly(_: ?*anyopaque, c: Io.Clock) Io.Timestamp {
    if (c != .awake) unreachable;
    return .{ .nanoseconds = 0 };
}

/// A call through a slot without a library contract (`clockResolution`): rejected (test_cli.py).
pub fn resolution(io: Io) i96 {
    const d = io.vtable.clockResolution(io.userdata, .awake) catch return 0;
    return d.nanoseconds;
}

/// That slot's function passed on as a plain function pointer: the call site cannot see
/// the slot, so the call is rejected by its type (the function type of a slot without a
/// contract).
pub fn resolutionPassed(io: Io) i96 {
    return callResolution(io.vtable.clockResolution, io.userdata);
}

fn callResolution(f: @FieldType(Io.VTable, "clockResolution"), userdata: ?*anyopaque) i96 {
    const d = f(userdata, .awake) catch return 0;
    return d.nanoseconds;
}

comptime {
    _ = &roll;
    _ = &rollToy;
    _ = &clock;
    _ = &clockToy;
    _ = &awakeOnly;
    _ = &resolution;
    _ = &resolutionPassed;
}
