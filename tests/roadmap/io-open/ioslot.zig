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
/// next state. Its vtable is `Io.failing`'s with `random` replaced; the other slots hold std's
/// failing functions, which the program cuts at the interface boundary (no library contract, no
/// AIR).
pub const Toy = struct {
    state: u8,

    fn random(userdata: ?*anyopaque, buffer: []u8) void {
        const t: *Toy = @ptrCast(@alignCast(userdata.?));
        t.state = t.state *% 5 +% 1;
        @memset(buffer, t.state);
    }

    const vtable: Io.VTable = v: {
        var vt = Io.failing.vtable.*;
        vt.random = random;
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

/// A call through a slot without a library contract (`now`): rejected (test_cli.py).
pub fn clock(io: Io) i96 {
    return io.vtable.now(io.userdata, .awake).nanoseconds;
}

comptime {
    _ = &roll;
    _ = &rollToy;
    _ = &clock;
}
