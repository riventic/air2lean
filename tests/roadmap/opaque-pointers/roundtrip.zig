//! The opaque round trip of a context that holds error storage (check.sh, `air-roundtrip`): an
//! interface `{ userdata: ?*anyopaque, vtable: *const VTable }` over a `State` with an error field
//! and an opaque field, as `std.Io` over `Io.Threaded` and `std.mem.Allocator` over its
//! implementations. `*State` is erased to `?*anyopaque` when the interface is built and recovered
//! with `@ptrCast(@alignCast(ud))` in each vtable function; the state is a local. (A state in a
//! global lets a pointer into an error-bearing global escape, which `checkErrorGlobalInstruction`
//! still rejects.) `peekCode` recovers the context as another type (`*u16` over the error
//! field): natively the error's number, in the model `.unspecified` (RunnerRoundtrip.lean).
const std = @import("std");

pub const E = error{ Busy, Gone };

pub const State = struct {
    n: u32,
    last: ?E = null,
    other: ?*anyopaque = null,
};

pub const VTable = struct {
    bump: *const fn (?*anyopaque, u32) E!u32,
    reset: *const fn (?*anyopaque) void,
};

pub const Iface = struct {
    userdata: ?*anyopaque,
    vtable: *const VTable,
};

fn bump(ud: ?*anyopaque, k: u32) E!u32 {
    const s: *State = @ptrCast(@alignCast(ud));
    if (k == 0) {
        s.last = error.Busy;
        return error.Busy;
    }
    if (k > 100) {
        s.last = error.Gone;
        return error.Gone;
    }
    s.n += k;
    return s.n;
}

fn reset(ud: ?*anyopaque) void {
    const s: *State = @ptrCast(@alignCast(ud));
    s.* = .{ .n = 0, .other = ud };
}

const vtable: VTable = .{ .bump = bump, .reset = reset };

pub noinline fn iface(s: *State) Iface {
    return .{ .userdata = s, .vtable = &vtable };
}

/// The error the last call left in the state, through the interface's own pointer.
pub noinline fn lastOf(i: Iface) u8 {
    const s: *State = @ptrCast(@alignCast(i.userdata));
    const e = s.last orelse return 0;
    return switch (e) {
        error.Busy => 1,
        error.Gone => 2,
    };
}

/// Three calls through one interface: the state persists in the recovered context.
pub noinline fn viaSeq(k: u32) u32 {
    var s: State = .{ .n = 1 };
    const i = iface(&s);
    const a = i.vtable.bump(i.userdata, 4) catch return 2000;
    const b = i.vtable.bump(i.userdata, k) catch return 1000 + @as(u32, lastOf(i));
    const c = i.vtable.bump(i.userdata, 5) catch return 3000;
    return a * 100 + b * 10 + c;
}

pub noinline fn viaLocal(k: u32) u32 {
    var s: State = .{ .n = 10 };
    const i = iface(&s);
    const r = i.vtable.bump(i.userdata, k) catch return 1000 + @as(u32, lastOf(i));
    i.vtable.reset(i.userdata);
    return r + s.n + @as(u32, @intFromBool(s.other == @as(?*anyopaque, &s)));
}

/// Erased storage recovered as another type: the error code of `State.last` as a `u16`.
pub noinline fn peekCode(ud: ?*anyopaque) u16 {
    const code: *const u16 = @ptrCast(@alignCast(ud));
    return code.*;
}

pub noinline fn viaPeek(k: u32) u16 {
    var s: State = .{ .n = 0 };
    const i = iface(&s);
    _ = i.vtable.bump(i.userdata, k) catch {};
    return peekCode(@ptrCast(&s.last));
}

pub fn main() void {
    std.debug.print("viaSeq {d} {d}\n", .{ viaSeq(2), viaSeq(0) });
    std.debug.print("viaLocal {d} {d} {d}\n", .{ viaLocal(3), viaLocal(0), viaLocal(200) });
    // No error: the zero code, natively and in the model. After an error the model reads its
    // fragments as an integer: `.unspecified` (RunnerRoundtrip.lean); natively its number.
    std.debug.print("viaPeek {d}\n", .{viaPeek(7)});
    std.debug.print("viaPeek error {d}\n", .{@intFromBool(viaPeek(0) != 0)});
}
