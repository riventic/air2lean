//! `noreturn` in memory (blocker B1, docs/thread-io-translation.md): `?noreturn` fields as
//! `std.Io.Threaded.Thread.futex_waiter` has one off the parking-futex targets, `[N]?noreturn`,
//! `??noreturn` and `E!noreturn`. Exported for every version (`exports.json`); `test_cli.py`
//! translates each export and its mutants. The values are compared natively by the layout
//! example's differential test (examples/layout: `waiterInit`, `waiterCopy`, `nestSet`,
//! `failedSet`).

/// `Io.Threaded.Thread`'s shape: the `?noreturn` field shares its offset with the next field.
pub const Thread = struct {
    next: ?*Thread,
    status: u32,
    futex_waiter: ?noreturn,
    cancel_protection: bool,
};

/// `Threaded.init`'s `.futex_waiter = undefined`, and a read of every other field.
pub fn threadInit(t: *Thread, s: u32) u32 {
    t.* = .{ .next = null, .status = s, .futex_waiter = undefined, .cancel_protection = false };
    return t.status +% @intFromBool(t.cancel_protection);
}

/// `if (thread.futex_waiter) |futex_waiter|` (`Thread.cancelAwaitable`): never taken.
pub fn threadWaiter(t: *const Thread) u32 {
    if (t.futex_waiter) |_| return 1;
    return t.status;
}

/// A capture by pointer (`optional_payload_ptr`) behind the null test: never taken.
pub fn threadWaiterPtr(t: *Thread) u32 {
    if (t.futex_waiter) |*w| {
        _ = w;
        return 1;
    }
    t.futex_waiter = null;
    return t.status;
}

/// `.?` of a `?noreturn`: the safety check always panics (`unwrapNull`). Zig 0.14.1 rejects it
/// at compile time (the value is comptime-known null), so the function is not in that export.
pub fn threadUnwrap(t: *const Thread) u32 {
    if (comptime @import("builtin").zig_version.minor >= 15) _ = t.futex_waiter.?;
    return t.status;
}

/// Through a pointer to the `?noreturn` field itself (`is_non_null_ptr`): no flag byte.
pub fn waiterPtrNull(p: *?noreturn) bool {
    return p.* == null;
}

pub const Slots = struct { a: u16, w: [3]?noreturn, b: u16 };

pub fn slotsSum(p: *Slots) u16 {
    p.w[1] = null;
    return p.a +% p.b +% @intFromBool(p.w[2] == null);
}

comptime {
    _ = &threadInit;
    _ = &threadWaiter;
    _ = &threadWaiterPtr;
    _ = &threadUnwrap;
    _ = &waiterPtrNull;
    _ = &slotsSum;
}
