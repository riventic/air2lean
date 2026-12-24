//! C handle types that std declares as opaque: `FILE` and `DIR` are named `opaque {}`,
//! `pthread_t` is `*opaque {}` without a name on Linux and macOS (check.sh, RunnerC.lean). Their
//! pointers are values like a pointer to any other opaque type: no name and no declaring module
//! decides it. A handle's value comes from its caller, from the program's own pointers or from a
//! bound call; `self` needs a binding of libc's `pthread_self`, so it does not translate.
const std = @import("std");
const c = std.c;

pub noinline fn sameFile(a: *c.FILE, b: *c.FILE) bool {
    return a == b;
}

pub noinline fn dirOr(h: ?*c.DIR, d: *c.DIR) *c.DIR {
    return h orelse d;
}

pub const Record = struct {
    count: u32,
    handle: c.pthread_t,
    log: ?*c.FILE,
};

pub noinline fn put(r: *Record, h: c.pthread_t) void {
    r.handle = h;
    r.log = null;
}

pub noinline fn handleIn(r: *const Record) c.pthread_t {
    return r.handle;
}

pub noinline fn hasLog(r: *const Record) bool {
    return r.log != null;
}

pub noinline fn address(h: c.pthread_t) usize {
    return @intFromPtr(h);
}

pub noinline fn erase(p: *u64) *c.FILE {
    return @ptrCast(p);
}

pub noinline fn recover(h: *c.FILE) *u64 {
    return @ptrCast(@alignCast(h));
}

// The native handle in a `std.Thread`. The hand model of `std.Thread` keeps its own thread id
// there (`Byte.handle`), which no other type reads.
pub noinline fn handleOf(t: *const std.Thread) c.pthread_t {
    return @as(*const c.pthread_t, @ptrCast(@alignCast(t))).*;
}

pub noinline fn self() c.pthread_t {
    return c.pthread_self();
}

comptime {
    _ = &sameFile;
    _ = &dirOr;
    _ = &put;
    _ = &handleIn;
    _ = &hasLog;
    _ = &address;
    _ = &erase;
    _ = &recover;
    _ = &handleOf;
    _ = &self;
}
