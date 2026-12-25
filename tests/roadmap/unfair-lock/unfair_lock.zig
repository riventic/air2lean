//! macOS `os_unfair_lock_lock`, `os_unfair_lock_unlock` and `os_unfair_lock_trylock`, called
//! through `std.c` (every Zig version declares them): the OS rows of premise OSL-01.
//! check.sh translates this file and runs the model; `--native` runs `main` on macOS.
const std = @import("std");

const Unfair = std.c.os_unfair_lock;

/// A try of a free lock (1), of a lock the caller holds (2, never), of the lock after its unlock (4).
pub noinline fn tries() u32 {
    var l: Unfair = .{};
    var got: u32 = 0;
    if (std.c.os_unfair_lock_trylock(&l)) got += 1;
    if (std.c.os_unfair_lock_trylock(&l)) got += 2;
    std.c.os_unfair_lock_unlock(&l);
    if (std.c.os_unfair_lock_trylock(&l)) got += 4;
    std.c.os_unfair_lock_unlock(&l);
    return got;
}

/// The word of a lock that was held and is free again: `0`.
pub noinline fn freeWord() u32 {
    var l: Unfair = .{};
    std.c.os_unfair_lock_lock(&l);
    std.c.os_unfair_lock_unlock(&l);
    return l._os_unfair_lock_opaque;
}

/// The word of a held lock: the SDK promises no value (natively the owner's port name).
pub noinline fn heldWord() u32 {
    var l: Unfair = .{};
    std.c.os_unfair_lock_lock(&l);
    const word = l._os_unfair_lock_opaque;
    std.c.os_unfair_lock_unlock(&l);
    return word;
}

/// The holder locks again: the C library ends the process.
pub noinline fn recursive() void {
    var l: Unfair = .{};
    std.c.os_unfair_lock_lock(&l);
    std.c.os_unfair_lock_lock(&l);
}

/// An unlock of a free lock: the C library ends the process.
pub noinline fn unlockFree() void {
    var l: Unfair = .{};
    std.c.os_unfair_lock_unlock(&l);
}

/// A plain counter behind the lock.
const Shared = struct { l: Unfair = .{}, n: u32 = 0 };

fn add(s: *Shared) void {
    std.c.os_unfair_lock_lock(&s.l);
    s.n += 1;
    std.c.os_unfair_lock_unlock(&s.l);
}

/// Two threads add under the lock: 2 on every schedule.
pub noinline fn counter() !u32 {
    var s: Shared = .{};
    const t = try std.Thread.spawn(.{}, add, .{&s});
    add(&s);
    t.join();
    return s.n;
}

fn release(l: *Unfair) void {
    std.c.os_unfair_lock_unlock(l);
}

/// Another thread unlocks the lock the caller holds: the C library ends the process.
pub noinline fn foreignUnlock() !void {
    var l: Unfair = .{};
    std.c.os_unfair_lock_lock(&l);
    const t = try std.Thread.spawn(.{}, release, .{&l});
    t.join();
}

extern "c" fn fork() c_int;
extern "c" fn waitpid(pid: c_int, status: *c_int, options: c_int) c_int;
extern "c" fn _exit(code: c_int) noreturn;

const Misuse = enum { recursive, unlockFree, foreignUnlock };

/// Whether a child process that runs `case` is ended by a signal.
fn killed(case: Misuse) bool {
    const pid = fork();
    if (pid == 0) {
        switch (case) {
            .recursive => recursive(),
            .unlockFree => unlockFree(),
            .foreignUnlock => foreignUnlock() catch _exit(2),
        }
        _exit(0);
    }
    var status: c_int = 0;
    if (pid < 0 or waitpid(pid, &status, 0) != pid) @panic("child");
    return status & 0x7f != 0;
}

pub fn main() !void {
    std.debug.print("tries {d}\n", .{tries()});
    std.debug.print("freeWord {d}\n", .{freeWord()});
    std.debug.print("heldWord {s}\n", .{if (heldWord() == 0) "0" else "opaque"});
    std.debug.print("counter {d}\n", .{try counter()});
    for ([_]Misuse{ .recursive, .unlockFree, .foreignUnlock }) |case|
        std.debug.print("{s} {s}\n", .{ @tagName(case), if (killed(case)) "refused" else "returned" });
}
