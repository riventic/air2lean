//! C14: `std.Thread.RwLock` and `std.Thread.Semaphore` of the older std (README.md). The clients of
//! the lock and of the semaphore are those of `examples/sync` over `Io.RwLock` and `Io.Semaphore`.

const std = @import("std");
const Thread = std.Thread;

const Shared = struct {
    l: Thread.RwLock = .{},
    n: u32 = 0,
};

fn writer(sh: *Shared) void {
    for (0..2) |_| {
        sh.l.lock();
        defer sh.l.unlock();
        sh.n += 1;
    }
}

fn readShared(sh: *Shared) u32 {
    sh.l.lockShared();
    defer sh.l.unlockShared();
    return sh.n;
}

/// A writer adds 1 two times; the main thread reads under the shared lock while it runs and after
/// the join: `10 * first + last`, first 0, 1 or 2, last always 2.
pub fn rwLockRead() !u32 {
    var sh: Shared = .{};
    const p = &sh;
    const t = try Thread.spawn(.{}, writer, .{p});
    const first = readShared(p);
    t.join();
    return 10 * first + readShared(p);
}

/// Both reads are under one shared hold, so they agree: 0, 11 or 22.
pub fn rwLockSnapshotPair() !u32 {
    var sh: Shared = .{};
    const p = &sh;
    const t = try Thread.spawn(.{}, writer, .{p});
    p.l.lockShared();
    const first = p.n;
    const second = p.n;
    p.l.unlockShared();
    t.join();
    return 10 * first + second;
}

const SemCounter = struct {
    s: Thread.Semaphore = .{ .permits = 1 },
    n: u32 = 0,
};

fn semWork(c: *SemCounter) void {
    for (0..2) |_| {
        c.s.wait();
        defer c.s.post();
        c.n += 1;
    }
}

/// Two threads add 2 each to a counter under a semaphore with one permit: always 4.
pub fn semaphoreCounter() !u32 {
    var c: SemCounter = .{};
    const p = &c;
    const t = try Thread.spawn(.{}, semWork, .{p});
    semWork(p);
    t.join();
    return p.n;
}

/// Reads under a shared lock that it takes only if it need not wait; `null` if it does not get it.
pub fn tryRead(sh: *Shared) ?u32 {
    if (!sh.l.tryLockShared()) return null;
    defer sh.l.unlockShared();
    return sh.n;
}

/// As `rwLockRead`, but the first read is `tryRead`, which may be refused (3): `10 * first + last`.
pub fn rwLockTryRead() !u32 {
    var sh: Shared = .{};
    const p = &sh;
    const t = try Thread.spawn(.{}, writer, .{p});
    const first = tryRead(p) orelse 3;
    t.join();
    return 10 * first + readShared(p);
}

/// Adds 1 under a write lock that it takes only if it need not wait.
pub fn tryWrite(sh: *Shared) bool {
    if (!sh.l.tryLock()) return false;
    defer sh.l.unlock();
    sh.n += 1;
    return true;
}

fn tryWriter(sh: *Shared) void {
    _ = tryWrite(sh);
}

/// A writer that uses `tryLock` next to a reader. std's `tryLock` lets both in (README.md).
pub fn tryLockRace() !u32 {
    var sh: Shared = .{};
    const p = &sh;
    const t = try Thread.spawn(.{}, tryWriter, .{p});
    const v = readShared(p);
    t.join();
    return v;
}

fn readBare(sh: *Shared) u32 {
    const v = sh.n;
    sh.l.lockShared();
    sh.l.unlockShared();
    return v;
}

fn readLeaky(sh: *Shared) u32 {
    sh.l.lockShared();
    return sh.n;
}

/// A client that breaks the protocol: it reads before it takes the lock (a data race).
pub fn bareRead() !u32 {
    var sh: Shared = .{};
    const p = &sh;
    const t = try Thread.spawn(.{}, writer, .{p});
    const v = readBare(p);
    t.join();
    return v;
}

/// A client that breaks the protocol: with no `unlockShared` the writer waits for ever (a deadlock).
pub fn leakyRead() !u32 {
    var sh: Shared = .{};
    const p = &sh;
    const t = try Thread.spawn(.{}, writer, .{p});
    const v = readLeaky(p);
    t.join();
    return v;
}

/// A client that breaks the protocol: with no `post` the other thread waits for ever (a deadlock).
pub fn leakyWait() !u32 {
    var c: SemCounter = .{};
    const p = &c;
    const t = try Thread.spawn(.{}, semWork, .{p});
    p.s.wait();
    const v = p.n;
    t.join();
    return v;
}

/// std's `broadcast`, which neither the semaphore nor the lock calls: the condition's contract
/// (`CondImpl`) states it, so the condition's instance needs its code.
pub fn wakeAll(c: *Thread.Condition) void {
    c.broadcast();
}

comptime {
    _ = &rwLockRead;
    _ = &rwLockSnapshotPair;
    _ = &semaphoreCounter;
    _ = &rwLockTryRead;
    _ = &tryRead;
    _ = &tryWrite;
    _ = &tryLockRace;
    _ = &bareRead;
    _ = &leakyRead;
    _ = &leakyWait;
    _ = &wakeAll;
}
