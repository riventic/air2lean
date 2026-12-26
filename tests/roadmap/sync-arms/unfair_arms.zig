//! The rows of `os_unfair_lock` (`Thread.Mutex.DarwinImpl`, Zig 0.15.2 on macOS), as `sync_arms.zig`.
const Mutex = @import("std").Thread.Mutex;

pub fn addLocked(m: *Mutex, p: *u32, v: u32) void {
    m.lock();
    p.* +%= v;
    m.unlock();
}

pub fn tryAdd(m: *Mutex, p: *u32, v: u32) bool {
    if (!m.tryLock()) return false;
    p.* +%= v;
    m.unlock();
    return true;
}

comptime {
    _ = &addLocked;
    _ = &tryAdd;
}
