//! `std.Thread.Mutex` on macOS (0.14.1, 0.15.2): `lock`, `unlock` and `tryLock` are translated
//! from std (`DarwinImpl`) down to the rows of unfair_lock.zig.
const std = @import("std");

/// As `tries` in unfair_lock.zig, through std's mutex: 5.
pub noinline fn mutexTries() u32 {
    var m: std.Thread.Mutex = .{};
    var got: u32 = 0;
    if (m.tryLock()) got += 1;
    if (m.tryLock()) got += 2;
    m.unlock();
    m.lock();
    if (m.tryLock()) got += 2;
    m.unlock();
    if (m.tryLock()) got += 4;
    m.unlock();
    return got;
}

pub fn main() void {
    std.debug.print("mutexTries {d}\n", .{mutexTries()});
}
