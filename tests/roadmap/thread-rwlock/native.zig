//! C14: `thread_rwlock.zig` run natively (check.sh --native). Each line is an outcome that is proved for
//! every schedule of the translation (`ThreadRwLock/Client.lean`); native.txt is the output.
const std = @import("std");
const thread_rwlock = @import("thread_rwlock.zig");

fn check(comptime name: []const u8, comptime program: fn () anyerror!u32, results: []const u32) !void {
    var ok = true;
    for (0..2000) |_| ok = ok and std.mem.indexOfScalar(u32, results, try program()) != null;
    std.debug.print("{s} gives one of {any}, 2000 times: {s}\n", .{ name, results, if (ok) "yes" else "NO" });
}

pub fn main() !void {
    // Without libc: with it std takes `PthreadRwLock`, which is not the code of the proofs.
    if (@import("builtin").link_libc) return error.LinksLibC;
    try check("rwLockRead", thread_rwlock.rwLockRead, &.{ 2, 12, 22 });
    try check("rwLockSnapshotPair", thread_rwlock.rwLockSnapshotPair, &.{ 0, 11, 22 });
    try check("rwLockTryRead", thread_rwlock.rwLockTryRead, &.{ 2, 12, 22, 32 });
    try check("semaphoreCounter", thread_rwlock.semaphoreCounter, &.{4});
}
