//! Calls of the OS model's rows of libc on Linux in certificates. `affinity` has none: the interpreter has no arm for
//! `sched_getaffinity` (`Sem.osReason`).
const std = @import("std");

/// The thread's `errno` cell.
pub fn errno() c_int {
    return std.c._errno().*;
}

pub fn affinity(set: *std.c.cpu_set_t) c_int {
    return std.c.sched_getaffinity(0, @sizeOf(std.c.cpu_set_t), set);
}

comptime {
    _ = &errno;
    _ = &affinity;
}
