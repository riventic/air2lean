//! The cancelable futex wait of any `std.Io` (docs/interfaces.md, "std.Io"): the vtable's
//! `futexWait` slot, called through std's wrapper with no timeout.
const std = @import("std");
const Io = std.Io;

/// Sleeps at `word` while it holds `expected`; may return early, or `error.Canceled`.
pub fn park(io: Io, word: *const u32, expected: u32) Io.Cancelable!void {
    return io.futexWait(u32, word, expected);
}

comptime {
    _ = &park;
}
