//! E03: an implementation of the `std.Io.Writer` drain contract from std itself, for the
//! contract's non-vacuity: `Io.Writer.Discarding`'s `drain` (it counts the bytes and keeps none),
//! translated from real code.
const std = @import("std");
const Discarding = std.Io.Writer.Discarding;

comptime {
    _ = &Discarding.drain;
}
