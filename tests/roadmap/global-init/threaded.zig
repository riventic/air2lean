//! Ordinary programs with a global `std.Io.Threaded`: its start value holds an allocator (a pointer
//! and a vtable) and `undefined` parts, and `io()` puts its address, a pointer to a global with
//! errors, into another global. They translate and elaborate with `--io-model translated
//! --allocator-model translated`.
const std = @import("std");
const Io = std.Io;

var single: Io.Threaded = .init_single_threaded;
var later: Io.Threaded = undefined;
const io = single.io();
const io_later = later.io();

pub fn wakeConst(p: *const u32, n: u32) void {
    io.futexWake(u32, p, n);
}
pub fn wakeLater(p: *const u32, n: u32) void {
    io_later.futexWake(u32, p, n);
}
pub fn wakeCall(p: *const u32, n: u32) void {
    single.io().futexWake(u32, p, n);
}
comptime {
    _ = &wakeConst;
    _ = &wakeLater;
    _ = &wakeCall;
}
