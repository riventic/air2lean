//! L04: pointer try under another `--error-limit` (`README.md`). The error code of a union is as wide
//! as the bit length of the limit: 10 bits (two bytes) under 1000, 17 bits (four bytes) under 100000,
//! so a payload lies at another byte than under the default limit. `exports.json` exports this file
//! under both limits; the functions are the ones of `try_payloads.zig` and `try_lifetimes.zig` that
//! take the payload pointer, write or read through it, cast it, or rewrite the union.
const std = @import("std");
pub const Failure = error{ Bad, Other };
/// The panic handler of `std` prints, and `std.Io` does not compile with a code below 16 bits.
pub const panic = std.debug.no_panic;

/// The payload after the code (byte 2 or 4).
pub fn writeAlias8(cell: *Failure!u8, value: u8) Failure!u8 {
    const p = &(try cell.*);
    const q = &(try cell.*);
    p.* = value;
    return q.*;
}

/// The payload before the code (byte 0) under both limits.
pub fn writeAlias32(cell: *Failure!u32, value: u32) Failure!u32 {
    const p = &(try cell.*);
    const q = &(try cell.*);
    p.* = value;
    return q.*;
}

pub fn writeAliasAny(cell: *anyerror!u32, value: u32) anyerror!u32 {
    const p = &(try cell.*);
    const q = &(try cell.*);
    p.* = value;
    return q.*;
}

/// `defer` and `errdefer` around a pointer try.
pub fn cleanup8(cell: *Failure!u8, ordinary: *u32, on_error: *u32) Failure!u8 {
    defer ordinary.* += 1;
    errdefer on_error.* += 1;
    const p = &(try cell.*);
    return p.*;
}

/// `errdefer` rewrites the whole addressed union after the pointer try captured the error.
pub fn resetOnError32(cell: *Failure!u32, fallback: u32) Failure!*u32 {
    errdefer cell.* = fallback;
    return &(try cell.*);
}

/// The payload at another element type: byte 1 is written, byte 3 is read.
pub fn payloadBytes32(cell: *Failure!u32, value: u8) Failure!u8 {
    const bytes: *[4]u8 = @ptrCast(&(try cell.*));
    bytes[1] = value;
    return bytes[3];
}

/// The payload is an owned `u32` of its own for a function that knows no union.
fn increment(p: *u32) void {
    p.* +%= 1;
}

pub fn incrementPayload(cell: *Failure!u32) Failure!u32 {
    increment(&(try cell.*));
    return cell.*;
}

/// A read only: a shared union is enough.
pub fn readPayload(cell: *const Failure!u32) Failure!u32 {
    const p = &(try cell.*);
    return p.*;
}

comptime {
    _ = &writeAlias8;
    _ = &writeAlias32;
    _ = &writeAliasAny;
    _ = &cleanup8;
    _ = &resetOnError32;
    _ = &payloadBytes32;
    _ = &increment;
    _ = &incrementPayload;
    _ = &readPayload;
}

// The native run (`try_widths_main.zig`, check.sh --native). It uses no `std` beyond the panic
// handler: a test runner does not compile under a small limit.

fn expect(ok: bool) error{Failed}!void {
    if (!ok) return error.Failed;
}

fn holds(comptime T: type, u: anyerror!T, value: T) error{Failed}!void {
    try expect(if (u) |x| x == value else |_| false);
}

fn fails(comptime T: type, u: anyerror!T, err: anyerror) error{Failed}!void {
    try expect(if (u) |_| false else |e| e == err);
}

fn checkAlias(comptime T: type, comptime E: type, comptime f: anytype, first: T, second: T) !void {
    var a: E!T = first;
    try holds(T, f(&a, second), second);
    try holds(T, a, second);
    a = error.Other;
    try fails(T, f(&a, second), error.Other);
    try fails(T, a, error.Other);
}

/// The layout of the unions for a code of `code` bytes, and every function on a payload and an error.
pub fn check(comptime code: usize) error{Failed}!void {
    try expect(@sizeOf(anyerror) == code);
    try expect(@sizeOf(Failure!u8) == 2 * code and @sizeOf(Failure!u32) == 8);
    var a: Failure!u8 = 1;
    var b: Failure!u32 = 1;
    if (a) |*p| try expect(@intFromPtr(p) - @intFromPtr(&a) == code) else |_| return error.Failed;
    if (b) |*p| try expect(@intFromPtr(p) == @intFromPtr(&b)) else |_| return error.Failed;

    try checkAlias(u8, Failure, writeAlias8, 0x01, 0xa1);
    try checkAlias(u32, Failure, writeAlias32, 0x01020304, 0xa1b2c3d4);
    try checkAlias(u32, anyerror, writeAliasAny, 0x01020304, 0xa1b2c3d4);

    var ordinary: u32 = 0;
    var on_error: u32 = 0;
    a = 7;
    try holds(u8, cleanup8(&a, &ordinary, &on_error), 7);
    try expect(ordinary == 1 and on_error == 0);
    a = error.Bad;
    try fails(u8, cleanup8(&a, &ordinary, &on_error), error.Bad);
    try expect(ordinary == 2 and on_error == 1);

    b = 0x01020304;
    try holds(u8, payloadBytes32(&b, 0xaa), 0x01);
    try holds(u32, b, 0x0102aa04);
    try holds(u32, incrementPayload(&b), 0x0102aa05);
    try holds(u32, readPayload(&b), 0x0102aa05);
    b = error.Bad;
    try fails(u8, payloadBytes32(&b, 0xaa), error.Bad);
    try fails(u32, incrementPayload(&b), error.Bad);
    try fails(u32, readPayload(&b), error.Bad);
    try fails(*u32, resetOnError32(&b, 0xa1b2c3d4), error.Bad);
    try holds(u32, b, 0xa1b2c3d4);
}
