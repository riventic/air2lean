//! Loads whose value nothing reads (`Air2Lean/SemDiscard.lean`): of each kind of value, with undefined bytes, on a
//! path of the function, in a loop, and in a concurrent function. `discard_certificates.py` elaborates the certificates.
const E = error{ Bad, Other };
const Row = struct { id: u32, on: bool, big: u64 };
const Mode = enum(u8) { off, on, auto };
const Event = union(enum) { none, count: u32, pair: [2]u8 };
const Flags = packed struct(u8) { a: u3, b: bool, rest: u4 };
const Raw = extern union { word: u32, bytes: [4]u8 };

pub fn word(p: *const u32) void {
    _ = p.*;
}
/// Padding bits.
pub fn narrow(p: *const u24) void {
    _ = p.*;
}
pub fn flag(p: *const bool) void {
    _ = p.*;
}
pub fn mode(p: *const Mode) void {
    _ = p.*;
}
pub fn ratio(p: *const f64) void {
    _ = p.*;
}
pub fn pointer(p: *const *u32) void {
    _ = p.*;
}
pub fn slice(p: *const []const u8) void {
    _ = p.*;
}
pub fn row(p: *const Row) void {
    _ = p.*;
}
pub fn items(p: *const [5]u16) void {
    _ = p.*;
}
pub fn optional(p: *const ?u32) void {
    _ = p.*;
}
pub fn event(p: *const Event) void {
    _ = p.*;
}
pub fn flags(p: *const Flags) void {
    _ = p.*;
}
pub fn raw(p: *const Raw) void {
    _ = p.*;
}
/// The access has the pointer's alignment, not the type's.
pub fn unaligned(p: *align(1) const u64) void {
    _ = p.*;
}
/// The bytes are undefined: no illegal behaviour in the generated code, nor in the semantics.
pub fn cleared(p: *u32) void {
    p.* = undefined;
    _ = p.*;
}
/// Between two stores, and beside a load that is read.
pub fn between(p: *u32, q: *Row) u32 {
    p.* = 1;
    _ = q.*;
    q.id = 2;
    return p.*;
}
pub fn branch(p: *const u32, q: *const Row, c: bool) u32 {
    if (c) {
        _ = q.*;
        return 1;
    }
    _ = p.*;
    return p.*;
}
pub fn caller(p: *const Row) u32 {
    row(p);
    return p.id;
}
pub fn repeated(p: *const [4]u32, n: usize) usize {
    var i: usize = 0;
    while (i < n) : (i += 1) _ = p.*;
    return i;
}
/// The payload behind the pointer is the error union's: the load of the whole is not read.
pub fn payload(p: *E!u32) E!*u32 {
    return &(try p.*);
}
/// The load is after another step and is the last one.
pub fn unwrapped(p: ?*const Row) void {
    _ = p.?.*;
}
/// Its bytes are in the state at a `try`, whose cases the proof splits.
pub fn tried(p: *const Row, q: *E!u32) E!u32 {
    _ = p.*;
    const v = &(try q.*);
    v.* = 3;
    return v.*;
}
/// The cases of a switch are the generated function's.
pub fn switched(p: *const Row, m: Mode) u32 {
    _ = p.*;
    return switch (m) {
        .off => 1,
        .on => 5,
        .auto => 7,
    };
}
/// Concurrent, by its atomic operation.
pub fn published(done: *u32, p: *const Row) void {
    _ = p.*;
    @atomicStore(u32, done, 1, .release);
}
pub fn announced(p: ?*const Row, q: *E!u32, done: *u32) E!u32 {
    _ = p.?.*;
    const v = &(try q.*);
    @atomicStore(u32, done, 1, .release);
    return v.*;
}
comptime {
    _ = &word;
    _ = &narrow;
    _ = &flag;
    _ = &mode;
    _ = &ratio;
    _ = &pointer;
    _ = &slice;
    _ = &row;
    _ = &items;
    _ = &optional;
    _ = &event;
    _ = &flags;
    _ = &raw;
    _ = &unaligned;
    _ = &cleared;
    _ = &between;
    _ = &branch;
    _ = &caller;
    _ = &repeated;
    _ = &payload;
    _ = &unwrapped;
    _ = &tried;
    _ = &switched;
    _ = &published;
    _ = &announced;
}
