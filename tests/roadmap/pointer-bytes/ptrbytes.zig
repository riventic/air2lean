// A pointer read from integer bytes (MM-11, docs/architecture-audit/2026-12-08-pointer-from-int-bytes.md).
// A non-allowzero pointer type cannot hold address 0 and a pointer type of alignment A cannot hold
// an address that is not a multiple of A: making one is illegal behaviour, however it is made
// (`@ptrFromInt` checks it; a load of integer bytes as the pointer does not). The model reads no
// pointer from integer bytes at all (`.illegal`, a conservative over-approximation: `punned`);
// `main` (native.zig) shows that the native result of the two illegal cases depends on the build
// mode.
const std = @import("std");

// The audit note's two counterexamples: the callee is not inlined, so the optimizer folds its
// test with the parameter's `nonnull` and `align 4` attributes.
pub noinline fn isZero(p: *u8) bool {
    return @intFromPtr(p) == 0;
}
pub export fn probe(x: *const usize) bool {
    const pp: *const *u8 = @ptrCast(x);
    return isZero(pp.*);
}
pub noinline fn low(p: *u32) usize {
    return @intFromPtr(p) & 3;
}
pub export fn probeAlign(x: *const usize) usize {
    const pp: *const *u32 = @ptrCast(x);
    return low(pp.*);
}

// The family: each reads a pointer of another kind or position from integer bytes and returns
// its address (the model: `.illegal`; `?*T`, allowzero and C pointers: zero bytes are null).
pub export fn one8(x: *const usize) usize {
    const pp: *const *u8 = @ptrCast(x);
    return @intFromPtr(pp.*);
}
pub export fn one32(x: *const usize) usize {
    const pp: *const *u32 = @ptrCast(x);
    return @intFromPtr(pp.*);
}
pub export fn many64(x: *const usize) usize {
    const pp: *const [*]u64 = @ptrCast(x);
    return @intFromPtr(pp.*);
}
pub export fn sentinel16(x: *const usize) usize {
    const pp: *const [*:0]u16 = @ptrCast(x);
    return @intFromPtr(pp.*);
}
pub export fn slicePtr(x: *const [2]usize) usize {
    const pp: *const []u32 = @ptrCast(x);
    return @intFromPtr(pp.*.ptr);
}
pub export fn fnPtr(x: *const usize) usize {
    const pp: *const *const fn () callconv(.c) void = @ptrCast(x);
    return @intFromPtr(pp.*);
}
pub const Holder = extern struct { tag: usize, p: *u32 };
pub export fn structField(x: *const [2]usize) usize {
    const hp: *const Holder = @ptrCast(x);
    const h = hp.*;
    return @intFromPtr(h.p);
}
pub export fn arrayItem(x: *const [2]usize) usize {
    const ap: *const [2]*u32 = @ptrCast(x);
    const a = ap.*;
    return @intFromPtr(a[1]);
}
pub export fn optional32(x: *const usize) usize {
    const pp: *const ?*u32 = @ptrCast(x);
    return if (pp.*) |p| @intFromPtr(p) else 7;
}
pub const Word = extern union { int: usize, ptr: *u32 };
pub export fn unionField(x: *const usize) usize {
    var w: Word = .{ .int = x.* };
    _ = &w;
    return @intFromPtr(w.ptr);
}
pub export fn fromBytes(b: *const [@sizeOf(usize)]u8) usize {
    var p: *u32 = undefined;
    const dst: *[@sizeOf(usize)]u8 = @ptrCast(&p);
    @memcpy(dst, b);
    return @intFromPtr(p);
}
pub export fn atomic32(x: *const usize) usize {
    const pp: *const *u32 = @ptrCast(x);
    return @intFromPtr(@atomicLoad(*u32, pp, .seq_cst));
}

// The over-approximation: a valid address written as an integer and read back as a pointer is a
// pointer natively (`true`); the model reads no pointer from integer bytes (`.illegal`).
pub export fn punned(t: *u32) bool {
    var w: usize = @intFromPtr(t);
    _ = &w;
    const pp: *const *u32 = @ptrCast(&w);
    return @intFromPtr(pp.*) == @intFromPtr(t);
}

// Unchanged: address 0 is a value of an allowzero or C pointer and the null of `?*T`; a pointer
// that is stored and loaded keeps its own bytes.
pub export fn allowzero32(x: *const usize) usize {
    const pp: *const *allowzero u32 = @ptrCast(x);
    return @intFromPtr(pp.*);
}
pub export fn cPtr32(x: *const usize) usize {
    const pp: *const [*c]u32 = @ptrCast(x);
    return @intFromPtr(pp.*);
}
pub export fn roundTrip(p: *u32) usize {
    var slot: [1]*u32 = .{p};
    _ = &slot;
    return @intFromPtr(slot[0]);
}
