// A pointer read from integer bytes (MM-11, docs/architecture-audit/2026-12-08-pointer-from-int-bytes.md).
// A non-allowzero pointer type cannot hold address 0 and a pointer type of alignment A cannot hold
// an address that is not a multiple of A: making one is illegal behaviour, however it is made
// (`@ptrFromInt` checks it; a load of integer bytes as the pointer does not). The model says
// `.illegal` for both; `main` (native.zig) shows that the native result depends on the build mode.
const std = @import("std");

// The audit note's two counterexamples: the callee is not inlined, so the optimizer folds its
// test with the parameter's `nonnull` and `align 4` attributes.
pub noinline fn isZero(p: *u8) bool {
    return @intFromPtr(p) == 0;
}
pub noinline fn probe(x: *const usize) bool {
    const pp: *const *u8 = @ptrCast(x);
    return isZero(pp.*);
}
pub noinline fn low(p: *u32) usize {
    return @intFromPtr(p) & 3;
}
pub noinline fn probeAlign(x: *const usize) usize {
    const pp: *const *u32 = @ptrCast(x);
    return low(pp.*);
}

// The family: each reads a pointer of another kind or position from integer bytes and returns
// its address (the model: the address, or `.illegal` at 0 or a misaligned address).
pub noinline fn one8(x: *const usize) usize {
    const pp: *const *u8 = @ptrCast(x);
    return @intFromPtr(pp.*);
}
pub noinline fn one32(x: *const usize) usize {
    const pp: *const *u32 = @ptrCast(x);
    return @intFromPtr(pp.*);
}
pub noinline fn many64(x: *const usize) usize {
    const pp: *const [*]u64 = @ptrCast(x);
    return @intFromPtr(pp.*);
}
pub noinline fn sentinel16(x: *const usize) usize {
    const pp: *const [*:0]u16 = @ptrCast(x);
    return @intFromPtr(pp.*);
}
pub noinline fn slicePtr(x: *const [2]usize) usize {
    const pp: *const []u32 = @ptrCast(x);
    return @intFromPtr(pp.*.ptr);
}
pub noinline fn fnPtr(x: *const usize) usize {
    const pp: *const *const fn () callconv(.c) void = @ptrCast(x);
    return @intFromPtr(pp.*);
}
pub const Holder = extern struct { tag: usize, p: *u32 };
pub noinline fn structField(x: *const [2]usize) usize {
    const hp: *const Holder = @ptrCast(x);
    const h = hp.*;
    return @intFromPtr(h.p);
}
pub noinline fn arrayItem(x: *const [2]usize) usize {
    const ap: *const [2]*u32 = @ptrCast(x);
    const a = ap.*;
    return @intFromPtr(a[1]);
}
pub noinline fn optional32(x: *const usize) usize {
    const pp: *const ?*u32 = @ptrCast(x);
    return if (pp.*) |p| @intFromPtr(p) else 7;
}
pub const Word = extern union { int: usize, ptr: *u32 };
pub noinline fn unionField(x: usize) usize {
    var w: Word = .{ .int = x };
    _ = &w;
    return @intFromPtr(w.ptr);
}
pub noinline fn fromBytes(b: *const [8]u8) usize {
    var p: *u32 = undefined;
    @memcpy(std.mem.asBytes(&p), b);
    return @intFromPtr(p);
}
pub noinline fn atomic32(x: *const usize) usize {
    const pp: *const *u32 = @ptrCast(x);
    return @intFromPtr(@atomicLoad(*u32, pp, .seq_cst));
}

// Unchanged: address 0 is a value of an allowzero or C pointer and the null of `?*T`; a pointer
// that is stored and loaded keeps its own bytes.
pub noinline fn allowzero32(x: *const usize) usize {
    const pp: *const *allowzero u32 = @ptrCast(x);
    return @intFromPtr(pp.*);
}
pub noinline fn cPtr32(x: *const usize) usize {
    const pp: *const [*c]u32 = @ptrCast(x);
    return @intFromPtr(pp.*);
}
pub noinline fn roundTrip(p: *u32) usize {
    var slot: [1]*u32 = .{p};
    _ = &slot;
    return @intFromPtr(slot[0]);
}
