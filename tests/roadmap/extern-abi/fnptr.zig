//! X01: pointers to C functions through the C-ABI conversion at a bound extern call
//! (docs/c-frontend.md §C-ABI conversion). The definitions are in `fnptr_lib.zig`; every
//! declaration here types a function pointer, its parameters or its result differently. Case `k`
//! selects one call; "illegal" marks the calls that pass a value which the type of the function
//! that takes it does not admit (Fnptr/Eval.lean, Fnptr/Text.lean). A function that
//! ignores its parameter shows that the conversion itself rejects the value.

comptime {
    _ = @import("fnptr_lib.zig");
}

extern fn lib_apply(f: ?*const fn (*const u8) callconv(.c) c_int, p: [*c]const u8) c_int;
extern fn lib_at(f: *const fn (*align(4) const u8) callconv(.c) c_int, base: [*]const u8, off: usize) c_int;
extern fn lib_text(f: ?*const fn ([*:0]const u8) callconv(.c) usize, s: [*]const u8) usize;
extern fn lib_pick(f: *const fn (c_int) callconv(.c) ?*const u8, k: c_int) u8;
extern fn lib_drop(f: *const fn (c_int) callconv(.c) ?*const u8, k: c_int) u8;
extern fn lib_nest(f: *const fn (?*const fn (?*const u16) callconv(.c) c_int) callconv(.c) c_int) c_int;
extern fn lib_get() ?*const fn (?*const u32) callconv(.c) u32;
extern fn lib_same(f: ?*const fn (?*const i8) callconv(.c) i8) ?*const fn (?*const i8) callconv(.c) i8;
extern fn lib_ops(ops: *const Ops, p: *const i16) i16;

/// Another declaration of `lib_apply`: a second function type that converts to the definition's.
const other = struct {
    extern fn lib_apply(f: *const fn ([*c]const u8) callconv(.c) c_int, p: ?*const u8) c_int;
};

const bytes = [8]u8{ 7, 11, 13, 17, 19, 23, 29, 31 };

fn one(p: *const u8) callconv(.c) c_int {
    return p.*;
}

fn two(p: *const u8) callconv(.c) c_int {
    return @as(c_int, p.*) * 2;
}

fn orZero(p: [*c]const u8) callconv(.c) c_int {
    return if (p == null) 0 else p.*;
}

fn ignored(p: *const u8) callconv(.c) c_int {
    _ = p;
    return 5;
}

/// The definition's parameter is `?*const u8`, that of `one`, `two` and `ignored` is `*const u8`.
pub export fn apply_case(k: u32) c_int {
    return switch (k) {
        0 => lib_apply(&one, &bytes[1]), // 11
        1 => lib_apply(&two, &bytes[1]), // 22
        2 => lib_apply(&one, null), // illegal: null into `one`'s parameter
        3 => lib_apply(null, &bytes[1]), // illegal: a null function
        4 => lib_apply(&ignored, &bytes[1]), // 5
        else => lib_apply(&ignored, null), // illegal, although `ignored` does not read it
    };
}

/// `orZero` takes a null pointer, through the same call in `lib_apply`.
pub export fn other_case(k: u32) c_int {
    return other.lib_apply(&orZero, if (k == 0) &bytes[2] else null); // 13, 0
}

fn aligned(p: *align(4) const u8) callconv(.c) c_int {
    return p.*;
}

fn address(p: *align(4) const u8) callconv(.c) c_int {
    _ = p;
    return 3;
}

/// The definition passes `*const anyopaque`, `aligned` and `address` take `*align(4) const u8`.
pub export fn at_case(off: usize) c_int {
    var words = [2]u32{ 0x01010107, 0x01010113 };
    words[1] +%= 0; // a stack block, aligned to 4
    // 0: 7, 4: 19, 8 and 12: 3, else illegal: misaligned
    return lib_at(if (off < 8) &aligned else &address, @ptrCast(&words), off & 7);
}

fn length(s: [*:0]const u8) callconv(.c) usize {
    var n: usize = 0;
    while (s[n] != 0) n += 1;
    return n;
}

fn untouched(s: [*:0]const u8) callconv(.c) usize {
    _ = s;
    return 4;
}

/// The definition passes `[*]const u8`, `length` and `untouched` take `[*:0]const u8`.
pub export fn text_case(k: u32) usize {
    const closed = [4]u8{ 'a', 'b', 'c', 0 };
    // 0: 3, 2: 4, 1 and 3 illegal: no sentinel
    return lib_text(if (k < 2) &length else &untouched, if (k & 1 == 0) &closed else &bytes);
}

fn pick(k: c_int) callconv(.c) ?*const u8 {
    return if (k < 8) &bytes[@intCast(k & 7)] else null;
}

/// `pick` returns `?*const u8`, the definitions take the result as `*const u8` (`lib_drop` does
/// not read it).
pub export fn pick_case(k: u32) u8 {
    // k < 8: bytes[k], 16 <= k < 24: 1, else illegal: a null result
    return if (k < 16) lib_pick(&pick, @intCast(k)) else lib_drop(&pick, @intCast(k & 15));
}

const halves = [2]u16{ 40, 60 };

fn withHalf(f: ?*const fn (?*const u16) callconv(.c) c_int) callconv(.c) c_int {
    return f.?(&halves[0]) + f.?(&halves[1]);
}

fn withNull(f: ?*const fn (?*const u16) callconv(.c) c_int) callconv(.c) c_int {
    return f.?(null);
}

/// A function pointer passed to a converted function pointer: the definition's `half` takes
/// `*const u16`, `withHalf` and `withNull` call it through `?*const u16`.
pub export fn nest_case(k: u32) c_int {
    return lib_nest(if (k == 0) &withHalf else &withNull); // 50, illegal: null into `half`
}

/// A function pointer in the result: the definition's `next` takes `*const u32`.
pub export fn get_case(k: u32) u32 {
    const f = lib_get().?;
    const x: u32 = 41;
    return f(if (k == 0) &x else null); // 42, illegal: null into `next`
}

fn plus(p: ?*const i8) callconv(.c) i8 {
    return if (p) |q| q.* +% 1 else -1;
}

fn minus(p: ?*const i8) callconv(.c) i8 {
    return if (p) |q| q.* -% 1 else 1;
}

/// The converted pointer is the address of the same function: equal to it and to no other one,
/// and a call through it runs that function, null included.
pub export fn same_case(k: u32) i32 {
    const f: ?*const fn (?*const i8) callconv(.c) i8 = if (k & 1 == 0) &plus else &minus;
    const g = lib_same(f);
    const x: i8 = 50;
    var r: i32 = g.?(if (k < 2) &x else null);
    if (g == f) r += 1000;
    if (g == @as(@TypeOf(f), &plus)) r += 2000;
    return r; // 3051 1049 2999 1001
}

const Ops = extern struct { f: ?*const fn (?*const i16) callconv(.c) i16 };

fn neg(p: ?*const i16) callconv(.c) i16 {
    return -%p.?.*;
}

/// A function pointer in a struct behind a pointer: no value of that type crosses the call, so
/// nothing converts it, and the definition's call through it is illegal in the model (a
/// conservative rejection: natively it runs `neg`).
pub export fn ops_case() i16 {
    const ops: Ops = .{ .f = &neg };
    const x: i16 = 5;
    return lib_ops(&ops, &x);
}
