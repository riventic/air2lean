//! The definitions of `fnptr.zig`'s extern functions (X01): each takes, returns or is passed a
//! pointer to a C function, whose type the declarations write differently.

export fn lib_apply(f: *const fn (?*const u8) callconv(.c) c_int, p: ?*const u8) c_int {
    return f(p);
}

export fn lib_at(f: *const fn (*const anyopaque) callconv(.c) c_int, base: [*]const u8, off: usize) c_int {
    return f(base + off);
}

export fn lib_text(f: *const fn ([*]const u8) callconv(.c) usize, s: [*]const u8) usize {
    return f(s);
}

export fn lib_pick(f: *const fn (c_int) callconv(.c) *const u8, k: c_int) u8 {
    return f(k).*;
}

/// Takes the result and does not read it.
export fn lib_drop(f: *const fn (c_int) callconv(.c) *const u8, k: c_int) u8 {
    _ = f(k);
    return 1;
}

fn half(p: *const u16) callconv(.c) c_int {
    return p.* / 2;
}

export fn lib_nest(f: *const fn (*const fn (*const u16) callconv(.c) c_int) callconv(.c) c_int) c_int {
    return f(&half);
}

fn next(p: *const u32) callconv(.c) u32 {
    return p.* +% 1;
}

export fn lib_get() *const fn (*const u32) callconv(.c) u32 {
    return &next;
}

export fn lib_same(f: *const fn (*const i8) callconv(.c) i8) *const fn (*const i8) callconv(.c) i8 {
    return f;
}

const Ops = extern struct { f: *const fn (*const i16) callconv(.c) i16 };

export fn lib_ops(ops: *const Ops, p: *const i16) i16 {
    return ops.f(p);
}
