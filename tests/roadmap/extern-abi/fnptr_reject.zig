//! X01: function pointers that the C-ABI conversion does not cover (test_cli.py). Each function
//! passes a pointer to a function type that differs from the definition's beyond the pointer
//! rules; the definitions are in `Definitions`.

const Pair = extern struct { a: i32, b: i32 };
const Same = extern struct { a: i32, b: i32 };

const Definitions = struct {
    export fn rej_variadic(f: *const fn (c_int) callconv(.c) c_int) c_int {
        return f(1);
    }
    export fn rej_convention(f: *const fn (c_short) callconv(.{ .x86_64_win = .{} }) c_int) c_int {
        return f(1);
    }
    export fn rej_width(f: *const fn (c_int, u8) callconv(.c) c_int) c_int {
        return f(1, 2);
    }
    export fn rej_count(f: *const fn (u16, u16) callconv(.c) c_int) c_int {
        return f(1, 2);
    }
    export fn rej_result(f: *const fn (u32) callconv(.c) c_int) c_int {
        return f(1);
    }
    export fn rej_align(f: *align(16) const fn (u64) callconv(.c) c_int) c_int {
        return f(1);
    }
    export fn rej_noalias(f: *const fn (*u8, *u8) callconv(.c) c_int, p: *u8) c_int {
        return f(p, p);
    }
    export fn rej_data(f: *const fn (i8) callconv(.c) c_int) c_int {
        return f(1);
    }
    export fn rej_struct(f: *const fn (Same) callconv(.c) c_int) c_int {
        return f(.{ .a = 1, .b = 2 });
    }
    fn small(x: i8) callconv(.c) i8 {
        return x;
    }
    export fn rej_nested(f: *const fn (*const fn (i8) callconv(.c) i8) callconv(.c) c_int) c_int {
        return f(&small);
    }
};

comptime {
    _ = Definitions;
}

extern fn rej_variadic(f: *const fn (c_int, ...) callconv(.c) c_int) c_int;
extern fn rej_convention(f: *const fn (c_short) callconv(.c) c_int) c_int;
extern fn rej_width(f: *const fn (c_long, u8) callconv(.c) c_int) c_int;
extern fn rej_count(f: *const fn (u16) callconv(.c) c_int) c_int;
extern fn rej_result(f: *const fn (u32) callconv(.c) void) c_int;
extern fn rej_align(f: *const fn (u64) callconv(.c) c_int) c_int;
extern fn rej_noalias(f: *const fn (noalias *u8, *u8) callconv(.c) c_int, p: *u8) c_int;
extern fn rej_data(f: ?*const anyopaque) c_int;
extern fn rej_struct(f: *const fn (Pair) callconv(.c) c_int) c_int;
extern fn rej_nested(f: *const fn (*const fn (c_long) callconv(.c) i8) callconv(.c) c_int) c_int;

/// A variadic function type against a fixed parameter list.
pub export fn variadic(f: *const fn (c_int, ...) callconv(.c) c_int) c_int {
    return rej_variadic(f);
}

fn short(x: c_short) callconv(.c) c_int {
    return x;
}

/// Two calling conventions.
pub export fn convention() c_int {
    return rej_convention(&short);
}

fn wide(x: c_long, y: u8) callconv(.c) c_int {
    return @intCast(x + y);
}

/// Integer parameters of two widths.
pub export fn width() c_int {
    return rej_width(&wide);
}

fn single(x: u16) callconv(.c) c_int {
    return x;
}

/// Two parameter counts.
pub export fn count() c_int {
    return rej_count(&single);
}

fn nothing(x: u32) callconv(.c) void {
    _ = x;
}

/// A result against none.
pub export fn result() c_int {
    return rej_result(&nothing);
}

fn long(x: u64) callconv(.c) c_int {
    return @truncate(@as(i64, @bitCast(x)));
}

/// A definition that asserts a function's alignment.
pub export fn alignment() c_int {
    return rej_align(&long);
}

/// A `noalias` parameter, which the definition's call does not promise.
pub export fn noalias_param(f: *const fn (noalias *u8, *u8) callconv(.c) c_int, p: *u8) c_int {
    return rej_noalias(f, p);
}

/// A data pointer for a function pointer.
pub export fn data(f: ?*const anyopaque) c_int {
    return rej_data(f);
}

fn sum(p: Pair) callconv(.c) c_int {
    return p.a + p.b;
}

/// Struct parameters by value of two declarations.
pub export fn structs() c_int {
    return rej_struct(&sum);
}

fn nest(f: *const fn (c_long) callconv(.c) i8) callconv(.c) c_int {
    return f(5);
}

/// The definition passes `fn (i8) i8` to `nest`, which calls it with a `c_long`.
pub export fn nested() c_int {
    return rej_nested(&nest);
}
