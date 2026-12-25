//! X01: function types whose printed name misstates their signature, because the name of another
//! type is part of it (test_cli.py). The C-ABI conversion reads the exported signature
//! (docs/air-json.md §Function types), so the names here change nothing.

/// A pointer to a function pointer of Zig's own calling convention: a C function can take it (the
/// compiler refuses the function pointer itself).
const Zigs = *const *const fn (u32) void;

const @"callconv(.c)" = opaque {};

fn Wrap(comptime F: type) type {
    return extern struct {
        x: u8,
        const Function = F;
    };
}

const Definitions = struct {
    export fn names_hidden(f: *const fn (?*const @"callconv(.c)", Zigs) callconv(.c) c_int, g: Zigs) c_int {
        return f(null, g);
    }
    export fn names_wrapped(f: *const fn (?*const Wrap(fn (u8) void)) callconv(.c) c_int, p: *const Wrap(fn (u8) void)) c_int {
        return f(p);
    }
};

comptime {
    _ = Definitions;
}

extern fn names_hidden(f: *const fn (*const @"callconv(.c)", Zigs) callconv(.c) c_int, g: Zigs) c_int;
extern fn names_wrapped(f: *const fn (*const Wrap(fn (u8) void)) callconv(.c) c_int, p: *const Wrap(fn (u8) void)) c_int;

fn five(_: *const @"callconv(.c)", _: Zigs) callconv(.c) c_int {
    return 5;
}

/// The function type names one of Zig's own calling convention: rejected. The name of the other
/// parameter's type reads like the missing `callconv(.c)`.
pub export fn hidden(g: Zigs) c_int {
    return names_hidden(&five, g);
}

fn read(p: *const Wrap(fn (u8) void)) callconv(.c) c_int {
    return p.x;
}

/// C functions of a pointer to a struct: converted, as for every other struct behind a pointer (its
/// fields are not looked at). The struct's name holds a function type without a calling convention.
pub export fn wrapped(p: *const Wrap(fn (u8) void)) c_int {
    return names_wrapped(&read, p);
}
