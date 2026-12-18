//! Constant pointers to a global behind an opaque pointee (check.sh): a string literal passed as
//! `*const anyopaque`, translate-c's form of a literal passed to a C `void *` parameter
//! (`@constCast("…")` to `?*anyopaque`), and a handle constant of a `var` global. The pointer
//! addresses the global's own bytes; a typed pointer recovered from it reads them, and a write
//! through it into the literal (`writeLiteral`, not run by `main`) is illegal: the literal is a
//! `const` global.
const std = @import("std");

pub const Handle = opaque {};

noinline fn read(p: *const anyopaque, n: usize) u8 {
    const b: [*]const u8 = @ptrCast(p);
    return b[n % 5];
}

noinline fn write(p: *anyopaque, n: usize) u8 {
    const b: [*]u8 = @ptrCast(p);
    b[n % 5] = 'j';
    return b[0];
}

/// A literal's bytes through `*const anyopaque`.
pub noinline fn viaAny(n: usize) u8 {
    return read("hello", n);
}

/// translate-c's form: `@constCast` of a literal to `?*anyopaque`.
pub noinline fn viaConstCast(n: usize) u8 {
    const p: ?*anyopaque = @constCast("hello");
    return read(p.?, n);
}

/// A write into the literal through the recovered `[*]u8`: illegal (a `const` global).
pub noinline fn writeLiteral(n: usize) u8 {
    const p: ?*anyopaque = @constCast("hello");
    return write(p.?, n);
}

/// A handle constant: the address of a `var` global behind an opaque type.
var backing: u32 = 5;
const backing_handle: *Handle = @ptrCast(&backing);

pub noinline fn handleConst() *Handle {
    return backing_handle;
}

pub noinline fn handleValue() u32 {
    const p: *u32 = @ptrCast(@alignCast(handleConst()));
    return p.*;
}

comptime {
    _ = &viaAny;
    _ = &viaConstCast;
    _ = &writeLiteral;
    _ = &handleValue;
}

pub fn main() void {
    std.debug.print("literal {d} {d} {d} {d}\n", .{ viaAny(0), viaAny(4), viaConstCast(1), viaConstCast(7) });
    std.debug.print("handle {d}\n", .{handleValue()});
}
