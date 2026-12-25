//! Fields of a std model handle (check.sh). `std.Thread` is one whole model value (a thread id)
//! without the native fields, so a field of the *value* (read, addressed in a local, or set by a
//! literal) has no translation and the checker rejects it. A field pointer into memory is an
//! address and translates. `std.mem.Allocator` is no handle: it is the ordinary struct
//! `{ptr, vtable}`, and the same uses of its fields translate.
const std = @import("std");
const Allocator = std.mem.Allocator;
const Thread = std.Thread;
const Impl = @FieldType(Thread, "impl");

// Rejected: `struct_field_val` of the handle.
pub fn implOf(t: Thread) Impl {
    return t.impl;
}

const ThreadHolder = struct { t: Thread, n: u32 };

pub fn nestedImpl(h: ThreadHolder) Impl {
    return h.t.impl;
}

// Rejected: `struct_field_ptr` into a local that the model holds as a value.
pub fn localImpl(t: Thread) Impl {
    var c = t;
    _ = &c;
    return c.impl;
}

pub fn localNestedImpl(t: Thread) Impl {
    var h: ThreadHolder = .{ .t = t, .n = 1 };
    _ = &h;
    return h.t.impl;
}

// Rejected: `aggregate_init` of the handle.
pub fn makeThread(i: Impl) Thread {
    return .{ .impl = i };
}

// Translated: the field's address in memory, and the holder's own fields.
pub fn implAddr(t: *Thread) usize {
    return @intFromPtr(&t.impl) - @intFromPtr(t);
}

pub fn countThread(h: ThreadHolder) u32 {
    return h.n;
}

pub fn passThread(h: ThreadHolder) Thread {
    return h.t;
}

// Translated: the same uses of the fields of an `Allocator`.
pub fn ctxOf(a: Allocator) usize {
    return @intFromPtr(a.ptr);
}

pub fn vtableOf(a: Allocator) usize {
    return @intFromPtr(a.vtable);
}

const Holder = struct { a: Allocator, n: u32 };

pub fn nested(h: Holder) usize {
    return @intFromPtr(h.a.ptr);
}

pub fn localCtx(a: Allocator) usize {
    var c = a;
    _ = &c;
    return @intFromPtr(c.ptr);
}

pub fn localNested(a: Allocator) usize {
    var h: Holder = .{ .a = a, .n = 1 };
    _ = &h;
    return @intFromPtr(h.a.vtable);
}

pub fn make(p: *anyopaque, v: *const Allocator.VTable) Allocator {
    return .{ .ptr = p, .vtable = v };
}

pub fn vtableAddr(a: *Allocator) usize {
    return @intFromPtr(&a.vtable) - @intFromPtr(a);
}

pub fn count(h: Holder) u32 {
    return h.n;
}

pub fn pass(h: Holder) Allocator {
    return h.a;
}

comptime {
    _ = &implOf;
    _ = &nestedImpl;
    _ = &localImpl;
    _ = &localNestedImpl;
    _ = &makeThread;
    _ = &implAddr;
    _ = &countThread;
    _ = &passThread;
    _ = &ctxOf;
    _ = &vtableOf;
    _ = &nested;
    _ = &localCtx;
    _ = &localNested;
    _ = &make;
    _ = &vtableAddr;
    _ = &count;
    _ = &pass;
}
