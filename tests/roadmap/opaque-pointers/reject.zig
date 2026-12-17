//! Uses of an opaque type that Zig compiles, at the translator's boundary (check.sh): the first
//! two are rejected, the others translate since the opaque round trip holds for every pointee
//! (docs/architecture-audit/2026-12-17-error-storage-cast-rules.md).
pub const Handle = opaque {};

// Rejected. A variable of an opaque type exists only as an `extern`: its storage is unknown.
extern var global_handle: Handle;
pub noinline fn externHandle() *Handle {
    return &global_handle;
}

// Rejected. An address is no provenance for the handle, as for `*anyopaque`.
pub noinline fn fromInt(a: usize) *Handle {
    return @ptrFromInt(a);
}

// A handle as a constant: the address of an error-free global behind the opaque type. Nothing is
// viewed through the opaque pointee; a typed view needs a checked recovery.
var backing: u32 = 5;
const backing_handle: *Handle = @ptrCast(&backing);
pub noinline fn globalHandle() *Handle {
    return backing_handle;
}

// A global that holds a handle: the opaque pointee is not followed by the capability walk.
var current: ?*Handle = null;
pub noinline fn setGlobal(h: ?*Handle) void {
    current = h;
}
pub noinline fn getGlobal() ?*Handle {
    return current;
}

// Erasing storage that can hold an error value: the bytes keep their symbolic errors, and a
// recovery as another type reads them as `.unspecified`.
pub noinline fn eraseError(p: *anyerror!u32) *Handle {
    return @ptrCast(p);
}

comptime {
    _ = &setGlobal;
    _ = &getGlobal;
    _ = &eraseError;
    _ = &externHandle;
    _ = &fromInt;
    _ = &globalHandle;
}
