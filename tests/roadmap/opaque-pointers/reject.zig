//! Boundary cases of opaque pointers. An opaque extern and the recovery from an integer are
//! rejected. The other cases exercise the opaque round trip, also of a constant handle over a
//! global that holds an error value.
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
    _ = &errorHandle;
    _ = &errorAddr;
    _ = &errorEq;
}

// A constant handle over a global that holds an error value: it views nothing, so it is returned,
// compared and converted like any other pointer.
var failing: anyerror!u32 = 5;
const failing_handle: *Handle = @ptrCast(&failing);
pub noinline fn errorHandle() *Handle {
    return failing_handle;
}
pub noinline fn errorEq(h: *Handle) bool {
    return h == failing_handle;
}
pub noinline fn errorAddr() usize {
    return @intFromPtr(failing_handle);
}
