//! Functions of the environment, bound through the model registry at the target's pointer width
//! (docs/external-models.md §Pointer width; README.md): an extern function that takes a pointer
//! and a length and returns a length, and a function of a module without AIR that takes a slice.
const filler = @import("filler.zig");

/// Writes `byte` to the `len` bytes at `ptr`; returns the number of bytes written.
extern fn fill_bytes(ptr: [*]u8, len: usize, byte: u8) usize;

/// Clears the bytes of `buf[0..len]` from `keep` on; returns how many that is.
export fn clearTail(buf: [*]u8, len: usize, keep: usize) usize {
    if (keep >= len) return 0;
    return fill_bytes(buf + keep, len - keep, 0);
}

/// Clears `buf[0..len]` through the function that takes a slice.
export fn clearAll(buf: [*]u8, len: usize) void {
    filler.fill(buf[0..len], 0);
}
