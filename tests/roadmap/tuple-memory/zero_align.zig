//! A tuple whose largest alignment is a zero-bit field's (L07, docs/upstream/tuple-size-alignment.md).
//! Zig 0.16.0 and 0.17.1 give `struct { u8, [0]u64 }` alignment 8 but size 1, which is not the
//! tuple rule (`tupleLayoutError?`): `check.sh` requires the rejection wherever the export has that
//! layout. Before 0.16 the `[0]u64` is a comptime field and the tuple translates. The tuple is read
//! through a pointer: a global of this type trips an assertion of the 0.16.0 compiler (`reached unreachable code` in a
//! build with safety checks; the upstream draft).

pub const Za = struct { u8, [0]u64 };

/// A field of the tuple, read through a pointer.
pub fn zeroAlign(p: *const Za) u8 {
    return p[0];
}

comptime {
    _ = &zeroAlign;
}
