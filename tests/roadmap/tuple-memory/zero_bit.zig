//! A zero-bit tuple field (L07, docs/aggregate-casts.md §Tuples in memory). From Zig 0.16 the
//! `void` field is a runtime field at offset 0 and the tuple is modelled; before 0.16 it is a
//! comptime field, which is outside the subset (`check.sh` requires the rejection there).

pub const Zb = struct { u8, void, u16 };
var gz: Zb = .{ 0, {}, 0 };

/// A zero-bit field between two fields with storage.
pub fn zeroBit(a: u8, b: u16) u16 {
    gz = .{ a, {}, b };
    return gz[0] + gz[2];
}

comptime {
    _ = &zeroBit;
}
