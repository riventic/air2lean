const std = @import("std");

/// M04: sentinel buffers of the scalar item kinds whose encoding is none of `wide.zig`'s and
/// `kinds.zig`'s, kept through a caller-supplied allocator: a float with padding bytes
/// (`[:1]f80`, 10 of its 16 bytes hold the value), a packed struct (`[:s]P`, stored as its backing
/// integer) and a non-exhaustive enum with an unnamed sentinel. The operations are `wide.zig`'s.
/// `Z` holds the sentinel, so a copy's name is the same on every Zig version (a value's spelling
/// is not).
fn Buf(comptime Z: type) type {
    const T = @TypeOf(Z.z);
    return struct {
        fn make(a: std.mem.Allocator, n: usize) ![:Z.z]T {
            return a.allocSentinel(T, n, Z.z);
        }
        fn append(a: std.mem.Allocator, s: [:Z.z]T, c: T) ![:Z.z]T {
            const g = try a.realloc(s.ptr[0 .. s.len + 1], s.len + 2);
            g[s.len] = c;
            g[s.len + 1] = Z.z;
            return g[0 .. s.len + 1 :Z.z];
        }
        fn resize(a: std.mem.Allocator, s: [:Z.z]T, n: usize) ![:Z.z]T {
            const g = try a.realloc(s.ptr[0 .. s.len + 1], n + 1);
            g[n] = Z.z;
            return g[0..n :Z.z];
        }
        fn release(a: std.mem.Allocator, s: [:Z.z]T) void {
            a.free(s);
        }
    };
}

const P = packed struct(u32) { a: u8, b: i24 };
const N = enum(u16) { a, b, _ };

const Ext80 = struct {
    const z: f80 = 1;
};
const Pack = struct {
    const z: P = .{ .a = 1, .b = -1 };
};
const Open = struct {
    const z: N = @enumFromInt(9);
};

comptime {
    for (.{ Buf(Ext80), Buf(Pack), Buf(Open) }) |B| {
        _ = &B.make;
        _ = &B.append;
        _ = &B.resize;
        _ = &B.release;
    }
}
