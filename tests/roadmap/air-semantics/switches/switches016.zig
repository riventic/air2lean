//! Labelled switches on a packed struct (Zig 0.16.0 and 0.17.1; a compile error before), whose items are compared by
//! their bits (`Sem.packedEq`). `loop_certificates.py` elaborates the certificates.

const Flags = packed struct(u8) { a: bool, b: bool, n: u6 };
const Real = packed struct(u40) { f: f32, a: u8 };

/// Every bit is determined.
pub fn flags(x: Flags) u8 {
    sw: switch (x) {
        .{ .a = false, .b = false, .n = 0 } => return 0,
        .{ .a = true, .b = true, .n = 1 } => continue :sw .{ .a = true, .b = false, .n = 2 },
        else => |f| return f.n,
    }
}

/// The bits of a NaN are not.
pub fn real(x: f32) u8 {
    sw: switch (Real{ .f = x, .a = 1 }) {
        .{ .f = 1.5, .a = 1 } => continue :sw .{ .f = x, .a = 2 },
        .{ .f = 1.5, .a = 2 } => return 1,
        else => |r| return r.a,
    }
}

comptime {
    _ = &flags;
    _ = &real;
}
