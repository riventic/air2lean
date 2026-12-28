//! `@bitCast` between a packed struct and an enum (Zig 0.17): the bits of the one, and then the check of the
//! other's tag. See `casts.zig`.

const Kind = enum(u3) { low, mid, high };
const Mode = enum(u16) { off, on, _ };

const T = packed struct(u3) { low: u2, high: bool };
const H = packed struct(u16) { half: f16 };

pub fn toKind(v: T) Kind {
    return @bitCast(v);
}
pub fn fromKind(v: Kind) T {
    return @bitCast(v);
}
/// An open enum, from bits that a NaN leaves undetermined.
pub fn toMode(v: H) Mode {
    return @bitCast(v);
}
pub fn fromMode(v: Mode) H {
    return @bitCast(v);
}

comptime {
    _ = &toKind;
    _ = &fromKind;
    _ = &toMode;
    _ = &fromMode;
}
