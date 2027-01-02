//! `@reduce` of `f80` lanes, of which the model has no vector at big endian (docs/air-semantics.md, V02).

/// On aarch64 compiler_rt reads the lanes, which must be canonical.
pub fn sum80(v: @Vector(2, f80)) f80 {
    return @reduce(.Add, v);
}

pub fn product80(v: @Vector(2, f80)) f80 {
    return @reduce(.Mul, v);
}

comptime {
    _ = &sum80;
    _ = &product80;
}
