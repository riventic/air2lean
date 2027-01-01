//! Lanes by an index of the run, which Zig has up to 0.15 (`Air2Lean/SemVecLane.lean`). `type_certificates.py`
//! elaborates the certificates.

const F = @Vector(4, f32);
const W = @Vector(4, u32);

pub fn lane(v: W, i: usize) u32 {
    return v[i];
}

pub fn floatLane(v: F, i: usize) f32 {
    return v[i];
}

pub fn total(v: W) u32 {
    var sum: u32 = 0;
    for (0..4) |i| sum +%= v[i];
    return sum;
}

comptime {
    _ = &lane;
    _ = &floatLane;
    _ = &total;
}
