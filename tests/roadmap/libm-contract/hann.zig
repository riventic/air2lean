//! F02: a numeric client of `@cos`. The Hann window `(1 - cos (2 pi i / n)) / 2` fades a block of `n` samples in
//! and out before a Fourier transform. The factor of sample `i` must not amplify, so it has to stay in `[0, 1]`.

fn hann(comptime T: type, i: u32, n: u32) T {
    const turn = @as(T, @floatFromInt(i)) / @as(T, @floatFromInt(n));
    return 0.5 * (1 - @cos(2 * 3.14159265358979323846 * turn));
}

pub export fn hann32(i: u32, n: u32) f32 {
    return hann(f32, i, n);
}

pub export fn hann64(i: u32, n: u32) f64 {
    return hann(f64, i, n);
}
