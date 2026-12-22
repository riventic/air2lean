//! F02: a numeric client of `@exp`. The logistic function in its numerically stable form: the
//! exponential is always taken of a nonpositive number, so it cannot overflow and the quotient is
//! never `inf / inf` (the textbook form `@exp(x) / (1 + @exp(x))` is NaN for x = 1000).

fn logistic(comptime T: type, x: T) T {
    if (x >= 0) return 1 / (1 + @exp(-x));
    const z = @exp(x);
    return z / (1 + z);
}

pub export fn logistic32(x: f32) f32 {
    return logistic(f32, x);
}

pub export fn logistic64(x: f64) f64 {
    return logistic(f64, x);
}
