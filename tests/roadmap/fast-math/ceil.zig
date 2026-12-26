// F03: `@divCeil` is new in Zig 0.17. A closed region.
comptime {
    _ = &run;
}

pub fn run(a: f64, b: f64) f64 {
    @setFloatMode(.optimized);
    return @divCeil(a, b);
}
