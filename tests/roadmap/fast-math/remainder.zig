//! E7 of docs/architecture-audit/2026-12-08-f03-envelope.md, as an object of its own that observe.py calls from
//! outside, so that no surrounding code changes how it is compiled.

export fn fm_rem_alone(a: f64, out: *f64) f64 {
    @setFloatMode(.optimized);
    const p = a / 3.0;
    out.* = p;
    return @rem(p - 1.0, 8.0);
}

export fn fm_mod_alone(a: f64, out: *f64) f64 {
    @setFloatMode(.optimized);
    const p = a / 3.0;
    out.* = p;
    return @mod(p - 1.0, 8.0);
}
