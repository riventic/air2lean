//! A value capture of an `E!noreturn` (`if (r) |_| … else |e| …`). Zig 0.14.1 keeps the `|_|`
//! branch, an `unwrap_errunion_payload` of type `noreturn` with nothing after it, behind a
//! `cond_br` on `false`; the translator makes the projection `unreach`
//! (`Air2Lean/Air/Op.lean`'s `unreachNoreturnPayloads`). Zig 0.15.2's Sema crashes on this source
//! (docs/upstream/noreturn-error-union-capture.md), so it has no 0.15.2 export.

pub const Failure = error{ Alpha, Beta };
pub const Failed = struct { a: u32, r: Failure!noreturn };

pub fn failedCode(p: *Failed, alpha: bool) u32 {
    p.r = if (alpha) error.Alpha else error.Beta;
    const code: u32 = if (p.r) |_| 0 else |e| switch (e) {
        error.Alpha => 1,
        error.Beta => 2,
    };
    return p.a +% code;
}

comptime {
    _ = &failedCode;
}
