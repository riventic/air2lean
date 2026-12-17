//! L07, rejected: error items in a Zig 0.14.1/0.15.2 representation `@bitCast` with an error
//! integer that has padding bits. Exported with `--error-limit 1000` (`exports.json`): the error
//! integer is a `u10` in two bytes, and which of its padding bits a load reads is the backend's,
//! so the cast fails closed (`reprBitSize`; `error_items.zig` has the default `u16`). Translated
//! alone and rejected with its diagnostic (`check.sh`, `reject/expected.txt`).
pub const E = error{ A, B };

/// 26 bits: one item's two bytes, then the last item's 10 (`@bitSizeOf`).
pub fn errorsToInt(a: [2]E) u26 {
    return @bitCast(a);
}

comptime {
    _ = &errorsToInt;
}
