//! Source of `air/0.16.0` (L12, README.md; exports.json).
extern var counter: u32;
extern const limit: u32;
var scratch: u32 = undefined;

export fn bump() u32 {
    counter += 1;
    return counter;
}
export fn readLimit() u32 {
    return limit;
}
export fn readScratch() u32 {
    return scratch;
}
export fn setScratch(v: u32) u32 {
    scratch = v;
    return scratch;
}
