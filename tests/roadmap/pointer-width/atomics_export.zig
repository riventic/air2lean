//! `atomics.zig`'s cases as exports, so a wasm32-freestanding module (no `main`) keeps each atomic
//! op: `wasm_threads.py` inspects the linked module (`check.sh --native`, ORD-06 evidence).
const a = @import("atomics.zig");

export fn usizeAdd(x: usize, y: usize) usize {
    return a.usizeAdd(x, y);
}
export fn usizeSub(x: usize, y: usize) usize {
    return a.usizeSub(x, y);
}
export fn isizeMaxMin(x: isize, y: isize, z: isize) isize {
    return a.isizeMaxMin(x, y, z);
}
export fn usizeCas(x: usize, n: usize) usize {
    return a.usizeCas(x, n);
}
export fn usizeCasWeak(x: usize, n: usize) usize {
    return a.usizeCasWeak(x, n);
}
export fn usizeBytes(x: usize) usize {
    return a.usizeBytes(x);
}
export fn valueFetch(x: usize, y: usize) usize {
    return a.valueFetch(x, y);
}
export fn u8Nand(x: u8, y: u8) u8 {
    return a.u8Nand(x, y);
}
export fn u16Bits(x: u16, y: u16) u16 {
    return a.u16Bits(x, y);
}
export fn u32MaxXchg(x: u32, y: u32) u32 {
    return a.u32MaxXchg(x, y);
}
export fn i32Min(x: i32, y: i32) i32 {
    return a.i32Min(x, y);
}
export fn enumOps() u8 {
    return a.enumOps();
}
export fn boolOps(x: bool) u8 {
    return a.boolOps(x);
}
export fn packedOps(lo: u8, hi: u16) u16 {
    return a.packedOps(@truncate(lo), @truncate(hi));
}
