//! F02 probe (docs/research/F02.md §Result relation): the third route of an f128 operation. LLVM
//! rewrites it to another compiler_rt helper, for a run-time operand. Read the calls in the assembly:
//!   zig build-obj -O<mode> -fllvm -target <target> -mcpu=baseline -fstrip -fno-emit-bin -femit-asm f128_routes.zig
//! aarch64-linux 0.14.1 to 0.17.1, ReleaseSafe: div8 __multf3, fmaNegZero __multf3, div __divtf3.
//! x86_64-linux 0.17.1: div8 __multf3 in ReleaseSafe and in Debug.
//! x86_64-linux 0.14.1 to 0.16.0, ReleaseSafe: div8 __divtf3, fmaNegZero fmaq (Zig calls the helper itself).
export fn div(x: f128, y: f128) f128 {
    return x / y;
}

export fn div8(x: f128) f128 {
    return x / 8.0;
}

export fn fmaNegZero(x: f128, y: f128) f128 {
    return @mulAdd(f128, x, y, -0.0);
}
