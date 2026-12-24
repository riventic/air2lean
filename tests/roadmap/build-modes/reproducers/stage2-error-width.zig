//! Zig's self-hosted backends write the code of a constant error or error union as 2 bytes at every
//! `--error-limit` (docs/architecture-audit/2026-12-24-stage2-error-width.md). `stage2_rules.py`
//! checks that the translator rejects the exported functions with an error type under a stage2_x86_64
//! profile whose code is not 2 bytes, and accepts them at 2 bytes and under stage2_llvm. `main` prints
//! what the compiled program computes; the audit records its output per version, backend and limit.
//! It calls libc's `printf` and not std: std's own code does not compile at most limits
//! (`Io.Threaded`, 0.16.0 and 0.17.1).
const std = @import("std");

pub const panic = std.debug.no_panic;
extern fn printf(format: [*:0]const u8, ...) c_int;

const Failure = error{ Bad, Other };

pub noinline fn constantRet() Failure!u8 {
    return 7;
}

pub noinline fn callRet() u8 {
    return constantRet() catch 99;
}

pub noinline fn constantLocal(bad: bool) u8 {
    var value: Failure!u8 = 7;
    if (bad) value = error.Bad;
    const p = &value;
    return p.* catch 99;
}

const table = [2]Failure!u8{ 7, error.Bad };

pub noinline fn constantGlobal(k: u1) u8 {
    @setRuntimeSafety(false); // no bounds check: `no_panic`'s handlers are not the program's own
    return table[k] catch 99;
}

const optionals = [3]?Failure{ null, error.Bad, error.Other };

pub noinline fn constantOptional(k: u2) u8 {
    @setRuntimeSafety(false);
    const e = optionals[k] orelse return 0;
    return if (e == error.Bad) 1 else 2;
}

pub noinline fn runtimeRet(x: u8) Failure!u8 {
    if (x > 100) return error.Other;
    return x;
}

pub noinline fn okPlain(x: u8) u8 {
    return x +% 1;
}

pub export fn main() c_int {
    var seven: u8 = 7;
    _ = &seven;
    _ = printf("%d %d %d %d | %d %d %d | %d %d %d\n", @as(c_int, callRet()), @as(c_int, constantLocal(false)), @as(c_int, constantLocal(true)), @as(c_int, constantGlobal(0)), @as(c_int, constantOptional(0)), @as(c_int, constantOptional(1)), @as(c_int, constantOptional(2)), @as(c_int, runtimeRet(seven) catch 99), @as(c_int, runtimeRet(200) catch 99), @as(c_int, okPlain(seven)));
    return 0;
}
