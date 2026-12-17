//! The outline-atomics `cmpxchg` family (`OUTLINE_ATOMIC`, docs/diagnostics.md): one function per
//! atomic op that Sema accepts on a cell of each kind that has a 16-byte atomic representation,
//! and controls. `test_outline_atomics.py` exports its AIR with the patched compiler of each
//! recorded Zig version for aarch64-linux-gnu at several CPUs (and aarch64-macos-none) and checks
//! that the translator rejects exactly the 16-byte `cmpxchg` (strong and weak, every pair of
//! orderings) on a CPU with `outline_atomics` and without `lse`, where LLVM calls
//! `__aarch64_cas16_*` (docs/aarch64-abi.md §Lowering of atomics), and the 16-byte `seq_cst` load
//! on a CPU with `lse2`, where LLVM emits `ldp; dmb ish`, which is not RCsc (`SEQ_CST_LOWERING`),
//! and accepts the rest (the `.monotonic` and `.acquire` loads among them).
//!
//! The names are `outline_cas16.<Kind>(<type>, …).f`: the kind and type come first, so the test
//! classifies each function from its AIR name.

const std = @import("std");
const AO = std.builtin.AtomicOrder;
const Op = std.builtin.AtomicRmwOp;

const E128 = enum(u128) { a, b, _ };
const P128 = packed struct(u128) { lo: u64, hi: u64 };

/// The cells with a 16-byte atomic representation, and 8-byte controls.
const wide = .{ u128, i128, E128, P128 };
const narrow = .{ u64, i64 };
const rmws = [_]AO{ .monotonic, .acquire, .release, .acq_rel, .seq_cst };
const failures = [_]AO{ .monotonic, .acquire, .seq_cst };
const loads = failures;
const int_ops = [_]Op{ .Xchg, .Add, .Sub, .And, .Nand, .Or, .Xor, .Max, .Min };

fn Cmpxchg(comptime T: type, comptime weak: bool, comptime s: AO, comptime fail: AO) type {
    return struct {
        fn f(p: *T, e: *const T, n: *const T, out: *T) callconv(.c) bool {
            const got = if (weak) @cmpxchgWeak(T, p, e.*, n.*, s, fail) else @cmpxchgStrong(T, p, e.*, n.*, s, fail);
            if (got) |v| out.* = v;
            return got == null;
        }
    };
}

fn Rmw(comptime T: type, comptime op: Op, comptime o: AO) type {
    return struct {
        fn f(p: *T, v: *const T, out: *T) callconv(.c) void {
            out.* = @atomicRmw(T, p, op, v.*, o);
        }
    };
}

fn Load(comptime T: type, comptime o: AO) type {
    return struct {
        fn f(p: *T, out: *T) callconv(.c) void {
            out.* = @atomicLoad(T, p, o);
        }
    };
}

fn Store(comptime T: type) type {
    return struct {
        fn f(p: *T, v: *const T) callconv(.c) void {
            @atomicStore(T, p, v.*, .seq_cst);
        }
    };
}

fn ordersOk(comptime s: AO, comptime fail: AO) bool {
    // Sema: the failure ordering is not stronger than the success ordering.
    return switch (fail) {
        .monotonic => true,
        .acquire => s == .acquire or s == .acq_rel or s == .seq_cst,
        .seq_cst => s == .seq_cst,
        else => false,
    };
}

fn exportName(comptime parts: []const u8) []const u8 {
    return "outline_cas16." ++ parts;
}

comptime {
    @setEvalBranchQuota(100_000);
    for (wide ++ narrow) |T| {
        for (.{ false, true }) |weak| for (rmws) |s| for (failures) |fail| {
            if (!ordersOk(s, fail)) continue;
            @export(&Cmpxchg(T, weak, s, fail).f, .{ .name = exportName("cmpxchg." ++ @typeName(T) ++
                (if (weak) ".weak." else ".strong.") ++ @tagName(s) ++ "." ++ @tagName(fail)) });
        };
        for (loads) |o|
            @export(&Load(T, o).f, .{ .name = exportName("load." ++ @typeName(T) ++ "." ++ @tagName(o)) });
        @export(&Store(T).f, .{ .name = exportName("store." ++ @typeName(T)) });
    }
    // RMW: the integer cells (`.Xchg` also on the enum and the packed struct, the only RMW Sema
    // accepts on them).
    for (.{ u128, i128, u64 }) |T| for (int_ops) |op|
        @export(&Rmw(T, op, .seq_cst).f, .{ .name = exportName("rmw." ++ @typeName(T) ++ "." ++ @tagName(op)) });
    for (.{ E128, P128 }) |T|
        @export(&Rmw(T, .Xchg, .seq_cst).f, .{ .name = exportName("rmw." ++ @typeName(T) ++ ".Xchg") });
}
