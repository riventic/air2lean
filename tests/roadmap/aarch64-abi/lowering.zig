//! T04, instruction-level ordering strength: one exported function per atomic operation, width
//! and ordering the compiler accepts. `scripts/aarch64-abi.py` builds this file with
//! `-femit-asm` at each CPU of the profile and records, per function, the instructions that
//! access memory, fence, branch or call (`lower` rows); `Lowering.lean` checks each row against
//! the ordering's requirement on ARMv8 (docs/aarch64-abi.md, §Lowering of atomics).
//!
//! The names are `t04.<kind>.<type>.<op>.<orderings>`: `<op>` is `-` but for an `@atomicRmw`,
//! and a `cmpxchg` has `<success>/<failure>`.

const std = @import("std");
const AO = std.builtin.AtomicOrder;
const Op = std.builtin.AtomicRmwOp;

/// The integer cells: every power-of-two width up to the widest atomic (`limit atomic_u256`),
/// and the padded widths `u24`/`u40` that the probe's `atomic` rows record.
const unsigned = .{ u8, u16, u24, u32, u40, u64, u128 };
/// `.Max`/`.Min` also at the signed types (a separate instruction family with LSE).
const signed = .{ i8, i16, i24, i32, i40, i64, i128 };
const loads = [_]AO{ .unordered, .monotonic, .acquire, .seq_cst };
const stores = [_]AO{ .unordered, .monotonic, .release, .seq_cst };
const rmws = [_]AO{ .monotonic, .acquire, .release, .acq_rel, .seq_cst };
const failures = [_]AO{ .monotonic, .acquire, .seq_cst };
const ops = [_]Op{ .Xchg, .Add, .Sub, .And, .Nand, .Or, .Xor, .Max, .Min };

// Operands and results go in registers, as the C-ABI integer `W` that holds `T` (an exported
// function needs the C calling convention, which has no `u24`), so the only memory accesses of a
// function besides its frame (`[sp…]`, `[x29…]`) are those of the cell `p`.

fn W(comptime T: type) type {
    const s = @typeInfo(T).int.signedness;
    return if (@bitSizeOf(T) <= 64) (if (s == .signed) i64 else u64) else (if (s == .signed) i128 else u128);
}

fn Load(comptime T: type, comptime o: AO) type {
    return struct {
        fn f(p: *T) callconv(.c) W(T) {
            return @atomicLoad(T, p, o);
        }
    };
}

fn Store(comptime T: type, comptime o: AO) type {
    return struct {
        fn f(p: *T, v: W(T)) callconv(.c) void {
            @atomicStore(T, p, @truncate(v), o);
        }
    };
}

fn Rmw(comptime T: type, comptime op: Op, comptime o: AO) type {
    return struct {
        fn f(p: *T, v: W(T)) callconv(.c) W(T) {
            return @atomicRmw(T, p, op, @truncate(v), o);
        }
    };
}

fn Cmpxchg(comptime T: type, comptime weak: bool, comptime s: AO, comptime fail: AO) type {
    return struct {
        /// The value the cell held if the exchange failed, else `n`.
        fn f(p: *T, e: W(T), n: W(T)) callconv(.c) W(T) {
            const got = if (weak) @cmpxchgWeak(T, p, @truncate(e), @truncate(n), s, fail) else @cmpxchgStrong(T, p, @truncate(e), @truncate(n), s, fail);
            return got orelse @truncate(n);
        }
    };
}

/// `t04.<kind>.<type>.<op>.<orderings>`.
fn name(comptime kind: []const u8, comptime T: type, comptime op: []const u8, comptime orders: []const u8) []const u8 {
    return "t04." ++ kind ++ "." ++ @typeName(T) ++ "." ++ op ++ "." ++ orders;
}

comptime {
    @setEvalBranchQuota(100_000);
    for (unsigned) |T| {
        for (loads) |o| @export(&Load(T, o).f, .{ .name = name("load", T, "-", @tagName(o)) });
        for (stores) |o| @export(&Store(T, o).f, .{ .name = name("store", T, "-", @tagName(o)) });
        for (ops) |op| for (rmws) |o|
            @export(&Rmw(T, op, o).f, .{ .name = name("rmw", T, @tagName(op), @tagName(o)) });
        for (.{ false, true }) |weak| for (rmws) |s| for (failures) |fail| {
            // The pairs the compiler accepts (`limits/cmpxchg_*`): the failure ordering is not
            // stronger than the success ordering.
            if (@intFromEnum(fail) <= @intFromEnum(s))
                @export(&Cmpxchg(T, weak, s, fail).f, .{ .name = name(if (weak) "cmpxchgweak" else "cmpxchg", T, "-", @tagName(s) ++ "/" ++ @tagName(fail)) });
        };
    }
    for (signed) |T| for ([_]Op{ .Max, .Min }) |op| for (rmws) |o|
        @export(&Rmw(T, op, o).f, .{ .name = name("rmw", T, @tagName(op), @tagName(o)) });
}

pub fn main() void {}
