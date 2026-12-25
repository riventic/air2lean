//! A02 probe (x86_64-linux): the vector instructions of the instruction model (`ZigLean/Isa/X86.lean`,
//! `Instr.vec`) run natively, one line for each run:
//!
//!     MNEMONIC [$IMM] SRC2 SRC1 [XMM0] = DST
//!
//! with 128-bit values in hexadecimal and the operands as in the Intel SDM: `SRC1` is the old destination
//! of a two-operand form and the middle operand of a three-operand one. `X86VectorProbe.lean` recomputes
//! every line with the model. It needs a CPU with SHA and AVX, and exits with status 3 on another one.
const std = @import("std");

const V = @Vector(4, u32);

fn legacy(comptime text: []const u8, src2: V, src1: V, xmm0: V) V {
    return asm (text ++ " %[src2], %[dst]"
        : [dst] "=x" (-> V),
        : [src1] "0" (src1),
          [src2] "x" (src2),
          [xmm0] "{xmm0}" (xmm0),
    );
}

fn vex(comptime text: []const u8, src2: V, src1: V) V {
    return asm (text ++ " %[src2], %[src1], %[dst]"
        : [dst] "=x" (-> V),
        : [src1] "x" (src1),
          [src2] "x" (src2),
    );
}

/// The memory form (`xmm3/m128`) at an address that is no multiple of 16.
fn vexMem(comptime text: []const u8, src2: V, src1: V) V {
    var buf: [17]u8 align(16) = undefined;
    // Volatile accesses keep the store before the block: a clobber list is not the same syntax in
    // every Zig version.
    const p: *volatile [16]u8 = buf[1..17];
    p.* = @bitCast(src2);
    return asm volatile (text ++ " (%[p]), %[src1], %[dst]"
        : [dst] "=x" (-> V),
        : [src1] "x" (src1),
          [p] "r" (p),
    );
}

/// SplitMix64: the inputs do not depend on the version of std.
const Gen = struct {
    s: u64,
    fn word(g: *Gen) u64 {
        g.s +%= 0x9e3779b97f4a7c15;
        var z = g.s;
        z = (z ^ (z >> 30)) *% 0xbf58476d1ce4e5b9;
        z = (z ^ (z >> 27)) *% 0x94d049bb133111eb;
        return z ^ (z >> 31);
    }
    fn vector(g: *Gen) V {
        return @bitCast([2]u64{ g.word(), g.word() });
    }
};

/// Zeros, ones and one bit in each lane, then pseudo-random values.
fn input(g: *Gen, k: usize) V {
    return switch (k % 16) {
        0 => @splat(0),
        1 => @splat(0xffffffff),
        2 => .{ 1, 0x80000000, 0x10000, 0x8000 },
        else => g.vector(),
    };
}

fn int(v: V) u128 {
    return @bitCast(v);
}

const print = std.debug.print;
const rows = 24;

fn cpuid(leaf: u32) [2]u32 {
    var a: u32 = undefined;
    var b: u32 = undefined;
    var c: u32 = undefined;
    var d: u32 = undefined;
    asm volatile ("cpuid"
        : [a] "={eax}" (a),
          [b] "={ebx}" (b),
          [c] "={ecx}" (c),
          [d] "={edx}" (d),
        : [leaf] "{eax}" (leaf),
          [sub] "{ecx}" (@as(u32, 0)),
    );
    return .{ b, c };
}

pub fn main() void {
    if ((cpuid(7)[0] >> 29) & 1 == 0 or (cpuid(1)[1] >> 28) & 1 == 0) {
        print("this CPU has no SHA or no AVX\n", .{});
        std.process.exit(3);
    }
    var g: Gen = .{ .s = 0x6a09e667f3bcc908 };
    inline for (.{ "sha256rnds2", "sha256msg1", "sha256msg2", "paddd" }) |name| {
        for (0..rows) |k| {
            const a = input(&g, k);
            const b = input(&g, k / 3);
            const c = input(&g, k / 2);
            const r = int(legacy(name, a, b, c));
            if (comptime std.mem.eql(u8, name, "sha256rnds2")) {
                print("{s} {x:0>32} {x:0>32} {x:0>32} = {x:0>32}\n", .{ name, int(a), int(b), int(c), r });
            } else print("{s} {x:0>32} {x:0>32} = {x:0>32}\n", .{ name, int(a), int(b), r });
        }
    }
    for (0..rows) |k| {
        const a = input(&g, k);
        const b = input(&g, k / 3);
        const r = int(vex("vpaddd", a, b));
        if (r != int(vexMem("vpaddd", a, b))) @panic("vpaddd: the memory form differs");
        print("vpaddd {x:0>32} {x:0>32} = {x:0>32}\n", .{ int(a), int(b), r });
    }
    inline for (.{ 0, 1, 4, 8, 15, 16, 17, 28, 31, 32, 33, 128, 255 }) |imm| {
        const n = std.fmt.comptimePrint("${d}", .{imm});
        for (3..6) |k| {
            const a = input(&g, k);
            const b = input(&g, k);
            const r = int(legacy("palignr " ++ n ++ ",", a, b, a));
            print("palignr {s} {x:0>32} {x:0>32} = {x:0>32}\n", .{ n, int(a), int(b), r });
            const v = int(vex("vpalignr " ++ n ++ ",", a, b));
            if (v != int(vexMem("vpalignr " ++ n ++ ",", a, b))) @panic("vpalignr: the memory form differs");
            print("vpalignr {s} {x:0>32} {x:0>32} = {x:0>32}\n", .{ n, int(a), int(b), v });
        }
    }
}
