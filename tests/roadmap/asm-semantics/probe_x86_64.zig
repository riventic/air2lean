//! A02 probe (x86_64-linux): the instructions of the A01 allowlist run natively, to record what
//! the hand-written A03 interpretation (`tests/roadmap/asm-wrappers/Interp.lean`, AH-01) claims
//! and what the CPU does. Not part of any proof. Build and run: see README.md.
const std = @import("std");

fn lzcnt(x: u64) u64 {
    return asm ("lzcnt %[x], %[ret]"
        : [ret] "=r" (-> u64),
        : [x] "r" (x),
        : .{ .cc = true });
}
fn popcnt(x: u64) u64 {
    return asm ("popcnt %[x], %[ret]"
        : [ret] "=r" (-> u64),
        : [x] "r" (x),
    );
}
/// `bsr` is what `lzcnt`'s encoding (F3 0F BD) runs as on a CPU without LZCNT.
fn bsr(x: u64) u64 {
    return asm ("bsr %[x], %[ret]"
        : [ret] "=r" (-> u64),
        : [x] "r" (x),
        : .{ .cc = true });
}
fn divl(a: u32, b: u32) [2]u32 {
    var q: u32 = undefined;
    var r: u32 = undefined;
    asm ("xorl %%edx, %%edx\n\tdivl %[b]"
        : [q] "={eax}" (q),
          [r] "=&{edx}" (r),
        : [a] "{eax}" (a),
          [b] "r" (b),
    );
    return .{ q, r };
}
fn tsc() u64 {
    return asm volatile ("rdtsc\n\tshlq $32, %%rdx\n\torq %%rdx, %%rax"
        : [ret] "={rax}" (-> u64),
        :
        : .{ .rdx = true, .cc = true });
}
fn rdrand() struct { u64, u8 } {
    var v: u64 = undefined;
    var f: u8 = undefined;
    asm volatile ("rdrand %[v]\n\tsetc %[ok]"
        : [v] "=r" (v),
          [ok] "=r" (f),
        :
        : .{ .cc = true });
    return .{ v, f };
}
fn cpuid(leaf: u32, sub: u32) [4]u32 {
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
          [sub] "{ecx}" (sub),
    );
    return .{ a, b, c, d };
}

/// `rep stos{b,w,l,q}` (by `T`) with the accumulator `v`, `n` elements at `dst`; `back`
/// brackets it with `std`/`cld` (DF = 1). Returns rdi's move (wrapping) and the final rcx.
fn repStos(comptime T: type, dst: [*]u8, n: u64, v: T, comptime back: bool) [2]u64 {
    var d = dst;
    var c = n;
    const s = switch (T) {
        u8 => "b",
        u16 => "w",
        u32 => "l",
        u64 => "q",
        else => @compileError("width"),
    };
    const t = (if (back) "std\n\t" else "") ++ "rep stos" ++ s ++ (if (back) "\n\tcld" else "");
    switch (T) {
        u8 => asm volatile (t
            : [d] "+{rdi}" (d),
              [c] "+{rcx}" (c),
            : [v] "{al}" (v),
            : .{ .memory = true }),
        u16 => asm volatile (t
            : [d] "+{rdi}" (d),
              [c] "+{rcx}" (c),
            : [v] "{ax}" (v),
            : .{ .memory = true }),
        u32 => asm volatile (t
            : [d] "+{rdi}" (d),
              [c] "+{rcx}" (c),
            : [v] "{eax}" (v),
            : .{ .memory = true }),
        else => asm volatile (t
            : [d] "+{rdi}" (d),
              [c] "+{rcx}" (c),
            : [v] "{rax}" (v),
            : .{ .memory = true }),
    }
    return .{ @intFromPtr(d) -% @intFromPtr(dst), c };
}
/// `rep movs<s>`: `n` elements from `src` to `dst`. Returns rdi's and rsi's moves and rcx.
fn repMovs(comptime s: []const u8, dst: [*]u8, src: [*]const u8, n: u64, comptime back: bool) [3]u64 {
    var d = dst;
    var r = src;
    var c = n;
    asm volatile ((if (back) "std\n\t" else "") ++ "rep movs" ++ s ++ (if (back) "\n\tcld" else "")
        : [d] "+{rdi}" (d),
          [s] "+{rsi}" (r),
          [c] "+{rcx}" (c),
        :
        : .{ .memory = true });
    return .{ @intFromPtr(d) -% @intFromPtr(dst), @intFromPtr(r) -% @intFromPtr(src), c };
}

/// The `rep` string rows (`ZigLean/Isa/X86String.lean`, kernel-checked in
/// `ZigLean/Isa/X86Vectors.lean`): a 16-byte buffer of 0x11, the destination at offset 4.
fn stringRows(p: anytype) void {
    const fresh: [16]u8 = @splat(0x11);
    var b = fresh;
    var r = repStos(u8, b[4..].ptr, 3, 0xab, false);
    p("rep stosb n=3 al=ab: {x} rdi+={} rcx={}\n", .{ b[0..], r[0], r[1] });
    b = fresh;
    r = repStos(u16, b[4..].ptr, 2, 0xbeef, false);
    p("rep stosw n=2 ax=beef: {x} rdi+={} rcx={}\n", .{ b[0..], r[0], r[1] });
    b = fresh;
    r = repStos(u32, b[4..].ptr, 2, 0x0403_0201, false);
    p("rep stosl n=2 eax=04030201: {x} rdi+={} rcx={}\n", .{ b[0..], r[0], r[1] });
    b = fresh;
    r = repStos(u64, b[4..].ptr, 1, 0x0807_0605_0403_0201, false);
    p("rep stosq n=1 rax=0807060504030201: {x} rdi+={} rcx={}\n", .{ b[0..], r[0], r[1] });
    b = fresh;
    r = repStos(u8, b[4..].ptr, 0, 0xab, false);
    p("rep stosb n=0: {x} rdi+={} rcx={}\n", .{ b[0..], r[0], r[1] });
    // DF = 1: the stores go down from rdi.
    b = fresh;
    r = repStos(u8, b[4..].ptr, 3, 0xab, true);
    p("std rep stosb n=3 al=ab: {x} rdi+={} rcx={}\n", .{ b[0..], @as(i64, @bitCast(r[0])), r[1] });
    const src = [_]u8{ 1, 2, 3, 4, 5, 6, 7, 8 };
    b = fresh;
    var m = repMovs("b", b[4..].ptr, &src, 5, false);
    p("rep movsb n=5: {x} rdi+={} rsi+={} rcx={}\n", .{ b[0..], m[0], m[1], m[2] });
    b = fresh;
    m = repMovs("q", b[4..].ptr, &src, 1, false);
    p("rep movsq n=1: {x} rdi+={} rsi+={} rcx={}\n", .{ b[0..], m[0], m[1], m[2] });
    b = fresh;
    m = repMovs("b", b[4..].ptr, src[4..].ptr, 3, true);
    p("std rep movsb n=3: {x} rdi+={} rsi+={} rcx={}\n", .{ b[0..], @as(i64, @bitCast(m[0])), @as(i64, @bitCast(m[1])), m[2] });
}

pub fn main() void {
    const p = std.debug.print;
    stringRows(p);
    const l1 = cpuid(1, 0);
    const l7 = cpuid(7, 0);
    const lx = cpuid(0x80000001, 0);
    p("cpuid popcnt={} rdrand={} lzcnt(abm)={}\n", .{
        (l1[2] >> 23) & 1, (l1[2] >> 30) & 1, (lx[2] >> 5) & 1,
    });
    _ = l7;
    for ([_]u64{ 0, 1, 0x8000_0000_0000_0000, 0xffff_ffff_ffff_ffff, 0x00f0_0000_0000_0000 }) |x|
        p("x={x:0>16} lzcnt={} popcnt={}\n", .{ x, lzcnt(x), popcnt(x) });
    // The same encoding as a CPU without LZCNT would run it: bsr is undefined-flag, and the
    // destination for a zero source is unchanged (documented undefined, AMD: unchanged).
    p("bsr(1)={} bsr(2^63)={}\n", .{ bsr(1), bsr(0x8000_0000_0000_0000) });
    p("divl 100/7={any} divl 0xffffffff/1={any}\n", .{ divl(100, 7), divl(0xffff_ffff, 1) });
    const t0 = tsc();
    const t1 = tsc();
    // Rosetta's counter is coarse: two reads may be equal, so only the weak order is recorded.
    p("tsc t1>=t0={}\n", .{t1 >= t0});
    const r0 = rdrand();
    const r1 = rdrand();
    p("rdrand ok={}/{} equal={}\n", .{ r0[1], r1[1], r0[0] == r1[0] });
}
