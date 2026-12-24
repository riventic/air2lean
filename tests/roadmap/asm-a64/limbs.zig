//! aarch64 asm blocks that the translator defines over the instruction model (A02, premise ASM-07).
//! `limbs_014.zig` is this file with the clobber syntax of Zig 0.14.

/// 256-bit addition in one carry chain, the block that Zig has no expression for: `out` is
/// `a + b` modulo 2^256 (least significant limb first), the result the carry out of the top limb.
export fn add256(out: *[4]u64, a: *const [4]u64, b: *const [4]u64) u64 {
    var r0: u64 = undefined;
    var r1: u64 = undefined;
    var r2: u64 = undefined;
    var r3: u64 = undefined;
    const carry = asm (
        \\adds %[r0], %[a0], %[b0]
        \\adcs %[r1], %[a1], %[b1]
        \\adcs %[r2], %[a2], %[b2]
        \\adcs %[r3], %[a3], %[b3]
        \\cset %[carry], cs
        : [carry] "=r" (-> u64),
          [r0] "=&r" (r0),
          [r1] "=&r" (r1),
          [r2] "=&r" (r2),
          [r3] "=&r" (r3),
        : [a0] "r" (a[0]),
          [a1] "r" (a[1]),
          [a2] "r" (a[2]),
          [a3] "r" (a[3]),
          [b0] "r" (b[0]),
          [b1] "r" (b[1]),
          [b2] "r" (b[2]),
          [b3] "r" (b[3]),
        : .{ .nzcv = true });
    out[0] = r0;
    out[1] = r1;
    out[2] = r2;
    out[3] = r3;
    return carry;
}

/// The remainder without a division by zero check: `udiv` gives 0 for a zero divisor, so the
/// result is then `n`. 32-bit operands, a pinned one, and a named scratch register.
export fn rem32(n: u32, d: u32) u32 {
    return asm (
        \\udiv w17, %[n:w], w9
        \\msub %[r:w], w17, w9, %[n:w]
        : [r] "=r" (-> u32),
        : [n] "r" (n),
          [d] "{w9}" (d),
        : .{ .x17 = true });
}

/// The 128-bit product of two words, least significant limb first: `mul` and `umulh`.
export fn mul128(out: *[2]u64, a: u64, b: u64) void {
    var lo: u64 = undefined;
    var hi: u64 = undefined;
    asm (
        \\mul %[lo], %[a], %[b]
        \\umulh %[hi], %[a], %[b]
        : [lo] "=&r" (lo),
          [hi] "=r" (hi),
        : [a] "r" (a),
          [b] "r" (b),
    );
    out[0] = lo;
    out[1] = hi;
}

/// Three 8-bit channels as one 5-6-5 bit pixel: the top bits of each, moved into place by bit-field
/// moves. The upper bits of the registers that hold the channels are not the operands' and are not
/// read.
export fn rgb565(r: u8, g: u8, b: u8) u32 {
    return asm (
        \\ubfx %[p:w], %[b:w], #3, #5
        \\ubfx w17, %[g:w], #2, #6
        \\bfi %[p:w], w17, #5, #6
        \\ubfx w17, %[r:w], #3, #5
        \\bfi %[p:w], w17, #11, #5
        : [p] "=&r" (-> u32),
        : [r] "r" (r),
          [g] "r" (g),
          [b] "r" (b),
        : .{ .x17 = true });
}

/// 1 if `lo <= x` and `x <= hi` (signed), else 0, without a branch: `ccmp` compares with `hi` only if
/// the first comparison holds, and else sets the flags to "greater".
export fn between(x: i64, lo: i64, hi: i64) u64 {
    return asm (
        \\cmp %[x], %[lo]
        \\ccmp %[x], %[hi], #0, ge
        \\cset %[r], le
        : [r] "=r" (-> u64),
        : [x] "r" (x),
          [lo] "r" (lo),
          [hi] "r" (hi),
        : .{ .nzcv = true });
}
