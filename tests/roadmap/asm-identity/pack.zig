//! Two aarch64 blocks with one template, one constraint list and one list of widths. Only the names
//! of the operands differ, and the names decide which register each `%[name]` is (A02, ASM-07).

/// The top five bits of `r`, six of `g` and five of `b`, `r` highest.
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

/// The same text with the names `r` and `b` exchanged: `b` is highest.
export fn bgr565(r: u8, g: u8, b: u8) u32 {
    return asm (
        \\ubfx %[p:w], %[b:w], #3, #5
        \\ubfx w17, %[g:w], #2, #6
        \\bfi %[p:w], w17, #5, #6
        \\ubfx w17, %[r:w], #3, #5
        \\bfi %[p:w], w17, #11, #5
        : [p] "=&r" (-> u32),
        : [b] "r" (r),
          [g] "r" (g),
          [r] "r" (b),
        : .{ .x17 = true });
}
