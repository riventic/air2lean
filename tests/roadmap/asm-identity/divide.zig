//! Two x86_64 blocks with one template, one constraint list and one list of widths. Only the names
//! of the inputs differ, and the name decides what `%[b]` divides by (A02, ASM-07).

/// `a / b`: the divisor is the register input.
export fn quotient(a: u32, b: u32) u32 {
    var rem: u32 = undefined;
    return asm ("xorl %%edx, %%edx\n\tdivl %[b]"
        : [q] "={eax}" (-> u32),
          [r] "=&{edx}" (rem),
        : [a] "{eax}" (a),
          [b] "r" (b),
    );
}

/// The same text with the names `a` and `b` exchanged: the divisor is `eax`, so this is `a / a`.
export fn quotientSelf(a: u32, b: u32) u32 {
    var rem: u32 = undefined;
    return asm ("xorl %%edx, %%edx\n\tdivl %[b]"
        : [q] "={eax}" (-> u32),
          [r] "=&{edx}" (rem),
        : [b] "{eax}" (a),
          [a] "r" (b),
    );
}
