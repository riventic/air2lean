//! Certificates of functions with an assembly block that can fault (V02): `divl` traps when the divisor is 0.

/// `a / b`, and `a % b` in `rem.*`: an output of the block is stored behind a pointer.
export fn divideInto(a: u32, b: u32, rem: *u32) u32 {
    return asm ("xorl %%edx, %%edx\n\tdivl %[b]"
        : [q] "={eax}" (-> u32),
          [r] "=&{edx}" (rem.*),
        : [a] "{eax}" (a),
          [b] "r" (b),
    );
}

/// The fault of the called function, after a store of its own.
export fn divideTwice(a: u32, b: u32, rem: *u32) u32 {
    rem.* = a;
    const half = divideInto(a, b, rem);
    return divideInto(half, b, rem);
}
