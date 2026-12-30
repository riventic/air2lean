//! Certificates of functions with an assembly block that can fault (V02): `divl` traps when the divisor is 0.

/// Takes the address of `divide`'s local, which is a block of memory for that reason.
export fn copy(from: *const u32, to: *u32) void {
    to.* = from.*;
}

/// `a / b`, and `a % b` in `rest.*`. The block stores an output in memory.
export fn divide(a: u32, b: u32, rest: *u32) u32 {
    var rem: u32 = 0;
    const quotient = asm ("xorl %%edx, %%edx\n\tdivl %[b]"
        : [q] "={eax}" (-> u32),
          [r] "=&{edx}" (rem),
        : [a] "{eax}" (a),
          [b] "r" (b),
    );
    copy(&rem, rest);
    return quotient;
}

/// The fault of the called function, after a store of its own.
export fn divideTwice(a: u32, b: u32, rest: *u32) u32 {
    rest.* = a;
    const quotient = divide(a, b, rest);
    return divide(quotient, b, rest);
}
