//! aarch64 environment reads (A02, premise ASM-05): what `mrs` gives comes from outside the program.

/// The virtual counter; `isb` keeps the CPU from reading it early.
export fn ticks() u64 {
    return asm volatile (
        \\isb
        \\mrs %[ret], cntvct_el0
        : [ret] "=r" (-> u64),
    );
}

export fn elapsed() u64 {
    const start = ticks();
    return ticks() -% start;
}

/// The block of `std.os.linux.tls.getThreadPointer`.
export fn threadPointer() usize {
    return asm (
        \\ mrs %[ret], tpidr_el0
        : [ret] "=r" (-> usize),
    );
}

/// One of the reads of `std.zig.system.linux`, which only Linux allows a program.
export fn isaFeatures() u64 {
    return asm ("mrs %[ret], " ++ "ID_AA64ISAR0_EL1"
        : [ret] "=r" (-> u64),
    );
}

/// `yield` has no effect: the result is the argument.
export fn pauseThen(x: u64) u64 {
    asm volatile ("yield");
    return x;
}
