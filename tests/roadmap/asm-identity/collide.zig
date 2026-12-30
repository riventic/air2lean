//! Two different aarch64 blocks whose identities have the same 32-bit hash (1547370170), found by a
//! search over immediates and operand names. The translator must stop: one name cannot stand for both.

export fn add161(x: u64) u64 {
    return asm ("add %[r], %[uyg], #161"
        : [r] "=r" (-> u64),
        : [uyg] "r" (x),
    );
}

export fn add1783(x: u64) u64 {
    return asm ("add %[r], %[tvg], #1783"
        : [r] "=r" (-> u64),
        : [tvg] "r" (x),
    );
}
