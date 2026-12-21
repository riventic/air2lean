//! T03: `concurrency.zig`'s futex case on the big-endian targets, exported with std's
//! `Thread.Futex.wait` closure for Zig 0.15.2 and 0.14.1 (`air/<version>/futex-reject/<target>`).
//! The wait is translated down to the OS futex row (OSF-01), which models little-endian targets
//! only, so the translator must reject it on s390x and mips64 (`test_cli.py`); x86_64 translates
//! and runs it (`concurrency.sh`).
const c = @import("concurrency.zig");

comptime {
    _ = &c.futexNoSleep;
}
