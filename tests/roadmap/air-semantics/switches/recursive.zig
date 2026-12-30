//! Labelled switches in recursive functions with memory and with slices (`Renumber.least_of_cellFree`).
//! `loop_certificates.py` elaborates the certificates.

/// Memory: the recursion runs before the dispatch.
pub fn walk(p: *u32, n: u32) void {
    sw: switch (n) {
        0 => {},
        1 => p.* +%= 1,
        else => |k| {
            walk(p, k / 2);
            continue :sw k - 2;
        },
    }
}

/// A slice that the function passes on.
pub fn depth(s: []const u8, d: usize) usize {
    sw: switch (d) {
        0 => return s.len,
        else => |k| {
            if (depth(s, k - 1) > 5) continue :sw 0;
            return k;
        },
    }
}

/// No memory: a function of the program's own table.
pub fn fib(n: u32) u32 {
    var sum: u32 = 0;
    sw: switch (n) {
        0, 1 => |k| return sum +% k,
        else => |k| {
            sum +%= fib(k - 1);
            continue :sw k - 2;
        },
    }
}

comptime {
    _ = &walk;
    _ = &depth;
    _ = &fib;
}
