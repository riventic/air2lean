//! T04 futex probe: the kernel's wait and wake calls that the OS rows of `ZigLean/Os/Futex.lean`
//! model (premises OSF-01, OSF-02), observed natively. `probe.zig` prints these rows after its
//! own; `tests/roadmap/aarch64-abi/Futex.lean` checks each one against the model's outcomes.
//!
//! Linux: `futex` with `FUTEX_WAIT`/`FUTEX_WAKE`, private and shared, through the std wrapper
//! that the translator binds (`futex_4arg`/`futex_3arg`; `futex_wait`/`futex_wake` on 0.14.1)
//! wherever its pointer type can carry the address, else through the raw system call. macOS:
//! libc's `__ulock_wait2`, `__ulock_wait` and `__ulock_wake` with `COMPARE_AND_WAIT | NO_ERRNO`.
//!
//! A row is `futex <case> <value>`. A value is a return code as a signed decimal (`-errno` on
//! failure), or a list of them. Every row is the same on every run: a threaded case records only
//! what does not depend on when its waiters fall asleep (the waker repeats its call until every
//! waiter has returned, and a case with several waiters records the returns only where each one
//! is forced). A waker that gives up at its bound prints `stuck` (a `domain` case: a wake return
//! of 0); a waiter that nothing wakes ends the run at the driver's timeout.
const std = @import("std");
const builtin = @import("builtin");

const is_linux = builtin.os.tag == .linux;
const linux = std.os.linux;
const c = std.c;
/// 0.15.0 on: `futex_4arg`/`futex_3arg` with an `anyopaque` address and a `FUTEX_OP`.
const v15 = builtin.zig_version.minor >= 15;

const Timespec = extern struct { sec: isize, nsec: isize };

const WAIT: u32 = 0;
const WAKE: u32 = 1;
const PRIVATE: u32 = 0x80;
/// The op of a domain: `FUTEX_PRIVATE_FLAG` unless shared.
fn opIn(cmd: u32, shared: bool) u32 {
    return if (shared) cmd else cmd | PRIVATE;
}
const EINTR: isize = -4;
const ENOENT: isize = -2;

/// Linux `futex(addr, op, val, timeout)` for `FUTEX_WAIT` (four arguments) or `FUTEX_WAKE` (three).
fn futex(addr: usize, op: u32, val: u32, timeout: ?*const Timespec) isize {
    const wait = op & ~PRIVATE == WAIT;
    const ts: ?*const linux.timespec = @ptrCast(timeout);
    // A non-optional pointer cannot be null, and 0.14.1's `*const i32` cannot be unaligned.
    const raw = addr == 0 or (!v15 and addr % 4 != 0);
    const r: usize = if (raw)
        (if (wait) linux.syscall4(.futex, addr, op, val, @intFromPtr(timeout)) else linux.syscall3(.futex, addr, op, val))
    else if (v15)
        (if (wait) linux.futex_4arg(@ptrFromInt(addr), @bitCast(op), val, ts) else linux.futex_3arg(@ptrFromInt(addr), @bitCast(op), val))
    else if (wait)
        linux.futex_wait(@ptrFromInt(addr), op, @bitCast(val), ts)
    else
        linux.futex_wake(@ptrFromInt(addr), op, @bitCast(val));
    return @bitCast(r);
}

fn ul(wake_all: bool) c.UL {
    return .{ .op = .COMPARE_AND_WAIT, .WAKE_ALL = wake_all, .NO_ERRNO = true };
}

/// macOS wait: `__ulock_wait2` (nanoseconds) or the older `__ulock_wait` (microseconds); a
/// timeout of 0 waits without one.
fn ulockWait(old: bool, addr: usize, val: u32, timeout: u64) isize {
    const p: ?*const anyopaque = @ptrFromInt(addr);
    return if (old) c.__ulock_wait(ul(false), p, val, @intCast(timeout)) else c.__ulock_wait2(ul(false), p, val, timeout, 0);
}

fn ulockWake(addr: usize, wake_all: bool) isize {
    return c.__ulock_wake(ul(wake_all), @ptrFromInt(addr), 0);
}

/// Sleeps for about `us` microseconds: a timed wait at a word of its own that nobody wakes.
fn nap(us: u32) void {
    var word: u32 = 0;
    if (is_linux) {
        const ts: Timespec = .{ .sec = 0, .nsec = @as(isize, us) * 1000 };
        _ = futex(@intFromPtr(&word), WAIT | PRIVATE, 0, &ts);
    } else {
        _ = ulockWait(false, @intFromPtr(&word), 0, @as(u64, us) * 1000);
    }
}

/// How a waiter waits: Linux's domain and macOS's call, and whether with a (long) timeout.
const How = struct { shared: bool = false, old: bool = false, timed: bool = false };

const max_waiters = 3;

/// The waiters of one case. The word stays 0, so a wait ends only by a wake (or `EINTR`, which
/// is retried). The struct lives on the main thread's stack: anonymous memory, as a shared
/// Linux key needs it (`Mem.anonAt`).
const Waiters = struct {
    word: u32 = 0,
    /// Another word to wait at (a file-backed page), else `word`.
    at: ?*u32 = null,
    done: u32 = 0,
    codes: [max_waiters]isize = @splat(0),
    threads: [max_waiters]std.Thread = undefined,
    n: usize = 0,

    fn wait(self: *Waiters, i: usize, how: How) void {
        const addr = @intFromPtr(self.at orelse &self.word);
        const long: Timespec = .{ .sec = 60, .nsec = 0 };
        var r: isize = EINTR;
        while (r == EINTR) {
            r = if (is_linux)
                futex(addr, opIn(WAIT, how.shared), 0, if (how.timed) &long else null)
            else
                ulockWait(how.old, addr, 0, if (!how.timed) 0 else if (how.old) 60_000_000 else 60_000_000_000);
        }
        self.codes[i] = r;
        _ = @atomicRmw(u32, &self.done, .Add, 1, .seq_cst);
    }

    fn start(self: *Waiters, n: usize, how: How) !void {
        self.n = n;
        for (0..n) |i| self.threads[i] = try std.Thread.spawn(.{}, wait, .{ self, i, how });
    }

    fn startAt(self: *Waiters, word: *u32, n: usize, how: How) !void {
        self.at = word;
        try self.start(n, how);
    }

    fn finished(self: *Waiters) usize {
        return @atomicLoad(u32, &self.done, .seq_cst);
    }

    fn join(self: *Waiters) void {
        for (self.threads[0..self.n]) |t| t.join();
    }
};

/// The bound of a threaded case: this many 200 µs naps (10 s).
const patience = 50_000;

/// A list of return codes, printed as `a,b,c` (`-` if empty).
const Codes = struct {
    items: [8]isize = undefined,
    len: usize = 0,
    stuck: bool = false,

    fn add(self: *Codes, r: isize) void {
        if (self.len == self.items.len) {
            self.stuck = true;
            return;
        }
        self.items[self.len] = r;
        self.len += 1;
    }

    fn print(self: *const Codes, out: anytype) !void {
        if (self.stuck) return out.print("stuck", .{});
        if (self.len == 0) return out.print("-", .{});
        for (self.items[0..self.len], 0..) |r, i| try out.print("{s}{d}", .{ if (i == 0) "" else ",", r });
    }
};

fn codesOf(w: *const Waiters) Codes {
    var codes: Codes = .{};
    for (w.codes[0..w.n]) |r| codes.add(r);
    return codes;
}

/// Linux: `n` waiters in `how`'s domain; the waker repeats `FUTEX_WAKE` with `val` in the domain
/// `wake_shared` until every waiter has returned. The result is the calls' non-zero returns, in
/// order.
fn linuxWake(w: *Waiters, n: usize, how: How, wake_shared: bool, val: u32) !Codes {
    var rets: Codes = .{};
    try w.start(n, how);
    var naps: u32 = 0;
    while (w.finished() < n and !rets.stuck) {
        const r = futex(@intFromPtr(&w.word), opIn(WAKE, wake_shared), val, null);
        if (r != 0) {
            rets.add(r);
            continue;
        }
        nap(200);
        naps += 1;
        if (naps == patience) rets.stuck = true;
    }
    // A stuck case leaves its waiters asleep: wake them, whatever the case's own call does.
    while (w.finished() < n) : (nap(200)) _ = futex(@intFromPtr(&w.word), opIn(WAKE, how.shared), max_waiters, null);
    w.join();
    return rets;
}

fn linuxRows(out: anytype) !void {
    var word: u32 = 1;
    const at = @intFromPtr(&word);
    // Bits 63 and 55 set: an address that no `access_ok` admits (`Linux.futexKey`).
    const kernel: usize = (1 << 63) | (1 << 55);
    // The word's address with a top-byte tag, and with bit 63 alone: whether the kernel admits
    // them depends on the process (the tagged-address ABI), so the model refuses both.
    const tagged = at | (1 << 56);
    const high = at | (1 << 63);
    const ms: Timespec = .{ .sec = 0, .nsec = 1_000_000 };
    const zero: Timespec = .{ .sec = 0, .nsec = 0 };
    const bad_nsec: Timespec = .{ .sec = 0, .nsec = 1_000_000_000 };
    const neg_nsec: Timespec = .{ .sec = 0, .nsec = -1 };
    const neg_sec: Timespec = .{ .sec = -1, .nsec = 0 };

    inline for (.{ .{ "private", false }, .{ "shared", true } }) |case| {
        const domain = case[0];
        const wait = opIn(WAIT, case[1]);
        const wake = opIn(WAKE, case[1]);
        // WAIT: the word is 1. An expected value of 0 is a mismatch; 1 sleeps.
        try out.print("futex wait_{s}_mismatch {d}\n", .{ domain, futex(at, wait, 0, null) });
        try out.print("futex wait_{s}_mismatch_timed {d}\n", .{ domain, futex(at, wait, 0, &ms) });
        try out.print("futex wait_{s}_timeout {d}\n", .{ domain, futex(at, wait, 1, &ms) });
        try out.print("futex wait_{s}_timeout_zero {d}\n", .{ domain, futex(at, wait, 1, &zero) });
        try out.print("futex wait_{s}_bad_nsec {d}\n", .{ domain, futex(at, wait, 1, &bad_nsec) });
        try out.print("futex wait_{s}_neg_nsec {d}\n", .{ domain, futex(at, wait, 1, &neg_nsec) });
        try out.print("futex wait_{s}_neg_sec {d}\n", .{ domain, futex(at, wait, 1, &neg_sec) });
        // The order of the checks: timeout, alignment, address, word.
        try out.print("futex wait_{s}_bad_nsec_mismatch {d}\n", .{ domain, futex(at, wait, 0, &bad_nsec) });
        try out.print("futex wait_{s}_bad_nsec_unaligned {d}\n", .{ domain, futex(at + 1, wait, 1, &bad_nsec) });
        try out.print("futex wait_{s}_bad_nsec_kernel {d}\n", .{ domain, futex(kernel, wait, 1, &bad_nsec) });
        try out.print("futex wait_{s}_unaligned {d}\n", .{ domain, futex(at + 1, wait, 1, null) });
        try out.print("futex wait_{s}_unaligned2 {d}\n", .{ domain, futex(at + 2, wait, 1, null) });
        try out.print("futex wait_{s}_unaligned_kernel {d}\n", .{ domain, futex(kernel + 1, wait, 1, null) });
        try out.print("futex wait_{s}_kernel {d}\n", .{ domain, futex(kernel, wait, 1, null) });
        try out.print("futex wait_{s}_kernel_top {d}\n", .{ domain, futex(std.math.maxInt(usize) - 3, wait, 1, null) });
        // A mismatch (the word is 1), so that a kernel that admits the address does not sleep.
        try out.print("futex wait_{s}_tagged {d}\n", .{ domain, futex(tagged, wait, 0, null) });
        try out.print("futex wait_{s}_high {d}\n", .{ domain, futex(high, wait, 0, null) });
        try out.print("futex wait_{s}_null {d}\n", .{ domain, futex(0, wait, 1, null) });
        // WAKE with nobody waiting.
        try out.print("futex wake_{s}_none {d}\n", .{ domain, futex(at, wake, 1, null) });
        try out.print("futex wake_{s}_none_val0 {d}\n", .{ domain, futex(at, wake, 0, null) });
        try out.print("futex wake_{s}_none_max {d}\n", .{ domain, futex(at, wake, std.math.maxInt(i32), null) });
        try out.print("futex wake_{s}_unaligned {d}\n", .{ domain, futex(at + 1, wake, 1, null) });
        try out.print("futex wake_{s}_unaligned_kernel {d}\n", .{ domain, futex(kernel + 1, wake, 1, null) });
        try out.print("futex wake_{s}_kernel {d}\n", .{ domain, futex(kernel, wake, 1, null) });
        try out.print("futex wake_{s}_kernel_top {d}\n", .{ domain, futex(std.math.maxInt(usize) - 3, wake, 1, null) });
        try out.print("futex wake_{s}_tagged {d}\n", .{ domain, futex(tagged, wake, 1, null) });
        try out.print("futex wake_{s}_high {d}\n", .{ domain, futex(high, wake, 1, null) });
        try out.print("futex wake_{s}_null {d}\n", .{ domain, futex(0, wake, 1, null) });
    }

    // One waiter: the first non-zero return of the wake, and the waiter's return. `val` is an
    // `int` in the kernel: 0 and 0xffffffff (-1) still wake one (`Linux.wakeLimit`).
    inline for (.{
        .{ "private", How{}, false },
        .{ "shared", How{ .shared = true }, true },
        .{ "private_timed", How{ .timed = true }, false },
    }) |case| {
        inline for (.{ 1, 2, 0, 0x7fffffff, 0xffffffff }) |val| {
            var w: Waiters = .{};
            const rets = try linuxWake(&w, 1, case[1], case[2], val);
            try out.print("futex wake1_{s}_val{x} ", .{ case[0], val });
            try rets.print(out);
            try out.print("/{d}\n", .{w.codes[0]});
        }
    }
    // Three waiters and a wake limit of one: three non-zero returns, each 1.
    inline for (.{ 1, 0, 0xffffffff }) |val| {
        var w: Waiters = .{};
        const rets = try linuxWake(&w, 3, .{}, false, val);
        try out.print("futex wake3_private_val{x} ", .{val});
        try rets.print(out);
        try out.print("/", .{});
        try codesOf(&w).print(out);
        try out.print("\n", .{});
    }
    // Three waiters and a larger limit: how the returns split depends on when the waiters fall
    // asleep, so the row has their sum and the number of returns above the limit.
    inline for (.{ 2, 0x7fffffff }) |val| {
        var w: Waiters = .{};
        const rets = try linuxWake(&w, 3, .{}, false, val);
        var sum: isize = 0;
        var above: usize = 0;
        for (rets.items[0..rets.len]) |r| {
            sum += r;
            if (r > val) above += 1;
        }
        if (rets.stuck) try out.print("futex wake3_private_val{x} stuck\n", .{val}) else {
            try out.print("futex wake3_private_val{x} sum={d},above={d}/", .{ val, sum, above });
            try codesOf(&w).print(out);
            try out.print("\n", .{});
        }
    }
    // The two domains have different keys at one address: a wake in the other domain wakes
    // nobody, also once the waiter sleeps (20 ms later); a wake in the waiter's domain wakes it.
    inline for (.{ .{ "shared", true }, .{ "private", false } }) |case| {
        var w: Waiters = .{};
        try w.start(1, .{ .shared = case[1] });
        nap(20_000);
        const other = futex(@intFromPtr(&w.word), opIn(WAKE, !case[1]), std.math.maxInt(i32), null);
        var own: isize = 0;
        var naps: u32 = 0;
        while (own == 0 and naps < patience) : (naps += 1) {
            own = futex(@intFromPtr(&w.word), opIn(WAKE, case[1]), 1, null);
            if (own == 0) nap(200);
        }
        w.join();
        try out.print("futex domain_{s}_waiter {d},{d}/{d}\n", .{ case[0], other, own, w.codes[0] });
    }

    // `EINTR`: a waiter interrupted by `SIG.IO` with std's no-op handler (no `SA_RESTART`).
    try eintrRows(out, .{
        .{ "private", How{} },
        .{ "shared", How{ .shared = true } },
        .{ "private_timed", How{ .timed = true } },
        .{ "shared_timed", How{ .shared = true, .timed = true } },
    });
    try fileRows(out);
}

/// `SIG.IO` (29 on aarch64-linux, 23 on macOS).
const sig_io: c_int = if (is_linux) 29 else 23;

fn noop(_: c_int) callconv(.c) void {}

/// Installs a no-op `SIG.IO` handler without `SA_RESTART`, as std's `Io.Threaded.init` does
/// (`flags = 0`, an empty mask): a thread that the signal interrupts in a blocking call returns
/// `EINTR`. Raw `rt_sigaction` on Linux and libc's `sigaction` on macOS, whose types differ
/// between the Zig versions' std.
fn installSigIo() void {
    if (is_linux) {
        // The aarch64 `struct sigaction`: handler, flags, restorer, mask (the vDSO returns).
        const act = extern struct { handler: usize, flags: u64, restorer: usize, mask: u64 }{
            .handler = @intFromPtr(&noop), .flags = 0, .restorer = 0, .mask = 0,
        };
        _ = linux.syscall4(.rt_sigaction, @intCast(sig_io), @intFromPtr(&act), 0, 8);
    } else {
        const act: darwin.Sigaction = .{ .handler = @intFromPtr(&noop), .mask = 0, .flags = 0 };
        _ = darwin.sigaction(sig_io, &act, null);
    }
}

/// A waiter whose word stays 0, so that only a signal (or a wake) ends its one wait.
const Interrupted = struct {
    word: u32 = 0,
    /// Linux: the thread id; macOS: the `pthread_t`.
    thread: usize = 0,
    code: isize = 0,
    done: u32 = 0,

    fn wait(self: *Interrupted, how: How) void {
        @atomicStore(usize, &self.thread, if (is_linux) linux.syscall0(.gettid) else darwin.pthread_self(), .seq_cst);
        const addr = @intFromPtr(&self.word);
        const long: Timespec = .{ .sec = 60, .nsec = 0 };
        self.code = if (is_linux)
            futex(addr, opIn(WAIT, how.shared), 0, if (how.timed) &long else null)
        else
            ulockWait(how.old, addr, 0, if (!how.timed) 0 else if (how.old) 60_000_000 else 60_000_000_000);
        @atomicStore(u32, &self.done, 1, .seq_cst);
    }
};

/// One wait (`how`) that the main thread interrupts: it sends `SIG.IO` to the waiter every
/// 200 µs until the wait returned. A signal that arrives before the waiter sleeps runs the
/// handler and is gone; the next one finds it asleep. The result is the wait's first return
/// (`stuck` past the bound).
fn interrupted(how: How) !Codes {
    var w: Interrupted = .{};
    const t = try std.Thread.spawn(.{}, Interrupted.wait, .{ &w, how });
    while (@atomicLoad(usize, &w.thread, .seq_cst) == 0) nap(200);
    const pid = if (is_linux) linux.syscall0(.getpid) else 0;
    var naps: u32 = 0;
    while (@atomicLoad(u32, &w.done, .seq_cst) == 0 and naps < patience) : (naps += 1) {
        if (is_linux) _ = linux.syscall3(.tgkill, pid, w.thread, @intCast(sig_io)) else _ = darwin.pthread_kill(w.thread, sig_io);
        nap(200);
    }
    var codes: Codes = .{ .stuck = @atomicLoad(u32, &w.done, .seq_cst) == 0 };
    // A stuck case leaves its waiter asleep: wake it.
    while (@atomicLoad(u32, &w.done, .seq_cst) == 0) : (nap(200)) {
        _ = if (is_linux) futex(@intFromPtr(&w.word), opIn(WAKE, how.shared), 1, null) else ulockWake(@intFromPtr(&w.word), true);
    }
    t.join();
    codes.add(w.code);
    return codes;
}

/// `futex eintr_<name> <code>` for each of `cases` (name, `How`).
fn eintrRows(out: anytype, comptime cases: anytype) !void {
    installSigIo();
    inline for (cases) |case| {
        const codes = try interrupted(case[1]);
        try out.print("futex eintr_{s} ", .{case[0]});
        try codes.print(out);
        try out.print("\n", .{});
    }
}

/// Shared keys on a file-backed page (Linux): one page of an unlinked file in `/tmp`, mapped
/// `MAP_SHARED` twice (`a`, `b`: two addresses, one inode and offset). A shared wake at one
/// address wakes a shared waiter at the other, also in a child process (`clone` with `SIGCHLD`,
/// a fork that inherits both mappings); a private key is the address space and the address, so a
/// private wake at the other address, or at the same address in the other process, wakes
/// nobody. Raw system calls: their std wrappers differ between the Zig versions.
fn fileRows(out: anytype) !void {
    const path = "/tmp/air2lean-t04-futex";
    const AT_FDCWD: usize = @bitCast(@as(isize, -100));
    const opened: isize = @bitCast(linux.syscall4(.openat, AT_FDCWD, @intFromPtr(path), 0o2 | 0o100 | 0o1000, 0o600));
    if (opened < 0) return error.FileRows;
    const fd: usize = @intCast(opened);
    defer _ = linux.syscall1(.close, fd);
    _ = linux.syscall3(.unlinkat, AT_FDCWD, @intFromPtr(path), 0);
    if (linux.syscall2(.ftruncate, fd, 4096) != 0) return error.FileRows;
    var maps: [2]usize = undefined;
    for (&maps) |*m| {
        m.* = linux.syscall6(.mmap, 0, 4096, 0x3, 0x1, fd, 0); // PROT_READ | PROT_WRITE, MAP_SHARED
        if (@as(isize, @bitCast(m.*)) < 0) return error.FileRows;
    }
    defer for (maps) |m| {
        _ = linux.syscall2(.munmap, m, 4096);
    };
    const a = maps[0];
    const b = maps[1];
    // The word at `a` is the word at `b`.
    @as(*volatile u32, @ptrFromInt(a)).* = 7;
    try out.print("futex file_alias_read {d}\n", .{@as(*volatile u32, @ptrFromInt(b)).*});
    @as(*volatile u32, @ptrFromInt(a)).* = 0;

    // A waiter at `a`; the waker repeats its wake at `b` until the waiter returned:
    // `<the wake's non-zero returns>/<the waiter's return>`.
    {
        var w: Waiters = .{};
        const rets = try fileWake(&w, a, b);
        try out.print("futex file_shared_alias ", .{});
        try rets.print(out);
        try out.print("/{d}\n", .{w.codes[0]});
    }
    // A private waiter at `a`: a private wake of all at `b` (20 ms later) wakes nobody, then a
    // private wake at `a` wakes it, as the `domain` rows.
    {
        var w: Waiters = .{};
        const word: *u32 = @ptrFromInt(a);
        try w.startAt(word, 1, .{});
        nap(20_000);
        const other = futex(b, opIn(WAKE, false), std.math.maxInt(i32), null);
        var own: isize = 0;
        var naps: u32 = 0;
        while (own == 0 and naps < patience) : (naps += 1) {
            own = futex(a, opIn(WAKE, false), 1, null);
            if (own == 0) nap(200);
        }
        w.join();
        try out.print("futex file_private_alias {d},{d}/{d}\n", .{ other, own, w.codes[0] });
    }
    // A child waits at `a` (shared, or private with a 100 ms timeout); the parent repeats a wake
    // in the child's domain at `b` (shared) or at `a` (private) until the child has exited:
    // `<the wake's non-zero returns>/<the child's return>`.
    inline for (.{ .{ "shared", true }, .{ "private", false } }) |case| {
        const shared = case[1];
        const child: isize = @bitCast(linux.syscall5(.clone, 17, 0, 0, 0, 0)); // SIGCHLD
        if (child == 0) {
            const limit: Timespec = if (shared) .{ .sec = 10, .nsec = 0 } else .{ .sec = 0, .nsec = 100_000_000 };
            const r = futex(a, opIn(WAIT, shared), 0, &limit);
            _ = linux.syscall1(.exit_group, @intCast(-r));
            unreachable;
        }
        if (child < 0) return error.FileRows;
        var rets: Codes = .{};
        var status: u32 = 0;
        var naps: u32 = 0;
        while (linux.syscall4(.wait4, @intCast(child), @intFromPtr(&status), 1, 0) == 0) : (naps += 1) { // WNOHANG
            if (naps == patience) rets.stuck = true;
            const r = futex(if (shared) b else a, opIn(WAKE, shared), 1, null);
            if (r != 0) rets.add(r);
            nap(200);
        }
        try out.print("futex file_fork_{s} ", .{case[0]});
        try rets.print(out);
        // An exit code `e` is the child's return `-e`; a signal ends it as `stuck`.
        if (status & 0x7f != 0) try out.print("/stuck\n", .{}) else try out.print("/{d}\n", .{-@as(isize, (status >> 8) & 0xff)});
    }
}

/// A shared waiter at `at`, and a waker that repeats a shared wake at `other` until the waiter
/// returned: its non-zero returns.
fn fileWake(w: *Waiters, at: usize, other: usize) !Codes {
    var rets: Codes = .{};
    try w.startAt(@ptrFromInt(at), 1, .{ .shared = true });
    var naps: u32 = 0;
    while (w.finished() < 1 and !rets.stuck) {
        const r = futex(other, opIn(WAKE, true), 1, null);
        if (r != 0) {
            rets.add(r);
            continue;
        }
        nap(200);
        naps += 1;
        if (naps == patience) rets.stuck = true;
    }
    while (w.finished() < 1) : (nap(200)) _ = futex(at, opIn(WAKE, true), 1, null);
    w.join();
    return rets;
}

/// macOS: `n` waiters; the waker repeats `__ulock_wake` until every waiter has returned, and
/// after each successful wake waits for a waiter to return (a second wake before that may find
/// the key's `ull` alive and return 0 without waking anybody). The result is the calls' returns
/// other than `-ENOENT` (nobody asleep yet), in order; with `distinct`, each value once.
fn macosWake(w: *Waiters, n: usize, how: How, wake_all: bool, distinct: bool) !Codes {
    var rets: Codes = .{};
    try w.start(n, how);
    var naps: u32 = 0;
    while (w.finished() < n and !rets.stuck) {
        const before = w.finished();
        const r = ulockWake(@intFromPtr(&w.word), wake_all);
        if (r != ENOENT and !(distinct and std.mem.indexOfScalar(isize, rets.items[0..rets.len], r) != null)) rets.add(r);
        if (r == 0) {
            while (w.finished() == before and naps < patience) : (naps += 1) nap(200);
        } else {
            nap(200);
            naps += 1;
        }
        if (naps >= patience) rets.stuck = true;
    }
    while (w.finished() < n) : (nap(200)) _ = ulockWake(@intFromPtr(&w.word), true);
    w.join();
    return rets;
}

fn macosRows(out: anytype) !void {
    var word: u32 = 1;
    const at = @intFromPtr(&word);
    // An aligned address in the unmapped zero page.
    const unmapped: usize = 8;

    inline for (.{ .{ "wait2", false, 1_000_000 }, .{ "wait", true, 1000 } }) |call| {
        const old = call[1];
        // The word is 1. An expected value of 0 is a mismatch; 1 sleeps (for 1 ms).
        try out.print("futex {s}_mismatch {d}\n", .{ call[0], ulockWait(old, at, 0, 0) });
        try out.print("futex {s}_mismatch_timed {d}\n", .{ call[0], ulockWait(old, at, 0, call[2]) });
        try out.print("futex {s}_timeout {d}\n", .{ call[0], ulockWait(old, at, 1, call[2]) });
        try out.print("futex {s}_null {d}\n", .{ call[0], ulockWait(old, 0, 1, 0) });
        try out.print("futex {s}_null_timed {d}\n", .{ call[0], ulockWait(old, 0, 1, call[2]) });
        try out.print("futex {s}_unaligned {d}\n", .{ call[0], ulockWait(old, at + 1, 1, 0) });
        try out.print("futex {s}_unaligned2 {d}\n", .{ call[0], ulockWait(old, at + 2, 0, 0) });
        try out.print("futex {s}_unmapped {d}\n", .{ call[0], ulockWait(old, unmapped, 1, 0) });
    }
    inline for (.{ .{ "one", false }, .{ "all", true } }) |call| {
        try out.print("futex wake_{s}_none {d}\n", .{ call[0], ulockWake(at, call[1]) });
        try out.print("futex wake_{s}_null {d}\n", .{ call[0], ulockWake(0, call[1]) });
        try out.print("futex wake_{s}_unaligned {d}\n", .{ call[0], ulockWake(at + 1, call[1]) });
        try out.print("futex wake_{s}_unmapped {d}\n", .{ call[0], ulockWake(unmapped, call[1]) });
    }

    // One waiter: the wake's returns until it has returned (one success, 0), and its return
    // (`--ull_nwaiters`: nobody else waits).
    inline for (.{
        .{ "wait2", How{} },
        .{ "wait", How{ .old = true } },
        .{ "wait2_timed", How{ .timed = true } },
        .{ "wait_timed", How{ .old = true, .timed = true } },
    }) |waiter| {
        inline for (.{ .{ "one", false }, .{ "all", true } }) |call| {
            var w: Waiters = .{};
            const rets = try macosWake(&w, 1, waiter[1], call[1], false);
            try out.print("futex wake1_{s}_{s} ", .{ call[0], waiter[0] });
            try rets.print(out);
            try out.print("/{d}\n", .{w.codes[0]});
        }
    }
    // Three waiters. A wake of one wakes exactly one: three successes. `WAKE_ALL` wakes every
    // waiter asleep at that moment, so the row has its distinct returns. A waiter returns the
    // number of waiters still in the kernel at its key, which depends on when the others fell
    // asleep: the row has `n` for a non-negative return.
    inline for (.{ .{ "one", false }, .{ "all", true } }) |call| {
        var w: Waiters = .{};
        const rets = try macosWake(&w, 3, .{}, call[1], call[1]);
        try out.print("futex wake3_{s} ", .{call[0]});
        try rets.print(out);
        for (w.codes[0..w.n], 0..) |r, i| {
            try out.print("{s}", .{if (i == 0) "/" else ","});
            if (r >= 0) try out.print("n", .{}) else try out.print("{d}", .{r});
        }
        try out.print("\n", .{});
    }

    try eintrRows(out, .{
        .{ "wait2", How{} },
        .{ "wait", How{ .old = true } },
        .{ "wait2_timed", How{ .timed = true } },
        .{ "wait_timed", How{ .old = true, .timed = true } },
    });
}

/// libc calls of macOS whose std declarations differ between the Zig versions, or that std
/// does not declare.
const darwin = struct {
    const Sigaction = extern struct { handler: usize, mask: u32, flags: c_int };
    extern "c" fn sigaction(sig: c_int, act: *const Sigaction, oact: ?*Sigaction) c_int;
    extern "c" fn pthread_kill(thread: usize, sig: c_int) c_int;
    extern "c" fn pthread_self() usize;
    extern "c" fn pthread_mach_thread_np(thread: usize) u32;
    /// `thread_info(port, THREAD_BASIC_INFO, …)`: `info[6]` is `run_state`.
    extern "c" fn thread_info(port: u32, flavor: c_int, info: *[10]i32, count: *u32) c_int;
    extern "c" fn fork() c_int;
    extern "c" fn waitpid(pid: c_int, status: *c_int, options: c_int) c_int;
    extern "c" fn _exit(code: c_int) noreturn;

    const THREAD_BASIC_INFO: c_int = 3;
    const TH_STATE_WAITING: i32 = 3;

    /// The calling thread's port name: the value `os_unfair_lock` stores in a held lock.
    fn port() u32 {
        return pthread_mach_thread_np(pthread_self());
    }

    /// Whether the thread with port `p` is blocked (`TH_STATE_WAITING`).
    fn blocked(p: u32) bool {
        var info: [10]i32 = undefined;
        var count: u32 = info.len;
        return thread_info(p, THREAD_BASIC_INFO, &info, &count) == 0 and info[6] == TH_STATE_WAITING;
    }
};

/// The lock of std's `Thread.Mutex.DarwinImpl` (0.14.1, 0.15.2: `oul: c.os_unfair_lock`, through
/// `c.os_unfair_lock_lock`/`_unlock`/`_trylock`; 0.16.0 and 0.17.1 only declare them).
const Unfair = std.c.os_unfair_lock;

/// A lock word as a row value: `0`, `port` (the owner's port name), `port&~1` (the owner's
/// port name with the no-waiters bit clear), else its hex.
fn wordName(word: u32, owner: u32, buf: []u8) []const u8 {
    if (word == 0) return "0";
    if (word == owner) return "port";
    if (word == owner & ~@as(u32, 1)) return "port&~1";
    return std.fmt.bufPrint(buf, "{x}", .{word}) catch "?";
}

/// A thread that takes the lock `l` (and releases it), or with `try_only` only tries it.
const Contender = struct {
    l: *Unfair,
    try_only: bool = false,
    port: u32 = 0,
    tried: bool = false,

    fn run(self: *Contender) void {
        @atomicStore(u32, &self.port, darwin.port(), .seq_cst);
        if (self.try_only) {
            self.tried = std.c.os_unfair_lock_trylock(self.l);
            return;
        }
        std.c.os_unfair_lock_lock(self.l);
        std.c.os_unfair_lock_unlock(self.l);
    }
};

/// How a child process that runs `case` ended: its `waitpid` status, or `null`.
fn childEnd(comptime case: []const u8) ?u32 {
    const pid = darwin.fork();
    if (pid == 0) {
        var l: Unfair = .{};
        if (comptime std.mem.eql(u8, case, "control")) {
            // No misuse: a second thread takes and releases the lock after this one.
            std.c.os_unfair_lock_lock(&l);
            std.c.os_unfair_lock_unlock(&l);
            var other: Contender = .{ .l = &l };
            const t = std.Thread.spawn(.{}, Contender.run, .{&other}) catch darwin._exit(2);
            t.join();
        } else if (comptime std.mem.eql(u8, case, "unlock_unowned")) {
            // The lock is held by this thread; another thread unlocks it.
            std.c.os_unfair_lock_lock(&l);
            const t = std.Thread.spawn(.{}, struct {
                fn unlock(p: *Unfair) void {
                    std.c.os_unfair_lock_unlock(p);
                }
            }.unlock, .{&l}) catch darwin._exit(2);
            t.join();
        } else if (comptime std.mem.eql(u8, case, "unlock_free")) {
            std.c.os_unfair_lock_unlock(&l);
        } else {
            std.c.os_unfair_lock_lock(&l);
            std.c.os_unfair_lock_lock(&l);
        }
        darwin._exit(0);
    }
    if (pid < 0) return null;
    var status: c_int = 0;
    if (darwin.waitpid(pid, &status, 0) != pid) return null;
    return @bitCast(status);
}

/// `os_unfair_lock` (macOS), the lock of std's `Thread.Mutex.DarwinImpl`: `unfair <case>
/// <value>` rows. Its word holds the owner's port name, with the no-waiters bit cleared while a
/// thread blocks in the lock; a `COMPARE_AND_WAIT` ulock call at a word where a thread blocks
/// in the lock (an `UNFAIR_LOCK` ulock) returns `-EDOM`; a misuse ends the process.
fn unfairRows(out: anytype) !void {
    var buf: [16]u8 = undefined;
    const me = darwin.port();
    var l: Unfair = .{};
    try out.print("unfair trylock_free {}\n", .{std.c.os_unfair_lock_trylock(&l)});
    try out.print("unfair word_held {s}\n", .{wordName(l._os_unfair_lock_opaque, me, &buf)});
    try out.print("unfair trylock_held {}\n", .{std.c.os_unfair_lock_trylock(&l)});
    {
        var other: Contender = .{ .l = &l, .try_only = true };
        const t = try std.Thread.spawn(.{}, Contender.run, .{&other});
        t.join();
        try out.print("unfair trylock_other {}\n", .{other.tried});
    }
    std.c.os_unfair_lock_unlock(&l);
    try out.print("unfair word_free {s}\n", .{wordName(l._os_unfair_lock_opaque, me, &buf)});

    // A second thread blocks in the lock: its port is set, it is blocked, and it has cleared
    // the no-waiters bit (or the bound runs out: `stuck`).
    std.c.os_unfair_lock_lock(&l);
    var b: Contender = .{ .l = &l };
    const t = try std.Thread.spawn(.{}, Contender.run, .{&b});
    var naps: u32 = 0;
    while (naps < patience and (@atomicLoad(u32, &b.port, .seq_cst) == 0 or !darwin.blocked(b.port) or
        @atomicLoad(u32, &l._os_unfair_lock_opaque, .monotonic) == me)) : (naps += 1) nap(200);
    const word = @atomicLoad(u32, &l._os_unfair_lock_opaque, .monotonic);
    if (naps == patience) try out.print("unfair word_contended stuck\n", .{}) else try out.print("unfair word_contended {s}\n", .{wordName(word, me, &buf)});
    const opaque_word: *const anyopaque = @ptrCast(&l._os_unfair_lock_opaque);
    try out.print("unfair ulock_wait_contended {d}\n", .{ulockWait(false, @intFromPtr(opaque_word), word, 1_000_000)});
    try out.print("unfair ulock_wake_contended {d}\n", .{ulockWake(@intFromPtr(opaque_word), false)});
    std.c.os_unfair_lock_unlock(&l);
    t.join();
    try out.print("unfair word_released {s}\n", .{wordName(l._os_unfair_lock_opaque, me, &buf)});

    // Each misuse in a child process, beside a child without one: `exit<code>` or
    // `signal<number>`.
    inline for (.{ "control", "unlock_unowned", "unlock_free", "lock_recursive" }) |case| {
        const status = childEnd(case);
        if (status == null)
            try out.print("unfair {s} stuck\n", .{case})
        else if (status.? & 0x7f == 0)
            try out.print("unfair {s} exit{d}\n", .{ case, (status.? >> 8) & 0xff })
        else
            try out.print("unfair {s} signal{d}\n", .{ case, status.? & 0x7f });
    }

    var lock: UnfairCounter = .{};
    var threads: [4]std.Thread = undefined;
    const rounds = 20_000;
    for (&threads) |*th| th.* = try std.Thread.spawn(.{}, UnfairCounter.work, .{ &lock, rounds });
    for (threads) |th| th.join();
    try out.print("unfair mutex {d}x{d}={d}\n", .{ threads.len, rounds, lock.counter });
}

/// A plain counter behind an `os_unfair_lock`.
const UnfairCounter = struct {
    l: Unfair = .{},
    counter: u64 = 0,

    fn work(self: *UnfairCounter, rounds: usize) void {
        for (0..rounds) |_| {
            std.c.os_unfair_lock_lock(&self.l);
            self.counter += 1;
            std.c.os_unfair_lock_unlock(&self.l);
        }
    }
};

/// A lock built on the probed calls alone (Drepper's three-state mutex: 0 free, 1 held, 2 held
/// with waiters), around a plain counter.
const Lock = struct {
    state: u32 = 0,
    counter: u64 = 0,

    fn sleep(self: *Lock) void {
        const addr = @intFromPtr(&self.state);
        _ = if (is_linux) futex(addr, WAIT | PRIVATE, 2, null) else ulockWait(false, addr, 2, 0);
    }

    fn lock(self: *Lock) void {
        if (@cmpxchgStrong(u32, &self.state, 0, 1, .acquire, .monotonic) == null) return;
        while (@atomicRmw(u32, &self.state, .Xchg, 2, .acquire) != 0) self.sleep();
    }

    fn unlock(self: *Lock) void {
        if (@atomicRmw(u32, &self.state, .Xchg, 0, .release) != 2) return;
        const addr = @intFromPtr(&self.state);
        if (is_linux) {
            _ = futex(addr, WAKE | PRIVATE, 1, null);
        } else {
            // As std does: the model's `__ulock_wake` may return `-EINTR` with nobody woken.
            while (ulockWake(addr, false) == EINTR) {}
        }
    }

    fn work(self: *Lock, rounds: usize) void {
        for (0..rounds) |_| {
            self.lock();
            self.counter += 1;
            self.unlock();
        }
    }
};

/// `futex mutex <threads>x<rounds>=<counter>`: no increment is lost (mutual exclusion) and the
/// run ends (no wake is lost).
fn mutexRow(out: anytype) !void {
    const rounds = 20_000;
    var lock: Lock = .{};
    var threads: [4]std.Thread = undefined;
    for (&threads) |*t| t.* = try std.Thread.spawn(.{}, Lock.work, .{ &lock, rounds });
    for (threads) |t| t.join();
    try out.print("futex mutex {d}x{d}={d}\n", .{ threads.len, rounds, lock.counter });
}

pub fn rows(out: anytype) !void {
    if (is_linux) try linuxRows(out) else try macosRows(out);
    try mutexRow(out);
    if (!is_linux) try unfairRows(out);
}
