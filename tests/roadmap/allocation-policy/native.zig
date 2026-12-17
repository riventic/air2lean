//! M03, native side of the OS-level policy cases (`Os.lean`): `policy.zig`'s `policy_run`, the
//! unchanged `std.heap.page_allocator`, with the kernel denying exactly the mappings the model's
//! failure decision (`Mem.mapDenied`) denies. Linux only.
//!
//! The denial is made by a supervisor thread through seccomp user notification
//! (`SECCOMP_RET_USER_NOTIF`, seccomp_unotify(2)): the main thread installs a filter that sends
//! each of its `mmap`, `munmap` and `mremap` calls to the supervisor, which answers `ENOMEM` (the
//! kernel returns it to the caller, the call does nothing) or lets the kernel run the call
//! (`SECCOMP_USER_NOTIF_FLAG_CONTINUE`). While a case runs the supervisor applies the case's
//! policy as `Mem.mapDenied` does: attempt `i` (every `mmap` and every growing `mremap`, counted
//! from 0, denied ones included) of `n` bytes is denied when `i` is `fail_at`, `n` is above
//! `max_bytes`, `i` is in `failures`, `fails(i, n)` holds, or the live mapped bytes plus `n`
//! exceed `budget`. The live mapped bytes are the lengths of the allowed mappings minus those
//! unmapped since the case began (`Mem.liveAllocBytes`; the page allocator passes page-aligned
//! lengths to all three calls, so these are whole pages).
//!
//! What this shows: the kernel returned `ENOMEM` to the std code at exactly the calls the
//! policy denies, several times in one run, and that code took the path the model gives it. What
//! it does not show: that a kernel under real memory pressure would deny these calls. The
//! decision is the supervisor's, as in the model it is the policy's (premise OSM-01: the kernel
//! may deny any mapping).
//!
//! Output: one line per case, `policy NAME OUTCOMES attempts N live B`, as `Os.lean` prints
//! the model's (`expected-linux.txt`).
const std = @import("std");
const builtin = @import("builtin");
const linux = std.os.linux;
const seccomp = linux.SECCOMP;
const policy = @import("policy.zig");

/// The model's `AllocPolicy` with `Mem.failAt`.
const Policy = struct {
    fail_at: ?usize = null,
    failures: []const usize = &.{},
    max_bytes: usize = std.math.maxInt(usize),
    fails: *const fn (usize, usize) bool = never,
    budget: ?usize = null,
};

fn never(_: usize, _: usize) bool {
    return false;
}

/// The supervisor's state. The main thread writes it before a case and reads it after; the
/// supervisor reads and writes it only while the main thread is blocked in a notified call.
var current: Policy = .{};
var armed = std.atomic.Value(bool).init(false);
var attempts = std.atomic.Value(usize).init(0);
var live = std.atomic.Value(usize).init(0);
var listener = std.atomic.Value(i32).init(-1);

fn denied(n: usize) bool {
    const p = current;
    const i = attempts.load(.acquire);
    if (p.fail_at == i or p.max_bytes < n or std.mem.indexOfScalar(usize, p.failures, i) != null) return true;
    if (p.fails(i, n)) return true;
    if (p.budget) |b| return b < live.load(.acquire) +| n;
    return false;
}

/// One allocation attempt of `n` bytes growing the live mappings by `grow` bytes if allowed.
fn attempt(n: usize, grow: usize) bool {
    const deny = denied(n);
    _ = attempts.fetchAdd(1, .acq_rel);
    if (!deny) _ = live.fetchAdd(grow, .acq_rel);
    return deny;
}

fn unmapped(n: usize) void {
    live.store(live.load(.acquire) -| n, .release);
}

/// The live accounting counts call lengths, as the model counts a mapping's bytes: it agrees
/// with the kernel's pages only for page-aligned lengths, which the page allocator passes.
fn pageAligned(n: u64) usize {
    if (n % std.heap.pageSize() != 0) fatal("a mapping call with a length that is no page multiple");
    return @intCast(n);
}

fn supervise() void {
    var fd: i32 = listener.load(.acquire);
    while (fd < 0) : (fd = listener.load(.acquire)) std.Thread.yield() catch {};
    while (true) {
        var req = std.mem.zeroes(seccomp.notif);
        const rc = linux.ioctl(fd, seccomp.IOCTL_NOTIF.RECV, @intFromPtr(&req));
        switch (linux.errno(rc)) {
            .SUCCESS => {},
            .INTR, .NOENT => continue,
            else => fatal("seccomp notification receive failed"),
        }
        var resp: seccomp.notif_resp = .{ .id = req.id, .val = 0, .@"error" = 0,
            .flags = seccomp.USER_NOTIF_FLAG_CONTINUE };
        if (armed.load(.acquire)) {
            const d = req.data;
            const deny = switch (d.nr) {
                @intFromEnum(linux.SYS.mmap) => attempt(pageAligned(d.arg1), pageAligned(d.arg1)),
                @intFromEnum(linux.SYS.munmap) => blk: {
                    unmapped(pageAligned(d.arg1));
                    break :blk false;
                },
                @intFromEnum(linux.SYS.mremap) => blk: {
                    const old = pageAligned(d.arg1);
                    const new = pageAligned(d.arg2);
                    if (new <= old) {
                        unmapped(old - new);
                        break :blk false;
                    }
                    break :blk attempt(new, new - old);
                },
                else => false,
            };
            if (deny) resp = .{ .id = req.id, .val = 0, .@"error" = -@as(i32, @intFromEnum(linux.E.NOMEM)),
                .flags = 0 };
        }
        _ = linux.ioctl(fd, seccomp.IOCTL_NOTIF.SEND, @intFromPtr(&resp));
    }
}

fn fatal(msg: []const u8) noreturn {
    std.debug.print("allocation-policy native: {s}\n", .{msg});
    linux.exit_group(2);
}

const SockFilter = extern struct { code: u16, jt: u8, jf: u8, k: u32 };
const SockFprog = extern struct { len: u16, filter: [*]const SockFilter };

fn stmt(code: u16, k: u32) SockFilter {
    return .{ .code = code, .jt = 0, .jf = 0, .k = k };
}

/// `seccomp_data.arch` of this target's native syscall ABI: `AUDIT_ARCH_*`, the ELF machine
/// with the 64-bit and little-endian bits. Spelled out because `linux.AUDIT.ARCH.current` does
/// not compile in Zig 0.17.1 (its `FRV` member names an `elf.EM` member that no longer exists).
const audit_arch: u32 = switch (builtin.cpu.arch) {
    .x86_64 => 0xC000_003E, // EM_X86_64 = 62
    .aarch64 => 0xC000_00B7, // EM_AARCH64 = 183
    else => @compileError("allocation-policy native: no AUDIT_ARCH for this target"),
};

/// Send this thread's `mmap`, `munmap` and `mremap` to the supervisor (not its other threads':
/// no `TSYNC`, so the supervisor's own calls run unfiltered).
fn install() void {
    const ld = 0x20; // BPF_LD | BPF_W | BPF_ABS: `seccomp_data.nr` at 0, `.arch` at 4
    const jeq = 0x15; // BPF_JMP | BPF_JEQ | BPF_K
    const ret = 0x06; // BPF_RET | BPF_K
    // A call of another syscall ABI (x86_64's i386 or x32 calls) has other numbers: allowed.
    const filter = [_]SockFilter{
        stmt(ld, 4),
        .{ .code = jeq, .jt = 1, .jf = 0, .k = audit_arch },
        stmt(ret, seccomp.RET.ALLOW),
        stmt(ld, 0),
        .{ .code = jeq, .jt = 3, .jf = 0, .k = @intFromEnum(linux.SYS.mmap) },
        .{ .code = jeq, .jt = 2, .jf = 0, .k = @intFromEnum(linux.SYS.munmap) },
        .{ .code = jeq, .jt = 1, .jf = 0, .k = @intFromEnum(linux.SYS.mremap) },
        stmt(ret, seccomp.RET.ALLOW),
        stmt(ret, seccomp.RET.USER_NOTIF),
    };
    const prog: SockFprog = .{ .len = filter.len, .filter = &filter };
    if (linux.errno(linux.prctl(@intFromEnum(linux.PR.SET_NO_NEW_PRIVS), 1, 0, 0, 0)) != .SUCCESS)
        fatal("PR_SET_NO_NEW_PRIVS refused");
    const rc = linux.seccomp(seccomp.SET_MODE_FILTER, seccomp.FILTER_FLAG.NEW_LISTENER, &prog);
    if (linux.errno(rc) != .SUCCESS) fatal("seccomp user notification refused");
    listener.store(@intCast(rc), .release);
}

const page = 4096;

/// One case: `policy_run` under `p`, printed as `Os.lean` prints the model's run.
fn case(name: []const u8, p: Policy, hold: bool, sizes: []const usize) void {
    var s = [6]usize{ 0, 0, 0, 0, 0, 0 };
    @memcpy(s[0..sizes.len], sizes);
    current = p;
    attempts.store(0, .release);
    live.store(0, .release);
    armed.store(true, .release);
    const bits = policy.policy_run(hold, sizes.len, s[0], s[1], s[2], s[3], s[4], s[5]);
    armed.store(false, .release);
    std.debug.print("policy {s} ", .{name});
    for (0..sizes.len) |i| std.debug.print("{d}", .{(bits >> @intCast(i)) & 1});
    std.debug.print(" attempts {d} live {d}\n", .{ attempts.load(.acquire), live.load(.acquire) });
}

fn evenAttempt(i: usize, _: usize) bool {
    return i % 2 == 0;
}
fn above8k(_: usize, n: usize) bool {
    return 8192 < n;
}
fn lateSmall(i: usize, n: usize) bool {
    return 2 <= i and n <= page;
}
fn secondOrLarge(i: usize, n: usize) bool {
    return i == 1 or 16384 <= n;
}
fn always(_: usize, _: usize) bool {
    return true;
}
fn everyThird(i: usize, _: usize) bool {
    return i % 3 == 2;
}
fn first(i: usize, _: usize) bool {
    return i == 0;
}

pub fn main() void {
    if (builtin.os.tag != .linux) fatal("Linux only");
    if (std.heap.pageSize() != page) fatal("the cases are written for 4 KiB pages");
    const t = std.Thread.spawn(.{}, supervise, .{}) catch fatal("no supervisor thread");
    t.detach();
    install();
    const mib = 1 << 20;
    case("legacy-success", .{}, false, &.{ 10, 10 });
    case("legacy-failure", .{ .fail_at = 0 }, false, &.{ 10, 10 });
    case("several-failures", .{ .failures = &.{ 0, 2 } }, false, &.{ 10, 10, 10, 10 });
    case("combined", .{ .fail_at = 0, .failures = &.{2} }, false, &.{ 10, 10, 10 });
    case("duplicate-indices", .{ .failures = &.{ 0, 0, 2 } }, false, &.{ 10, 10, 10 });
    case("all-fail", .{ .failures = &.{ 0, 1, 2 } }, false, &.{ 10, 10, 10 });
    case("cap-boundary", .{ .max_bytes = 2 * page }, false, &.{ 2 * page, 2 * page + 1, page });
    case("raised-cap", .{ .max_bytes = 2 * mib }, false, &.{mib + 1});
    case("harness-cap", .{ .max_bytes = mib }, false, &.{mib + 1});
    case("zero", .{ .max_bytes = 0, .failures = &.{0} }, false, &.{0});
    case("oracle-even-attempts", .{ .fails = evenAttempt }, false, &.{ 10, 10, 10, 10, 10, 10 });
    case("oracle-by-size", .{ .fails = above8k }, false, &.{ 10, 10000, 2 * page, 2 * page + 1 });
    case("oracle-attempt-and-size", .{ .fails = lateSmall }, false, &.{ 10, 10, 10, 5000, 1 });
    case("oracle-two-rules", .{ .fails = secondOrLarge }, false, &.{ 10, 10, 4 * page, 10 });
    case("oracle-all", .{ .fails = always }, false, &.{ 10, 10, 10 });
    case("oracle-with-list-and-cap", .{ .max_bytes = 2 * page, .failures = &.{1}, .fails = everyThird },
        false, &.{ 10, 10, 10, 2 * page + 1, 2 * page, 10 });
    case("budget-held", .{ .budget = 5 * page }, true, &.{ 2 * page, 2 * page, 2 * page, page, 1 });
    case("budget-released", .{ .budget = 2 * page }, false, &.{ 2 * page, 2 * page, 2 * page + 1, page });
    case("budget-zero", .{ .budget = 0 }, false, &.{ 1, 10 });
    case("budget-and-oracle", .{ .budget = 2 * page, .fails = first }, true, &.{ page, page, page, page });
}
