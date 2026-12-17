//! M03, the native side's OS failure decision (README.md): the kernel denies exactly the mappings
//! the model's failure decision (`Mem.mapDenied`) denies. Linux only, 4 KiB pages.
//!
//! The denial is made by a supervisor thread through seccomp user notification
//! (`SECCOMP_RET_USER_NOTIF`, seccomp_unotify(2)): the main thread installs a filter that sends
//! each of its `mmap`, `munmap` and `mremap` calls to the supervisor, which answers `ENOMEM` (the
//! kernel returns it to the caller, the call does nothing) or lets the kernel run the call
//! (`SECCOMP_USER_NOTIF_FLAG_CONTINUE`). While armed with a policy the supervisor decides as
//! `Mem.mapDenied` does: attempt `i` (every `mmap` and every growing `mremap`, counted from 0,
//! denied ones included) of `n` bytes is denied when `i` is `fail_at`, `n` is above `max_bytes`,
//! `i` is in `failures`, the oracle (`fails`, or a rule of `oracle`) selects `(i, n)`, or the live
//! mapped bytes plus `n` exceed `budget`. The live mapped bytes are the lengths of the allowed
//! mappings minus those unmapped since arming (`Mem.liveAllocBytes`); a call whose length is no
//! page multiple ends the run, as the two counts then differ from the kernel's pages.
//!
//! What this shows: the kernel returned `ENOMEM` to the std code at exactly the calls the
//! policy denies, and that code took the path the model gives it. What it does not show: that a
//! kernel under real memory pressure would deny these calls. The decision is the supervisor's,
//! as in the model it is the policy's (premise OSM-01: the kernel may deny any mapping).
const std = @import("std");
const builtin = @import("builtin");
const linux = std.os.linux;
const seccomp = linux.SECCOMP;

pub const page = 4096;

/// One rule of an oracle over (attempt, bytes), the differential harness's rule language
/// (docs/allocation-policy.md): it matches when every bound holds.
pub const Rule = struct {
    attempt_min: usize = 0,
    attempt_max: usize = std.math.maxInt(usize),
    attempt_mod: usize = 1,
    attempt_rem: usize = 0,
    bytes_min: usize = 0,
    bytes_max: usize = std.math.maxInt(usize),

    fn matches(r: Rule, i: usize, n: usize) bool {
        return r.attempt_min <= i and i <= r.attempt_max and i % r.attempt_mod == r.attempt_rem and
            r.bytes_min <= n and n <= r.bytes_max;
    }
};

/// The model's `AllocPolicy` with `Mem.failAt`; its oracle `fails` is a function or a list of
/// rules (either may select).
pub const Policy = struct {
    fail_at: ?usize = null,
    failures: []const usize = &.{},
    max_bytes: usize = std.math.maxInt(usize),
    fails: *const fn (usize, usize) bool = never,
    oracle: []const Rule = &.{},
    budget: ?usize = null,
};

/// A generated case of an `lp.zig` client (`gen_cases.py`, `lists_cases.zig`).
pub const ListsCase = struct {
    name: []const u8,
    func: enum { lp_sum_range, lp_list_sum, lp_evens, lp_dupe, lp_dupe_z_len },
    n: usize,
    seed: u64 = 0,
    policy: Policy,
};

fn never(_: usize, _: usize) bool {
    return false;
}

/// The supervisor's state. The main thread writes `current` before arming and reads the counts
/// after; the supervisor reads and writes them only while the main thread is blocked in a
/// notified call.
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
    for (p.oracle) |r| if (r.matches(i, n)) return true;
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

fn pageAligned(n: u64) usize {
    if (n % page != 0) fatal("a mapping call with a length that is no page multiple");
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
        // A refused answer (the call was interrupted and will be notified again) would count the
        // attempt twice: fail closed.
        if (linux.errno(linux.ioctl(fd, seccomp.IOCTL_NOTIF.SEND, @intFromPtr(&resp))) != .SUCCESS)
            fatal("a notification answer was refused");
    }
}

pub fn fatal(msg: []const u8) noreturn {
    std.debug.print("allocation-policy native: {s}\n", .{msg});
    linux.exit_group(2);
}

const SockFilter = extern struct { code: u16, jt: u8, jf: u8, k: u32 };
const SockFprog = extern struct { len: u16, filter: [*]const SockFilter };

fn stmt(code: u16, k: u32) SockFilter {
    return .{ .code = code, .jt = 0, .jf = 0, .k = k };
}

/// `seccomp_data.arch` of this target's native syscall ABI: `AUDIT_ARCH_*`, the ELF machine
/// with the 64-bit and little-endian bits. Spelled out because `linux.AUDIT.ARCH` does not compile
/// in Zig 0.15.2 to 0.17.1 (docs/upstream/linux-audit-arch-frv.md).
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

/// Start the supervisor thread and filter the calling (main) thread.
pub fn start() void {
    if (builtin.os.tag != .linux) fatal("Linux only");
    if (std.heap.pageSize() != page) fatal("the cases are written for 4 KiB pages");
    const t = std.Thread.spawn(.{}, supervise, .{}) catch fatal("no supervisor thread");
    t.detach();
    install();
}

/// From now on, decide the main thread's mapping calls by `p`, counting from attempt 0 and no
/// live mapping.
pub fn arm(p: Policy) void {
    current = p;
    attempts.store(0, .release);
    live.store(0, .release);
    armed.store(true, .release);
}

/// The attempts and the live mapped bytes since `arm`; the calls are then allowed again.
pub fn disarm() struct { attempts: usize, live: usize } {
    armed.store(false, .release);
    return .{ .attempts = attempts.load(.acquire), .live = live.load(.acquire) };
}
