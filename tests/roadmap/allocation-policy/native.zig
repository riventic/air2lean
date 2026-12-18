//! M03, native side of the OS-level policy cases (`AllocPolicy/Os.lean`, `AllocPolicy/Lists.lean`):
//! `policy.zig`'s `policy_run` and `lp.zig`'s clients of `examples/lists`, over the unchanged
//! `std.heap.page_allocator`, with the kernel denying exactly the mappings each case's policy
//! denies (`supervisor.zig`). Output: one line per case, as the model's (`expected-linux.txt`).
const std = @import("std");
const policy = @import("policy.zig");
const lp = @import("lp.zig");
const sup = @import("supervisor.zig");
const lists_cases = @import("lists_cases.zig");

const page = sup.page;

/// One case of `policy_run` under `p`: `policy NAME OUTCOMES attempts N live B`.
fn case(name: []const u8, p: sup.Policy, hold: bool, sizes: []const usize) void {
    var s = [6]usize{ 0, 0, 0, 0, 0, 0 };
    @memcpy(s[0..sizes.len], sizes);
    sup.arm(p);
    const bits = policy.policy_run(hold, sizes.len, s[0], s[1], s[2], s[3], s[4], s[5]);
    const r = sup.disarm();
    std.debug.print("policy {s} ", .{name});
    for (0..sizes.len) |i| std.debug.print("{d}", .{(bits >> @intCast(i)) & 1});
    std.debug.print(" attempts {d} live {d}\n", .{ r.attempts, r.live });
}

/// A generated case of a lists client (`lists_cases.zig`): `lists NAME RESULT attempts N live B`.
pub const ListsCase = sup.ListsCase;

fn listsCase(c: ListsCase) void {
    sup.arm(c.policy);
    const v = switch (c.func) {
        .lp_sum_range => lp.lp_sum_range(c.n),
        .lp_list_sum => lp.lp_list_sum(c.n, c.seed),
        .lp_evens => lp.lp_evens(c.n, c.seed),
        .lp_dupe => lp.lp_dupe(c.n, c.seed),
        .lp_dupe_z_len => lp.lp_dupe_z_len(c.n, c.seed),
    };
    const r = sup.disarm();
    std.debug.print("lists {s} {d} attempts {d} live {d}\n", .{ c.name, v, r.attempts, r.live });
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
    sup.start();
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
    for (lists_cases.cases) |c| listsCase(c);
}
