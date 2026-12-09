// A recursive function whose straight-line head (docs/generated-code.md §Split bodies) is split
// off into a `prefix` part when its group is above the group weight bound: check.sh translates
// it whole (default bounds) and split (--split-group-weight 3), and TallySpec.lean proves one value
// contract, unchanged, against both translations with `fsym`. No `inline for`: the head is a
// straight line, a block (the `if`) and the argument of the recursive call.
const std = @import("std");

fn tally(d: u32, x: u32) u32 {
    const a = x *% 3 +% 7;
    const b = (a ^ x) >> 1;
    if (d == 0) return b;
    return tally(d - 1, x) +% b;
}

pub fn run(d: u32, x: u32) u32 {
    return tally(d, x);
}

comptime {
    _ = &run;
}

// The native results (check.sh --native); TallyAgree.lean checks the same values.
test "native results" {
    const cases = [_][3]u32{
        // d, x, run(d, x)
        .{ 0, 0, 3 },
        .{ 5, 7, 78 },
        .{ 12, 0xdeadbeef, 2972536441 },
        .{ 40, 0xffffffff, 2147483525 },
    };
    for (cases) |c| try std.testing.expectEqual(c[2], run(c[0], c[1]));
}
