//! The native run of map.zig that check.sh compares with expected.txt: the same calls on both
//! implementations, through the interface: absent and present keys, a key beyond the capacity
//! (put fails), the two clients, and an overwrite.
const std = @import("std");
const map = @import("map.zig");

fn show(tag: []const u8, m: map.Map) void {
    std.debug.print("{s}:", .{tag});
    var k: u8 = 0;
    while (k < 6) : (k += 1) std.debug.print(" {?d}", .{m.get(k)});
    std.debug.print("\n", .{});
}

fn run(name: []const u8, m: map.Map) void {
    std.debug.print("{s}\n", .{name});
    show("empty", m);
    std.debug.print("put {} {} {} beyond {}\n", .{ m.put(0, 10), m.put(2, 20), m.put(3, 30), m.put(5, 50) });
    show("three", m);
    std.debug.print("swap 0 2 {} swap 0 1 {}\n", .{ map.swap(m, 0, 2), map.swap(m, 0, 1) });
    show("swapped", m);
    std.debug.print("bump 3 {} bump 1 {} bump 5 {}\n", .{ map.bump(m, 3), map.bump(m, 1), map.bump(m, 5) });
    show("bumped", m);
    std.debug.print("put 1 {} bump 1 {}\n", .{ m.put(1, 0xffffffff), map.bump(m, 1) });
    show("wrapped", m);
}

pub fn main() void {
    // capacity 5: keys 0 to 4
    var flags: [5]bool = @splat(false);
    var cells: [5]u32 = @splat(0);
    var d = map.Direct{ .present = &flags, .vals = &cells };
    run("direct", d.map());

    var words: [5]u32 = @splat(0);
    var b = map.Bits{ .mask = 0, .vals = &words };
    run("bits", b.map());
}
