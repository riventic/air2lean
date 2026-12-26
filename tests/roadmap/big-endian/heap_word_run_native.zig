//! T03 native observations of `heap_word_run.zig`: one line per case on stderr, in
//! `f80_native.zig`'s format (an error by its name). `BigEndian/HeapWordRun/<V>/Diff.lean` prints
//! the same lines from the generated model of each target; `check.sh` compares them with
//! `observed/heap_word_run-<version>-<arch>-linux.txt`, and `check.sh --native` this program's
//! output with the same file.
const std = @import("std");
const h = @import("heap_word_run.zig");

pub fn main() void {
    const words = [_]u32{ 0x0A0B_0C0D, 0, 0xFFFF_FFFF, 0xFE00_0001 };
    for (words) |x| for ([_]u8{ 8, 3 }) |room| {
        if (h.heapWordRun(x, room)) |v|
            std.debug.print("heapWordRun {d} {d} -> {d}\n", .{ x, room, v })
        else |e|
            std.debug.print("heapWordRun {d} {d} -> error.{s}\n", .{ x, room, @errorName(e) });
    };
}
