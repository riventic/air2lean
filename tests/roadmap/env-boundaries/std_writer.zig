//! E03: a client of `std.Io.Writer`, whose vtable the caller supplies (docs/interfaces.md): it
//! is proved for every implementation of the drain/flush contract.
const std = @import("std");
const Writer = std.Io.Writer;

fn writeFlush(w: *Writer, bytes: []const u8) Writer.Error!void {
    try w.writeAll(bytes);
    try w.flush();
}

comptime {
    _ = &writeFlush;
}
