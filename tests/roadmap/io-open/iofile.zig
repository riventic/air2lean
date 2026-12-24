//! Streaming file I/O through any `std.Io` (docs/interfaces.md, "std.Io"): clients of std's
//! `File.writeStreamingAll`, `readStreaming` and `close`, which call the vtable's slots `operate`
//! and `fileClose`, and a toy implementation of the two slots.
const std = @import("std");
const Io = std.Io;

/// Writes `bytes` and closes the file, on success and on an error.
pub fn save(io: Io, file: Io.File, bytes: []const u8) Io.File.Writer.Error!void {
    defer file.close(io);
    try file.writeStreamingAll(io, bytes);
}

/// One write, which may be partial.
pub fn put(io: Io, file: Io.File, bytes: []const u8) Io.File.Writer.Error!usize {
    return file.writeStreaming(io, &.{}, &.{bytes}, 1);
}

/// One read into `buffer`; closes the file.
pub fn fetch(io: Io, file: Io.File, buffer: []u8) Io.File.ReadStreamingError!usize {
    defer file.close(io);
    return file.readStreaming(io, &.{buffer});
}

/// A toy implementation: a file that accepts one byte per write and keeps the last one and their
/// number; a read finds the end of the stream.
pub const Tape = struct {
    count: u64,
    last: u8,

    pub fn operate(userdata: ?*anyopaque, operation: Io.Operation) Io.Cancelable!Io.Operation.Result {
        const t: *Tape = @ptrCast(@alignCast(userdata.?));
        switch (operation) {
            .file_write_streaming => |o| {
                const first = if (o.header.len != 0)
                    o.header[0]
                else if (o.data[0].len != 0 and (o.data.len > 1 or o.splat != 0))
                    o.data[0][0]
                else
                    return .{ .file_write_streaming = 0 };
                t.count +%= 1;
                t.last = first;
                return .{ .file_write_streaming = 1 };
            },
            .file_read_streaming => return .{ .file_read_streaming = error.EndOfStream },
            else => unreachable,
        }
    }

    pub fn fileClose(_: ?*anyopaque, _: []const Io.File) void {}

    const vtable: Io.VTable = v: {
        var vt = Io.failing.vtable.*;
        vt.operate = operate;
        vt.fileClose = fileClose;
        break :v vt;
    };

    pub fn io(t: *Tape) Io {
        return .{ .userdata = t, .vtable = &vtable };
    }
};

/// The client over the toy.
pub fn saveTape(t: *Tape, file: Io.File, bytes: []const u8) Io.File.Writer.Error!void {
    return save(t.io(), file, bytes);
}

/// An `operate` function outside the contract: it claims to have written more than it was offered.
pub fn boastful(_: ?*anyopaque, _: Io.Operation) Io.Cancelable!Io.Operation.Result {
    return .{ .file_write_streaming = std.math.maxInt(usize) };
}

comptime {
    _ = &save;
    _ = &put;
    _ = &fetch;
    _ = &saveTape;
    _ = &boastful;
}
