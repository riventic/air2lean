//! Streaming file I/O through any `std.Io` (docs/interfaces.md, "std.Io"): clients that call the
//! vtable's slots `operate` and `fileClose` through std's own code, a toy implementation of the
//! two slots, and an implementation outside the contract.
const std = @import("std");
const Io = std.Io;

/// One write, which may be partial, then `close`.
pub fn offer(io: Io, file: Io.File, bytes: []const u8) Io.Cancelable!Io.Operation.Result {
    defer file.close(io);
    return io.operate(.{ .file_write_streaming = .{
        .file = file,
        .header = &.{},
        .data = &.{bytes},
        .splat = 1,
    } });
}

/// std's wrappers of `operate`: they translate (test_cli.py) and have no proof yet (README.md).
pub fn save(io: Io, file: Io.File, bytes: []const u8) Io.File.Writer.Error!void {
    defer file.close(io);
    try file.writeStreamingAll(io, bytes);
}

pub fn fetch(io: Io, file: Io.File, buffer: []u8) Io.File.ReadStreamingError!usize {
    defer file.close(io);
    return file.readStreaming(io, &.{buffer});
}

/// A toy implementation, of a task that was canceled: every operation returns `error.Canceled`. It
/// counts them.
pub const Halted = struct {
    calls: u64,

    pub fn operate(userdata: ?*anyopaque, _: Io.Operation) Io.Cancelable!Io.Operation.Result {
        const t: *Halted = @ptrCast(@alignCast(userdata.?));
        t.calls +%= 1;
        return error.Canceled;
    }

    pub fn fileClose(_: ?*anyopaque, _: []const Io.File) void {}

    const vtable: Io.VTable = v: {
        var vt = Io.failing.vtable.*;
        vt.operate = operate;
        vt.fileClose = fileClose;
        break :v vt;
    };

    pub fn io(t: *Halted) Io {
        return .{ .userdata = t, .vtable = &vtable };
    }
};

/// The client over the toy.
pub fn offerHalted(t: *Halted, file: Io.File, bytes: []const u8) Io.Cancelable!Io.Operation.Result {
    return offer(t.io(), file, bytes);
}

/// A `fileClose` function outside the contract: it closes one file only.
pub fn closeOne(_: ?*anyopaque, files: []const Io.File) void {
    if (files.len != 1) unreachable;
}

comptime {
    _ = &offer;
    _ = &save;
    _ = &fetch;
    _ = &offerHalted;
    _ = &closeOne;
}
