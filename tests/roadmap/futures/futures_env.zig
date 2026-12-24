const std = @import("std");
const Io = std.Io;
const linux = std.os.linux;

// The task's error set. `error.EndOfStream` is the parent's own.
const ReadError = error{ WouldBlock, InputOutput, Unexpected };

// The task: one read(2) of at most one byte into the parent's buffer.
fn readOne(fd: linux.fd_t, buf: *[1]u8) ReadError!usize {
    const rc = linux.read(fd, buf, buf.len);
    return switch (linux.errno(rc)) {
        .SUCCESS => rc,
        .AGAIN => error.WouldBlock,
        .IO => error.InputOutput,
        else => error.Unexpected,
    };
}

// The parent gets the task's count or error through `await`, and the byte through its buffer.
pub fn awaitRead(io: Io, fd: linux.fd_t) (ReadError || error{EndOfStream})!u8 {
    var buf = [1]u8{0};
    var f = io.async(readOne, .{ fd, &buf });
    const n = try f.await(io);
    if (n == 0) return error.EndOfStream;
    return buf[0];
}

comptime {
    _ = &awaitRead;
}
