const std = @import("std");
const linux = std.os.linux;
const posix = std.posix;

// One `writev`/`readv` of a slice of iovecs: the raw `usize` result (a byte count or `-errno`).
// Both primitives are bound (ENV-03), so the translation is the slice split into pointer and
// count around one registry model call, on x86_64-linux and aarch64-linux alike.

fn writevRaw(fd: linux.fd_t, iov: []const posix.iovec_const) usize {
    return linux.writev(fd, iov.ptr, iov.len);
}

fn readvRaw(fd: linux.fd_t, iov: []const posix.iovec) usize {
    return linux.readv(fd, iov.ptr, iov.len);
}

comptime {
    _ = &writevRaw;
    _ = &readvRaw;
}
