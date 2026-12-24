//! The slot `fileClose` of std's `Io.Threaded` (0.16.0, 0.17.1): std's own function, taken from
//! the vtable of `Io.Threaded.io`, and std's `File.close` over an `Io` that holds it.
const std = @import("std");
const Io = std.Io;

/// The function in `Io.Threaded`'s vtable (`Io.Threaded.fileClose`, which is private).
const threadedFileClose = blk: {
    var t: Io.Threaded = undefined;
    break :blk t.io().vtable.fileClose;
};

/// `Io.failing` with the threaded `fileClose`.
const vtable: Io.VTable = v: {
    var vt = Io.failing.vtable.*;
    vt.fileClose = threadedFileClose;
    break :v vt;
};

pub fn closeFile(t: *Io.Threaded, file: Io.File) void {
    file.close(.{ .userdata = t, .vtable = &vtable });
}

/// The same from one of several threads, which count the files still open: `os.linux.close` in a
/// concurrent program.
pub fn closeCounted(t: *Io.Threaded, file: Io.File, open: *std.atomic.Value(u32)) void {
    closeFile(t, file);
    _ = open.fetchSub(1, .release);
}

comptime {
    _ = &closeFile;
    _ = &closeCounted;
}
