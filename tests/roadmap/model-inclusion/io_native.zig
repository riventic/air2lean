//! W3 native leg for `std.Io`: one call of a `sync`/`iogroup` differential function or an
//! architecture-audit `std.Io` probe with a REAL `std.Io` implementation, printed to stderr as
//! the differential protocol's line (`{"ok":<u32>}` or `{"ok":{"err":"<Name>"}}`). A call that
//! never returns is a hang: `check.sh` runs each call under a timeout. Stock Zig 0.16.0:
//!   zig build-exe -OReleaseSafe -mcpu=baseline --dep sync --dep iogroup --dep io_probe \
//!     -Mroot=tests/roadmap/model-inclusion/io_native.zig -Msync=examples/sync/sync.zig \
//!     -Miogroup=examples/iogroup/iogroup.zig \
//!     -Mio_probe=tests/roadmap/architecture-audit/models/io_probe.zig
//! Usage: io_native threaded|single_threaded <function>
const std = @import("std");
const sync = @import("sync");
const iogroup = @import("iogroup");
const io_probe = @import("io_probe");

fn report(result: anytype) void {
    switch (@typeInfo(@TypeOf(result))) {
        .error_union => if (result) |v| {
            std.debug.print("{{\"ok\":{d}}}\n", .{v});
        } else |e| {
            std.debug.print("{{\"ok\":{{\"err\":\"{s}\"}}}}\n", .{@errorName(e)});
        },
        else => std.debug.print("{{\"ok\":{d}}}\n", .{result}),
    }
}

/// The modules, by the example (or probe) name that prefixes their functions.
const modules = .{ .{ "sync", sync }, .{ "iogroup", iogroup }, .{ "io_probe", io_probe } };

pub fn main(init: std.process.Init.Minimal) !void {
    if (init.args.vector.len != 3) return error.Usage;
    const kind = std.mem.span(init.args.vector[1]);
    const name = std.mem.span(init.args.vector[2]);
    var threaded: std.Io.Threaded = .init(std.heap.page_allocator, .{});
    defer threaded.deinit();
    const io = if (std.mem.eql(u8, kind, "threaded"))
        threaded.io()
    else if (std.mem.eql(u8, kind, "single_threaded"))
        std.Io.Threaded.global_single_threaded.io()
    else
        return error.Usage;
    // Every public function of a module takes only the `Io`: a new one is run without an entry here.
    inline for (modules) |module| {
        inline for (@typeInfo(module[1]).@"struct".decls) |decl| {
            if (std.mem.eql(u8, name, module[0] ++ "." ++ decl.name))
                return report(@field(module[1], decl.name)(io));
        }
    }
    return error.Usage;
}
