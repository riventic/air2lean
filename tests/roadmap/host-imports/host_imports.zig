//! A module that calls the two host imports of premise ENV-04 (docs/env-boundaries.md §Host imports)
//! the way the browser engine of our production client does: a log sink that puts a scope before
//! the message, and a panic handler that hands the message to the host and then traps.

/// Appends a record to the host's log. Returns.
extern "env" fn boxhub_log(level: u32, ptr: [*]const u8, len: usize) void;
/// Gives the host the message of a panic. Returns, or the host ends the activation.
extern "env" fn boxhub_panic(ptr: [*]const u8, len: usize) void;

/// The longest record that is sent with its scope.
const capacity = 64;

/// Logs `scope ++ msg`, or `msg` alone if both do not fit in the buffer.
export fn logRecord(level: u32, scope: [*]const u8, scope_len: usize, msg: [*]const u8, msg_len: usize) void {
    var buf: [capacity]u8 = undefined;
    if (scope_len > buf.len or msg_len > buf.len - scope_len) {
        boxhub_log(level, msg, msg_len);
        return;
    }
    @memcpy(buf[0..scope_len], scope[0..scope_len]);
    @memcpy(buf[scope_len..][0..msg_len], msg[0..msg_len]);
    boxhub_log(level, &buf, scope_len + msg_len);
}

/// The panic handler: the host gets the message, and the module stops whatever the host does.
export fn fail(msg: [*]const u8, len: usize) noreturn {
    boxhub_panic(msg, len);
    @trap();
}

/// Logs a message of at most `limit` bytes; a longer one is a panic.
export fn logShort(msg: [*]const u8, len: usize, limit: usize) void {
    const too_long = "record too long";
    if (len > limit) {
        boxhub_panic(too_long, too_long.len);
        @trap();
    }
    boxhub_log(1, msg, len);
}

/// A handler that relies on the host to stop the module. ENV-04 does not say that it does
/// (Neg.lean): the hosts in use record the message and return.
export fn failOpen(msg: [*]const u8, len: usize) void {
    boxhub_panic(msg, len);
}
