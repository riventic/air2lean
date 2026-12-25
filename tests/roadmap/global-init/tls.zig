//! Thread-local globals: a start value with an `undefined` part, one that holds an error, and one
//! that points into a global with errors. Zig 0.14.1 exports the address of a thread-local as a
//! constant, which the translator rejects. Names as in parts.zig.
const Error = error{ Low, High };
const Pair = struct { a: u32, b: u8 };
const State = struct { last: ?Error, count: u32 };

threadlocal var local: Pair = .{ .a = 22, .b = undefined };
threadlocal var status: Error!u32 = error.High;
threadlocal var current: *State = &shared;
var shared: State = .{ .last = error.Low, .count = 50 };

pub export fn localA() u32 {
    const p = &local.a;
    return p.*;
}
pub export fn uLocalB() u32 {
    const p = &local.b;
    return p.*;
}
pub export fn statusIsHigh() u32 {
    return if (status) |_| 0 else |e| (if (e == error.High) 1 else 2);
}
pub export fn statusCleared() u32 {
    status = 51;
    return status catch 99;
}
pub export fn currentCount() u32 {
    current.count += 1;
    return shared.count;
}
pub export fn currentLast() u32 {
    return if (current.last) |e| (if (e == error.Low) 1 else 2) else 0;
}
