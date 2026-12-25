//! Rejected: a program's own declaration of the C function with another type. The row is the
//! contract of std's declaration.
extern "c" fn os_unfair_lock_lock(word: *u32) void;

pub noinline fn wordLock() u32 {
    var w: u32 = 0;
    os_unfair_lock_lock(&w);
    return w;
}

pub fn main() void {
    _ = wordLock();
}
