//! A function that the host of a wasm32 module supplies when it instantiates the module. No
//! premise covers such an import, so a program that calls one is rejected without a registry row
//! (docs/env-boundaries.md §Not claimed).

extern "env" fn host_log(level: u32, ptr: [*]const u8, len: usize) void;

export fn logBytes(ptr: [*]const u8, len: usize) void {
    host_log(1, ptr, len);
}
