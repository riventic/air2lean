//! A third host import, which no premise covers: it returns a number and writes the program's memory
//! (`out`). A program that calls it is rejected, also when the two imports of ENV-04 are bound.
extern "env" fn host_log(level: u32, ptr: [*]const u8, len: usize) void;
extern "env" fn host_rule_decide(module: i32, records: [*]const u32, count: i32, out: [*]u32) i32;

export fn decide(records: [*]const u32, count: i32, out: [*]u32) i32 {
    host_log(2, "decide", 6);
    return host_rule_decide(0, records, count, out);
}
