//! The native results of the roots of values.zig: `NAME ARGUMENTS RESULT`, the lines of expected.txt. A line that
//! is `unspecified` there reads undefined bytes, so its native result is any value.
const std = @import("std");
const values = @import("values.zig");

fn row(name: []const u8, result: u32) void {
    std.debug.print("{s} {d}\n", .{ name, result });
}

pub fn main() void {
    row("okStruct", values.okStruct());
    row("badStruct", values.badStruct());
    row("okStructOf 7", values.okStructOf(7));
    row("badStructOf 7", values.badStructOf(7));
    row("okWhole", values.okWhole());
    row("badWhole", values.badWhole());
    row("badScalar", values.badScalar());
    row("okArray", values.okArray());
    row("badArray", values.badArray());
    row("okArrayOf 7", values.okArrayOf(7));
    row("badArrayOf 7", values.badArrayOf(7));
    row("okTupleOf 7", values.okTupleOf(7));
    row("badTupleOf 7", values.badTupleOf(7));
    row("okNested", values.okNested());
    row("badNested", values.badNested());
    row("okNestedOf 7", values.okNestedOf(7));
    row("badNestedOf 7", values.badNestedOf(7));
    row("okOptional false", values.okOptional(false));
    row("okOptional true", values.okOptional(true));
    row("badOptional false", values.badOptional(false));
    row("badOptional true", values.badOptional(true));
    row("okOptionalOf false 7", values.okOptionalOf(false, 7));
    row("okOptionalOf true 7", values.okOptionalOf(true, 7));
    row("badOptionalOf false 7", values.badOptionalOf(false, 7));
    row("badOptionalOf true 7", values.badOptionalOf(true, 7));
    row("okResult false", values.okResult(false));
    row("okResult true", values.okResult(true));
    row("badResult false", values.badResult(false));
    row("badResult true", values.badResult(true));
    row("okTried false", values.okTried(false));
    row("okTried true", values.okTried(true));
    row("okTriedOf false 7", values.okTriedOf(false, 7));
    row("okTriedOf true 7", values.okTriedOf(true, 7));
    row("badTriedOf false 7", values.badTriedOf(false, 7));
    row("badTriedOf true 7", values.badTriedOf(true, 7));
    row("okChoice", values.okChoice());
    row("badChoice", values.badChoice());
    row("okChoiceOf 7", values.okChoiceOf(7));
    row("okRefs", values.okRefs());
    row("badRefs", values.badRefs());
    row("okBranch false", values.okBranch(false));
    row("okBranch true", values.okBranch(true));
    row("badBranch false", values.badBranch(false));
    row("badBranch true", values.badBranch(true));
    row("okParam", values.okParam());
    row("badParam", values.badParam());
    row("okThrough", values.okThrough());
    row("badThrough", values.badThrough());
    row("okCopies", values.okCopies());
    row("badCopies", values.badCopies());
    row("okField 7", values.okField(7));
    row("badField 7", values.badField(7));
    row("okPointer false", values.okPointer(false));
    row("okPointer true", values.okPointer(true));
    row("badPointer false", values.badPointer(false));
    row("badPointer true", values.badPointer(true));
    row("okPointerArg false", values.okPointerArg(false));
    row("okPointerArg true", values.okPointerArg(true));
    row("badPointerArg", values.badPointerArg());
    row("okFilled 7", values.okFilled(7));
    row("badFilled 7", values.badFilled(7));
}
