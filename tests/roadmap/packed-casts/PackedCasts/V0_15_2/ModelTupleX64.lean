import PackedCasts.V0_15_2.TupleItemsX64

/-! `tuple_items.zig` exported for the self-hosted x86_64 backend (`air/<version>/tuple_items_x64`):
a tuple field with padding bits is decoded with the profile's storage encoding
(`Dialect.intPadding` `.extended`, `Zig.intEncExt`), as an optional's payload is
(`ModelOptX64`). The backend reads a `u24` field's padding byte as part of the value (in a 0.15.2
Debug x86_64 build, `intToTri10` of the bytes `56 34 12 77` returns `0x77123456`), so the model
says `.unspecified` there, where the LLVM model (`ModelTuple.intToTri10_padding`) ignores the
byte. Written for Zig 0.15.2; the module of 0.14.1 is that one with the version renamed. -/

open Zig PackedCasts.V0_15_2.TupleItemsX64

namespace PackedCasts.V0_15_2.ModelTupleX64

theorem intToTri10_padding : (intToTri10 0x0000009A771234560000000000000000#128).run =
    some (.error .unspecified) := by
  decide +kernel
/-- Padding that is the field's zero extension: the value. -/
theorem intToTri10_ok : (intToTri10 0x0000009A001234560000000000000000#128).run =
    some (.ok 0x123456) := by
  decide +kernel
/-- An `i12` field whose upper four bits are not its sign's extension. -/
theorem intToOdd10_upper : (intToOdd10 0x005D3ABC00000000#64).run = some (.error .unspecified) := by
  decide +kernel
theorem intToOdd10_ok : (intToOdd10 0x005DFABC00000000#64).run = some (.ok 0xABC) := by
  decide +kernel

end PackedCasts.V0_15_2.ModelTupleX64
