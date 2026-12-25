import Fnptr.Gen

/-! A callback whose parameter asserts a sentinel (`fnptr.zig`'s `text_case`), for the exports that
record sentinel values (`sentinel_byte`, Zig 0.16.0 on): the definition passes `[*]const u8`, the
functions take `[*:0]const u8`. The defined cases have the native results (`expected-fnptr.txt`). -/
namespace Fnptr.Text

private def run (k : BitVec 32) := ((Fnptr.text_case k).run' (Fnptr.mem0 .fresh)).run

#guard run 0#32 matches some (.ok 3)
#guard run 2#32 matches some (.ok 4)
-- No 0 byte at or after the pointer in its object, also where the function ignores it.
#guard run 1#32 matches some (.error .illegal)
#guard run 3#32 matches some (.error .illegal)

end Fnptr.Text
