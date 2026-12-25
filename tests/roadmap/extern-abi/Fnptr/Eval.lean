import Fnptr.Gen

/-! Pointers to C functions through the C-ABI conversion (X01, `docs/c-frontend.md` §C-ABI
conversion), on `fnptr.zig` and `fnptr_lib.zig`. `check.sh` checks this file against the
translation of each export in `air-fnptr/` (every Zig version; x86_64-linux, aarch64-macos and
wasm32-wasi). The defined cases have the native results (`expected-fnptr.txt`, from
`fnptr_native.zig`). -/
namespace Fnptr.Eval

private def run {α : Type} (m : Zig.MemM α) : Option (Except Zig.Error α) :=
  (m.run' (Fnptr.mem0 .fresh)).run

private def ok {α : Type} [BEq α] (m : Zig.MemM α) (v : α) : Bool :=
  match run m with
  | some (.ok x) => x == v
  | _ => false

private def illegal {α : Type} (m : Zig.MemM α) : Bool :=
  match run m with
  | some (.error .illegal) => true
  | _ => false

-- Two functions of one type: each address runs its own function.
#guard ok (Fnptr.apply_case 0#32) 11#32
#guard ok (Fnptr.apply_case 1#32) 22#32
#guard ok (Fnptr.apply_case 4#32) 5#32
-- Null into the function's non-optional parameter, also where the function ignores it; a null
-- function.
#guard illegal (Fnptr.apply_case 2#32)
#guard illegal (Fnptr.apply_case 5#32)
#guard illegal (Fnptr.apply_case 3#32)
-- A function of another type through the same call: its `[*c]` parameter admits null.
#guard ok (Fnptr.other_case 0#32) 13#32
#guard ok (Fnptr.other_case 1#32) 0#32
-- The function's `align(4)` parameter.
#guard ok (Fnptr.at_case 0) 7#32
#guard ok (Fnptr.at_case 4) 19#32
#guard ok (Fnptr.at_case 8) 3#32
#guard ok (Fnptr.at_case 12) 3#32
-- (from 8 on, the function ignores it)
#guard [1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15].all fun off => illegal (Fnptr.at_case off)
-- The function's `?*const u8` result taken as `*const u8`.
#guard ok (Fnptr.pick_case 0#32) 7#8
#guard ok (Fnptr.pick_case 7#32) 31#8
#guard illegal (Fnptr.pick_case 8#32)
-- The definition ignores the result.
#guard ok (Fnptr.pick_case 16#32) 1#8
#guard illegal (Fnptr.pick_case 24#32)
-- A function pointer passed to a converted function pointer.
#guard ok (Fnptr.nest_case 0#32) 50#32
#guard illegal (Fnptr.nest_case 1#32)
-- A function pointer in the result.
#guard ok (Fnptr.get_case 0#32) 42#32
#guard illegal (Fnptr.get_case 1#32)
-- The converted pointer equals the function's address and no other one.
#guard ok (Fnptr.same_case 0#32) 3051#32
#guard ok (Fnptr.same_case 1#32) 1049#32
#guard ok (Fnptr.same_case 2#32) 2999#32
#guard ok (Fnptr.same_case 3#32) 1001#32
-- Nothing converts a function pointer in a struct behind a pointer (conservative).
#guard illegal Fnptr.ops_case

end Fnptr.Eval
