import PointerWidth.X64.Gen
import ZigLean.Sep.Full.AutoAll

/-!
# T02: the width-generic `fsym` rules walk the 32-bit and the 64-bit translation

`copy4` (`pointer_width.zig`: an array as a slice, its length check, the `@memcpy` aliasing
check through `&d[4]`/`&s[4]` and `ptrLe`, then `@memcpy`) translated for x86_64-linux, walked
by `fsym` through the any-width rules at `BitVec 64` and their 64-bit instances
(`memcpyRegionsAll`).

`check.sh` elaborates this file's statement and proof text unchanged over the wasm32-freestanding
and wasm32-wasi translations (`X64` replaced by `Wasm32`, `Wasi`): there the walk goes through
the same rules at `BitVec 32` (`ptrProject_elemOf_of`, `memcpyRegionsAllOf`). Those runs are
gate-time checks, not committed theorems: every theorem in the full-state logic carries ORD-06
(`fsym`'s rule modules carry THR-01 and ORD-01, `assurance/premises.json` `tactic_modules`), and
wasm32 has no memory-model qualification (`memory_model.unqualified`), so a committed theorem
about a wasm32 translation would claim a premise that does not hold for it.
-/

namespace PointerWidth.Rules

open Zig Zig.Full Zig.Full.FAssn

variable {d s : Ptr} {A S A' S' a a' : Nat} {K K' : BlockKind} {bd bs : Array Byte}

theorem copy4_x64 (hd : bd.size = 4) (hs : bs.size = 4) :
    FTotalTriple (up (regionIn d A S K a bd) ⋆ up (regionIn s A' S' K' a' bs)) (X64.copy4 d s)
      (fun _ => up (regionIn d A S K a bs) ⋆ up (regionIn s A' S' K' a' bs)) := by
  fsym

end PointerWidth.Rules
