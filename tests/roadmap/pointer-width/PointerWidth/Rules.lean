import PointerWidth.Wasm32.Gen
import PointerWidth.Wasi.Gen
import PointerWidth.X64.Gen
import ZigLean.Sep.Full.AutoAll

/-!
# T02: the width-generic `fsym` rules walk the 32-bit and the 64-bit translation

`copy4` (`pointer_width.zig`: an array as a slice, its length check, the `@memcpy` aliasing
check through `&d[4]`/`&s[4]` and `ptrLe`, then `@memcpy`) translated for wasm32-freestanding,
wasm32-wasi and x86_64-linux. One statement and one proof text, `fsym`, for all three: the
32-bit translations go through the any-width rules (`ptrProject_elemOf_of`, `memcpyRegionsAllOf`
at `BitVec 32`), the 64-bit one through the same rules at `BitVec 64` and their 64-bit instances
(`memcpyRegionsAll`).
-/

namespace PointerWidth.Rules

open Zig Zig.Full Zig.Full.FAssn

variable {d s : Ptr} {A S A' S' a a' : Nat} {K K' : BlockKind} {bd bs : Array Byte}

theorem copy4_w32 (hd : bd.size = 4) (hs : bs.size = 4) :
    FTotalTriple (up (regionIn d A S K a bd) ⋆ up (regionIn s A' S' K' a' bs)) (Wasm32.copy4 d s)
      (fun _ => up (regionIn d A S K a bs) ⋆ up (regionIn s A' S' K' a' bs)) := by
  fsym

theorem copy4_wasi (hd : bd.size = 4) (hs : bs.size = 4) :
    FTotalTriple (up (regionIn d A S K a bd) ⋆ up (regionIn s A' S' K' a' bs)) (Wasi.copy4 d s)
      (fun _ => up (regionIn d A S K a bs) ⋆ up (regionIn s A' S' K' a' bs)) := by
  fsym

theorem copy4_x64 (hd : bd.size = 4) (hs : bs.size = 4) :
    FTotalTriple (up (regionIn d A S K a bd) ⋆ up (regionIn s A' S' K' a' bs)) (X64.copy4 d s)
      (fun _ => up (regionIn d A S K a bs) ⋆ up (regionIn s A' S' K' a' bs)) := by
  fsym

end PointerWidth.Rules
