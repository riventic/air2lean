import PointerWidth.Wasm32.Gen
import PointerWidth.Wasi.Gen
import PointerWidth.X64.Gen
import ZigLean.Sep.Full.AutoAll

/-!
# T02: the width-generic `fsym` rules walk the 32-bit and the 64-bit translation

`copy4` (`pointer_width.zig`: an array as a slice, its length check, the `@memcpy` aliasing
check through `&d[4]`/`&s[4]` and `ptrLe`, then `@memcpy`) translated for wasm32-freestanding,
wasm32-wasi and x86_64-linux. One statement, one proof (`fsym`) per translation: the rules are
stated once for every `Zig.PtrWidth`, and each walk instantiates them, at `BitVec 32`
(`ptrProject_elemOf_of`, `memcpyRegionsAllOf`) or at `BitVec 64` (their 64-bit instances,
`memcpyRegionsAll`). No rule or tactic here is specific to a width or to `copy4`.

Every theorem in the full-state logic carries ORD-06 (`fsym`'s rule modules carry THR-01 and
ORD-01, `assurance/premises.json` `tactic_modules`). The wasm32 theorems may: wasm32 is qualified
in `memory_model.targets` for an export whose CPU lacks the `atomics` feature (no shared memory,
no threads), and the default CPU of both wasm32 exports (`lime1`) lacks it; the target binding
checks the features the profile header records (`test_memory_model.py`).

`check.sh` also checks a negative: with a 3-byte source the 4-byte `@memcpy` is not provable at
32 bits.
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
