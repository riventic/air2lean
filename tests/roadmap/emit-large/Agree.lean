import ZigLean
import EmitLarge.Gen
import EmitLargeSplit.Gen
import Clique.Gen

/-!
# Split and whole bodies agree, with each other and natively

`EmitLarge.Gen` is the default translation of `emit_large.zig` (check.sh): the `chain` body of
`small` is one definition, those of `scale1`, `scale2`, `scale4` and the switch of `wide` are
split. `EmitLargeSplit.Gen` is the same AIR translated with `--split-weight 4`, which splits
`small`'s body too. `Clique.Gen` is the default translation of `clique.zig`, whose two rings of
recursive functions are each split until their `mutual` block fits Lean's budget for one command.
Every value below is the one `zig test emit_large.zig` or `zig test clique.zig` checks natively.
`#guard` evaluates the compiled code (the code generator's output for the split definitions);
`decide` evaluates `small` in the kernel.
-/

open Zig

namespace EmitLargeChecks

/-- The value of a run from program start, if it returns. -/
def okNat {α : Type} (toNat : α → Nat) (r : Result α) : Option Nat :=
  match r.run with
  | some (.ok v) => some (toNat v)
  | _ => none

/-- Each input of the native test and its four results (`small`, `scale1`, `scale2`, `scale4`). -/
def expected : List (BitVec 32 × List Nat) :=
  [(0, [255, 45481384520, 94912272208, 210620266912]),
   (1, [2996, 225201278514869, 14757395330379556881, 14757395419582945133]),
   (7, [18358, 675538421822747, 7378697688914900071, 7378697743304121899]),
   (0xdeadbeef, [31624954734, 4937071227921953987, 6714661047258018383, 183705750963]),
   (0xffffffff, [38654703518, 4919056805802096083, 4919131879275848287, 262229580547])]

def whole (x : BitVec 32) : List (Option Nat) :=
  [EmitLarge.small x, EmitLarge.scale1 x, EmitLarge.scale2 x, EmitLarge.scale4 x].map fun f =>
    okNat BitVec.toNat (f.run' (EmitLarge.mem0 .fresh))

def split (x : BitVec 32) : List (Option Nat) :=
  [EmitLargeSplit.small x, EmitLargeSplit.scale1 x, EmitLargeSplit.scale2 x,
      EmitLargeSplit.scale4 x].map fun f =>
    okNat BitVec.toNat (f.run' (EmitLargeSplit.mem0 .fresh))

#guard expected.all fun (x, vs) => whole x == vs.map some && split x == vs.map some

#guard [(5, 38), (95, 668), (96, 3)].all fun ((s, v) : BitVec 32 × Nat) =>
  okNat BitVec.toNat (EmitLarge.wide s 3) == some v &&
  okNat BitVec.toNat (EmitLargeSplit.wide s 3) == some v

theorem small_whole :
    okNat BitVec.toNat ((EmitLarge.small 7).run' (EmitLarge.mem0 .fresh)) = some 18358 := by
  decide +kernel

theorem small_split :
    okNat BitVec.toNat ((EmitLargeSplit.small 7).run' (EmitLargeSplit.mem0 .fresh)) =
      some 18358 := by
  decide +kernel

/-- Each case of `zig test clique.zig`: `d`, `x`, `clique4 d x`, `clique8 d x`. -/
def cliqueExpected : List (BitVec 32 × BitVec 32 × Nat × Nat) :=
  [(0, 0, 55019566440, 55019566440),
   (3, 7, 303609567992, 303609567992),
   (9, 0xdeadbeef, 793127592668, 804157268924),
   (17, 0xffffffff, 1568602607628, 1564972733388)]

#guard cliqueExpected.all fun (d, x, v4, v8) =>
  okNat BitVec.toNat ((Clique.clique4 d x).run' (Clique.mem0 .fresh)) == some v4 &&
  okNat BitVec.toNat ((Clique.clique8 d x).run' (Clique.mem0 .fresh)) == some v8

end EmitLargeChecks
