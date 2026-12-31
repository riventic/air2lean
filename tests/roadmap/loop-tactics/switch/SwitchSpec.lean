import Switch.Gen
import ZigLean.Sep.Fsym.AutoAll

/-!
# What switch.zig's machines compute (P09, loops of a labelled `switch`)

One function per machine: what is left to compute from a state on the items left. `air2lean-invgen` reads the
loops' invariants from them (`--contract`): each iteration keeps the value of the function. They are the
specification of the machines (`Proof.lean` states the results by them), and name no index and no iteration.
-/

namespace Switch

open Zig

/-- The words that begin in the items left: a word is a run of bytes that are no spaces. -/
def wordsLeft : Word → List (BitVec 8) → Nat
  | .gap, [] => 0
  | .gap, c :: cs => if c = 32#8 then wordsLeft .gap cs else wordsLeft .word cs + 1
  | .word, [] => 0
  | .word, c :: cs => if c = 32#8 then wordsLeft .gap cs else wordsLeft .word cs
  | .done, _ => 0

/-- Whether the machine of `accepts` accepts the items left from the state `k`. (By `if`, whose tests a walk decides.) -/
def accepted : BitVec 8 → List (BitVec 8) → Bool
  | k, [] => decide (k = 3#8)
  | k, c :: cs =>
    if k = 0#8 then if c = 97#8 then accepted 1#8 cs else false
    else if k = 1#8 ∨ k = 2#8 then
      if c = 98#8 then accepted 2#8 cs else if c = 99#8 then accepted 3#8 cs else false
    else false

/-- The state 9 accepts nothing. -/
@[fsym_arith] theorem accepted_dead (cs : List (BitVec 8)) : accepted 9#8 cs = false := by
  cases cs <;> simp [accepted]

/-- The state 3 accepts the end of the input. -/
@[fsym_arith] theorem accepted_end (cs : List (BitVec 8)) : accepted 3#8 cs = decide (cs.length = 0) := by
  cases cs <;> simp [accepted]

/-- The checksum that the items left, before the first 0, make of the sum `v`. -/
def sumFrom : Sum → BitVec 8 → List (BitVec 8) → BitVec 8
  | .start, v, [] => v
  | .start, v, c :: cs => if c = 0#8 then v else sumFrom .start (v * 31#8 + c) cs
  | .item, v, [] => v
  | .item, v, c :: cs => if c = 0#8 then v else sumFrom .start (v * 31#8 + c) cs
  | .end, v, _ => v

mutual

/-- The strings that end in the items left, outside a string. -/
def stringsLeft : Text → List (BitVec 8) → Nat
  | .text, [] => 0
  | .text, c :: cs => if c = 34#8 then stringLeft .body cs else stringsLeft .text cs
  | .end, _ => 0

/-- The strings that end in the items left, inside a string. -/
def stringLeft : Str → List (BitVec 8) → Nat
  | .body, [] => 0
  | .body, c :: cs =>
    if c = 92#8 then stringLeft .escape cs else if c = 34#8 then stringsLeft .text cs + 1 else stringLeft .body cs
  | .escape, [] => 0
  | .escape, _ :: cs => stringLeft .body cs

end

/-- What `double` has still to add for the units left. -/
def doubleLeft : Phase → Nat → Nat
  | .ask, n => 2 * n
  | .take, n => 2 * n
  | .stop, _ => 0

/-- The bytes that `follow` passes from the state `k` on: up to a byte 0, which is the last one. -/
def followLeft : BitVec 8 → List (BitVec 8) → Nat
  | _, [] => 0
  | k, c :: cs => if k = 0#8 then 0 else followLeft c cs + 1

/-- The state 0 passes nothing. -/
@[fsym_arith] theorem followLeft_dead (cs : List (BitVec 8)) : followLeft 0#8 cs = 0 := by
  cases cs <;> simp [followLeft]

/-- What `thrice` has still to add in the state `k`. -/
def thriceLeft (k : BitVec 16) : Nat := 3 * k.toNat

/-- What `climb` has still to add in the state `k`, up to 100. -/
def climbLeft (k : BitVec 32) : Nat := 4 * (100 - k.toNat)

/-- What the inner machine of `laps` has still to add in the state `k`. -/
def lapLeft (k : BitVec 8) : Nat := 2 * k.toNat

/-- What `laps` has still to add with `n` laps remaining. -/
def lapsLeft : Lap → BitVec 8 → Nat
  | .count, n => 2 * n.toNat
  | .done, _ => 0

example : followLeft 1 [2, 3, 0, 9] = 3 := by decide
example : wordsLeft .gap [97, 98, 32, 32, 99] = 2 := by decide
example : accepted 0 [97, 98, 98, 99] = true := by decide
example : accepted 0 [97, 99, 99] = false := by decide
example : sumFrom .start 0 [2, 3, 0, 9] = 65 := by decide
example : stringsLeft .text [34, 97, 92, 34, 34, 34] = 1 := by decide

end Switch
