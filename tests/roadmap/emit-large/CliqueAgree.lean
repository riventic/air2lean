import ZigLean
import Clique.Gen

/-!
# The split rings agree with native

`Clique.Gen` is clique.zig translated at the default bounds (check.sh): each ring is above the
group bounds as lowered first, so the head of every member's body (its 40 `inline for` steps, the
`if`, the call's arguments) is split off into a `prefix` part outside the ring's `mutual` block
(docs/generated-code.md §Split bodies). `#guard` evaluates the compiled code on the cases that
`zig test clique.zig` checks natively.
-/

open Zig

namespace CliqueChecks

def okNat {α : Type} (toNat : α → Nat) (r : Result α) : Option Nat :=
  match r.run with
  | some (.ok v) => some (toNat v)
  | _ => none

/-- `d`, `x`, `clique4 d x`, `clique8 d x`. -/
def expected : List (BitVec 32 × BitVec 32 × Nat × Nat) :=
  [(0, 0, 55019566440, 55019566440), (3, 7, 303609567992, 303609567992),
   (9, 0xdeadbeef, 793127592668, 804157268924), (17, 0xffffffff, 1568602607628, 1564972733388)]

#guard expected.all fun (d, x, v4, v8) =>
  okNat BitVec.toNat ((Clique.clique4 d x).run' (Clique.mem0 .fresh)) == some v4 &&
  okNat BitVec.toNat ((Clique.clique8 d x).run' (Clique.mem0 .fresh)) == some v8

end CliqueChecks
