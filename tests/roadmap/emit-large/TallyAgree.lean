import ZigLean
import Tally.Gen

/-! `Tally.Gen` (whole or split, check.sh) on the cases that `zig test tally.zig` checks
natively: `d`, `x`, `run d x`. `#guard` evaluates the compiled code. -/

#guard [((0 : BitVec 32), (0 : BitVec 32), 3), (5, 7, 78), (12, 0xdeadbeef, 2972536441),
    (40, 0xffffffff, 2147483525)].all fun (d, x, v) =>
  match (Tally.run d x).run with
  | some (.ok r) => r.toNat == v
  | _ => false
