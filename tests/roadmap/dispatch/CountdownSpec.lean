import Countdown.Gen
import ZigLean.Sep.Fsym.AutoAttr

/-!
# What the nested machines of `countdown` compute (P09, loops of a labelled `switch`)

One function per machine: the value that it still makes from a state. `air2lean-invgen` reads the loops' invariants
from them (`--contract`, docs/invariant-synthesis.md).
-/

namespace Dispatch.CountdownSpec

/-- The value that `countdown` returns from the outer state `k`, with `n` remaining and the sum `acc`. -/
@[fsym_arith] def result (k n acc : BitVec 8) : BitVec 8 :=
  if k = 0#8 then acc + 2#8 * n else if k = 1#8 then acc else 99#8

/-- The sum that the inner machine leaves from the state `k` and the sum `acc`. -/
@[fsym_arith] def counted (k acc : BitVec 8) : BitVec 8 := acc + 2#8 * k

end Dispatch.CountdownSpec
