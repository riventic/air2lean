import ZigLean.Sep.Full.AutoAll

/-!
# Open engine-ledger rows: the smallest goal `fsym` does not close

One example for each open row of `assurance/engine-ledger.json` that has a small repro. Each is
an **expected failure**: the goal is true, `fsym` leaves it, and `fail_if_success` keeps the
example green until the engine closes it. When a row is fixed its example here fails; then the
goal moves to the regressions (`Walk.lean`, `Update.lean`, `WP*.lean`, …) as a theorem and the row
closes.
-/

namespace SepAuto.LedgerOpen

open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto

set_option linter.unusedVariables false

/-! ## Row 66: regions -/

/-- An empty region beside the whole one. -/
example (p : Ptr) (A S : Nat) (K : BlockKind) (bs : Array Byte) (hb : 0 < bs.size) : True := by
  fail_if_success
    have : FTotalTriple (up (regionIn p A S K 1 bs)) (pure () : MemM Unit)
        (fun _ => (FAssn.ex fun pad : Array Byte =>
            ⟪pad.size = 0⟫ ⋆ up (regionIn p A S K 1 pad)) ⋆ up (regionIn p A S K 1 bs)) := by
      fsym
      done
  trivial

/-- A carve at the start of a region, to a larger alignment that the start has. -/
example (p : Ptr) (A S : Nat) (K : BlockKind) (bs : Array Byte) (k : Nat) (hk : k ≤ bs.size)
    (hp : 8 ∣ p.off.toNat) (hA : 8 ∣ A) : True := by
  fail_if_success
    have : FTotalTriple (up (regionIn p A S K 1 bs)) (pure () : MemM Unit)
        (fun _ => up (regionIn p A S K 8 (bs.extract 0 k)) ⋆
          FAssn.ex fun t : Array Byte =>
            ⟪t.size = bs.size - k⟫ ⋆ up (regionIn (p.add k) A S K 1 t)) := by
      fsym
      done
  trivial

/-! ## Row value-eq-user-def: a caller's definition of a value in a pure fact -/

/-- `f` of the payload; an error stays. -/
def onPayload {α β : Type} (f : α → β) : Except ErrName α → Except ErrName β
  | .ok x => .ok (f x)
  | .error e => .error e

/-- The two values are equal by arithmetic under `.ok`. -/
example (p : Ptr) (x : BitVec 32) (y : BitVec 8) : True := by
  fail_if_success
    have : FTotalTriple (up (pts p 4 x))
        (pure (.ok ((putBits x 8 y).extractLsb' 24 8)) : MemM (Except ErrName (BitVec 8)))
        (fun r => ⟪r = onPayload (·.extractLsb' 24 8) (.ok x)⟫ ⋆ up (pts p 4 x)) := by
      fsym
      done
  trivial

end SepAuto.LedgerOpen
