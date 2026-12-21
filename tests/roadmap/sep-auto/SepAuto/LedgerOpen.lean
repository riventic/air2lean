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

/-! ## Row typed-cell-other-elem: another element type under a typed cell

The reproducers of the row that are true goals. Its reproducer (3), a `u32` load from a `[4]u8`
cell, is not one: a `[4]u8` can hold bytes no `u32` decodes (`not_encField_bytes4_bitVec32`,
`Full/EncViews.lean`). -/

/-- (1) A `u8` store at byte 0 of a `u32` cell (`*u32` as `*[4]u8`). -/
example (q : Ptr) (x : BitVec 32) (y : BitVec 8) : True := by
  fail_if_success
    have : FTotalTriple (up (pts q 4 x)) (Zig.store 1 q y)
        (fun _ => up (pts q 4 (x.extractLsb' 8 24 ++ y : BitVec 32))) := by
      fsym
      done
  trivial

/-- (2) A `u8` load at byte 1 of a `u32` cell. -/
example (q : Ptr) (x : BitVec 32) : True := by
  fail_if_success
    have : FTotalTriple (up (pts q 4 x)) (Zig.load (BitVec 8) 1 (q.add 1))
        (fun r => ⟪r = x.extractLsb' 8 8⟫ ⋆ up (pts q 4 x)) := by
      fsym
      done
  trivial

/-- (4) A `u8` load at the payload of an owned `anyerror!u32` that holds `.ok x`. -/
example (q : Ptr) (x : BitVec 32) : True := by
  fail_if_success
    have : FTotalTriple (up (pts q 4 (Except.ok x : Except ErrName (BitVec 32))))
        (Zig.load (BitVec 8) 1 (errPayloadPtr (BitVec 32) q))
        (fun r => ⟪r = x.extractLsb' 0 8⟫ ⋆ up (pts q 4 (Except.ok x : Except ErrName (BitVec 32)))) := by
      fsym
      done
  trivial

/-- (5) A store at a region's own start pointer. -/
example (q : Ptr) (A S : Nat) (K : BlockKind) (bs : Array Byte) (hs : bs.size = 4) (y : BitVec 32) :
    True := by
  fail_if_success
    have : FTotalTriple (up (regionIn q A S K 4 bs)) (Zig.store 1 q y)
        (fun _ => up (regionIn q A S K 4 (writeBytes bs 0 (Enc.encode y)))) := by
      fsym
      done
  trivial

end SepAuto.LedgerOpen
