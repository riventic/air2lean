import ZigLean.Sep.Alloc.ResetLedger
import ZigLean.Sep.Iface.Dispatch

/-!
# The contract of a resettable allocator

A program that gives back all of an allocator's blocks at once calls three things: the allocator
(`std.mem.Allocator`), a reset and a deinit. `ResetScope` is what a client of all three relies on,
and names no implementation: an allocator with a reset ledger (`ResetLedger`) that meets
`CAllocSpec` in every epoch, whose reset takes the state with the whole epoch token (so with no
grant outstanding, `ResetLedger.granted_epTok_false`) to the next epoch, and whose deinit ends in
`closed e`, what the allocator leaves after `e` resets (an arena: its child's state with every
block back). The epoch counts the resets, so a client's postcondition over `closed` says how often
it reset.

Its instances: the translated patched `ArenaAllocator` over every child and `FixedBufferAllocator`
(`tests/roadmap/alloc-arena/Session/Instance.lean`).
-/

namespace Zig

open FAssn

/-- The allocator `vt` with context `ctx`, its `reset` and its `deinit`, with the invariant `I e`
in epoch `e` of the ledger `γ` (module doc). -/
structure ResetScope {Tgt : Type} (vt : CVTable Tgt) (ctx : Ptr) (reset deinit : Ptr → ConcM Tgt Unit)
    (γ : Nat) (I : Nat → FAllocInv) (closed : Nat → FAssn) where
  alloc : ∀ e, CAllocSpec vt ctx (I e)
  ledger : ∀ e, ResetLedger (I e) γ e
  reset : ∀ e, CTriple ((I e).own ⋆ epTok γ e Frac.one) (reset ctx)
    (fun _ => (I (e + 1)).own ⋆ epTok γ (e + 1) Frac.one)
  deinit : ∀ e, CTriple ((I e).own ⋆ epTok γ e Frac.one) (deinit ctx) (fun _ => closed e)

namespace ResetScope

variable {Tgt : Type} {vt : CVTable Tgt} {ctx : Ptr} {reset deinit : Ptr → ConcM Tgt Unit} {γ : Nat}
  {I : Nat → FAllocInv} {closed : Nat → FAssn}

/-- The whole epoch token is the whole fee. -/
theorem fee_one (h : ResetScope vt ctx reset deinit γ I closed) (e : Nat) :
    (I e).fee Frac.one = epTok γ e Frac.one := by
  rw [(h.ledger e).fee_eq]
  funext r
  exact propext ⟨fun h => (sep_lift.mp (sep_comm h)).2,
    fun h => sep_comm (sep_lift.mpr ⟨by decide, h⟩)⟩

/-- `reset` from the whole fee: every grant is back. -/
theorem reset_fee (h : ResetScope vt ctx reset deinit γ I closed) (e : Nat) :
    CTriple ((I e).own ⋆ (I e).fee Frac.one) (reset ctx)
      (fun _ => (I (e + 1)).own ⋆ (I (e + 1)).fee Frac.one) := by
  rw [h.fee_one, h.fee_one]; exact h.reset e

/-- `deinit` from the whole fee: every grant is back. -/
theorem deinit_fee (h : ResetScope vt ctx reset deinit γ I closed) (e : Nat) :
    CTriple ((I e).own ⋆ (I e).fee Frac.one) (deinit ctx) (fun _ => closed e) := by
  rw [h.fee_one]; exact h.deinit e

end ResetScope

end Zig
