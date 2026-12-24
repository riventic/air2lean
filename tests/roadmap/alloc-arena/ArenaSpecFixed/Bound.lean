import ArenaSpecFixed.Spec

/-!
# `ArenaSpecFixed`: runs of the patched arena at the bounds of its specification

* The largest requests return `null` where the stock arena's size arithmetic overflows and panics (`#guard`, over
  every alignment), so the arena's `fits` takes every request.
* `alloc` counts steps (`alloc_ticks`), so no invariant that meets the contract holds next to a full step meter
  (`no_spec_under_meter`, kernel-checked). This is why the instance's state holds the plain mode (`Code.specInv`).
-/

namespace AllocArena.ArenaSpecFixed.Bound

open Zig Zig.FAssn AllocArena.ArenaFixedLinux

/-- A `FixedBufferAllocator` over the 256-byte global `small` and an arena over it, on the stack. -/
def setup : MemM Ptr := do
  let fba ← allocStack 24 8
  let arena ← allocStack 32 8
  store (α := heap_FixedBufferAllocator) 8 fba (← heap_FixedBufferAllocator_init ⟨⟨some 0, 0⟩, 256⟩)
  store (α := heap_ArenaAllocator) 8 arena (← heap_ArenaAllocator_init (← heap_FixedBufferAllocator_allocator fba))
  pure arena

/-- The memory after `setup` from the program start. -/
def mInit : Mem := match (setup.run (mem0 .fresh #[])).run with
  | some (.ok (_, m)) => m
  | _ => default

/-- The arena that `setup` made. -/
def arena : Ptr := match (setup.run (mem0 .fresh #[])).run with
  | some (.ok (p, _)) => p
  | _ => default

theorem mInit_fseq : mInit.FSeq := by decide +kernel

/-! ## The largest requests -/

/-- `alloc` of 8 bytes (the arena gets a node), then of `n` bytes at alignment `2 ^ k`. -/
def client (n : BitVec 64) (k : Nat) : ConcM Tgt (Option Ptr) := do
  let _ ← vt.alloc arena 8 0 0
  vt.alloc arena n k 0

/-- Whether a run returns `null`. -/
def isNull (r : Option (Except Error (Option Ptr × Mem))) : Bool := match r with
  | some (.ok (none, _)) => true
  | _ => false

-- `2 ^ 64 - 2 ^ k` bytes and one byte less at alignment `2 ^ k` give `null` for every `k` (native: `native_edge.zig`).
#guard (List.range 64).all fun k => [0, 1].all fun less =>
  isNull ((Sched.soloRun 1000 (client (BitVec.ofNat 64 (2 ^ 64 - 2 ^ k - less)) k)).run mInit).run

/-! ## The steps of `alloc` -/

/-- The steps counted up to the end of a run that returns (`0` for any other run). -/
def ticksOf {α : Type} (r : Option (Except Error (α × Mem))) : Nat := match r with
  | some (.ok (_, m)) => m.ticks
  | _ => 0

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **`alloc` of 8 bytes counts steps**: its entry and its loop's body. -/
theorem alloc_ticks : 0 < ticksOf (((Sched.soloRun 1000 (vt.alloc arena 8 0 0)).run mInit).run) := by
  unfold vt
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **No specification of the arena has its state next to a full meter**: for every invariant `I` with
`CAllocSpec vt arena I` whose `fits` admits 8 bytes, `I.own` and a fee do not hold right after `init` in a frame with
the credit authority `●0`. The arena's own resources do (`creation` holds in every frame), so the state of an
instance has to hold more: credits, or, as `Code.specInv` does, that no meter runs. -/
theorem no_spec_under_meter (I : FAllocInv) (h : CAllocSpec vt arena I) (h8 : I.fits 8 0) :
    ¬ ∃ φ r rF, Holds mInit r rF ∧ (I.own ⋆ I.fee φ) r ∧ 0 < rF.gh.ac.auth .cred 0 := by
  rintro ⟨φ, r, rF, hh, ho, hF⟩
  have ht := (h.alloc 8 0 0 φ (by decide) (by decide) h8).toSolo 1000 mInit r rF hh ho mInit_fseq
  have hn := alloc_ticks
  revert ht hn
  generalize ((Sched.soloRun 1000 (vt.alloc arena 8 0 0)).run mInit).run = x
  rcases x with _ | _ | ⟨v, m'⟩
  · exact fun _ h => absurd h (by decide)
  · exact fun _ h => absurd h (by simp [ticksOf])
  · rintro ⟨r', hh', -, -⟩ hn
    have := hh'.ghost.2.2.2.tick.meter 0 (by simp only [Ghost.add_ac, ACell.add_auth]; omega)
    simp only [ticksOf] at hn
    omega

end AllocArena.ArenaSpecFixed.Bound

#print axioms AllocArena.ArenaSpecFixed.Bound.no_spec_under_meter
