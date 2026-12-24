import ArenaSpecFixed.Spec
import ZigLean.Conc.RunResult

/-!
# `ArenaSpecFixed`: the request that the patched `alloc` cannot take (kernel-checked)

The patch makes `alloc`'s size arithmetic fail instead of panicking, but for one length per alignment:
the guard lets `n + alignment = 2 ^ 64` pass, and the fast path computes `n + alignment - 1` from the
left, with an overflow check. So an arena with a node panics on `alloc(2 ^ 64 - 2 ^ k, 2 ^ k)`, and no
`FAllocSpec` of it whose `fits` takes every request holds after `init` (`not_fits_all`). The arena's
`fits` leaves out exactly these requests (`Zig.nodeFits`, `alloc_ct`); a larger one returns `null`.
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

/-- `alloc` of 8 bytes (the arena gets a node), then of `n` bytes, both at alignment `1`. -/
def client (n : BitVec 64) : ConcM Tgt (Option Ptr) := do
  let _ ← vt.alloc arena 8 0 0
  vt.alloc arena n 0 0

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **The run overflows** at `n = 2 ^ 64 - 1`: the fast path's checked `n + 1`. -/
theorem client_overflow :
    Witness.errOf ((Sched.soloRun 1000 (client 0xFFFFFFFFFFFFFFFF)).run mInit) = some .overflow := by
  unfold client vt
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

set_option maxRecDepth 20000 in
/-- **No specification of the patched arena takes every request**: for every invariant `I` with
`CAllocSpec vt arena I` whose `fits` admits 8 and `2 ^ 64 - 1` bytes, `I.own` and two fees do not hold in
the memory right after `init`, with any frame. -/
theorem not_fits_all (I : FAllocInv) (h : CAllocSpec vt arena I) (h8 : I.fits 8 0)
    (hmax : I.fits (2 ^ 64 - 1) 0) :
    ¬ ∃ φ₁ φ₂ r rF, Holds mInit r rF ∧ (I.own ⋆ (I.fee φ₁ ⋆ I.fee φ₂)) r := by
  rintro ⟨φ₁, φ₂, r, rF, hh, ho⟩
  have hct : CTriple (I.own ⋆ (I.fee φ₁ ⋆ I.fee φ₂)) (client 0xFFFFFFFFFFFFFFFF) (fun _ _ => True) := by
    refine CTriple.pre (CTriple.bind ((h.alloc 8 0 0 φ₁ (by decide) (by decide) h8).frame (R := I.fee φ₂))
      (S := fun _ _ => True) fun o => ?_) fun _ h => sep_assoc' h
    refine CTriple.pre (P := (I.own ⋆ I.fee φ₂) ⋆ fun _ => True)
      (((h.alloc 0xFFFFFFFFFFFFFFFF 0 0 φ₂ (by decide) (by decide) hmax).frame).post fun _ _ _ => trivial) fun r hr => ?_
    have hr' : ((I.own ⋆ fun _ => True) ⋆ I.fee φ₂) r := by
      cases o <;> exact sep_mono_left (fun r h => sep_mono_right (fun _ _ => trivial) h) hr
    exact of_eq (by ac_rfl) hr'
  have ht := hct.toSolo 1000 mInit r rF hh ho mInit_fseq
  rw [Witness.errOf_eq_some.mp client_overflow] at ht
  cases ht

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
instance has to hold more: that no meter runs (`Code.specInv`). -/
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

#print axioms AllocArena.ArenaSpecFixed.Bound.not_fits_all
#print axioms AllocArena.ArenaSpecFixed.Bound.no_spec_under_meter
