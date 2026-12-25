import AllocBudget.Impl
import ZigLean.Sep.Fsym.AutoAll

/-!
# `Budget` against the allocator contract, over every child

The child is a variable: `CI : ChildAlloc` with `CAllocSpec` for the calls through its vtable.

* **The policy.** `alloc_at`, `resize_at`, `remap_at` and `free_at` start from an exact count `c` of the bytes
  that are out. A success moves the count by the lengths, a refusal (by the limit or by the child) leaves it at
  `c`, and the invariant bounds every count by the limit.
* **The contract.** `cAllocSpec` forgets the count (`CTriple.tally_any`); `cAllocSpec_dispatch` is the contract of
  the calls through `Budget`'s own vtable, and `fallocSpec` its one-thread reading.
* **Creation.** `cAllocSpec.creation`: `init` and `allocator` make the state with the count at zero.
-/

namespace AllocBudget

open Zig Zig.FAssn Gen Gen.Budget

section Entries

variable [Ext] (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
  (ctx : Ptr) (L : BitVec 64) (γ c : Nat)
include h

/-- **`alloc`**, exactly. -/
theorem alloc_at (len : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Frac) (hl : 0 < len.toNat) (hk : k < 64)
    (hfit : (inv CI ctx L γ).fits len.toNat k) :
    CTriple (((invAt CI ctx L γ (· = c)).own ⋆ (inv CI ctx L γ).fee φ) ⋆ plain) (vt.alloc ctx len k ra)
      (fun r => match r with
        | none => (invAt CI ctx L γ (· = c)).allocPost len.toNat k φ none ⋆ plain
        | some p => (invAt CI ctx L γ (· = c + len.toNat)).allocPost len.toNat k φ (some p) ⋆ plain) := by
  simp only [vt]
  rw [Budget_alloc.eq_def]
  fsym [fun (h3 : len.toNat ≤ L.toNat) => CAllocSpec.alloc h len k ra φ hl hk (hfit h3)]

set_option maxHeartbeats 1000000 in
/-- **`resize`**, exactly. -/
theorem resize_at (s : Slice) (k : Nat) (n ra : BitVec 64) (A S : Nat) (K : BlockKind) (q q' φ : Frac)
    (tl : Array Byte) (hk : k < 64) (hn : 0 < n.toNat) (hfit : (inv CI ctx L γ).fits n.toNat k)
    (hpos : 0 < s.len.toNat) (hq : q'.val ≤ q.val) (hqq : n.toNat < s.len.toNat → q' = q) :
    CTriple (((invAt CI ctx L γ (· = c)).own ⋆ ((inv CI ctx L γ).held s.ptr s.len.toNat k A S K q q' φ ⋆
        (inv CI ctx L γ).relBytes s.ptr A S K n.toNat s.len.toNat tl)) ⋆ plain)
      (vt.resize ctx s k n ra)
      (fun r => (invAt CI ctx L γ (· = if r then c - s.len.toNat + n.toNat else c)).rresizePost s.ptr k s.len.toNat
        n.toNat A S K q q' φ tl r ⋆ plain) := by
  simp only [vt]
  rw [Budget_resize.eq_def]
  fsym [fun (h3 : n.toNat ≤ L.toNat) => CAllocSpec.resize h s k n ra A S K q q' φ tl hk hn (hfit h3) hpos hq hqq]

set_option maxHeartbeats 1000000 in
/-- **`remap`**, exactly. -/
theorem remap_at (s : Slice) (k : Nat) (n ra : BitVec 64) (φ : Frac) (bs : Array Byte) (hk : k < 64)
    (hn : 0 < n.toNat) (hfit : (inv CI ctx L γ).fits n.toNat k) (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    CTriple (((invAt CI ctx L γ (· = c)).own ⋆ (inv CI ctx L γ).granted s.ptr k φ bs) ⋆ plain) (vt.remap ctx s k n ra)
      (fun r => match r with
        | none => (invAt CI ctx L γ (· = c)).remapPost s.ptr k φ bs n.toNat none ⋆ plain
        | some p => (invAt CI ctx L γ (· = c - bs.size + n.toNat)).remapPost s.ptr k φ bs n.toNat (some p) ⋆
            plain) := by
  simp only [vt]
  rw [Budget_remap.eq_def]
  fsym [fun (h3 : n.toNat ≤ L.toNat) => CAllocSpec.remap h s k n ra φ bs hk hn (hfit h3) hlen hpos]

/-- **`free`**, exactly. -/
theorem free_at (s : Slice) (k : Nat) (ra : BitVec 64) (φ : Frac) (bs : Array Byte) (hk : k < 64)
    (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    CTriple (((invAt CI ctx L γ (· = c)).own ⋆ (inv CI ctx L γ).granted s.ptr k φ bs) ⋆ plain) (vt.free ctx s k ra)
      (fun _ => (((invAt CI ctx L γ fun u => u + bs.size = c).own ⋆ (inv CI ctx L γ).fee φ) ⋆
        (inv CI ctx L γ).freed s.ptr) ⋆ plain) := by
  simp only [vt]
  rw [Budget_free.eq_def]
  fsym [CAllocSpec.free h]

/-! ## The contract -/

/-- **`Budget` meets the allocator contract over every child that meets it.** -/
theorem cAllocSpec : CAllocSpec vt ctx (specInv CI ctx L γ) :=
  .holding_of
    (fun len k ra φ h1 h2 h3 => CTriple.tally_any (fun c => alloc_at CI h ctx L γ c len k ra φ h1 h2 h3)
      fun _ r _ => by cases r <;> exact sep_mono_left fun _ => sep_mono_left fun _ => tallyInvAt.any)
    (fun s k n ra A S K q q' φ tl h1 h2 h3 h4 h5 h6 =>
      CTriple.tally_any (fun c => resize_at CI h ctx L γ c s k n ra A S K q q' φ tl h1 h2 h3 h4 h5 h6)
        fun _ r _ => by cases r <;> exact sep_mono_left fun _ => sep_mono_left fun _ => tallyInvAt.any)
    (fun s k n ra φ bs h1 h2 h3 h4 h5 =>
      CTriple.tally_any (fun c => remap_at CI h ctx L γ c s k n ra φ bs h1 h2 h3 h4 h5)
        fun _ r _ => by cases r <;> exact sep_mono_left fun _ => sep_mono_left fun _ => tallyInvAt.any)
    (fun s k ra φ bs h1 h2 h3 => CTriple.tally_any (fun c => free_at CI h ctx L γ c s k ra φ bs h1 h2 h3)
      fun _ _ _ => sep_mono_left fun _ => sep_mono_left fun _ => sep_mono_left fun _ => tallyInvAt.any)

/-- The same through `Budget`'s vtable, so a `Budget` can be the child of another one. -/
theorem cAllocSpec_dispatch : CAllocSpec (CVTable.dispatch tables fns) ctx (specInv CI ctx L γ) :=
  .dispatch (impl := vt) selects (cAllocSpec CI h ctx L γ)

/-- **`FAllocSpec`**: the entries read in one thread, at every depth. -/
theorem fallocSpec (fuel : Nat) : FAllocSpec FLogic.partial (vt.solo fuel) ctx (specInv CI ctx L γ) :=
  (cAllocSpec CI h ctx L γ).solo fuel

end Entries

/-! ## Creation -/

/-- `Budget`'s vtable: global 9. -/
abbrev vtp : Ptr := ⟨some 9, 0⟩

/-- **`allocator()` of an initialized struct** (`used = 0`) over a child with its state and a fee: the `Allocator`
over this struct and the generated vtable, the invariant at a new count, and the count's whole fee. -/
theorem allocator_init (CI : ChildAlloc) (ctx : Ptr) (L : BitVec 64) (φ : Frac) :
    FTTotalTriple (mem CI ctx L 0 ⋆ ((CI.own ⋆ CI.fee φ) ⋆ vtR CI.vtp CI.fns.toList)) (Budget_allocator ctx)
      (fun a => FAssn.ex fun γ => ⟪a = (⟨ctx, vtp⟩ : mem_Allocator)⟫ ⋆
        ((inv CI ctx L γ).own ⋆ (CI.fee φ ⋆ epTok γ 0 Frac.one))) := by
  refine FTTotalTriple.eupd_post (Q := fun a => ⟪a = (⟨ctx, vtp⟩ : mem_Allocator)⟫ ⋆
    (mem CI ctx L 0 ⋆ ((CI.own ⋆ CI.fee φ) ⋆ vtR CI.vtp CI.fns.toList))) (by fsym) fun _ => ?_
  exact EUpd.lift fun ha => EUpd.trans (tallyInv_start (limit := L.toNat))
    (EUpd.of_imp fun _ ⟨γ, h⟩ => ⟨γ, sep_lift.mpr ⟨ha, h⟩⟩)

/-- **Creation** (`FAllocInv.creationPost`) over a child that accepts a request, next to the plain mode. -/
theorem cAllocSpec.creation (CI : ChildAlloc) (ctx : Ptr) (L : BitVec 64) (φ : Frac) (h0 : 0 < φ.val)
    (h1 : φ.val ≤ 1) (hf : ∃ len : BitVec 64, ∃ k, 0 < len.toNat ∧ k < 64 ∧ CI.fits len.toNat k) :
    FTotalTriple ((mem CI ctx L 0 ⋆ ((CI.own ⋆ CI.fee φ) ⋆ vtR CI.vtp CI.fns.toList)) ⋆ plain) (Budget_allocator ctx)
      (fun _ => FAssn.ex fun γ => (specInv CI ctx L γ).creationPost) := by
  refine FTotalTriple.eupd_post (FTotalTriple.frame (Q := fun _ =>
    mem CI ctx L 0 ⋆ ((CI.own ⋆ CI.fee φ) ⋆ vtR CI.vtp CI.fns.toList)) (by fsym)) fun _ => ?_
  exact EUpd.trans (EUpd.frame (tallyInv_create (limit := L.toNat) h0 h1 hf)) (EUpd.ex fun γ =>
    EUpd.trans FAllocInv.creationPost_holding (EUpd.of_imp fun _ h => ⟨γ, h⟩))

end AllocBudget
