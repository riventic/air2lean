import AllocBudget.Impl
import ZigLean.Sep.Fsym.AutoAll

namespace AllocBudget

open Zig Zig.FAssn Gen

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
  have hd := child_decode CI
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
  have hd := child_decode CI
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
  have hd := child_decode CI
  simp only [vt]
  rw [Budget_remap.eq_def]
  fsym [fun (h3 : n.toNat ≤ L.toNat) => CAllocSpec.remap h s k n ra φ bs hk hn (hfit h3) hlen hpos]

/-- **`free`**, exactly. -/
theorem free_at (s : Slice) (k : Nat) (ra : BitVec 64) (φ : Frac) (bs : Array Byte) (hk : k < 64)
    (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    CTriple (((invAt CI ctx L γ (· = c)).own ⋆ (inv CI ctx L γ).granted s.ptr k φ bs) ⋆ plain) (vt.free ctx s k ra)
      (fun _ => (((invAt CI ctx L γ fun u => u + bs.size = c).own ⋆ (inv CI ctx L γ).fee φ) ⋆
        (inv CI ctx L γ).freed s.ptr) ⋆ plain) := by
  have hd := child_decode CI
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
end AllocBudget
