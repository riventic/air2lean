import AllocBudget.Impl
import ZigLean.Sep.Fsym.AutoAll

/-!
# `Budget` is totally correct over every child that is

The statements of `Spec.lean` about the same entries, each with a deadline (`Zig.ConcM.deadline`,
`docs/alloc-spec.md`, "The total contract"). The child's entries return within `d` stops, so `Budget`'s do:
an entry calls the child once and does nothing else that stops. A step of the clock
(`Zig.tick`) needs that no meter runs (`unmetered`), and nothing about the stack: no entry has a stack slot.
-/

namespace AllocBudget

open Zig Zig.FAssn Gen Gen.Budget

/-- The invariant as an instance of the total contract: the state also holds that no meter runs. -/
abbrev totalInv (CI : ChildAlloc) (ctx : Ptr) (L : BitVec 64) (γ : Nat) : FAllocInv := (inv CI ctx L γ).holding unmetered

section Entries

variable [Ext] {d : Nat} (CI : ChildAlloc)
  (h : CAllocSpec ((CVTable.dispatch tables CI.fns).deadline d) CI.cctx CI.toFAllocInv)
  (ctx : Ptr) (L : BitVec 64) (γ c : Nat)
include h

/-- **`alloc`**, exactly, and it returns. -/
theorem alloc_total (len : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Frac) (hl : 0 < len.toNat) (hk : k < 64)
    (hfit : (inv CI ctx L γ).fits len.toNat k) :
    CTriple (((invAt CI ctx L γ (· = c)).own ⋆ (inv CI ctx L γ).fee φ) ⋆ unmetered)
      ((vt.alloc ctx len k ra).deadline d)
      (fun r => match r with
        | none => (invAt CI ctx L γ (· = c)).allocPost len.toNat k φ none ⋆ unmetered
        | some p => (invAt CI ctx L γ (· = c + len.toNat)).allocPost len.toNat k φ (some p) ⋆ unmetered) := by
  simp only [vt]
  rw [Budget_alloc.eq_def]
  fsym [fun (h3 : len.toNat ≤ L.toNat) => CAllocSpec.alloc h len k ra φ hl hk (hfit h3)]

set_option maxHeartbeats 1000000 in
/-- **`resize`**, exactly, and it returns. -/
theorem resize_total (s : Slice) (k : Nat) (n ra : BitVec 64) (A S : Nat) (K : BlockKind) (q q' φ : Frac)
    (tl : Array Byte) (hk : k < 64) (hn : 0 < n.toNat) (hfit : (inv CI ctx L γ).fits n.toNat k)
    (hpos : 0 < s.len.toNat) (hq : q'.val ≤ q.val) (hqq : n.toNat < s.len.toNat → q' = q) :
    CTriple (((invAt CI ctx L γ (· = c)).own ⋆ ((inv CI ctx L γ).held s.ptr s.len.toNat k A S K q q' φ ⋆
        (inv CI ctx L γ).relBytes s.ptr A S K n.toNat s.len.toNat tl)) ⋆ unmetered)
      ((vt.resize ctx s k n ra).deadline d)
      (fun r => (invAt CI ctx L γ (· = if r then c - s.len.toNat + n.toNat else c)).rresizePost s.ptr k s.len.toNat
        n.toNat A S K q q' φ tl r ⋆ unmetered) := by
  simp only [vt]
  rw [Budget_resize.eq_def]
  fsym [fun (h3 : n.toNat ≤ L.toNat) => CAllocSpec.resize h s k n ra A S K q q' φ tl hk hn (hfit h3) hpos hq hqq]

set_option maxHeartbeats 1000000 in
/-- **`remap`**, exactly, and it returns. -/
theorem remap_total (s : Slice) (k : Nat) (n ra : BitVec 64) (φ : Frac) (bs : Array Byte) (hk : k < 64)
    (hn : 0 < n.toNat) (hfit : (inv CI ctx L γ).fits n.toNat k) (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    CTriple (((invAt CI ctx L γ (· = c)).own ⋆ (inv CI ctx L γ).granted s.ptr k φ bs) ⋆ unmetered)
      ((vt.remap ctx s k n ra).deadline d)
      (fun r => match r with
        | none => (invAt CI ctx L γ (· = c)).remapPost s.ptr k φ bs n.toNat none ⋆ unmetered
        | some p => (invAt CI ctx L γ (· = c - bs.size + n.toNat)).remapPost s.ptr k φ bs n.toNat (some p) ⋆
            unmetered) := by
  simp only [vt]
  rw [Budget_remap.eq_def]
  fsym [fun (h3 : n.toNat ≤ L.toNat) => CAllocSpec.remap h s k n ra φ bs hk hn (hfit h3) hlen hpos]

/-- **`free`**, exactly, and it returns. -/
theorem free_total (s : Slice) (k : Nat) (ra : BitVec 64) (φ : Frac) (bs : Array Byte) (hk : k < 64)
    (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    CTriple (((invAt CI ctx L γ (· = c)).own ⋆ (inv CI ctx L γ).granted s.ptr k φ bs) ⋆ unmetered)
      ((vt.free ctx s k ra).deadline d)
      (fun _ => (((invAt CI ctx L γ fun u => u + bs.size = c).own ⋆ (inv CI ctx L γ).fee φ) ⋆
        (inv CI ctx L γ).freed s.ptr) ⋆ unmetered) := by
  simp only [vt]
  rw [Budget_free.eq_def]
  fsym [CAllocSpec.free h]

/-! ## The contract -/

/-- **`Budget` meets the total contract over every child that meets it**, with the child's deadline. -/
theorem cAllocSpec_total : CAllocSpec (vt.deadline d) ctx (totalInv CI ctx L γ) :=
  .holding_of
    (fun len k ra φ h1 h2 h3 => CTriple.tally_any (fun c => alloc_total CI h ctx L γ c len k ra φ h1 h2 h3)
      fun _ r _ => by cases r <;> exact sep_mono_left fun _ => sep_mono_left fun _ => tallyInvAt.any)
    (fun s k n ra A S K q q' φ tl h1 h2 h3 h4 h5 h6 =>
      CTriple.tally_any (fun c => resize_total CI h ctx L γ c s k n ra A S K q q' φ tl h1 h2 h3 h4 h5 h6)
        fun _ r _ => by cases r <;> exact sep_mono_left fun _ => sep_mono_left fun _ => tallyInvAt.any)
    (fun s k n ra φ bs h1 h2 h3 h4 h5 =>
      CTriple.tally_any (fun c => remap_total CI h ctx L γ c s k n ra φ bs h1 h2 h3 h4 h5)
        fun _ r _ => by cases r <;> exact sep_mono_left fun _ => sep_mono_left fun _ => tallyInvAt.any)
    (fun s k ra φ bs h1 h2 h3 => CTriple.tally_any (fun c => free_total CI h ctx L γ c s k ra φ bs h1 h2 h3)
      fun _ _ _ => sep_mono_left fun _ => sep_mono_left fun _ => sep_mono_left fun _ => tallyInvAt.any)

/-- The same through `Budget`'s vtable, so a `Budget` can be the child of another one. -/
theorem cAllocSpec_dispatch_total :
    CAllocSpec ((CVTable.dispatch tables fns).deadline d) ctx (totalInv CI ctx L γ) :=
  .dispatch_deadline (impl := vt) selects (cAllocSpec_total CI h ctx L γ)

/-- **`FAllocSpec` in the total logic**: the entries read in one thread, at every depth that reaches the child's
deadline. -/
theorem fallocSpec_total {fuel : Nat} (hd : d ≤ fuel) :
    FAllocSpec FLogic.total (vt.solo fuel) ctx (totalInv CI ctx L γ) :=
  (cAllocSpec_total CI h ctx L γ).solo_total hd

end Entries

end AllocBudget
