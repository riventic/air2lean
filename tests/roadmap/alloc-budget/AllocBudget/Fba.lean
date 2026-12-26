import AllocBudget.Impl
import AllocBudget.Inv
import ZigLean.Sep.Fsym.AutoAll

/-!
# The translated `FixedBufferAllocator` is a child for `Budget`

The program's child allocator is std's, translated in the same module: its four entries meet the contract over
its generated invariant (`Inv.lean`), each by a bare `fsym` walk, and a call through its vtable reaches them
(`fbaSelects`). So `fba` is a `ChildAlloc` with no assumption about it (`fba_spec`).
-/

namespace AllocBudget

open Zig Zig.FAssn Gen

/-- The invariant of the `FixedBufferAllocator` at `ctx` over the buffer `N` (generated). -/
abbrev finv := heap_FixedBufferAllocator.inv

section

variable (ctx : Ptr) (N : BumpBuf) (γ e : Nat)

theorem fba_alloc (n : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Frac) (hn : 0 < n.toNat) (hk : k < 64)
    (hfit : (finv ctx N γ e).fits n.toNat k) :
    FTTotalTriple ((finv ctx N γ e).own ⋆ (finv ctx N γ e).fee φ) (fbaVt.alloc ctx n k ra)
      ((finv ctx N γ e).allocPost n.toNat k φ) := by fsym

theorem fba_resize (s : Slice) (k : Nat) (n ra : BitVec 64) (A S : Nat) (K : BlockKind) (q q' φ : Frac)
    (tl : Array Byte) (hk : k < 64) (hn : 0 < n.toNat) (hfit : (finv ctx N γ e).fits n.toNat k)
    (hpos : 0 < s.len.toNat) (hq : q'.val ≤ q.val) :
    FTTotalTriple ((finv ctx N γ e).own ⋆ ((finv ctx N γ e).held s.ptr s.len.toNat k A S K q q' φ ⋆
      (finv ctx N γ e).relBytes s.ptr A S K n.toNat s.len.toNat tl)) (fbaVt.resize ctx s k n ra)
      ((finv ctx N γ e).rresizePost s.ptr k s.len.toNat n.toNat A S K q q' φ tl) := by fsym

theorem fba_remap (s : Slice) (k : Nat) (n ra : BitVec 64) (φ : Frac) (bs : Array Byte) (hk : k < 64)
    (hn : 0 < n.toNat) (hfit : (finv ctx N γ e).fits n.toNat k) (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    FTTotalTriple ((finv ctx N γ e).own ⋆ (finv ctx N γ e).granted s.ptr k φ bs) (fbaVt.remap ctx s k n ra)
      ((finv ctx N γ e).remapPost s.ptr k φ bs n.toNat) := by fsym

theorem fba_free (s : Slice) (k : Nat) (ra : BitVec 64) (φ : Frac) (bs : Array Byte) (hlen : s.len.toNat = bs.size)
    (hpos : 0 < bs.size) :
    FTTotalTriple ((finv ctx N γ e).own ⋆ (finv ctx N γ e).granted s.ptr k φ bs) (fbaVt.free ctx s k ra)
      (fun _ => ((finv ctx N γ e).own ⋆ (finv ctx N γ e).fee φ) ⋆ (finv ctx N γ e).freed s.ptr) := by fsym

/-- The `FixedBufferAllocator` at `ctx` over the buffer `N` as a child: its generated vtable is global 10. -/
abbrev fba : ChildAlloc := { finv ctx N γ e with cctx := ctx, vtp := ⟨some 10, 0⟩, fns := fbaFns }

/-- **The child meets the total contract through its vtable**: its entries return without a stop. -/
theorem fba_spec_total [Ext] : CAllocSpec ((CVTable.dispatch tables (fba ctx N γ e).fns).deadline 0)
    (fba ctx N γ e).cctx (fba ctx N γ e).toFAllocInv :=
  .dispatch_deadline (impl := CVTable.ofRaw fbaVt) fbaSelects (CAllocSpec.ofRaw_deadline
    (fun len k ra φ h1 h2 h3 => fba_alloc ctx N γ e len k ra φ h1 h2 h3)
    (fun s k n ra A S K q q' φ tl h1 h2 h3 h4 h5 _ => fba_resize ctx N γ e s k n ra A S K q q' φ tl h1 h2 h3 h4 h5)
    (fun s k n ra φ bs h1 h2 h3 h4 h5 => fba_remap ctx N γ e s k n ra φ bs h1 h2 h3 h4 h5)
    (fun s k ra φ bs _ h2 h3 => fba_free ctx N γ e s k ra φ bs h2 h3))

/-- **The child meets the contract through its vtable.** -/
theorem fba_spec [Ext] :
    CAllocSpec (CVTable.dispatch tables (fba ctx N γ e).fns) (fba ctx N γ e).cctx (fba ctx N γ e).toFAllocInv :=
  (fba_spec_total ctx N γ e).of_deadline

end

end AllocBudget
