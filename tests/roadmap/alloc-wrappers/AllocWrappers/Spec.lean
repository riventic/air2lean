import AllocWrappers.Impl
import ZigLean.Sep.Fsym.AutoAll

/-!
# The three wrappers against the allocator contract, over every child

The child is a variable: `CI : ChildAlloc` with `CAllocSpec` for the calls through its vtable. Each entry is one
`fsym` walk over the generated invariant (`Inv.lean`), whose words `cap`, `seed`, `tag`, `owner` and `largest` are the
struct's, by offset. `stack` puts the wrappers on top of each other through their vtables, over every child.
-/

namespace AllocWrappers

open Zig Zig.FAssn Gen

section Entries

variable [Ext] (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv) (ctx : Ptr)
include h

set_option maxHeartbeats 1000000 in
/-- **`Quota`**: the bytes that are out are at most `cap`. -/
theorem quota (cap seed : BitVec 64) (tag : BitVec 32) (γ : Nat) :
    CAllocSpec quotaVt ctx ((Quota.inv CI ctx cap seed tag γ).holding plain) :=
  .holding_of
    (fun len k ra φ hl hk hfit => by
      simp only [quotaVt]; rw [Quota_take.eq_def]
      fsym [fun (h0 : len.toNat ≤ cap.toNat) => CAllocSpec.alloc h len k ra φ hl hk (hfit h0)])
    (fun s k n ra A S K q q' φ tl hk hn hfit hpos hq hqq => by
      simp only [quotaVt]; rw [Quota_grow.eq_def]
      fsym [fun (h0 : n.toNat ≤ cap.toNat) => CAllocSpec.resize h s k n ra A S K q q' φ tl hk hn (hfit h0) hpos hq hqq])
    (fun s k n ra φ bs hk hn hfit hlen hpos => by
      simp only [quotaVt]; rw [Quota_move.eq_def]
      fsym [fun (h0 : n.toNat ≤ cap.toNat) => CAllocSpec.remap h s k n ra φ bs hk hn (hfit h0) hlen hpos])
    (fun s k ra φ bs hk hlen hpos => by
      simp only [quotaVt]; rw [Quota_give.eq_def]
      fsym [CAllocSpec.free h])

set_option maxHeartbeats 1000000 in
/-- **`Counter`**: the bytes that are out are what the word says; it has no limit. -/
theorem counter (owner : BitVec 32) (γ : Nat) : CAllocSpec counterVt ctx ((Counter.inv CI ctx owner γ).holding plain) :=
  .holding_of
    (fun len k ra φ hl hk hfit => by
      simp only [counterVt]; rw [Counter_alloc.eq_def]
      fsym [CAllocSpec.alloc h len k ra φ hl hk (hfit (by omega))])
    (fun s k n ra A S K q q' φ tl hk hn hfit hpos hq hqq => by
      simp only [counterVt]; rw [Counter_resize.eq_def]
      fsym [CAllocSpec.resize h s k n ra A S K q q' φ tl hk hn (hfit (by omega)) hpos hq hqq])
    (fun s k n ra φ bs hk hn hfit hlen hpos => by simp only [counterVt]; fsym)
    (fun s k ra φ bs hk hlen hpos => by
      simp only [counterVt]; rw [Counter_free.eq_def]
      fsym [CAllocSpec.free h])

set_option maxHeartbeats 1000000 in
/-- **`Forward`**: the child's state and grants, next to the struct's words. -/
theorem forward (largest : BitVec 64) (owner : BitVec 32) :
    CAllocSpec forwardVt ctx ((Forward.inv CI ctx largest owner).holding plain) := by
  rw [FAllocInv.holding_holding]
  exact .holding_of
    (fun len k ra φ hl hk hfit => by
      simp only [forwardVt]; rw [Forward_alloc.eq_def]
      fsym [CAllocSpec.alloc h len k ra φ hl hk hfit])
    (fun s k n ra A S K q q' φ tl hk hn hfit hpos hq hqq => by
      simp only [forwardVt]; rw [Forward_resize.eq_def]
      fsym [CAllocSpec.resize h s k n ra A S K q q' φ tl hk hn hfit hpos hq hqq])
    (fun s k n ra φ bs hk hn hfit hlen hpos => by
      simp only [forwardVt]; rw [Forward_remap.eq_def]
      fsym [CAllocSpec.remap h s k n ra φ bs hk hn hfit hlen hpos])
    (fun s k ra φ bs hk hlen hpos => by
      simp only [forwardVt]; rw [Forward_free.eq_def]
      fsym [CAllocSpec.free h])

end Entries

/-! ## On top of each other -/

/-- `Forward` as a child: its vtable is global 22. -/
abbrev forwardOver (CI : ChildAlloc) (ctx : Ptr) (largest : BitVec 64) (owner : BitVec 32) : ChildAlloc :=
  { (Forward.inv CI ctx largest owner).holding plain with cctx := ctx, vtp := ⟨some 22, 0⟩, fns := forwardFns }

/-- `Counter` as a child: its vtable is global 21. -/
abbrev counterOver (CI : ChildAlloc) (ctx : Ptr) (owner : BitVec 32) (γ : Nat) : ChildAlloc :=
  { (Counter.inv CI ctx owner γ).holding plain with cctx := ctx, vtp := ⟨some 21, 0⟩, fns := counterFns }

/-- **`Quota` over `Counter` over `Forward`**, each called through its vtable as `wrappers_client` puts them on
top of each other, meets the contract over every child. -/
theorem stack [Ext] (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
    (f c q : Ptr) (largest cap seed : BitVec 64) (idf idc tag : BitVec 32) (γ γ' : Nat) :
    CAllocSpec (CVTable.dispatch tables quotaFns) q
      ((Quota.inv (counterOver (forwardOver CI f largest idf) c idc γ) q cap seed tag γ').holding plain) :=
  .dispatch quotaSelects (quota (counterOver (forwardOver CI f largest idf) c idc γ)
    (.dispatch counterSelects (counter (forwardOver CI f largest idf)
      (.dispatch forwardSelects (forward CI h f largest idf)) c idc γ)) q cap seed tag γ')

end AllocWrappers
