import ArenaSpecFixed.AllocFree
import ArenaSpecFixed.AllocHead

/-!
# `ArenaSpecFixed`: what `alloc`'s body calls

The inputs of `air2lean-invgen` for the states at the joins of `alloc` (`ArenaSpecFixed/StatesInv.lean`; `scripts/invgen.py`,
`FIRST_JOINS`), besides the contracts of `AllocHead.lean`, `AllocFree.lean` and the library: the search, over the free list as the
arena's state has it, and what `alloc`'s guard tells of the request.
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux NodeLayout

/-- The request lies within the address space, with the padding. -/
def Padded (len : BitVec 64) (k : Nat) : Prop := len.toNat + 2 ^ k < 2 ^ 64

/-- `search_ct` over a free list of any nodes. -/
theorem search_chain (CI : ChildAlloc) (len : BitVec 64) (k : Nat) (hk : k < 64) (hc : len.toNat + 2 ^ k < 2 ^ 64) (F : Ptr) (cf : Nat)
    (s : heap_ArenaAllocator_allocLocals) (h1 : s.it = some F) (h2 : s.it_prev = none) (h3 : s.best_fit_prev = none)
    (h4 : s.best_fit = none) (h5 : s.best_fit_diff = 18446744073709551615) :
    CTriple (Tgt := Tgt) (node.ChainC CI (some F) cf ⋆ plain)
      ((Zig.loop (heap_ArenaAllocator_alloc.loop375 len ⟨BitVec.ofNat 6 k⟩) heap_ArenaAllocator_alloc.again375).run s)
      (fun r => FAssn.ex fun nd : ChildNode => FAssn.ex fun p : Option Ptr => FAssn.ex fun z : Option Ptr =>
        FAssn.ex fun nxt : Option Ptr => FAssn.ex fun L : Ptr =>
        ⟪r.1 = .br374 ∧ r.2.cur_new_node = s.cur_new_node ∧ r.2.local33 = s.local33 ∧ r.2.local34 = s.local34 ∧
          r.2.best_fit = some nd.N ∧ r.2.best_fit_prev = p ∧ r.2.it_prev = some L ∧ z.or (some nd.N) = some L ∧ 0 ≤ L.off⟫ ⋆
        (node.Found CI F nd.N nd p z nxt ⋆ plain)) :=
  CTriple.pre (P := FAssn.ex fun ns => listSeg (node.WholeAt CI) (some F) none ns ⋆ plain)
    (CTriple.ex fun ns => search_ct CI len k hk hc F ns s h1 h2 h3 h4 h5) fun _ h => sep_ex.mp (sep_mono_left (fun _ => chainC_seg) h)

end AllocArena.ArenaSpecFixed
