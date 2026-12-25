import ArenaSpecFixed.AllocInv
import ArenaSpecFixed.SearchInv
import ZigLean.Sep.Inv.NodeList
import ZigLean.Sep.Atomic.AtomicBits

/-!
# `ArenaSpecFixed`: `alloc`'s free list

The search for the node that fits best (`loop375`) and `pushFreeList`, which gives a list back to the empty
free list.
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux NodeLayout

variable (CI : ChildAlloc) (ctx : Ptr)

/-- `pushFreeList`'s loop: a failed `cmpxchg` writes the free list's head, `null`, to the last node again. -/
theorem push_loop (u : Option Ptr) (F L : Ptr) (A S : Nat) (K : BlockKind) (hL : 0 ≤ L.off)
    (s : heap_ArenaAllocator_pushFreeListLocals) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (up (regionIn (L.add 16) A S K 8 (Enc.encode (none : Option Ptr))) ⋆ plain))
      ((Zig.loop (heap_ArenaAllocator_pushFreeList.loop19 ctx F L) heap_ArenaAllocator_pushFreeList.again19).run s)
      (fun r => ⟪r.1 = .br18⟫ ⋆ (mem CI ctx u (some F) ⋆ (up (regionIn (L.add 16) A S K 8 (Enc.encode (none : Option Ptr))) ⋆ plain))) := by
  refine CTriple.loop (fun _ => mem CI ctx u none ⋆ (up (regionIn (L.add 16) A S K 8 (Enc.encode (none : Option Ptr))) ⋆ plain))
    _ (fun s => ?_) s
  unfold heap_ArenaAllocator_pushFreeList.loop19
  fsym [FTotalTriple.region_storeAll]

/-- `pushFreeList` of one node. -/
theorem push_one (u : Option Ptr) (F L : Ptr) (z : ChildNode) (hz : z.N = L) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (node.WholeAt CI F z none ⋆ plain)) (heap_ArenaAllocator_pushFreeList ctx F L)
      (fun _ => mem CI ctx u (some F) ⋆ (node.WholeAt CI F z none ⋆ plain)) := by
  subst hz
  unfold heap_ArenaAllocator_pushFreeList
  fsym [push_loop CI ctx]

/-- `pushFreeList` of two nodes. -/
theorem push_two (u : Option Ptr) (F L : Ptr) (y z : ChildNode) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (node.WholeAt CI F y (some L) ⋆ (node.WholeAt CI L z none ⋆ plain)))
      (heap_ArenaAllocator_pushFreeList ctx F L)
      (fun _ => mem CI ctx u (some F) ⋆ (node.WholeAt CI F y (some L) ⋆ (node.WholeAt CI L z none ⋆ plain))) := by
  unfold heap_ArenaAllocator_pushFreeList
  fsym [push_loop CI ctx]

set_option maxHeartbeats 450000 in
/-- `pushFreeList` of three nodes or more: the first two and the last. -/
theorem push_more (u q : Option Ptr) (F M L : Ptr) (y m z : ChildNode) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (node.WholeAt CI F y (some M) ⋆ (node.WholeAt CI M m q ⋆
        (node.WholeAt CI L z none ⋆ plain)))) (heap_ArenaAllocator_pushFreeList ctx F L)
      (fun _ => mem CI ctx u (some F) ⋆ (node.WholeAt CI F y (some M) ⋆ (node.WholeAt CI M m q ⋆
        (node.WholeAt CI L z none ⋆ plain)))) := by
  unfold heap_ArenaAllocator_pushFreeList
  fsym [push_loop CI ctx]

section List

attribute [local fsym_atom] NodeLayout.WholeAt

/-- **`pushFreeList`** of the list from `F` whose last node is `L`, onto an empty free list. -/
theorem push_ct (u : Option Ptr) (F L : Ptr) (ns : List ChildNode) (hL : lastN ns = some L) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (listSeg (node.WholeAt CI) (some F) none ns ⋆ plain))
      (heap_ArenaAllocator_pushFreeList ctx F L)
      (fun _ => mem CI ctx u (some F) ⋆ (listSeg (node.WholeAt CI) (some F) none ns ⋆ plain)) := by
  rcases ns with _ | ⟨y, ns⟩
  · cases hL
  rcases ns.eq_nil_or_concat with rfl | ⟨ms, z, rfl⟩
  · have hy : y.N = L := by simpa [lastN] using hL
    simp only [listSeg]
    fsym [push_one CI ctx, hy]
  · have hz : z.N = L := by
      rw [List.concat_eq_append, ← List.cons_append, lastN_snoc] at hL; exact Option.some.inj hL
    rcases ms with _ | ⟨m, ms⟩
    · simp only [List.concat_eq_append, List.nil_append, listSeg]
      fsym [push_two CI ctx, hz]
    · subst hz
      simp only [List.concat_eq_append, List.cons_append, listSeg, listSeg_append]
      fsym [push_more CI ctx]

end List

/-- `pushFreeList` of a list told by its ends. -/
theorem push_ends (u : Option Ptr) (F L : Ptr) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (node.Ends CI F L none ⋆ plain)) (heap_ArenaAllocator_pushFreeList ctx F L)
      (fun _ => FAssn.ex fun cf : Nat => mem CI ctx u (some F) ⋆ (node.ChainC CI (some F) cf ⋆ plain)) := by
  refine CTriple.pre (P := FAssn.ex fun ns => ⟪lastN ns = some L⟫ ⋆ (mem CI ctx u none ⋆
    (listSeg (node.WholeAt CI) (some F) none ns ⋆ plain))) (CTriple.ex fun ns => CTriple.lift fun hL =>
      CTriple.post (push_ct CI ctx u F L ns hL) fun _ _ h => ⟨node.cap ns, sep_mono_right (fun _ => sep_mono_left
        (Q := node.ChainC CI (some F) (node.cap ns)) fun _ h => ⟨ns, sep_lift.mpr ⟨rfl, by rw [chain_seg]; exact h⟩⟩) h⟩) fun _ h => ?_
  obtain ⟨ns, h⟩ := sep_ex.mp (of_eq (Q := node.Ends CI F L none ⋆ (mem CI ctx u none ⋆ plain)) (by ac_rfl) h)
  exact ⟨ns, of_eq (by ac_rfl) h⟩

/-- `pushFreeList` of two lists, the first linked to the second. -/
theorem push_joined (u : Option Ptr) (F M G L : Ptr) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (node.Ends CI F M (some G) ⋆ (node.Ends CI G L none ⋆ plain)))
      (heap_ArenaAllocator_pushFreeList ctx F L)
      (fun _ => FAssn.ex fun cf : Nat => mem CI ctx u (some F) ⋆ (node.ChainC CI (some F) cf ⋆ plain)) :=
  CTriple.pre (push_ends CI ctx u F L) fun _ h => sep_mono_right (fun _ h => sep_mono_left (fun _ => ends_join) (sep_assoc' h)) h

/-- The list with the chosen node, by its ends. -/
theorem found_ends {F B L N : Ptr} {A Sz : Nat} {K : BlockKind} {sz : Nat} {q : Frac} {p z nxt : Option Ptr} {r : Res}
    (hL : z.or (some N) = some L)
    (h : (node.Before CI F B p ⋆ (node.NodeAt CI B ⟨N, A, Sz, K, sz, q⟩ nxt ⋆ node.After CI nxt z)) r) :
    node.Ends CI F L none r := by
  have hN : N = B := by obtain ⟨_, _, -, -, -, ⟨_, _, -, -, h, -⟩⟩ := h; exact wholeAt_N _ h
  subst hN
  have h : (node.Before CI F N p ⋆ node.Ends CI N L none) r := by
    refine sep_mono_right (fun _ h => ?_) h
    have hw : ∀ {x r}, node.WholeAt CI N ⟨N, A, Sz, K, sz, q⟩ x r → node.Ends CI N N x r := fun h =>
      ends_last.mpr ⟨[], _, sep_comm (sep_lift.mpr ⟨rfl, h⟩)⟩
    cases z with
    | none =>
      obtain ⟨rfl, h'⟩ := sep_lift.mp (sep_comm h)
      cases hL
      exact hw h'
    | some z =>
      obtain ⟨G, h⟩ := sep_exR h
      obtain ⟨rfl, h'⟩ := sep_lift.mp (of_eq (Q := ⟪nxt = some G⟫ ⋆ (node.WholeAt CI N ⟨N, A, Sz, K, sz, q⟩ nxt ⋆
        node.Ends CI G z none)) (by rw [show node.WholeAt CI N = node.NodeAt CI N from rfl]; ac_rfl) h)
      cases hL
      exact ends_join (sep_mono_left (fun _ => hw) h')
  cases p with
  | none =>
    obtain ⟨rfl, h⟩ := sep_lift.mp h
    exact h
  | some p => exact ends_join h

/-- **The list with the chosen node**: the nodes before the node `nd` at `B` (the last of them `p`), that node, open,
and the nodes after it (the last of them `z`). -/
def Found (F B : Ptr) (nd : ChildNode) (p z nxt : Option Ptr) : FAssn :=
  node.Before CI F B p ⋆ (node.NodeAt CI B nd nxt ⋆ node.After CI nxt z)

/-- `pushFreeList` of a list with a chosen node (told by its parts), whole again. -/
theorem push_found (u : Option Ptr) (F L B N : Ptr) (A Sz : Nat) (K : BlockKind) (sz : Nat) (q : Frac) (p z nxt : Option Ptr)
    (hL : z.or (some N) = some L) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (Found CI F B ⟨N, A, Sz, K, sz, q⟩ p z nxt ⋆ plain))
      (heap_ArenaAllocator_pushFreeList ctx F L)
      (fun _ => FAssn.ex fun cf : Nat => mem CI ctx u (some F) ⋆ (node.ChainC CI (some F) cf ⋆ plain)) := by
  refine CTriple.eupd ?_ (push_ends CI ctx u F L)
  refine EUpd.of_imp fun _ h => sep_mono_right (fun _ => sep_mono_left fun _ h => ?_) h
  exact found_ends CI hL h

/-- A store of a whole node's link. -/
theorem wholeAt_storeNext (N : Ptr) (nd : ChildNode) (q x : Option Ptr) :
    FTTotalTriple (node.WholeAt CI N nd q) (Zig.store (α := Option Ptr) 8 (N.add 16) x) (fun _ => node.WholeAt CI N nd x) := by
  fsym [FTotalTriple.region_storeAll]

/-- A store of a list's last link. -/
theorem ends_storeNext (F L : Ptr) (q x : Option Ptr) :
    FTTotalTriple (node.Ends CI F L q) (Zig.store (α := Option Ptr) 8 (L.add 16) x) (fun _ => node.Ends CI F L x) :=
  FTTotalTriple.conseq (P := FAssn.ex fun m : List ChildNode => FAssn.ex fun z : ChildNode =>
      node.WholeAt CI L z q ⋆ listSeg (node.WholeAt CI) (some F) (some L) m)
    (FTTotalTriple.ex fun m => FTTotalTriple.ex fun z => ((wholeAt_storeNext CI L z q x).frame).conseq (fun _ h => h)
      fun _ _ h => ends_last.mpr ⟨m, z, h⟩) (fun _ h => ends_last.mp h) fun _ _ h => h

/-- `loop375` from its entry: every node of the list from `F` passed, and one of them chosen, `best_fit`. The last
node is one of the list's, so its pointer is not `undefined` (the null test of `it_prev` observes it). -/
theorem search_ct (len : BitVec 64) (k : Nat) (hk : k < 64) (hc : len.toNat + 2 ^ k < 2 ^ 64) (F : Ptr) (ns : List ChildNode)
    (s : heap_ArenaAllocator_allocLocals) (h1 : s.it = some F) (h2 : s.it_prev = none) (h3 : s.best_fit_prev = none)
    (h4 : s.best_fit = none) (h5 : s.best_fit_diff = 18446744073709551615) :
    CTriple (Tgt := Tgt) (listSeg (node.WholeAt CI) (some F) none ns ⋆ plain)
      ((Zig.loop (heap_ArenaAllocator_alloc.loop375 len ⟨BitVec.ofNat 6 k⟩) heap_ArenaAllocator_alloc.again375).run s)
      (fun r => FAssn.ex fun nd : ChildNode => FAssn.ex fun p : Option Ptr => FAssn.ex fun z : Option Ptr =>
        FAssn.ex fun nxt : Option Ptr => FAssn.ex fun L : Ptr =>
        ⟪r.1 = .br374 ∧ r.2.cur_new_node = s.cur_new_node ∧ r.2.local33 = s.local33 ∧ r.2.local34 = s.local34 ∧
          r.2.best_fit = some nd.N ∧ r.2.best_fit_prev = p ∧ r.2.it_prev = some L ∧ z.or (some nd.N) = some L ∧ 0 ≤ L.off⟫ ⋆
        (Found CI F nd.N nd p z nxt ⋆ plain)) := by
  refine CTriple.post (Q := heap_ArenaAllocator_alloc.loop375.post len ⟨BitVec.ofNat 6 k⟩ CI ns s) ?_ fun ⟨x, s'⟩ _ h => ?_
  · have hf : len.toNat + 2 ^ (BitVec.ofNat 6 k).toNat < 2 ^ 64 := by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
    fsym [alignedIndex_of]
  · obtain ⟨⟨rfl, -, h⟩, hw⟩ := sep_lift.mp h
    obtain ⟨_, _, hd, rfl, hw, hp⟩ := hw
    rcases walked_kept_prev (t := (·.it_prev)) (c := (·.best_fit)) (p := (·.best_fit_prev))
      (fun h => ⟨h.1, h.2.imp And.symm And.symm⟩) hw with ⟨hc, -, -⟩ | ⟨us, nd, ws, B, nxt, -, hc, hs⟩
    · have hn : ns = [] := List.length_eq_zero_iff.mp (by simp_all)
      subst hn
      rw [h1] at hw
      cases hw.1.1
    · have hN : nd.N = B := by obtain ⟨_, _, -, -, -, ⟨_, _, -, -, h, -⟩⟩ := hs; exact wholeAt_N _ h
      subst hN
      rw [h1, h2] at hs
      have hbp : s'.best_fit_prev = lastN us.reverse := by
        obtain ⟨_, _, -, -, h, -⟩ := hs; simpa using lastSeg_lastN h
      have hz : s'.it_prev = (lastN ws.reverse).or (some nd.N) := by
        obtain ⟨_, _, -, -, -, ⟨_, _, -, -, -, h⟩⟩ := hs; exact lastSeg_lastN h
      obtain ⟨L, hL⟩ : ∃ L, (lastN ws.reverse).or (some nd.N) = some L := by cases lastN ws.reverse <;> simp
      have hf : Found CI F nd.N nd (lastN us.reverse) (lastN ws.reverse) nxt _ :=
        sep_mono (fun _ h => seg_before (walked_seg.seg h)) (fun _ => sep_mono_right fun _ h => seg_after (walked_seg.seg h)) hs
      exact ⟨nd, _, _, nxt, L, sep_lift.mpr ⟨⟨rfl, by simp_all, by simp_all, by simp_all, hc, hbp, hz.trans hL, hL,
        (facts_ends _ (found_ends CI hL hf)).2.2⟩, _, _, hd, rfl, hf, hp⟩⟩

end AllocArena.ArenaSpecFixed
