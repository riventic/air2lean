import ArenaSpecFixed.AllocInv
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

/-- **The list with the chosen node**: the nodes `l₁` before the node `nd` at `B`, open, and `l₂` after it. -/
def Found (F B : Ptr) (nd : ChildNode) (l₁ l₂ : List ChildNode) (nxt : Option Ptr) : FAssn :=
  listSeg (node.WholeAt CI) (some F) (some B) l₁ ⋆ (node.NodeAt CI B nd nxt ⋆ listSeg (node.WholeAt CI) nxt none l₂)

/-- `pushFreeList` of a list with a chosen node (told by its parts), whole again. -/
theorem push_found (u : Option Ptr) (F L B N : Ptr) (A Sz : Nat) (K : BlockKind) (sz : Nat) (q : Frac) (l₁ l₂ : List ChildNode)
    (nxt : Option Ptr) (hL : lastN (l₁ ++ ⟨N, A, Sz, K, sz, q⟩ :: l₂) = some L) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (Found CI F B ⟨N, A, Sz, K, sz, q⟩ l₁ l₂ nxt ⋆ plain))
      (heap_ArenaAllocator_pushFreeList ctx F L)
      (fun _ => FAssn.ex fun cf : Nat => mem CI ctx u (some F) ⋆ (node.ChainC CI (some F) cf ⋆ plain)) := by
  refine CTriple.post (CTriple.pre (push_ct CI ctx u F L (l₁ ++ ⟨N, A, Sz, K, sz, q⟩ :: l₂) hL) fun _ h => ?_) fun _ _ h => ?_
  · refine sep_mono_right (fun _ h => sep_mono_left (fun _ h => ?_) h) h
    rw [listSeg_append]
    exact ⟨some B, sep_mono_right (fun _ x => ⟨B, nxt, sep_lift.mpr ⟨rfl, x⟩⟩) h⟩
  · refine ⟨node.cap (l₁ ++ ⟨N, A, Sz, K, sz, q⟩ :: l₂), sep_mono_right (R := node.ChainC CI (some F) _ ⋆ plain)
      (fun _ h => sep_mono_left (Q := node.ChainC CI (some F) _) (fun _ h => ?_) h) h⟩
    exact ⟨_, sep_lift.mpr ⟨rfl, by rw [chain_seg]; exact h⟩⟩

/-- `pushFreeList` of a list told as its nodes before the last one, `z` at `L`. -/
theorem push_last (u : Option Ptr) (F L : Ptr) (m : List ChildNode) (z : ChildNode) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (listSeg (node.WholeAt CI) (some F) (some L) m ⋆
        (node.WholeAt CI L z none ⋆ plain))) (heap_ArenaAllocator_pushFreeList ctx F L)
      (fun _ => FAssn.ex fun cf : Nat => mem CI ctx u (some F) ⋆ (node.ChainC CI (some F) cf ⋆ plain)) := by
  refine CTriple.pre (P := ⟪z.N = L⟫ ⋆ (mem CI ctx u none ⋆ (Found CI F L z m [] none ⋆ plain)))
    (CTriple.lift fun hz => push_found CI ctx u F L L z.N z.A z.S z.K z.sz z.q m [] none (by rw [lastN_snoc, hz])) fun _ h => ?_
  have h : (node.WholeAt CI L z none ⋆ (mem CI ctx u none ⋆ (listSeg (node.WholeAt CI) (some F) (some L) m ⋆ plain))) _ :=
    of_eq (by ac_rfl) h
  have hN : z.N = L := by obtain ⟨_, _, -, -, h, -⟩ := h; exact wholeAt_N _ h
  refine sep_lift.mpr ⟨hN, of_eq (P := (node.WholeAt CI L z none ⋆ listSeg (node.WholeAt CI) none none []) ⋆
    (mem CI ctx u none ⋆ (listSeg (node.WholeAt CI) (some F) (some L) m ⋆ plain))) (by rw [Found]; ac_rfl)
    (sep_mono_left (fun _ h => sep_comm (sep_lift.mpr ⟨rfl, h⟩)) h)⟩

/-- `pushFreeList` of a list of one node. -/
theorem push_single (u : Option Ptr) (F : Ptr) (z : ChildNode) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (node.WholeAt CI F z none ⋆ plain)) (heap_ArenaAllocator_pushFreeList ctx F F)
      (fun _ => FAssn.ex fun cf : Nat => mem CI ctx u (some F) ⋆ (node.ChainC CI (some F) cf ⋆ plain)) :=
  CTriple.pre (push_last CI ctx u F F [] z) fun _ h => sep_mono_right (fun _ h => sep_lift.mpr ⟨rfl, h⟩) h

/-- `pushFreeList` of a list told as its first node, the nodes `m`, and the last one, `z` at `L`. -/
theorem push_ends (u q : Option Ptr) (F L : Ptr) (f z : ChildNode) (m : List ChildNode) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (node.WholeAt CI F f q ⋆ (listSeg (node.WholeAt CI) q (some L) m ⋆
        (node.WholeAt CI L z none ⋆ plain)))) (heap_ArenaAllocator_pushFreeList ctx F L)
      (fun _ => FAssn.ex fun cf : Nat => mem CI ctx u (some F) ⋆ (node.ChainC CI (some F) cf ⋆ plain)) :=
  CTriple.pre (push_last CI ctx u F L (f :: m) z) fun _ h => sep_mono_right (fun _ h =>
    sep_mono_left (Q := listSeg (node.WholeAt CI) (some F) (some L) (f :: m)) (fun _ h => ⟨F, q, sep_lift.mpr ⟨rfl, h⟩⟩)
      (sep_assoc' h)) h

/-- `pushFreeList` of a list told as its first node, the nodes `m₁`, `p` at `Q`, the nodes `m₂`, and the last one. -/
theorem push_mid (u q nxt : Option Ptr) (F Q L : Ptr) (f p z : ChildNode) (m₁ m₂ : List ChildNode) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (node.WholeAt CI F f q ⋆ (listSeg (node.WholeAt CI) q (some Q) m₁ ⋆
        (node.WholeAt CI Q p nxt ⋆ (listSeg (node.WholeAt CI) nxt (some L) m₂ ⋆ (node.WholeAt CI L z none ⋆ plain))))))
      (heap_ArenaAllocator_pushFreeList ctx F L)
      (fun _ => FAssn.ex fun cf : Nat => mem CI ctx u (some F) ⋆ (node.ChainC CI (some F) cf ⋆ plain)) := by
  refine CTriple.pre (push_ends CI ctx u q F L f z (m₁ ++ p :: m₂)) fun _ h => ?_
  refine sep_mono_right (fun _ => sep_mono_right fun _ h => ?_) h
  refine sep_mono_left (Q := listSeg (node.WholeAt CI) q (some L) (m₁ ++ p :: m₂)) (fun _ h => ?_)
    (of_eq (Q := (listSeg (node.WholeAt CI) q (some Q) m₁ ⋆ (node.WholeAt CI Q p nxt ⋆
      listSeg (node.WholeAt CI) nxt (some L) m₂)) ⋆ (node.WholeAt CI L z none ⋆ plain)) (by ac_rfl) h)
  rw [listSeg_append]
  exact ⟨some Q, sep_mono_right (fun _ x => ⟨Q, nxt, sep_lift.mpr ⟨rfl, x⟩⟩) h⟩

/-- A store of a whole node's link. -/
theorem wholeAt_storeNext (N : Ptr) (nd : ChildNode) (q x : Option Ptr) :
    FTTotalTriple (node.WholeAt CI N nd q) (Zig.store (α := Option Ptr) 8 (N.add 16) x) (fun _ => node.WholeAt CI N nd x) := by
  fsym [FTotalTriple.region_storeAll]

/-- `loop375`'s invariant: the nodes passed (`NodeLayout.Search`) and the list from the cursor. -/
def Inv375 (x : Option Ptr) (s0 s : heap_ArenaAllocator_allocLocals) : FAssn :=
  FAssn.ex fun ns : List ChildNode =>
    ⟪s.cur_new_node = s0.cur_new_node ∧ s.local33 = s0.local33 ∧ s.local34 = s0.local34 ∧
      (s.best_fit = none → s.best_fit_diff = 18446744073709551615)⟫ ⋆
    (node.Search CI x s.it s.it_prev s.best_fit_prev s.best_fit ⋆ (listSeg (node.WholeAt CI) s.it none ns ⋆ plain))

/-- `loop375`'s exit: every node passed. -/
def Exit375 (x : Option Ptr) (s0 : heap_ArenaAllocator_allocLocals) :
    heap_ArenaAllocator_allocExit × heap_ArenaAllocator_allocLocals → FAssn
  | (.br374, s) => ⟪s.cur_new_node = s0.cur_new_node ∧ s.local33 = s0.local33 ∧ s.local34 = s0.local34⟫ ⋆
      (node.Search CI x none s.it_prev s.best_fit_prev s.best_fit ⋆ plain)
  | _ => ⟪False⟫

set_option maxHeartbeats 1000000 in
/-- One node of the search. A request within `fits` leaves the difference of the first node below the start
value, so a node is chosen. -/
theorem loop375_step (len : BitVec 64) (k : Nat) (hk : k < 64) (hc : len.toNat + 2 ^ k < 2 ^ 64) (x : Option Ptr)
    (s0 s : heap_ArenaAllocator_allocLocals) :
    CTriple (Tgt := Tgt) (Inv375 CI x s0 s) ((heap_ArenaAllocator_alloc.loop375 len ⟨BitVec.ofNat 6 k⟩).run s)
      (fun r => if heap_ArenaAllocator_alloc.again375 r.1 then Inv375 CI x s0 r.2 else Exit375 CI x s0 r) := by
  unfold heap_ArenaAllocator_alloc.loop375
  rcases hb : s.best_fit with _ | B <;>
  fsym [alignedIndex_spec, search_choose (Y := node) (CI := CI), search_pass (Y := node) (CI := CI), hb]

/-- `loop375` from the head of a nonempty list chooses a node. -/
theorem loop375_ct (len : BitVec 64) (k : Nat) (hk : k < 64) (hc : len.toNat + 2 ^ k < 2 ^ 64) (x : Option Ptr)
    (s : heap_ArenaAllocator_allocLocals) :
    CTriple (Tgt := Tgt) (Inv375 CI x s s)
      ((Zig.loop (heap_ArenaAllocator_alloc.loop375 len ⟨BitVec.ofNat 6 k⟩) heap_ArenaAllocator_alloc.again375).run s)
      (Exit375 CI x s) :=
  CTriple.loop (Inv375 CI x s) (Exit375 CI x s) (loop375_step CI len k hk hc x s) s

/-- `loop375` from its entry: every node of the list from `F` passed, and one of them chosen, `best_fit`. -/
theorem search_ct (len : BitVec 64) (k : Nat) (hk : k < 64) (hc : len.toNat + 2 ^ k < 2 ^ 64) (F : Ptr) (ns : List ChildNode)
    (s : heap_ArenaAllocator_allocLocals) (h1 : s.it = some F) (h2 : s.it_prev = none) (h3 : s.best_fit_prev = none)
    (h4 : s.best_fit = none) (h5 : s.best_fit_diff = 18446744073709551615) :
    CTriple (Tgt := Tgt) (listSeg (node.WholeAt CI) (some F) none ns ⋆ plain)
      ((Zig.loop (heap_ArenaAllocator_alloc.loop375 len ⟨BitVec.ofNat 6 k⟩) heap_ArenaAllocator_alloc.again375).run s)
      (fun r => FAssn.ex fun nd : ChildNode => FAssn.ex fun l₁ : List ChildNode => FAssn.ex fun l₂ : List ChildNode =>
        FAssn.ex fun nxt : Option Ptr => FAssn.ex fun L : Ptr =>
        ⟪r.1 = .br374 ∧ r.2.cur_new_node = s.cur_new_node ∧ r.2.local33 = s.local33 ∧ r.2.local34 = s.local34 ∧
          r.2.best_fit = some nd.N ∧ r.2.best_fit_prev = lastN l₁ ∧ r.2.it_prev = some L ∧ lastN (l₁ ++ nd :: l₂) = some L⟫ ⋆
        (Found CI F nd.N nd l₁ l₂ nxt ⋆ plain)) := by
  refine CTriple.post (CTriple.pre (loop375_ct CI len k hk hc (some F) s) fun _ h =>
    ⟨ns, sep_lift.mpr ⟨⟨rfl, rfl, rfl, fun _ => h5⟩, ?_⟩⟩) fun ⟨x, s'⟩ _ h => ?_
  · rw [h1, h2, h3, h4]
    exact sep_lift.mpr ⟨⟨rfl, rfl, rfl⟩, h⟩
  · cases x <;> try exact h.1.elim
    obtain ⟨⟨e1, e2, e3⟩, h⟩ := sep_lift.mp h
    rcases hb : s'.best_fit with _ | B
    · rw [hb] at h
      obtain ⟨_, _, -, -, h, -⟩ := h
      cases h.1.1
    · rw [hb] at h
      obtain ⟨nd, h⟩ := sep_ex.mp h
      obtain ⟨l₁, h⟩ := sep_ex.mp h
      obtain ⟨l₂, h⟩ := sep_ex.mp h
      obtain ⟨nxt, h⟩ := sep_ex.mp h
      obtain ⟨⟨hp, hi⟩, h⟩ := sep_lift.mp (sep_assoc h)
      have hN : nd.N = B := by obtain ⟨_, _, -, -, ⟨_, _, -, -, -, ⟨_, _, -, -, h, -⟩⟩, -⟩ := h; exact wholeAt_N _ h
      subst hN
      obtain ⟨L, hL⟩ : ∃ L, lastN (l₁ ++ nd :: l₂) = some L :=
        ⟨_, by rw [lastN, List.getLast?_eq_some_getLast (by simp)]; rfl⟩
      exact ⟨nd, l₁, l₂, nxt, L, sep_lift.mpr ⟨⟨rfl, e1, e2, e3, rfl, hp, hi.trans hL, hL⟩, h⟩⟩

end AllocArena.ArenaSpecFixed
