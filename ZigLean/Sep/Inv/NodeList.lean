import ZigLean.Sep.Inv.NodeBump
import ZigLean.Sep.Inv.ListSeg
import ZigLean.Sep.Atomic.AtomicBits

/-!
# Lists of whole nodes, by segments

A list of whole nodes (`NodeLayout.Chain`, the free list of an allocator over nodes) is a segment of the
library's list family (`listSeg`) over the node `NodeLayout.WholeAt`: a walk that searches the list, takes
one node out and links the others keeps it as the segments before and after that node.
-/

namespace Zig
open FAssn

section Append

variable {V : Type} {N : Ptr → V → Option Ptr → FAssn}

/-- A segment of an append is the two segments, from where the first one ends. -/
theorem listSeg_append {tl : Option Ptr} {ys : List V} : ∀ {xs : List V} {hd : Option Ptr},
    listSeg N hd tl (xs ++ ys) = FAssn.ex fun md => listSeg N hd md xs ⋆ listSeg N md tl ys
  | [], hd => by
    funext r
    exact propext ⟨fun h => ⟨hd, sep_lift.mpr ⟨rfl, h⟩⟩, fun ⟨_, h⟩ => by
      obtain ⟨rfl, h⟩ := sep_lift.mp h; exact h⟩
  | x :: xs, hd => by
    funext r
    refine propext ⟨fun ⟨p, q, h⟩ => ?_, fun ⟨md, h⟩ => ?_⟩
    · obtain ⟨hp, h⟩ := sep_lift.mp h
      rw [show xs.append ys = xs ++ ys from rfl, listSeg_append] at h
      obtain ⟨md, h⟩ := sep_exR h
      exact ⟨md, sep_mono_left (fun _ x => ⟨p, q, sep_lift.mpr ⟨hp, x⟩⟩) (sep_assoc' h)⟩
    · obtain ⟨p, q, hp, h⟩ := listSeg_cons h
      exact ⟨p, q, sep_lift.mpr ⟨hp, by rw [show xs.append ys = xs ++ ys from rfl, listSeg_append]; exact sep_mono_right (fun _ h => ⟨md, h⟩) h⟩⟩

/-- `null` starts no segment that ends at a node. -/
@[fsym_facts] theorem facts_listSeg_none {p : Ptr} : ∀ {vs : List V}, Auto.AtomFacts (listSeg N none (some p) vs) False
  | [], _, h => nomatch h.1
  | _ :: _, _, ⟨_, _, h⟩ => nomatch (sep_lift.mp h).1

end Append

namespace NodeLayout

variable (Y : NodeLayout) (CI : ChildAlloc)

/-- **A whole node** `nd` at `N` whose link word holds `nxt`, open: its header, its buffer, the child's token and share. -/
def NodeAt (N : Ptr) (nd : ChildNode) (nxt : Option Ptr) : FAssn :=
  FAssn.ex fun i : BitVec 64 => FAssn.ex fun buf : Array Byte =>
    ⟪nd.N = N ∧ nd.Facts Y ∧ buf.size = nd.sz - Y.hdr⟫ ⋆
      ((Y.words nd.N nd.sz i ⋆ (up (regionIn (nd.N.add Y.link) nd.A nd.S nd.K 8 (Enc.encode nxt)) ⋆
        (CI.ntok nd.N nd.sz Y.lg nd.A nd.S nd.K nd.q ⋆ pshare nd.N nd.q (nd.N.off.toNat + nd.sz) CI.tag))) ⋆
        (up (regionIn (nd.N.add Y.hdr) nd.A nd.S nd.K 1 buf) ⋆
          pclaim nd.N nd.N.off.toNat (nd.N.off.toNat + nd.sz) CI.tag))

/-- **A whole node of a list** (`NodeLayout.Chain`): `NodeAt`. A walk that opens only the node it works on keeps the
other nodes as atoms (`attribute [local fsym_atom] NodeLayout.WholeAt`) with their facts and `Live.wholeAt`: the
regions of `n` open nodes would give the solver a disjointness fact for each pair. -/
def WholeAt (N : Ptr) (nd : ChildNode) (nxt : Option Ptr) : FAssn := Y.NodeAt CI N nd nxt

variable {Y CI}

/-- **The list of whole nodes is a segment** of the list family that ends at `null`. -/
theorem chain_seg : ∀ {ns : List ChildNode} {x : Option Ptr}, Y.Chain CI ns x = listSeg (Y.WholeAt CI) x none ns
  | [], none => by funext r; exact propext ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  | [], some _ => by funext r; exact propext ⟨fun h => h.1.elim, fun h => nomatch h.1⟩
  | _ :: _, none => by funext r; exact propext ⟨fun h => h.1.elim, fun ⟨_, _, h⟩ => nomatch (sep_lift.mp h).1⟩
  | nd :: ns, some N => by
    funext r
    simp only [Chain, listSeg, chain_seg (ns := ns)]
    refine propext ⟨fun ⟨i, nxt, buf, h⟩ => ?_, fun ⟨p, nxt, h⟩ => ?_⟩
    · obtain ⟨hf, h⟩ := sep_lift.mp h
      exact ⟨N, nxt, sep_lift.mpr ⟨rfl, sep_mono_left (fun _ x => ⟨i, buf, sep_lift.mpr ⟨hf, x⟩⟩)
        (of_eq (by ac_rfl) h)⟩⟩
    · obtain ⟨hp, h⟩ := sep_lift.mp h
      cases hp
      obtain ⟨i, h⟩ := sep_ex.mp h
      obtain ⟨buf, h⟩ := sep_ex.mp h
      obtain ⟨hf, h⟩ := sep_lift.mp (sep_assoc h)
      exact ⟨i, nxt, buf, sep_lift.mpr ⟨hf, of_eq (by ac_rfl) h⟩⟩

/-- The capacity of an append. -/
@[simp, fsym_arith] theorem cap_append (xs ys : List ChildNode) : Y.cap (xs ++ ys) = Y.cap xs + Y.cap ys := by
  simp [cap]

/-- The last node of a list. -/
def lastN (ns : List ChildNode) : Option Ptr := ns.getLast?.map ChildNode.N

@[simp, fsym_arith] theorem lastN_nil : lastN [] = none := rfl

@[simp, fsym_arith] theorem lastN_snoc (ns : List ChildNode) (nd : ChildNode) : lastN (ns ++ [nd]) = some nd.N := by
  simp [lastN]

@[simp, fsym_arith] theorem lastN_one (nd : ChildNode) : lastN [nd] = some nd.N := rfl

/-- The last node of a list told as the nodes before and after one of its nodes: a change of that node that keeps
its pointer keeps the last node. -/
@[simp, fsym_arith] theorem lastN_mid (xs ys : List ChildNode) (nd : ChildNode) :
    lastN (xs ++ nd :: ys) = (lastN ys).or (some nd.N) := by
  cases h : ys.getLast? <;> simp [lastN, List.getLast?_cons, h]

variable (Y CI)

/-- **A search of a list for one node**, at the cursor `y` of the list from `x`: the nodes that the walk has
passed, the last of them `it` (`null` at the start), as the segments before and after the node `b` that
it has chosen, whose predecessor is `bp`. Nothing is chosen only before the first node. -/
@[fsym_atom] def Search (x y it bp : Option Ptr) : Option Ptr → FAssn
  | none => ⟪y = x ∧ it = none ∧ bp = none⟫
  | some B => FAssn.ex fun nd : ChildNode => FAssn.ex fun l₁ : List ChildNode => FAssn.ex fun l₂ : List ChildNode =>
      FAssn.ex fun nxt : Option Ptr => ⟪bp = lastN l₁ ∧ it = lastN (l₁ ++ nd :: l₂)⟫ ⋆
        (listSeg (Y.WholeAt CI) x (some B) l₁ ⋆ (Y.WholeAt CI B nd nxt ⋆ listSeg (Y.WholeAt CI) nxt y l₂))

variable {Y CI}

/-- A node's own pointer. -/
theorem wholeAt_N {N : Ptr} {nd : ChildNode} {nxt : Option Ptr} : Auto.AtomFacts (Y.WholeAt CI N nd nxt) (nd.N = N) :=
  fun _ h => by obtain ⟨_, _, h⟩ := h; exact (sep_lift.mp h).1.1

/-- The facts of a whole node that a walk keeps as one atom. -/
@[fsym_facts] theorem facts_wholeAt {N : Ptr} {nd : ChildNode} {nxt : Option Ptr} :
    Auto.AtomFacts (Y.WholeAt CI N nd nxt) (nd.N = N ∧ (∃ b, N.block = some b) ∧ 0 ≤ N.off) := fun r h => by
  have hN := wholeAt_N r h
  subst hN
  obtain ⟨_, _, h⟩ := h
  obtain ⟨⟨-, hf, -⟩, h⟩ := sep_lift.mp h
  obtain ⟨_, _, -, -, -, ⟨_, _, -, -, ⟨⟨-, -, b, hb, -⟩, -⟩, -⟩⟩ := h
  exact ⟨rfl, ⟨b, hb⟩, hf.1⟩

/-- A whole node: its block is live from the node on. -/
@[fsym_provider] theorem _root_.Zig.Live.wholeAt [hY : Y.Lawful] {N : Ptr} {nd : ChildNode} {nxt : Option Ptr} {b : BlockId}
    (hb : N.block = some b) (hl : 0 < Y.link.toNat) :
    Live b N.off.toNat (N.off.toNat + Y.link.toNat) (Y.WholeAt CI N nd nxt) := fun m r rF hh h => by
  have hN := wholeAt_N r h
  subst hN
  obtain ⟨_, _, h⟩ := h
  exact (Live.of_ownsList (hY.words hb) hl).of_within (fun _ h => ⟨_, sep_assoc h⟩) m r rF hh (sep_lift.mp h).2

/-- A whole node owns its header's bytes. -/
private theorem wholeAt_owns [hY : Y.Lawful] {N : Ptr} {nd : ChildNode} {nxt : Option Ptr} {b : BlockId}
    (hb : N.block = some b) : OwnsList (locRange b N.off.toNat Y.link.toNat) (Y.WholeAt CI N nd nxt) := fun r h => by
  have hN := wholeAt_N r h
  subst hN
  obtain ⟨_, _, h⟩ := h
  obtain ⟨r₁, r₂, hd, rfl, h1, -⟩ := sep_assoc (sep_lift.mp h).2
  obtain ⟨hn, ho⟩ := hY.words hb r₁ h1
  refine ⟨hn, fun l hl => ?_⟩
  rcases hd l with e | e
  · exact (ho l hl e).elim
  · simpa [e] using ho l hl

/-- Two owners of bytes from one pointer are not separate. -/
private theorem apart_of_owns {X Z : FAssn} {N M : Ptr} {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (hX : ∀ {b}, N.block = some b → OwnsList (locRange b N.off.toNat n) X)
    (hZ : ∀ {b}, M.block = some b → OwnsList (locRange b M.off.toNat m) Z) (hN : ∀ r, X r → ∃ b, N.block = some b) :
    Auto.AtomFacts (X ⋆ Z) (¬ (N.block = M.block ∧ N.off = M.off)) := fun r h ⟨e1, e2⟩ => by
  obtain ⟨b, hb⟩ := h.elim fun r₁ ⟨_, _, _, h1, _⟩ => hN r₁ h1
  have := ((hX hb).sep (hZ (e1 ▸ hb)) r h).1
  rw [List.nodup_append] at this
  exact this.2.2 (b, N.off.toNat) (mem_locRange.mpr ⟨rfl, by omega, by omega⟩) (b, N.off.toNat)
    (mem_locRange.mpr ⟨rfl, by omega, by omega⟩) rfl

/-- **Two whole nodes are at different places.** -/
@[fsym_facts] theorem facts_wholeAt_wholeAt [hY : Y.Lawful] {N M : Ptr} {nd nd' : ChildNode} {nxt nxt' : Option Ptr}
    (hl : 0 < Y.link.toNat) :
    Auto.AtomFacts (Y.WholeAt CI N nd nxt ⋆ Y.WholeAt CI M nd' nxt') (¬ (N.block = M.block ∧ N.off = M.off)) :=
  apart_of_owns hl hl wholeAt_owns wholeAt_owns fun _ h => (facts_wholeAt _ h).2.1

/-- **A whole node is not at an owned word**, for example at the header of the node that the walk has open. -/
@[fsym_facts] theorem facts_wholeAt_wpts [hY : Y.Lawful] {N M : Ptr} {nd : ChildNode} {nxt : Option Ptr} {v : BitVec 64}
    (hl : 0 < Y.link.toNat) :
    Auto.AtomFacts (Y.WholeAt CI N nd nxt ⋆ wpts M v) (¬ (N.block = M.block ∧ N.off = M.off)) :=
  apart_of_owns hl (by decide : 0 < 8) wholeAt_owns OwnsList.wpts fun _ h => (facts_wholeAt _ h).2.1

/-- **An opened node is whole again.** -/
theorem wholeAt_close {N : Ptr} {nd : ChildNode} {nxt : Option Ptr} : EUpd (Y.NodeAt CI N nd nxt) (Y.WholeAt CI N nd nxt) :=
  EUpd.of_imp fun _ h => h

/-- The passed nodes as one segment. -/
private theorem search_seg {x y it bp b : Option Ptr} {r : Res} (h : Y.Search CI x y it bp b r) :
    (FAssn.ex fun ns => ⟪it = lastN ns⟫ ⋆ listSeg (Y.WholeAt CI) x y ns) r := by
  cases b with
  | none => exact ⟨[], sep_lift.mpr ⟨h.1.2.1, h.1.1.symm, h.2⟩⟩
  | some B =>
    obtain ⟨nd, l₁, l₂, nxt, h⟩ := h
    obtain ⟨⟨-, hi⟩, h⟩ := sep_lift.mp h
    refine ⟨l₁ ++ nd :: l₂, sep_lift.mpr ⟨hi, ?_⟩⟩
    rw [listSeg_append]
    exact ⟨some B, sep_mono_right (fun _ x => ⟨B, nxt, sep_lift.mpr ⟨rfl, x⟩⟩) h⟩

/-- **The search chooses the node at the cursor.** -/
theorem search_choose {x q it bp b : Option Ptr} {C : Ptr} {nd : ChildNode} :
    EUpd (Y.Search CI x (some C) it bp b ⋆ Y.WholeAt CI C nd q) (Y.Search CI x q (some C) it (some C)) :=
  EUpd.of_imp fun _ h => by
    obtain ⟨ns, h⟩ := sep_ex.mp (sep_mono_left (fun _ => search_seg) h)
    obtain ⟨hi, h⟩ := sep_lift.mp (sep_assoc h)
    have hN : nd.N = C := by obtain ⟨_, _, -, -, -, h⟩ := h; exact wholeAt_N _ h
    exact ⟨nd, ns, [], q, sep_lift.mpr ⟨⟨hi, by rw [lastN_snoc, hN]⟩, sep_mono_right (fun _ h =>
      sep_comm (sep_lift.mpr ⟨rfl, h⟩)) h⟩⟩

/-- **The search passes the node at the cursor** and keeps its choice. -/
theorem search_pass {x q it bp : Option Ptr} {B C : Ptr} {nd : ChildNode} :
    EUpd (Y.Search CI x (some C) it bp (some B) ⋆ Y.WholeAt CI C nd q) (Y.Search CI x q (some C) bp (some B)) :=
  EUpd.of_imp fun _ h => by
    have hN : nd.N = C := by obtain ⟨_, _, -, -, -, h⟩ := h; exact wholeAt_N _ h
    obtain ⟨n1, h⟩ := sep_ex.mp h
    obtain ⟨l₁, h⟩ := sep_ex.mp h
    obtain ⟨l₂, h⟩ := sep_ex.mp h
    obtain ⟨nxt, h⟩ := sep_ex.mp h
    obtain ⟨⟨hb, -⟩, h⟩ := sep_lift.mp (sep_assoc h)
    refine ⟨n1, l₁, l₂ ++ [nd], nxt, sep_lift.mpr ⟨⟨hb, ?_⟩, ?_⟩⟩
    · rw [← List.cons_append, ← List.append_assoc, lastN_snoc, hN]
    · exact sep_mono_right (fun _ h => sep_mono_right (fun _ => listSeg_snoc) (sep_assoc h)) (sep_assoc h)

end NodeLayout

end Zig
