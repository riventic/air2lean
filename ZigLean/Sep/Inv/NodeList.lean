import ZigLean.Sep.Inv.Consumed
import ZigLean.Sep.Inv.NodeBump
import ZigLean.Sep.Inv.Walked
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

/-- **The capacity of the nodes left** (`left_tail`) is at most the whole list's. -/
theorem cap_left {ns ms : List ChildNode} (h : ns <:+ ms) : Y.cap ns ≤ Y.cap ms := left_sum _ h

/-- The last node of a list. -/
def lastN (ns : List ChildNode) : Option Ptr := ns.getLast?.map ChildNode.N

@[simp, fsym_arith] theorem lastN_nil : lastN [] = none := rfl

@[simp, fsym_arith] theorem lastN_snoc (ns : List ChildNode) (nd : ChildNode) : lastN (ns ++ [nd]) = some nd.N := by
  simp [lastN]

/-- The last node of a list told as the nodes before and after one of its nodes: a change of that node that keeps
its pointer keeps the last node. -/
@[simp, fsym_arith] theorem lastN_mid (xs ys : List ChildNode) (nd : ChildNode) :
    lastN (xs ++ nd :: ys) = (lastN ys).or (some nd.N) := by
  cases h : ys.getLast? <;> simp [lastN, List.getLast?_cons, h]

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
  obtain ⟨fc, e, hK⟩ := ho l hl
  exact ⟨fc, by simp [e], hK⟩

/-- A whole node's block is no read-only global. -/
@[fsym_provider] theorem _root_.Zig.Mutable.wholeAt [Y.Lawful] {N : Ptr} {nd : ChildNode} {nxt : Option Ptr} {b : BlockId}
    (hb : N.block = some b) (hl : 0 < Y.link.toNat) : Mutable b (Y.WholeAt CI N nd nxt) :=
  Mutable.of_ownsList (wholeAt_owns hb) hl

/-- **A whole node is not at an owned word**, for example at the header of the node that the walk has open. The word's
block is known there; the fact waits for the node's (the branch of a pointer comparison that says it is the same one). -/
@[fsym_facts] theorem facts_wholeAt_wpts [hY : Y.Lawful] {N M : Ptr} {nd : ChildNode} {nxt : Option Ptr} {v : BitVec 64}
    {b : BlockId} (hb : M.block = some b) (hl : 0 < Y.link.toNat) :
    Auto.AtomFacts (Y.WholeAt CI N nd nxt ⋆ wpts M v) (N.block = some b → N.off ≠ M.off) := fun r h hN e => by
  have := ((wholeAt_owns hN).sep (OwnsList.wpts hb) r h).1
  rw [List.nodup_append] at this
  exact this.2.2 (b, N.off.toNat) (mem_locRange.mpr ⟨rfl, by omega, by omega⟩) (b, N.off.toNat)
    (mem_locRange.mpr ⟨rfl, by omega, by omega⟩) rfl

/-- A walk's last node (`lastSeg`) is the segment's. -/
theorem lastSeg_lastN {hd l₀ tl l : Option Ptr} : ∀ {vs : List ChildNode} {r : Res},
    lastSeg (Y.WholeAt CI) hd l₀ tl l vs r → l = (lastN vs.reverse).or l₀
  | [], _, h => h.1.2
  | v :: _, _, ⟨_, _, h⟩ => by
    obtain ⟨hl, h⟩ := sep_lift.mp h
    obtain ⟨_, _, -, -, h, -⟩ := h
    rw [List.reverse_cons, lastN_snoc, wholeAt_N _ h]
    exact hl

/-! ## A nonempty list told by its two ends -/

variable (Y CI) in
/-- **A nonempty list by its ends**: whole nodes from the one at `F` to the one at `L`, whose link word holds `q`. A walk that
compares its ends, links its last node and gives it to a list needs none of the nodes between. -/
def Ends (F L : Ptr) (q : Option Ptr) : FAssn :=
  FAssn.ex fun ns : List ChildNode => ⟪lastN ns = some L⟫ ⋆ listSeg (Y.WholeAt CI) (some F) q ns

/-- The last node, and the nodes before it. -/
theorem ends_last {F L : Ptr} {q : Option Ptr} {r : Res} : Y.Ends CI F L q r ↔
    ∃ m z, (Y.WholeAt CI L z q ⋆ listSeg (Y.WholeAt CI) (some F) (some L) m) r := by
  refine ⟨fun ⟨ns, h⟩ => ?_, fun ⟨m, z, h⟩ => ⟨m ++ [z], sep_lift.mpr ⟨?_, listSeg_snoc (sep_comm h)⟩⟩⟩
  · obtain ⟨hL, h⟩ := sep_lift.mp h
    rcases ns.eq_nil_or_concat with rfl | ⟨m, z, rfl⟩
    · cases hL
    rw [List.concat_eq_append] at hL h
    rw [lastN_snoc] at hL
    rw [listSeg_append] at h
    obtain ⟨md, h⟩ := h
    obtain ⟨p, q', hp, h⟩ := listSeg_cons (sep_comm h)
    subst hp
    have hN : z.N = p := by obtain ⟨_, _, -, -, h, -⟩ := h; exact wholeAt_N _ h
    cases hL
    subst hN
    obtain ⟨rfl, h'⟩ := sep_lift.mp (of_eq (Q := ⟪q' = q⟫ ⋆ (Y.WholeAt CI z.N z q' ⋆
      listSeg (Y.WholeAt CI) (some F) (some z.N) m)) (by simp only [listSeg]; ac_rfl) h)
    exact ⟨m, z, h'⟩
  · rw [lastN_snoc]
    obtain ⟨_, _, -, -, h, -⟩ := h
    rw [wholeAt_N _ h]

/-- The first node. -/
theorem ends_first {F L : Ptr} {q : Option Ptr} {r : Res} (h : Y.Ends CI F L q r) :
    ∃ nd nxt R, (Y.WholeAt CI F nd nxt ⋆ R) r := by
  obtain ⟨ns, h⟩ := h
  obtain ⟨hL, h⟩ := sep_lift.mp h
  cases ns with
  | nil => cases hL
  | cons nd ns =>
    obtain ⟨p, nxt, h⟩ := h
    obtain ⟨hp, h⟩ := sep_lift.mp h
    cases hp
    exact ⟨nd, nxt, _, h⟩

/-- The facts of the ends that a walk keeps as one atom. -/
@[fsym_facts] theorem facts_ends {F L : Ptr} {q : Option Ptr} : Auto.AtomFacts (Y.Ends CI F L q)
    (((∃ b, F.block = some b) ∧ 0 ≤ F.off) ∧ (∃ b, L.block = some b) ∧ 0 ≤ L.off) := fun r h => by
  obtain ⟨_, _, _, _, _, -, -, h1, -⟩ := ends_first h
  obtain ⟨_, _, _, _, -, -, h2, -⟩ := ends_last.mp h
  exact ⟨(facts_wholeAt _ h1).2, (facts_wholeAt _ h2).2⟩

/-- The first node's block is live from the node on. -/
@[fsym_provider] theorem _root_.Zig.Live.ends_first [Y.Lawful] {F L : Ptr} {q : Option Ptr} {b : BlockId}
    (hb : F.block = some b) (hl : 0 < Y.link.toNat) :
    Live b F.off.toNat (F.off.toNat + Y.link.toNat) (Y.Ends CI F L q) := fun m r rF hh h => by
  obtain ⟨_, _, R, h⟩ := NodeLayout.ends_first h
  exact (Live.wholeAt hb hl).of_within (fun _ h => ⟨R, h⟩) m r rF hh h

/-- The last node's block is live from the node on. -/
@[fsym_provider] theorem _root_.Zig.Live.ends_last [Y.Lawful] {F L : Ptr} {q : Option Ptr} {b : BlockId}
    (hb : L.block = some b) (hl : 0 < Y.link.toNat) :
    Live b L.off.toNat (L.off.toNat + Y.link.toNat) (Y.Ends CI F L q) := fun m r rF hh h => by
  obtain ⟨_, _, h⟩ := NodeLayout.ends_last.mp h
  exact (Live.wholeAt hb hl).of_within (fun _ h => ⟨_, h⟩) m r rF hh h

/-- The ends' blocks are no read-only globals. -/
@[fsym_provider] theorem _root_.Zig.Mutable.ends_first [Y.Lawful] {F L : Ptr} {q : Option Ptr} {b : BlockId}
    (hb : F.block = some b) (hl : 0 < Y.link.toNat) : Mutable b (Y.Ends CI F L q) := fun m r rF hh h => by
  obtain ⟨_, _, R, h⟩ := NodeLayout.ends_first h
  exact (Mutable.wholeAt hb hl).of_within (fun _ h => ⟨R, h⟩) m r rF hh h

@[fsym_provider] theorem _root_.Zig.Mutable.ends_last [Y.Lawful] {F L : Ptr} {q : Option Ptr} {b : BlockId}
    (hb : L.block = some b) (hl : 0 < Y.link.toNat) : Mutable b (Y.Ends CI F L q) := fun m r rF hh h => by
  obtain ⟨_, _, h⟩ := NodeLayout.ends_last.mp h
  exact (Mutable.wholeAt hb hl).of_within (fun _ h => ⟨_, h⟩) m r rF hh h

/-- **The ends are not at an owned word** (`facts_wholeAt_wpts`). -/
@[fsym_facts] theorem facts_ends_wpts [Y.Lawful] {F L M : Ptr} {q : Option Ptr} {v : BitVec 64} {b : BlockId}
    (hb : M.block = some b) (hl : 0 < Y.link.toNat) : Auto.AtomFacts (Y.Ends CI F L q ⋆ wpts M v)
      ((F.block = some b → F.off ≠ M.off) ∧ (L.block = some b → L.off ≠ M.off)) := fun r h => by
  have key : ∀ N nd nxt R, ((Y.WholeAt CI N nd nxt ⋆ R) ⋆ wpts M v) r → N.block = some b → N.off ≠ M.off := fun N nd nxt R h => by
    obtain ⟨_, _, -, -, h, -⟩ := of_eq (Q := (Y.WholeAt CI N nd nxt ⋆ wpts M v) ⋆ R) (by ac_rfl) h
    exact facts_wholeAt_wpts hb hl _ h
  obtain ⟨r₁, r₂, hd, e, h1, h2⟩ := h
  obtain ⟨_, _, _, h3⟩ := ends_first h1
  obtain ⟨_, _, h4⟩ := ends_last.mp h1
  exact ⟨key _ _ _ _ ⟨r₁, r₂, hd, e, h3, h2⟩, key _ _ _ _ ⟨r₁, r₂, hd, e, h4, h2⟩⟩

/-- A list's part, linked to the next one. -/
theorem ends_join {F L G M : Ptr} {q : Option Ptr} {r : Res} (h : (Y.Ends CI F L (some G) ⋆ Y.Ends CI G M q) r) :
    Y.Ends CI F M q r := by
  obtain ⟨ns, h⟩ := sep_ex.mp h
  obtain ⟨-, h⟩ := sep_lift.mp (sep_assoc h)
  obtain ⟨ms, h⟩ := sep_exR h
  obtain ⟨hM, h⟩ := sep_lift.mp (of_eq (Q := ⟪lastN ms = some M⟫ ⋆ (listSeg (Y.WholeAt CI) (some F) (some G) ns ⋆
    listSeg (Y.WholeAt CI) (some G) q ms)) (by ac_rfl) h)
  refine ⟨ns ++ ms, sep_lift.mpr ⟨?_, by rw [listSeg_append]; exact ⟨some G, h⟩⟩⟩
  rcases ms.eq_nil_or_concat with rfl | ⟨m, z, rfl⟩
  · cases hM
  · rw [List.concat_eq_append] at hM ⊢
    rw [← List.append_assoc, lastN_snoc]
    rwa [lastN_snoc] at hM

variable (Y CI) in
/-- The nodes of a list from `F` up to the node at `B`: none, or a list whose last node, `p`, is linked to `B`. -/
def Before (F B : Ptr) : Option Ptr → FAssn
  | none => ⟪F = B⟫
  | some p => Y.Ends CI F p (some B)

variable (Y CI) in
/-- The nodes of a list from `x` to its end: none, or a list whose last node is `z`. -/
def After (x : Option Ptr) : Option Ptr → FAssn
  | none => ⟪x = none⟫
  | some z => FAssn.ex fun G => ⟪x = some G⟫ ⋆ Y.Ends CI G z none

/-- A segment to a node by its ends. -/
theorem seg_before {F B : Ptr} {ns : List ChildNode} {r : Res} (h : listSeg (Y.WholeAt CI) (some F) (some B) ns r) :
    Y.Before CI F B (lastN ns) r := by
  cases hL : lastN ns with
  | none =>
    obtain rfl : ns = [] := by simpa [lastN] using hL
    exact ⟨Option.some.inj h.1, h.2⟩
  | some p => exact ⟨ns, sep_lift.mpr ⟨hL, h⟩⟩

/-- A segment to the list's end by its ends. -/
theorem seg_after {x : Option Ptr} {ns : List ChildNode} {r : Res} (h : listSeg (Y.WholeAt CI) x none ns r) :
    Y.After CI x (lastN ns) r := by
  cases hL : lastN ns with
  | none =>
    obtain rfl : ns = [] := by simpa [lastN] using hL
    exact h
  | some z =>
    cases x with
    | none => cases ns with
      | nil => cases hL
      | cons nd ns => obtain ⟨p, _, h⟩ := h; cases (sep_lift.mp h).1
    | some G => exact ⟨G, sep_lift.mpr ⟨rfl, ns, sep_lift.mpr ⟨hL, h⟩⟩⟩

/-- A list with a capacity (`ChainC`) as a segment, for a walk of it. -/
theorem chainC_seg {x : Option Ptr} {c : Nat} {r : Res} (h : Y.ChainC CI x c r) :
    (FAssn.ex fun ns => listSeg (Y.WholeAt CI) x none ns) r := by
  obtain ⟨ns, h⟩ := h
  have h := (sep_lift.mp h).2
  rw [chain_seg] at h
  exact ⟨ns, h⟩

/-- **The capacity of a segment to the list's end and a header fit in `2 ^ 63`** (`chain_cap_le`). -/
@[fsym_facts] theorem facts_cap [Y.Lawful] (hh : Y.hdr ≤ 2 ^ 63) {ns : List ChildNode} {x : Option Ptr} :
    MemFacts (listSeg (Y.WholeAt CI) x none ns) (Y.cap ns + Y.hdr ≤ 2 ^ 63) :=
  chain_seg ▸ chain_cap_le hh

variable (Y CI) in
/-- **A list with a chosen node**: the nodes before the node `nd` at `B` (the last of them `p`), that node, open,
and the nodes after it (the last of them `z`). -/
def Found (F B : Ptr) (nd : ChildNode) (p z nxt : Option Ptr) : FAssn :=
  Y.Before CI F B p ⋆ (Y.NodeAt CI B nd nxt ⋆ Y.After CI nxt z)

/-- The list with the chosen node by its ends: the last node is `z`, or the chosen one if there is none after it. -/
theorem found_ends {F B L : Ptr} {nd : ChildNode} {p z nxt : Option Ptr} {r : Res} (hL : z.or (some nd.N) = some L)
    (h : Y.Found CI F B nd p z nxt r) : Y.Ends CI F L none r := by
  obtain rfl : nd.N = B := by obtain ⟨_, _, -, -, -, ⟨_, _, -, -, h, -⟩⟩ := h; exact wholeAt_N _ h
  have h : (Y.Before CI F nd.N p ⋆ Y.Ends CI nd.N L none) r := by
    refine sep_mono_right (fun _ h => ?_) h
    have hw : ∀ {x r}, Y.WholeAt CI nd.N nd x r → Y.Ends CI nd.N nd.N x r := fun h =>
      ends_last.mpr ⟨[], _, sep_comm (sep_lift.mpr ⟨rfl, h⟩)⟩
    cases z with
    | none =>
      obtain ⟨rfl, h'⟩ := sep_lift.mp (sep_comm h)
      cases hL
      exact hw h'
    | some z =>
      obtain ⟨G, h⟩ := sep_exR h
      obtain ⟨rfl, h'⟩ := sep_lift.mp (of_eq (Q := ⟪nxt = some G⟫ ⋆ (Y.WholeAt CI nd.N nd nxt ⋆
        Y.Ends CI G z none)) (by rw [show Y.WholeAt CI nd.N = Y.NodeAt CI nd.N from rfl]; ac_rfl) h)
      cases hL
      exact ends_join (sep_mono_left (fun _ => hw) h')
  cases p with
  | none =>
    obtain ⟨e, h'⟩ := sep_lift.mp h
    exact e ▸ h'
  | some p => exact ends_join h

/-- **A store of a whole node's link**, for every layout. -/
theorem wholeAt_storeNext (N : Ptr) (nd : ChildNode) (q x : Option Ptr) :
    FTTotalTriple (Y.WholeAt CI N nd q) (Zig.store (α := Option Ptr) 8 (N.add Y.link) x) (fun _ => Y.WholeAt CI N nd x) := by
  refine FTTotalTriple.ex fun i => FTTotalTriple.ex fun buf => FTTotalTriple.lift fun hf => ?_
  obtain ⟨rfl, -, -⟩ := id hf
  let RG := fun v : Option Ptr => up (regionIn (nd.N.add Y.link) nd.A nd.S nd.K 8 (Enc.encode v))
  let R := Y.words nd.N nd.sz i ⋆ ((CI.ntok nd.N nd.sz Y.lg nd.A nd.S nd.K nd.q ⋆ pshare nd.N nd.q (nd.N.off.toNat + nd.sz) CI.tag) ⋆
    (up (regionIn (nd.N.add Y.hdr) nd.A nd.S nd.K 1 buf) ⋆ pclaim nd.N nd.N.off.toNat (nd.N.off.toNat + nd.sz) CI.tag))
  have hs : ∀ v : Option Ptr, (Enc.encode v).size = 8 := fun v => LawfulEnc.size_encode _
  have ht : FTTotalTriple (RG q) (Zig.store (α := Option Ptr) 8 (nd.N.add Y.link) x) (fun _ => RG x) := by
    refine FTTotalTriple.conseq (P := ⟪(nd.A + (nd.N.add Y.link).off.toNat) % 8 = 0⟫ ⋆ RG q) (Q := fun _ => RG x)
      (FTTotalTriple.lift fun hA => ?_) (fun _ h => sep_lift.mpr ⟨?_, h⟩) fun _ _ h => h
    · refine FTTotalTriple.ofSeq ((FTotalTriple.region_storeAll x (by decide) hA).conseq
        (fun _ h => ⟨_, sep_lift.mpr ⟨hs q, h⟩⟩) fun _ _ h => h) (ThreadLocal.store ?_)
      exact OwnsPtr.regionIn_in rfl (Int.le_refl _) (by rw [hs, hs]; omega)
    · exact h.1.1
  refine (ht.frame (R := R)).conseq (fun _ h => of_eq (by simp only [RG, R]; ac_rfl) h) fun _ _ h =>
    ⟨i, buf, sep_lift.mpr ⟨hf, of_eq (by simp only [RG, R]; ac_rfl) h⟩⟩

/-- **A store of a list's last link**, for every layout. -/
theorem ends_storeNext (F L : Ptr) (q x : Option Ptr) :
    FTTotalTriple (Y.Ends CI F L q) (Zig.store (α := Option Ptr) 8 (L.add Y.link) x) (fun _ => Y.Ends CI F L x) :=
  FTTotalTriple.conseq (P := FAssn.ex fun m : List ChildNode => FAssn.ex fun z : ChildNode =>
      Y.WholeAt CI L z q ⋆ listSeg (Y.WholeAt CI) (some F) (some L) m)
    (FTTotalTriple.ex fun m => FTTotalTriple.ex fun z => ((wholeAt_storeNext L z q x).frame).conseq (fun _ h => h)
      fun _ _ h => ends_last.mpr ⟨m, z, h⟩) (fun _ h => ends_last.mp h) fun _ _ h => h

end NodeLayout

end Zig
