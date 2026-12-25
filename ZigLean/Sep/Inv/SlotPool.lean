import ZigLean.Sep.Fsym.AutoClaims
import ZigLean.Sep.Inv.Bump
import ZigLean.Sep.Inv.ListSeg

/-!
# Slot pools: an allocator that cuts its region into slots of one size

A **slot pool** hands out slots of `Z` bytes of one region `N` (`BumpBuf`: any region of any block), each at an
alignment `2 ^ la`. A slot that comes back goes on a free list, which is threaded through the free slots
themselves, so the allocator needs no other memory for it. This module is that state, once for every slot
size, alignment, number of slots, and size of a pointer (`Enc (Option Ptr)`):

* `freshSlots N Z la t c`: the slots from the `c`-th on, which were never handed out;
* `freeSlot N Z la t p v next`: a free slot at `p`: its first bytes hold the link `next`. It is a node of the
  library's lists (`listSeg`), with its own address as the item, so the free list is `listSeg` of the addresses
  of the free slots;
* `slotRest N Z la t p n k A S K`: what the pool keeps of a slot that is out as a grant of `n` bytes: the rest of
  its bytes and half of its share of the block's extent. It is the grant's token, so a grant of another
  allocator has none, and a slot that is out is on no list.

`t` is the tag of the world that the region came from (`none`, or a parent allocator's epoch).

| update | step |
|---|---|
| `slot_cut` | the first fresh slot becomes a grant of any length that it holds |
| `slot_pop` | a free slot becomes a grant |
| `slot_back` | a grant and what the pool kept of its slot are the whole slot again |
| `slot_grow`, `slot_shrink` | a grant changes its length within its slot |

All but `slot_back` are registered (`@[fsym_upd]`), so a walk of a pool's entries names none of them. A `free`
that writes the link into the grant's bytes, of which there may be fewer than the link has, starts from
`slot_back`.

`slotInvAt hdr N Z la P t` is the allocator invariant of the family, for the pool's own memory `hdr c hd` when
`c` slots were cut and the free list starts at `hd`, in the states whose `c` and free list `P` says. An entry is
proved at each exact state, which states the policy; `slotInv` is the same in any state.

Proof-only: not reachable from `ZigLean.lean`.
-/

namespace Zig

open FAssn

/-! ## The state -/

/-- The start of the slot `i` of the region. -/
@[reducible] def BumpBuf.slot (N : BumpBuf) (Z i : Nat) : Ptr := N.ptr.add ((Z * i : Nat) : Int)

/-- `p` is the start of a slot of the region. -/
@[reducible] def BumpBuf.IsSlot (N : BumpBuf) (Z : Nat) (p : Ptr) : Prop :=
  p.block = N.ptr.block ∧ N.ptr.off ≤ p.off ∧ (p.off.toNat - N.ptr.off.toNat) % Z = 0 ∧
    p.off.toNat + Z ≤ N.ptr.off.toNat + N.cap

/-- **A region that can be cut into slots** of `Z` bytes at the alignment `2 ^ la`. -/
structure BumpBuf.Slots (N : BumpBuf) (Z la : Nat) : Prop where
  pos : 0 < Z
  blk : N.ptr.block.isSome
  off : 0 ≤ N.ptr.off
  addr : N.A + (N.ptr.off.toNat + N.cap) < 2 ^ 64
  al : (N.A + N.ptr.off.toNat) % 2 ^ la = 0
  size : Z % 2 ^ la = 0

/-- The whole slot at `p`, with the contents `bs`: its claim and a share of the block's extent up to its end. -/
@[reducible] def slotBytes (N : BumpBuf) (Z la : Nat) (t : STag) (p : Ptr) (bs : Array Byte) (q : Frac) : FAssn :=
  up (regionIn p N.A N.S N.K (2 ^ la) bs) ⋆
    (pshare p q (p.off.toNat + Z) t ⋆ pclaim p p.off.toNat (p.off.toNat + Z) t)

/-- **A free slot** at `p` (module doc). -/
@[reducible] def freeSlot [Enc (Option Ptr)] (N : BumpBuf) (Z la : Nat) (t : STag) (p v : Ptr) (next : Option Ptr) :
    FAssn :=
  FAssn.ex fun bs : Array Byte => FAssn.ex fun q : Frac =>
    ⟪v = p ∧ bs.size = Z ∧ N.IsSlot Z p⟫ ⋆ slotBytes N Z la t p (writeBytes bs 0 (Enc.encode next)) q

/-- **The slots from the `c`-th on**, which were never handed out (module doc). -/
@[fsym_atom] def freshSlots (N : BumpBuf) (Z la : Nat) (t : STag) (c : Nat) : FAssn :=
  FAssn.ex fun bs : Array Byte => FAssn.ex fun q : Frac => ⟪N.Slots Z la ∧ Z * c + bs.size = N.cap⟫ ⋆
    (known N.blk N.A ⋆ (up (regionIn (N.slot Z c) N.A N.S N.K (2 ^ la) bs) ⋆
      (pshare N.ptr q N.fin t ⋆ pclaim N.ptr (N.ptr.off.toNat + Z * c) N.fin t)))

/-- **What the pool keeps of a slot that is out** as a grant of `n` bytes at `p` (module doc). -/
@[fsym_atom] def slotRest (N : BumpBuf) (Z la : Nat) (t : STag) (p : Ptr) (n A S : Nat) (K : BlockKind) : FAssn :=
  FAssn.ex fun bs : Array Byte => FAssn.ex fun q : Frac =>
    ⟪N.IsSlot Z p ∧ 0 ≤ N.ptr.off ∧ (N.A + p.off.toNat) % 2 ^ la = 0 ∧ n + bs.size = Z ∧
        A = N.A ∧ S = N.S ∧ K = N.K⟫ ⋆
      (up (regionIn (p.add (n : Int)) N.A N.S N.K 1 bs) ⋆
        (pshare p q (p.off.toNat + Z) t ⋆ pclaim p (p.off.toNat + n) (p.off.toNat + Z) t))

section Upd

variable {N : BumpBuf} {Z la : Nat} {t : STag} {c c' n len k a A S : Nat} {K : BlockKind} {p : Ptr} {bs : Array Byte}

private theorem ptr_ext {p q : Ptr} (hb : p.block = q.block) (ho : p.off = q.off) : p = q := by
  cases p; cases q; simp_all

/-- Two shares at a pointer, the first raised to the bound of the second (`share_raise`). -/
private theorem pshare_raise {q₁ q₂ : Frac} {k₁ k₂ : Nat} (h : k₁ ≤ k₂) :
    EUpd (pshare p q₁ k₁ t ⋆ pshare p q₂ k₂ t) (pshare p q₁ k₂ t ⋆ pshare p q₂ k₂ t) := by
  refine EUpd.ex fun _ => EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift fun hb => ?_)
  refine EUpd.trans (EUpd.frameL (EUpd.of_imp fun _ h => (pshare_iff hb).mp h)) (EUpd.trans Auto.share_raise ?_)
  rw [Nat.max_eq_right h]
  exact EUpd.of_imp fun _ h => sep_mono (fun _ => (pshare_iff hb).mpr) (fun _ => (pshare_iff hb).mpr) h

private theorem pshare_halves {q : Frac} {e : Nat} :
    EUpd (pshare p q e t) (pshare p q.half e t ⋆ pshare p q.half e t) :=
  EUpd.exAll fun _ => EUpd.lift fun hb => EUpd.trans Auto.share_halves
    (EUpd.of_imp fun _ h => sep_mono (fun _ => (pshare_iff hb).mpr) (fun _ => (pshare_iff hb).mpr) h)

/-- **A whole slot is a grant** of `n` bytes at the alignment `2 ^ k`, and what the pool keeps of it. -/
@[fsym_upd] theorem slot_pop {q : Frac} (hs : N.IsSlot Z p) (h0 : 0 ≤ N.ptr.off) (hz : bs.size = Z)
    (hn : n ≤ Z) (hk : 2 ^ k ≤ 2 ^ la) :
    EUpd (slotBytes N Z la t p bs q)
      (FAssn.ex fun bs : Array Byte => FAssn.ex fun q : Frac => ⟪bs.size = n⟫ ⋆
        (up (regionIn p N.A N.S N.K (2 ^ k) bs) ⋆ (slotRest N Z la t p bs.size N.A N.S N.K ⋆
          (pshare p q (p.off.toNat + bs.size) t ⋆ pclaim p p.off.toNat (p.off.toNat + bs.size) t)))) := by
  have hk : k ≤ la := (Nat.pow_le_pow_iff_right (by decide)).mp hk
  have hb1 : (bs.extract 0 n).size = n := by simp only [Array.size_extract]; omega
  have hb2 : n + (bs.extract n bs.size).size = Z := by simp only [Array.size_extract]; omega
  refine EUpd.withFact (φ := (N.A + p.off.toNat) % 2 ^ la = 0) (fun _ _ _ _ h _ => ?_) fun ha => ?_
  · obtain ⟨_, _, _, _, h, _⟩ := h
    exact h.1.1
  unfold slotBytes
  rw [← pclaim_split (m := p.off.toNat + n) (by omega) (by omega)]
  let R := pclaim p p.off.toNat (p.off.toNat + n) t ⋆ pclaim p (p.off.toNat + n) (p.off.toNat + Z) t
  refine EUpd.trans (EUpd.frame (R := pshare p q (p.off.toNat + Z) t ⋆ R)
    (Auto.up_region_split (k := n) (a' := 1) (by omega) (Nat.mod_one _))) (EUpd.trans (EUpd.frameL
      (EUpd.frame (EUpd.trans pshare_halves (EUpd.frame (EUpd.pweaken (k' := p.off.toNat + n) (by omega))))))
      (EUpd.of_imp fun _ h => ⟨bs.extract 0 n, q.half, sep_lift.mpr ⟨hb1, ?_⟩⟩))
  rw [hb1]
  have h := of_eq (Q := up (regionIn p N.A N.S N.K (2 ^ la) (bs.extract 0 n)) ⋆
    ((up (regionIn (p.add (n : Int)) N.A N.S N.K 1 (bs.extract n bs.size)) ⋆ (pshare p q.half (p.off.toNat + Z) t ⋆
      pclaim p (p.off.toNat + n) (p.off.toNat + Z) t)) ⋆ (pshare p q.half (p.off.toNat + n) t ⋆
        pclaim p p.off.toNat (p.off.toNat + n) t))) (by simp only [R]; ac_rfl) h
  exact sep_mono (fun _ x => up_imp (fun _ y => Region.regionIn_weaken y (Nat.pow_dvd_pow 2 hk)) x)
    (fun _ x => sep_mono_left (fun _ y => ⟨_, _, sep_lift.mpr ⟨⟨hs, h0, ha, hb2, rfl, rfl, rfl⟩, y⟩⟩) x) h

/-- **A grant that comes back is a whole slot again**, with what the pool kept of it. -/
theorem slot_back {q : Frac} :
    EUpd (slotRest N Z la t p bs.size A S K ⋆ (up (regionIn p A S K a bs) ⋆
        (pshare p q (p.off.toNat + bs.size) t ⋆ pclaim p p.off.toNat (p.off.toNat + bs.size) t)))
      (FAssn.ex fun bs : Array Byte => FAssn.ex fun q : Frac => ⟪bs.size = Z ∧ N.IsSlot Z p⟫ ⋆ slotBytes N Z la t p bs q) := by
  refine EUpd.ex fun tl => EUpd.ex fun q' => EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h)
    (EUpd.lift fun ⟨hs, _, ha, hz, hA, hS, hK⟩ => ?_)
  subst hA hS hK
  refine EUpd.trans (EUpd.of_ac (Q := (up (regionIn p N.A N.S N.K a bs) ⋆ up (regionIn (p.add (bs.size : Int)) N.A N.S N.K 1 tl)) ⋆
    ((pshare p q (p.off.toNat + bs.size) t ⋆ pshare p q' (p.off.toNat + Z) t) ⋆
      (pclaim p p.off.toNat (p.off.toNat + bs.size) t ⋆ pclaim p (p.off.toNat + bs.size) (p.off.toNat + Z) t))) (by ac_rfl)) ?_
  rw [pclaim_split (by omega) (by omega)]
  refine EUpd.trans (EUpd.frame (EUpd.trans Auto.up_region_join (Auto.up_region_realign ha))) (EUpd.trans (EUpd.frameL
    (EUpd.frame (pshare_raise (by omega)))) (EUpd.trans (EUpd.of_ac (Q := pshare p q' (p.off.toNat + Z) t ⋆
      slotBytes N Z la t p (bs ++ tl) q) (by simp only [slotBytes]; ac_rfl)) ?_))
  refine EUpd.trans ?_ (EUpd.of_imp fun _ h => ⟨bs ++ tl, q, sep_lift.mpr ⟨⟨by simp only [Array.size_append]; omega, hs⟩, h⟩⟩)
  exact EUpd.ex fun _ => EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift fun _ => EUpd.bshare_drop)

/-- **The first fresh slot is cut** as a grant of `n` bytes at the alignment `2 ^ k`. -/
@[fsym_upd] theorem slot_cut (hb : p.block = N.ptr.block) (ho : p.off = N.ptr.off + ((Z * c : Nat) : Int))
    (hc : Z * c + Z ≤ N.cap) (hc' : c' = c + 1) (hn : n ≤ Z) (hk : 2 ^ k ≤ 2 ^ la) :
    EUpd (freshSlots N Z la t c)
      (freshSlots N Z la t c' ⋆ FAssn.ex fun bs : Array Byte => FAssn.ex fun q : Frac => ⟪bs.size = n⟫ ⋆
        (up (regionIn p N.A N.S N.K (2 ^ k) bs) ⋆ (slotRest N Z la t p bs.size N.A N.S N.K ⋆
          (pshare p q (p.off.toNat + bs.size) t ⋆ pclaim p p.off.toNat (p.off.toNat + bs.size) t)))) := by
  subst hc'
  obtain rfl : p = N.slot Z c := ptr_ext hb ho
  refine EUpd.exAll fun bs => EUpd.exAll fun q => EUpd.lift fun ⟨hN, hz⟩ => ?_
  have h0 := hN.off
  have e : Z * (c + 1) = Z * c + Z := Nat.mul_succ ..
  have hoff : (N.slot Z c).off.toNat = N.ptr.off.toNat + Z * c := by simp only [Ptr.add]; omega
  have hs : N.IsSlot Z (N.slot Z c) := ⟨rfl, by simp only [Ptr.add]; omega,
    by rw [hoff, Nat.add_sub_cancel_left]; exact Nat.mul_mod_right _ _, by omega⟩
  have ha : (N.A + (N.slot Z c).off.toNat + Z) % 2 ^ la = 0 := by
    have h1 := Nat.dvd_of_mod_eq_zero hN.al
    have h2 := Nat.dvd_of_mod_eq_zero hN.size
    rw [hoff, show N.A + (N.ptr.off.toNat + Z * c) + Z = (N.A + N.ptr.off.toNat) + (Z * c + Z) by omega]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add h1 (Nat.dvd_add (Nat.dvd_mul_right_of_dvd h2 _) h2))
  have ep : (N.slot Z c).add (Z : Int) = N.slot Z (c + 1) := ptr_ext rfl (by simp only [Ptr.add]; omega)
  have hb1 : (bs.extract 0 Z).size = Z := by simp only [Array.size_extract]; omega
  have hcl : pclaim N.ptr (N.ptr.off.toNat + Z * c) N.fin t =
      (pclaim (N.slot Z c) (N.slot Z c).off.toNat ((N.slot Z c).off.toNat + Z) t ⋆
        pclaim N.ptr (N.ptr.off.toNat + Z * (c + 1)) N.fin t) := by
    rw [pclaim_rebase (p := N.slot Z c) (p' := N.ptr) rfl, hoff, e, ← Nat.add_assoc,
      pclaim_split (by omega) (by unfold BumpBuf.fin; omega)]
  have hsh : ∀ q e, pshare (N.slot Z c) q e t = pshare N.ptr q e t := fun _ _ => rfl
  refine EUpd.trans (EUpd.frameL (EUpd.trans (EUpd.frame (Auto.up_region_split (k := Z) (a' := 2 ^ la) (by omega) ha))
    (EUpd.frameL (EUpd.frame (EUpd.trans pshare_halves (EUpd.frame
      (EUpd.pweaken (k' := (N.slot Z c).off.toNat + Z) (by unfold BumpBuf.fin; omega)))))))) ?_
  rw [hcl, ep]
  refine EUpd.trans (EUpd.of_ac (Q := (known N.blk N.A ⋆ (up (regionIn (N.slot Z (c + 1)) N.A N.S N.K (2 ^ la) (bs.extract Z bs.size)) ⋆
      (pshare N.ptr q.half N.fin t ⋆ pclaim N.ptr (N.ptr.off.toNat + Z * (c + 1)) N.fin t))) ⋆
    slotBytes N Z la t (N.slot Z c) (bs.extract 0 Z) q.half) (by simp only [slotBytes, hsh]; ac_rfl)) ?_
  exact EUpd.trans (EUpd.frameL (slot_pop hs h0 hb1 hn hk)) (EUpd.of_imp fun _ h => sep_mono_left (fun _ x =>
    ⟨_, _, sep_lift.mpr ⟨⟨hN, by simp only [Array.size_extract]; omega⟩, x⟩⟩) h)

/-- **A grant grows** from `len` to `n` bytes within its slot. -/
@[fsym_upd] theorem slot_grow {q : Frac} (hn : len ≤ n) (hz : n ≤ Z) :
    EUpd (slotRest N Z la t p len A S K ⋆ pshare p q (p.off.toNat + len) t)
      (slotRest N Z la t p n A S K ⋆ (pshare p q (p.off.toNat + n) t ⋆
        FAssn.ex fun tl : Array Byte => ⟪tl.size = n - len⟫ ⋆ (up (regionIn (p.add (len : Int)) A S K 1 tl) ⋆
          pclaim p (p.off.toNat + len) (p.off.toNat + n) t))) := by
  refine EUpd.ex fun bs => EUpd.ex fun q' => EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h)
    (EUpd.lift fun ⟨hs, h0, ha, hsz, hA, hS, hK⟩ => ?_)
  subst hA hS hK
  have hp : 0 ≤ p.off := Int.le_trans h0 hs.2.1
  have ep : (p.add (len : Int)).add ((n - len : Nat) : Int) = p.add (n : Int) := ptr_ext rfl (by simp only [Ptr.add]; omega)
  have hb1 : (bs.extract 0 (n - len)).size = n - len := by simp only [Array.size_extract]; omega
  rw [← pclaim_split (m := p.off.toNat + n) (by omega) (by omega)]
  let R := pclaim p (p.off.toNat + len) (p.off.toNat + n) t ⋆ pclaim p (p.off.toNat + n) (p.off.toNat + Z) t
  refine EUpd.trans (EUpd.of_ac (Q := up (regionIn (p.add (len : Int)) N.A N.S N.K 1 bs) ⋆
    ((pshare p q (p.off.toNat + len) t ⋆ pshare p q' (p.off.toNat + Z) t) ⋆ R)) (by simp only [R]; ac_rfl)) ?_
  refine EUpd.trans (EUpd.frame (Auto.up_region_split (k := n - len) (a' := 1) (by omega) (Nat.mod_one _)))
    (EUpd.trans (EUpd.frameL (EUpd.frame (EUpd.trans (pshare_raise (by omega)) (EUpd.frame
      (EUpd.pweaken (k' := p.off.toNat + n) (by omega)))))) (EUpd.of_imp fun _ h => ?_))
  rw [ep] at h
  have h := of_eq (Q := (up (regionIn (p.add (n : Int)) N.A N.S N.K 1 (bs.extract (n - len) bs.size)) ⋆
      (pshare p q' (p.off.toNat + Z) t ⋆ pclaim p (p.off.toNat + n) (p.off.toNat + Z) t)) ⋆ (pshare p q (p.off.toNat + n) t ⋆
    (up (regionIn (p.add (len : Int)) N.A N.S N.K 1 (bs.extract 0 (n - len))) ⋆
      pclaim p (p.off.toNat + len) (p.off.toNat + n) t))) (by simp only [R]; ac_rfl) h
  exact sep_mono (fun _ x => ⟨_, _, sep_lift.mpr ⟨⟨hs, h0, ha, by simp only [Array.size_extract]; omega, rfl, rfl, rfl⟩, x⟩⟩)
    (fun _ x => sep_mono_right (fun _ y => ⟨_, sep_lift.mpr ⟨hb1, y⟩⟩) x) h

/-- **A grant shrinks** from `len` to `n` bytes: the pool keeps the rest of its slot. -/
@[fsym_upd] theorem slot_shrink {q : Frac} (hn : n ≤ len) :
    EUpd (slotRest N Z la t p len A S K ⋆ ((FAssn.ex fun tl : Array Byte =>
        ⟪tl.size = len - n⟫ ⋆ up (regionIn (p.add (n : Int)) A S K 1 tl)) ⋆
          (pshare p q (p.off.toNat + len) t ⋆ pclaim p (p.off.toNat + n) (p.off.toNat + len) t)))
      (slotRest N Z la t p n A S K ⋆ pshare p q (p.off.toNat + n) t) := by
  refine EUpd.ex fun bs => EUpd.ex fun q' => EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h)
    (EUpd.lift fun ⟨hs, h0, ha, hsz, hA, hS, hK⟩ => ?_)
  subst hA hS hK
  have hp : 0 ≤ p.off := Int.le_trans h0 hs.2.1
  let X := up (regionIn (p.add (len : Int)) N.A N.S N.K 1 bs) ⋆ (pshare p q' (p.off.toNat + Z) t ⋆
    pclaim p (p.off.toNat + len) (p.off.toNat + Z) t)
  let Y := pshare p q (p.off.toNat + len) t ⋆ pclaim p (p.off.toNat + n) (p.off.toNat + len) t
  refine EUpd.trans (EUpd.of_ac (Q := (FAssn.ex fun tl : Array Byte => ⟪tl.size = len - n⟫ ⋆
    up (regionIn (p.add (n : Int)) N.A N.S N.K 1 tl)) ⋆ (X ⋆ Y)) (by simp only [X, Y]; ac_rfl)) ?_
  refine EUpd.ex fun tl => EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift fun hl => ?_)
  have ep : (p.add (len : Int)) = (p.add (n : Int)).add (tl.size : Int) := ptr_ext rfl (by simp only [Ptr.add]; omega)
  refine EUpd.trans (EUpd.of_ac (Q := (up (regionIn (p.add (n : Int)) N.A N.S N.K 1 tl) ⋆
      up (regionIn ((p.add (n : Int)).add (tl.size : Int)) N.A N.S N.K 1 bs)) ⋆ (pshare p q (p.off.toNat + len) t ⋆
    (pshare p q' (p.off.toNat + Z) t ⋆ (pclaim p (p.off.toNat + n) (p.off.toNat + len) t ⋆
      pclaim p (p.off.toNat + len) (p.off.toNat + Z) t)))) (by simp only [X, Y, ep]; ac_rfl)) ?_
  rw [pclaim_split (by omega) (by omega)]
  refine EUpd.trans (EUpd.frame Auto.up_region_join) (EUpd.trans (EUpd.frameL (EUpd.frame
    (EUpd.pweaken (k' := p.off.toNat + n) (by omega)))) (EUpd.of_imp fun _ h => ?_))
  have h := of_eq (Q := (up (regionIn (p.add (n : Int)) N.A N.S N.K 1 (tl ++ bs)) ⋆ (pshare p q' (p.off.toNat + Z) t ⋆
    pclaim p (p.off.toNat + n) (p.off.toNat + Z) t)) ⋆ pshare p q (p.off.toNat + n) t) (by ac_rfl) h
  exact sep_mono_left (fun _ x => ⟨_, _, sep_lift.mpr ⟨⟨hs, h0, ha, by simp only [Array.size_append]; omega, rfl, rfl,
    rfl⟩, x⟩⟩) h

/-- **A new pool**: a free region of a held block, with its claim in the world `t`, whose slots are all fresh. -/
theorem slot_start {b : BlockId} {q : Frac} (hN : N.Slots Z la) (hb : N.ptr.block = some b) (hs : bs.size = N.cap) :
    EUpd (known b N.A ⋆ (pshare N.ptr q N.fin t ⋆ (up (regionIn N.ptr N.A N.S N.K a bs) ⋆
        pclaim N.ptr N.ptr.off.toNat N.fin t))) (freshSlots N Z la t 0) := by
  obtain rfl : N.blk = b := by simp only [BumpBuf.blk, hb, Option.getD_some]
  have e0 : N.slot Z 0 = N.ptr := ptr_ext rfl (by simp only [Ptr.add]; omega)
  refine EUpd.trans (EUpd.frameL (EUpd.frameL (EUpd.frame (Auto.up_region_realign hN.al)))) (EUpd.of_imp fun _ h =>
    ⟨bs, q, sep_lift.mpr ⟨⟨hN, by omega⟩, ?_⟩⟩)
  rw [e0, Nat.mul_zero, Nat.add_zero]
  exact of_eq (by ac_rfl) h

/-! ## What `fsym` reads from the atoms -/

/-- The fresh slots lie in a block below the address space's end. -/
@[fsym_facts] theorem Auto.facts_freshSlots : Auto.AtomFacts (freshSlots N Z la t c)
    ((∃ b, N.ptr.block = some b) ∧ 0 ≤ N.ptr.off ∧ Z * c ≤ N.cap ∧ N.A + (N.ptr.off.toNat + N.cap) < 2 ^ 64 ∧
      (N.A + N.ptr.off.toNat) % 2 ^ la = 0) := fun _ ⟨_, _, h⟩ =>
  let ⟨hN, hz⟩ := (sep_lift.mp h).1
  ⟨Option.isSome_iff_exists.mp hN.blk, hN.off, by omega, hN.addr, hN.al⟩

/-- A grant that is out is within a slot of the region, and has the region's labels. -/
@[fsym_facts] theorem Auto.facts_slotRest : Auto.AtomFacts (slotRest N Z la t p n A S K)
    (N.IsSlot Z p ∧ 0 ≤ N.ptr.off ∧ (N.A + p.off.toNat) % 2 ^ la = 0 ∧ n ≤ Z ∧ A = N.A ∧ S = N.S ∧ K = N.K) :=
  fun _ ⟨_, _, h⟩ =>
    let ⟨hs, h0, ha, hz, hl⟩ := (sep_lift.mp h).1
    ⟨hs, h0, ha, by omega, hl⟩

/-- **Memory that is owned next to the fresh slots is none of them**: it lies below the first or after the last. -/
@[fsym_facts] theorem MemFacts.freshSlots_region :
    MemFacts (freshSlots N Z la t c ⋆ up (regionIn p A S K a bs)) (bs.size = 0 ∨ N.cap = Z * c ∨
      A + p.off.toNat + bs.size ≤ N.A + (N.ptr.off.toNat + Z * c) ∨ N.A + (N.ptr.off.toNat + N.cap) ≤ A + p.off.toNat) := by
  intro m r rF hh h hs
  obtain ⟨fr, h⟩ := sep_ex.mp h
  obtain ⟨q, h⟩ := sep_ex.mp h
  obtain ⟨⟨hN, hz⟩, h⟩ := sep_lift.mp (sep_assoc h)
  have h0 := hN.off
  have h := of_eq (Q := (up (regionIn (N.slot Z c) N.A N.S N.K (2 ^ la) fr) ⋆ up (regionIn p A S K a bs)) ⋆
    (known N.blk N.A ⋆ (pshare N.ptr q N.fin t ⋆ pclaim N.ptr (N.ptr.off.toNat + Z * c) N.fin t))) (by ac_rfl) h
  have hf := MemFacts.regions_apart.sepL m r rF hh h hs
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, ⟨_, _, _, _, hp, _⟩, _⟩, _⟩ := h
  simp only [Ptr.add] at hf
  omega

/-- The region's block has its address. -/
@[fsym_provider] theorem AddrOf.freshSlots {b : BlockId} (hb : N.ptr.block = some b) :
    AddrOf b N.A (Zig.freshSlots N Z la t c) := fun m r rF hh ⟨_, _, h⟩ => by
  obtain rfl : N.blk = b := by simp only [BumpBuf.blk, hb, Option.getD_some]
  exact AddrOf.known.sepL m r rF hh (sep_lift.mp h).2

/-- The region's block reaches the region's end, when the region's world is active. -/
@[fsym_provider] theorem Reaches.freshSlots {b : BlockId} {P : FAssn} (hb : N.ptr.block = some b)
    (hw : Within (Zig.freshSlots N Z la t c) P) (ha : Active t P) :
    Reaches b (N.ptr.off.toNat + N.cap) P := fun m r rF hh hp => by
  obtain ⟨R, h⟩ := hw r hp
  obtain ⟨_, h⟩ := sep_ex.mp h
  obtain ⟨_, h⟩ := sep_ex.mp h
  have h := (sep_lift.mp (sep_assoc h)).2
  obtain ⟨blk, h1, -, h2, -⟩ := hh.pshareW
    (Within.sepL (Within.sepR (Within.sepR (Within.sepL (Within.refl _))))) h hb (ha r hp)
  exact ⟨blk, h1, h2⟩

end Upd

/-! ## The allocator invariant -/

/-- **A slot pool** in the states that `P` says: `P c fs` for `c` slots that were cut and the addresses `fs` of the
free ones, the first one to be handed out next first. `hdr c hd` is the pool's own memory then, with the free list's
head `hd`; it witnesses the region's world `t` as active (automatic for a region of the root world). A pool
accepts every request, and refuses those that no slot fits. -/
def slotInvAt [Enc (Option Ptr)] (hdr : Nat → Option Ptr → FAssn) (N : BumpBuf) (Z la : Nat)
    (P : Nat → List Ptr → Prop) (t : STag := none)
    (hact : ∀ c hd r, hdr c hd r → Act r.gh.ls t := by intro _ _ _ _; exact Act.root) : FAllocInv where
  own := FAssn.ex fun c : Nat => FAssn.ex fun hd : Option Ptr => FAssn.ex fun fs : List Ptr => ⟪P c fs⟫ ⋆
    (hdr c hd ⋆ (listSeg (freeSlot N Z la t) hd none fs ⋆ freshSlots N Z la t c))
  tok p n _ A S K _ _ := slotRest N Z la t p n A S K
  tag := t
  act := fun _ ⟨c, hd, _, h⟩ => by
    obtain ⟨r₁, r₂, -, rfl, h1, -⟩ := (sep_lift.mp h).2
    exact (hact c hd r₁ h1).mono (Ghost.ls_add _ _)

/-- **A slot pool** in any state. -/
abbrev slotInv [Enc (Option Ptr)] (hdr : Nat → Option Ptr → FAssn) (N : BumpBuf) (Z la : Nat) (t : STag := none)
    (hact : ∀ c hd r, hdr c hd r → Act r.gh.ls t := by intro _ _ _ _; exact Act.root) : FAllocInv :=
  slotInvAt hdr N Z la (fun _ _ => True) t hact

private theorem junk_join {r : Res} (h : (Junk ⋆ Junk) r) : Junk r :=
  have ⟨_, h⟩ := sep_ex.mp h
  junk_absorb h

private theorem junk_of_bytes {X : Assn} {p p' : Ptr} {q : Frac} {t : STag} {e lo hi : Nat} :
    EUpd (up X ⋆ (pshare p q e t ⋆ pclaim p' lo hi t)) Junk := by
  refine EUpd.trans (EUpd.of_ac (Q := pshare p q e t ⋆ (pclaim p' lo hi t ⋆ up X)) (by ac_rfl)) (EUpd.trans
    (EUpd.ex fun _ => EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift fun _ => EUpd.bshare_drop))
    (EUpd.trans pclaim_drop (EUpd.of_imp fun _ h => junk_absorb (sep_mono_right (fun _ => junk_emp)
      (Zig.sep_emp.mpr h)))))

section Exact

variable [Enc (Option Ptr)] {hdr : Nat → Option Ptr → FAssn} {N : BumpBuf} {Z la : Nat} {t : STag}
  {hact : ∀ c hd r, hdr c hd r → Act r.gh.ls t}

/-- The states `P` are states of the pool. -/
theorem slotInvAt.any {P : Nat → List Ptr → Prop} {r : Res} (h : (slotInvAt hdr N Z la P t hact).own r) :
    (slotInv hdr N Z la t hact).own r :=
  have ⟨c, hd, fs, h⟩ := h
  ⟨c, hd, fs, sep_mono_left (fun _ x => ⟨trivial, x.2⟩) h⟩

/-- **An entry's triple at every state is its triple over the invariant**, when each state it leaves is one. -/
theorem FTTotalTriple.slot_any {α : Type} {x : MemM α} {R : FAssn} {Q' : Nat → List Ptr → α → FAssn} {Q : α → FAssn}
    (h : ∀ c fs, FTTotalTriple ((slotInvAt hdr N Z la (fun d gs => d = c ∧ gs = fs) t hact).own ⋆ R) x (Q' c fs))
    (hQ : ∀ c fs a r, Q' c fs a r → Q a r) : FTTotalTriple ((slotInv hdr N Z la t hact).own ⋆ R) x Q := by
  refine FTTotalTriple.conseq (P := FAssn.ex fun c => FAssn.ex fun fs =>
    (slotInvAt hdr N Z la (fun d gs => d = c ∧ gs = fs) t hact).own ⋆ R)
    (FTTotalTriple.ex fun c => FTTotalTriple.ex fun fs => (h c fs).conseq (fun _ h => h) (hQ c fs))
    (fun _ ⟨r₁, r₂, hc, e, ⟨c, hd, fs, h1⟩, h2⟩ => ?_) fun _ _ h => h
  exact ⟨c, fs, r₁, r₂, hc, e, ⟨c, hd, fs, sep_mono_left (fun _ x => ⟨⟨rfl, rfl⟩, x.2⟩) h1⟩, h2⟩

/-- **A grant that comes back is a whole slot** (`slot_back` over the contract's `granted`): the start of the walk
of a `free`. -/
theorem slotInv.granted_back {P : Nat → List Ptr → Prop} {p : Ptr} {k : Nat} {φ : Frac} {bs : Array Byte} :
    EUpd ((slotInvAt hdr N Z la P t hact).granted p k φ bs) (FAssn.ex fun bs : Array Byte => FAssn.ex fun q : Frac =>
      ⟪bs.size = Z ∧ N.IsSlot Z p⟫ ⋆ slotBytes N Z la t p bs q) :=
  EUpd.exAll fun _ => EUpd.exAll fun _ => EUpd.exAll fun _ => EUpd.exAll fun _ =>
    EUpd.trans (EUpd.of_ac (by simp only [slotInvAt]; ac_rfl)) slot_back

/-- **A new pool**, exactly: its memory over a free region of a held block, no slot cut and none free. -/
theorem slotInv_start {b : BlockId} {q : Frac} {a : Nat} {bs : Array Byte} (hN : N.Slots Z la)
    (hb : N.ptr.block = some b) (hs : bs.size = N.cap) :
    EUpd (hdr 0 none ⋆ (known b N.A ⋆ (pshare N.ptr q N.fin t ⋆ (up (regionIn N.ptr N.A N.S N.K a bs) ⋆
        pclaim N.ptr N.ptr.off.toNat N.fin t))))
      (slotInvAt hdr N Z la (fun c fs => c = 0 ∧ fs = []) t hact).own :=
  EUpd.trans (EUpd.frameL (slot_start hN hb hs)) (EUpd.of_imp fun _ h => ⟨0, none, [], sep_lift.mpr ⟨⟨rfl, rfl⟩,
    sep_mono_right (fun _ x => sep_lift.mpr ⟨rfl, x⟩) h⟩⟩)

/-- **Creation** (`FAllocInv.creationPost`): the state of a pool is all that a request needs. -/
theorem slotInv_create : EUpd (slotInv hdr N Z la t hact).own (slotInv hdr N Z la t hact).creationPost :=
  EUpd.trans (EUpd.of_imp fun _ => Zig.sep_emp.mpr)
    (FAllocInv.creationPost_intro _ Frac.one (by decide) ⟨1, 0, by decide, by decide, trivial⟩)

/-! ### The end of a pool -/

private theorem junk_of_free {tl : Option Ptr} : ∀ (fs : List Ptr) (hd : Option Ptr),
    EUpd (listSeg (freeSlot N Z la t) hd tl fs) Junk
  | [], _ => EUpd.of_imp fun _ h => junk_emp ((sep_lift.mp (Zig.sep_emp.mpr h)).2)
  | _ :: fs, _ => EUpd.exAll fun _ => EUpd.exAll fun q => EUpd.lift fun _ => EUpd.trans (EUpd.frameL (junk_of_free fs q))
      (EUpd.ex fun _ => EUpd.trans (EUpd.of_imp fun _ h => h) (EUpd.ex fun _ => EUpd.trans (EUpd.of_imp fun _ h =>
        sep_assoc h) (EUpd.lift fun _ => EUpd.trans (EUpd.frame junk_of_bytes) (EUpd.of_imp fun _ => junk_join))))

/-- **A program that ends gives up the pool** with its slots, when it gives up the pool's own memory. -/
theorem slotInvAt.junk {P : Nat → List Ptr → Prop} (h : ∀ c hd, EUpd (hdr c hd) Junk) :
    EUpd (slotInvAt hdr N Z la P t hact).own Junk := by
  refine EUpd.exAll fun c => EUpd.exAll fun hd => EUpd.exAll fun fs => EUpd.lift fun _ => ?_
  refine EUpd.trans (EUpd.frame (h c hd)) (EUpd.trans (EUpd.frameL (EUpd.trans (EUpd.frame (junk_of_free fs hd))
    (EUpd.trans (EUpd.frameL ?_) (EUpd.of_imp fun _ => junk_join)))) (EUpd.of_imp fun _ => junk_join))
  exact EUpd.exAll fun _ => EUpd.exAll fun _ => EUpd.lift fun _ => EUpd.trans Auto.known_drop junk_of_bytes

end Exact

end Zig
