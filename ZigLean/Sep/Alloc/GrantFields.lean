import ZigLean.Sep.Core.Const
import ZigLean.Sep.Mem.Struct
import ZigLean.Sep.Alloc.AllocSpec
import ZigLean.Sep.Alloc.Reclaim
import ZigLean.Sep.Fsym.AutoRules

/-!
# A granted struct through its fields

A program that allocates a struct `T` (`create(T)`) owns a grant of `Enc.size T` bytes
(`FAllocInv.granted`), and uses it through the struct's fields. Both are stated here once for every
struct that the translator writes (`Enc.IsRecord`), at any field order, with any padding and with
structs inside it:

* `FAllocInv.grantedAs I p k φ v`: a grant whose bytes hold the fields of the value `v : T`;
* `ptsFields p v ⋆ I.fieldsRest T k φ p`: the same grant as the struct's fields, each at the offset
  that the translation gives (`ptsFields`), and the rest of the grant: what is known of its block,
  the bytes of no field, the allocator's token, and the grant's extent share and claim.

`EUpd.fields_of_grantedAs` and `EUpd.grantedAs_of_fields` convert between them. What an instance
gives is `Enc.IsRecord.Fits T k`, facts on its offsets that `decide` closes: the fields lie in the
struct without overlap, and each is aligned in a grant at alignment `2 ^ k`.

A field's `pts` hides its cells' labels (block address, size, kind), which the token names. The rest
keeps them as knowledge of the block (`blockLabels`: `known` and `knownKind`; the size is a label
that `EUpd.relabel` changes), so the way back holds for every layout, without padding too. Without
that knowledge it does not (`tests/roadmap/sep-full/GrantLabelsCX.lean`). The knowledge is a step in
the memory, so both ways are updates (`EUpd`).
-/

namespace Zig

open FAssn

/-! ## Some cells of a region -/

/-- `h` owns the bytes `f i` at the offsets `i` from `p` with `P i`, in a block with address `A`,
size `S` and kind `K` (`bytesAt` for bytes that are not consecutive). -/
def bytesOn (p : Ptr) (A S : Nat) (K : BlockKind) (f : Nat → Byte) (P : Nat → Bool) : Assn := fun h =>
  ∃ b, p.block = some b ∧ 0 ≤ p.off ∧ ∀ l : Loc, h l =
    if l.1 = b ∧ p.off.toNat ≤ l.2 ∧ P (l.2 - p.off.toNat) = true
    then some ⟨f (l.2 - p.off.toNat), A, S, K⟩ else none

/-- The offsets of the ranges `rs` (`(offset, size)`). -/
def inRanges (rs : List (Nat × Nat)) (i : Nat) : Bool :=
  rs.any fun r => decide (r.1 ≤ i) && decide (i < r.1 + r.2)

/-- The `n` bytes of `f` from `o`. -/
def bytesFrom (f : Nat → Byte) (o n : Nat) : Array Byte := Array.ofFn (n := n) fun i => f (o + i)

@[simp] theorem bytesFrom_size {f : Nat → Byte} {o n : Nat} : (bytesFrom f o n).size = n :=
  Array.size_ofFn

theorem bytesFrom_congr {f g : Nat → Byte} {o n : Nat} (h : ∀ i, o ≤ i → i < o + n → f i = g i) :
    bytesFrom f o n = bytesFrom g o n := by
  unfold bytesFrom
  exact congrArg Array.ofFn (funext fun i => h _ (by omega) (by omega))

theorem bytesFrom_extract {f : Nat → Byte} {N o n : Nat} (h : o + n ≤ N) :
    (bytesFrom f 0 N).extract o (o + n) = bytesFrom f o n := by
  apply Array.ext
  · simp; omega
  · intro i h1 h2; simp [bytesFrom]

theorem bytesFrom_getElem! (bs : Array Byte) : bytesFrom (bs[·]!) 0 bs.size = bs := by
  apply Array.ext
  · simp
  · intro i h1 h2; simp [bytesFrom]

section Cells

variable {p : Ptr} {A S : Nat} {K : BlockKind} {f g : Nat → Byte} {P Q R : Nat → Bool} {h : Heap}

theorem bytesOn_congr (hf : ∀ i, P i = true → f i = g i) (hP : ∀ i, P i = Q i)
    (hc : bytesOn p A S K f P h) : bytesOn p A S K g Q h := by
  obtain rfl : P = Q := funext hP
  obtain ⟨b, hb, h0, hl⟩ := hc
  refine ⟨b, hb, h0, fun l => ?_⟩
  rw [hl]
  split
  · rename_i hi; rw [hf _ hi.2.2]
  · rfl

/-- Consecutive cells are owned bytes, `o` bytes after `p`. -/
theorem bytesAt_iff_bytesOn {o n : Nat} (h0 : 0 ≤ p.off) :
    bytesAt (p.add o) A S K (bytesFrom f o n) h ↔ bytesOn p A S K f (inRanges [(o, n)]) h := by
  have ho : (p.add o).off.toNat = p.off.toNat + o := by simp [Ptr.add]; omega
  have hl (b : BlockId) (l : Loc) :
      (if l.1 = b ∧ (p.add o).off.toNat ≤ l.2 ∧ l.2 < (p.add o).off.toNat + (bytesFrom f o n).size
        then some (⟨(bytesFrom f o n)[l.2 - (p.add o).off.toNat]!, A, S, K⟩ : Cell) else none) =
      if l.1 = b ∧ p.off.toNat ≤ l.2 ∧ inRanges [(o, n)] (l.2 - p.off.toNat) = true
        then some ⟨f (l.2 - p.off.toNat), A, S, K⟩ else none := by
    rw [ho]
    simp only [bytesFrom_size, inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases hc : l.1 = b ∧ p.off.toNat + o ≤ l.2 ∧ l.2 < p.off.toNat + o + n
    · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, by omega, by omega, by omega⟩]
      have hi : l.2 - (p.off.toNat + o) < n := by omega
      congr 2
      rw [getElem!_pos _ _ (by simpa using hi)]
      simp only [bytesFrom, Array.getElem_ofFn]
      congr 1; omega
    · rw [ite_eq_right hc, ite_eq_right fun hd => hc ⟨hd.1, by omega, by omega⟩]
  constructor
  · rintro ⟨b, hb, -, hh⟩
    exact ⟨b, hb, h0, fun l => (hh l).trans (hl b l)⟩
  · rintro ⟨b, hb, -, hh⟩
    exact ⟨b, hb, by simp [Ptr.add]; omega, fun l => (hh l).trans (hl b l).symm⟩

theorem bytesOn_split (hP : ∀ i, P i = (Q i || R i)) (hd : ∀ i, Q i = true → R i = false)
    (hc : bytesOn p A S K f P h) : (bytesOn p A S K f Q ∗ bytesOn p A S K f R) h := by
  obtain ⟨b, hb, h0, hl⟩ := hc
  refine ⟨fun l => if l.1 = b ∧ p.off.toNat ≤ l.2 ∧ Q (l.2 - p.off.toNat) = true
      then some ⟨f (l.2 - p.off.toNat), A, S, K⟩ else none,
    fun l => if l.1 = b ∧ p.off.toNat ≤ l.2 ∧ R (l.2 - p.off.toNat) = true
      then some ⟨f (l.2 - p.off.toNat), A, S, K⟩ else none, fun l => ?_, funext fun l => ?_,
    ⟨b, hb, h0, fun _ => rfl⟩, ⟨b, hb, h0, fun _ => rfl⟩⟩
  · by_cases hq : l.1 = b ∧ p.off.toNat ≤ l.2 ∧ Q (l.2 - p.off.toNat) = true
    · exact .inr (ite_eq_right fun hr => by rw [hd _ hq.2.2] at hr; exact Bool.noConfusion hr.2.2)
    · exact .inl (ite_eq_right hq)
  · rw [hl, hP]
    show _ = Option.or (if _ then _ else _) (if _ then _ else _)
    by_cases h1 : l.1 = b ∧ p.off.toNat ≤ l.2
    · generalize Q (l.2 - p.off.toNat) = x, R (l.2 - p.off.toNat) = y
      cases x <;> cases y <;> simp [h1]
    · have h2 (x : Prop) : ¬ (l.1 = b ∧ p.off.toNat ≤ l.2 ∧ x) := fun h => h1 ⟨h.1, h.2.1⟩
      rw [ite_eq_right (h2 _), ite_eq_right (h2 _), ite_eq_right (h2 _)]; rfl

/-- Two sets of cells with the same labels are one, with the bytes of each. -/
theorem bytesOn_join (hc : (bytesOn p A S K f Q ∗ bytesOn p A S K g R) h) :
    bytesOn p A S K (fun i => if Q i then f i else g i) (fun i => Q i || R i) h := by
  obtain ⟨h₁, h₂, -, rfl, ⟨b, hb, h0, hl⟩, ⟨b', hb', -, hl'⟩⟩ := hc
  rw [hb] at hb'; cases hb'
  refine ⟨b, hb, h0, fun l => ?_⟩
  show Option.or _ _ = _
  rw [hl, hl']
  by_cases h1 : l.1 = b ∧ p.off.toNat ≤ l.2
  · cases hq : Q (l.2 - p.off.toNat) <;> cases hr : R (l.2 - p.off.toNat) <;> simp [h1, hq, hr]
  · have h2 (x : Prop) : ¬ (l.1 = b ∧ p.off.toNat ≤ l.2 ∧ x) := fun h => h1 ⟨h.1, h.2.1⟩
    rw [ite_eq_right (h2 _), ite_eq_right (h2 _), ite_eq_right (h2 _)]; rfl

end Cells

/-! ## The labels of a block, kept as knowledge

A cell records its block's address and kind (its labels), and a typed points-to hides them. What
names the labels of bytes that are split into typed parts (an allocator's token) keeps them as
knowledge of the block, which owns nothing: it is duplicable, so every grant of the block has it,
and it is true as long as the block's id is used. -/

/-- The block of the `n` bytes at `p` has the address `A` and the kind `K` (up to its normal form).
Without a byte it says nothing: no cell carries a label then. -/
def blockLabels (p : Ptr) (n A : Nat) (K : BlockKind) : FAssn :=
  if n = 0 then emp else FAssn.ex fun b => ⟪p.block = some b⟫ ⋆ (known b A ⋆ knownKind b K)

theorem Persistent.blockLabels {p : Ptr} {n A : Nat} {K : BlockKind} :
    Persistent (Zig.blockLabels p n A K) := by
  unfold Zig.blockLabels
  split
  · exact .emp
  · exact .ex fun _ => .sep .lift (.sep .known .knownKind)

section Labels

variable {p : Ptr} {n A S : Nat} {K : BlockKind}

/-- What the labels say of the memory. -/
theorem Holds.blockLabels {m : Mem} {r rF : Res} {R : FAssn} {b : BlockId} (hh : Holds m r rF)
    (h : (Zig.blockLabels p n A K ⋆ R) r) (hn : 0 < n) (hb : p.block = some b) :
    ∃ blk, m.blocks[b]? = some blk ∧ blk.addr = A ∧ blk.kind.norm = K.norm := by
  rw [Zig.blockLabels, ite_eq_right (by omega)] at h
  obtain ⟨b', h⟩ := sep_ex.mp h
  obtain ⟨hb', h⟩ := sep_lift.mp (sep_assoc h)
  rw [hb] at hb'; cases hb'
  obtain ⟨_, _, -, rfl, ⟨_, _, -, rfl, h1, h2⟩, -⟩ := h
  obtain ⟨blk, e, ha⟩ := hh.know (.addr b A) (.inl (.inl (by rw [h1.2.1]; rfl)))
  obtain ⟨blk', e', hk⟩ := hh.know (.kind b K.norm) (.inl (.inr (by rw [h2.2.1]; rfl)))
  rw [e] at e'; cases e'
  exact ⟨blk, e, ha, hk⟩

/-- Owned bytes give their block's labels. -/
theorem EUpd.blockLabels_intro {a : Nat} {bs : Array Byte} :
    EUpd (up (regionIn p A S K a bs))
      (Zig.blockLabels p bs.size A K ⋆ up (regionIn p A S K a bs)) := by
  unfold Zig.blockLabels
  split
  · exact of_imp fun _ h => sep_comm (sep_emp.mpr h)
  · intro m r rF hh h hs
    obtain ⟨⟨ha, hK, hb⟩, hk⟩ := h
    obtain ⟨b, hpb, -, -⟩ := id hb
    obtain ⟨r', hh', h'⟩ := ((known_of_bytesAt hpb (by omega)).trans
      (EUpd.frame (knownKind_of_bytesAt hpb (by omega)))) m r rF hh ⟨hb, hk⟩ hs
    refine ⟨r', hh', sep_ex.mpr ⟨b, sep_assoc' (sep_lift.mpr ⟨hpb, ?_⟩)⟩⟩
    have h' := sep_comm (sep_assoc h')
    exact sep_mono (fun _ h => sep_comm h) (fun _ h => ⟨⟨ha, hK, h.1⟩, h.2⟩) h'

/-- **A typed value of a block whose labels are known is cells with these labels**
(`EUpd.relabel`). -/
theorem EUpd.cells_of_pts {T : Type} [Enc T] {o a : Nat} {v : T} (h0 : 0 ≤ p.off)
    (hn : o + Enc.size T ≤ n) :
    EUpd (Zig.blockLabels p n A K ⋆ up (pts (p.add o) a v)) (Zig.blockLabels p n A K ⋆
      FAssn.ex fun g : Nat → Byte => ⟪Enc.decode (bytesFrom g o (Enc.size T)) = pure v⟫ ⋆
        up (bytesOn p A S K g (inRanges [(o, Enc.size T)]))) := by
  intro m r rF hh hr hs
  have hl := fun hn b hb => Holds.blockLabels (b := b) hh hr hn hb
  obtain ⟨r₁, r₂, hd, rfl, hL, ⟨⟨A', S', K', bs, ha, hsz, hv, hbs, hK'⟩, hk⟩⟩ := hr
  -- the value's bytes, by their offsets from `p`
  have hgb : bytesFrom (fun i => bs[i - o]!) o (Enc.size T) = bs :=
    Array.ext (by simp [hsz]) fun i h1 h2 => by simp [bytesFrom, h2]
  suffices h : ∃ r', Holds m r' rF ∧
      (Zig.blockLabels p n A K ⋆ up (bytesAt (p.add o) A S K bs)) r' by
    obtain ⟨r', hh', hr'⟩ := h
    exact ⟨r', hh', sep_mono_right (fun _ h => ⟨_, sep_lift.mpr ⟨by rw [hgb]; exact hv,
      (bytesAt_iff_bytesOn h0).mp (by rw [hgb]; exact h.1), h.2⟩⟩) hr'⟩
  obtain ⟨b, hb, h0', hc⟩ := id hbs
  by_cases hz : bs.size = 0
  · refine ⟨_, hh, r₁, r₂, hd, rfl, hL, ⟨b, hb, h0', fun l => ?_⟩, hk⟩
    rw [hc, ite_eq_right (by omega), ite_eq_right (by omega)]
  · have hr : (Zig.blockLabels p n A K ⋆ up (regionIn (p.add o) A' S' K' a bs)) _ :=
      ⟨r₁, r₂, hd, rfl, hL, ⟨ha, hK', hbs⟩, hk⟩
    obtain ⟨b1, e1, a1, k1⟩ := hl (by omega) b hb
    obtain ⟨b2, e2, -, -, -, a2, k2⟩ :=
      (Owns.within (Owns.region (i := 0) hb (by omega)) (Within.sepR (Within.refl _))).block hh hr
    rw [e1] at e2; cases e2
    obtain rfl : A' = A := a2.symm.trans a1
    obtain ⟨r', hh', hr'⟩ :=
      EUpd.frameL (EUpd.relabel (S' := S) (K' := K) (k1.symm.trans k2)) m _ rF hh hr hs
    exact ⟨r', hh', sep_mono_right (fun _ h => ⟨h.1.2.2, h.2⟩) hr'⟩

end Labels

/-! ## The fields of a record in its bytes -/

namespace Enc.Parts

/-- The fields' values decoded from the bytes `f`. -/
def Gets (f : Nat → Byte) : {τ : Type} → Enc.Parts τ → τ → Prop
  | _, .last off enc, x => enc.decode (bytesFrom f off enc.size) = pure x
  | _, .cons off enc ps, t => enc.decode (bytesFrom f off enc.size) = pure t.1 ∧ ps.Gets f t.2

/-- Each field's offset and alignment divide into a block aligned to `a`. -/
def Aligned (a : Nat) : {τ : Type} → Enc.Parts τ → Bool
  | _, .last off enc => decide (enc.align ∣ a) && decide (enc.align ∣ off)
  | _, .cons off enc ps => decide (enc.align ∣ a) && decide (enc.align ∣ off) && ps.Aligned a

theorem Gets.congr {f g : Nat → Byte} : ∀ {τ : Type} {ps : Enc.Parts τ} {t : τ},
    (∀ i, inRanges ps.ranges i = true → g i = f i) → ps.Gets f t → ps.Gets g t
  | _, .last off enc, _, h, hg => by
    rw [Gets, bytesFrom_congr (g := f) fun i h1 h2 => h i (by simp [inRanges, ranges, h1, h2])]
    exact hg
  | _, .cons off enc ps, _, h, hg => by
    refine ⟨?_, Gets.congr (fun i hi => h i ?_) hg.2⟩
    · rw [bytesFrom_congr (g := f) fun i h1 h2 => h i (by simp [inRanges, ranges, h1, h2])]
      exact hg.1
    · simp only [inRanges, ranges, List.any_cons, Bool.or_eq_true]; exact .inr hi

/-- The fields' values decoded from the bytes `bs` of the record, as an assertion with one fact for
each field (`fsym` reads each off the stores that wrote it). -/
def decoded (bs : Array Byte) : {τ : Type} → Enc.Parts τ → τ → FAssn
  | _, .last off enc, x => ⟪enc.decode (bs.extract off (off + enc.size)) = pure x⟫
  | _, .cons off enc ps, t =>
    ⟪enc.decode (bs.extract off (off + enc.size)) = pure t.1⟫ ⋆ ps.decoded bs t.2

theorem decoded_iff {N : Nat} {f : Nat → Byte} {R : FAssn} {r : Res} :
    ∀ {τ : Type} {ps : Enc.Parts τ} {t : τ}, LayoutOk N ps.ranges = true →
      ((ps.decoded (bytesFrom f 0 N) t ⋆ R) r ↔ ps.Gets f t ∧ R r)
  | _, .last off enc, _, hok => by
    rw [decoded, Gets, bytesFrom_extract (layoutOk_cons hok).1, sep_lift]
  | _, .cons off enc ps, _, hok => by
    rw [decoded, Gets, bytesFrom_extract (layoutOk_cons hok).1, sep_assoc_eq, sep_lift,
      decoded_iff (layoutOk_cons hok).2.2, and_assoc]

variable {p : Ptr} {A S N a : Nat} {K : BlockKind}

theorem disjoint_ranges {x : Nat × Nat} {rs : List (Nat × Nat)} (h : LayoutOk N (x :: rs) = true)
    (i : Nat) (hi : inRanges rs i = true) : inRanges [x] i = false := by
  obtain ⟨y, hy, hi⟩ := List.any_eq_true.mp hi
  have := (layoutOk_cons h).2.1 y hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  simp only [inRanges, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  omega

theorem inRanges_cons (x : Nat × Nat) (rs : List (Nat × Nat)) (i : Nat) :
    inRanges (x :: rs) i = (inRanges [x] i || inRanges rs i) := by
  simp [inRanges]

/-- One field off the cells. -/
theorem pts_of_cells {f : Nat → Byte} {P : Nat → Bool} {α : Type} {enc : Enc α} {off : Nat} {x : α}
    (hK : K ≠ .constGlobal) (ha : (A + p.off.toNat) % a = 0) (hal : enc.align ∣ a) (ho : enc.align ∣ off)
    (hP : ∀ i, inRanges [(off, enc.size)] i = true → P i = true)
    (hx : enc.decode (bytesFrom f off enc.size) = pure x) {r : Res} (h : up (bytesOn p A S K f P) r) :
    (up (@pts _ enc (p.add off) enc.align x) ⋆
      up (bytesOn p A S K f fun i => P i && !inRanges [(off, enc.size)] i)) r := by
  obtain ⟨-, -, h0, -⟩ := id h.1
  refine sep_mono_left (fun r' h' => ⟨?_, h'.2⟩) (up_sep ⟨bytesOn_split
    (Q := inRanges [(off, enc.size)]) (fun i => ?_) (fun i hi => by simp [hi]) h.1, h.2⟩)
  · refine ⟨A, S, K, _, ?_, bytesFrom_size, hx, (bytesAt_iff_bytesOn h0).mpr h'.1, hK⟩
    rw [show (p.add off).off.toNat = p.off.toNat + off by simp [Ptr.add]; omega, ← Nat.add_assoc]
    exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_add (Nat.dvd_trans hal (Nat.dvd_of_mod_eq_zero ha)) ho)
  · have := hP i
    cases hi : inRanges [(off, enc.size)] i <;> simp_all

/-- **The fields off the cells of a record.** -/
theorem ptsAt_of_cells {f : Nat → Byte} (hK : K ≠ .constGlobal) (ha : (A + p.off.toNat) % a = 0) :
    ∀ {τ : Type} {ps : Enc.Parts τ} {t : τ} {P : Nat → Bool}, LayoutOk N ps.ranges = true →
      ps.Aligned a = true → (∀ i, inRanges ps.ranges i = true → P i = true) → ps.Gets f t →
      ∀ {r : Res}, up (bytesOn p A S K f P) r →
        (ps.ptsAt p t ⋆ up (bytesOn p A S K f fun i => P i && !inRanges ps.ranges i)) r
  | _, .last off enc, t, P, _, hal, hP, hg, r, h => by
    simp only [Aligned, Bool.and_eq_true, decide_eq_true_eq] at hal
    exact pts_of_cells hK ha hal.1 hal.2 hP hg h
  | _, .cons off enc ps, t, P, hok, hal, hP, hg, r, h => by
    simp only [Aligned, Bool.and_eq_true, decide_eq_true_eq] at hal
    have h1 := pts_of_cells hK ha hal.1.1 hal.1.2
      (fun i hi => hP i (by rw [ranges, inRanges_cons, hi]; rfl)) hg.1 h
    have h2 := sep_mono_right (fun r h => ptsAt_of_cells hK ha (layoutOk_cons hok).2.2 hal.2
      (fun i hi => by
        rw [hP i (by rw [ranges, inRanges_cons, hi, Bool.or_true]), disjoint_ranges hok i hi]; rfl)
      hg.2 h) h1
    refine sep_mono_right (fun r h => ⟨bytesOn_congr (fun _ _ => rfl) (fun i => ?_) h.1, h.2⟩)
      (sep_assoc' h2)
    rw [ranges, inRanges_cons (off, _) ps.ranges, Bool.not_or, Bool.and_assoc]

/-- **The fields back into the cells of a record** of a block whose labels are known
(`EUpd.cells_of_pts`, field by field). -/
theorem cells_of_ptsAt (h0 : 0 ≤ p.off) :
    ∀ {τ : Type} {ps : Enc.Parts τ} {t : τ}, LayoutOk N ps.ranges = true →
      EUpd (blockLabels p N A K ⋆ ps.ptsAt p t) (blockLabels p N A K ⋆
        FAssn.ex fun g : Nat → Byte => ⟪ps.Gets g t⟫ ⋆ up (bytesOn p A S K g (inRanges ps.ranges)))
  | _, .last off enc, t, hok => @EUpd.cells_of_pts _ _ _ _ _ _ enc _ _ _ h0 (layoutOk_cons hok).1
  | _, .cons off enc ps, t, hok => by
    refine (EUpd.of_imp fun _ h => sep_assoc' h).trans ((EUpd.frame
      (@EUpd.cells_of_pts _ _ _ S _ _ enc _ _ _ h0 (layoutOk_cons hok).1)).trans ?_)
    refine (EUpd.of_imp fun _ h => ac_cast h (by ac_rfl)).trans ((EUpd.frame
      (cells_of_ptsAt h0 (layoutOk_cons hok).2.2)).trans (EUpd.of_imp fun _ h => ?_))
    refine sep_mono_right (fun _ h => ?_) (sep_assoc h)
    obtain ⟨g₂, h⟩ := sep_ex.mp h
    obtain ⟨hg₂, h⟩ := sep_lift.mp (sep_assoc h)
    obtain ⟨g₁, h⟩ := sep_ex.mp (sep_comm h)
    obtain ⟨hg₁, h⟩ := sep_lift.mp (sep_assoc h)
    obtain ⟨hc, hk⟩ := sep_up h
    refine ⟨_, sep_lift.mpr ⟨⟨?_, hg₂.congr fun i hi => ?_⟩, bytesOn_congr (fun _ _ => rfl)
      (fun i => (inRanges_cons (off, enc.size) ps.ranges i).symm) (bytesOn_join hc), hk⟩⟩
    · rw [bytesFrom_congr fun i h1 h2 => ite_eq_left (by simp [inRanges, h1, h2])]; exact hg₁
    · exact ite_eq_right (by rw [disjoint_ranges hok i hi]; decide)

end Enc.Parts

/-! ## The grant of a struct -/

/-- The log2 of a type's alignment: the `k` of a grant for one `T` (`create(T)`), as the allocator's
contracts state an alignment (`2 ^ k`). A statement about the memory of a `T` names `Enc.size T` and
`Enc.log2Align T`, so that a retranslation with another layout changes no specification; `fsym`
evaluates both (`reduceEncSize`, `reduceEncLog2Align`). -/
def Enc.log2Align (T : Type) [Enc T] : Nat := (Enc.align T).log2

open Lean Meta Simp in
/-- `Enc.log2Align T` of a closed type, as a literal (as `reduceEncSize` for its size). -/
dsimproc [fsym_arith] reduceEncLog2Align (Enc.log2Align _) := fun e => do
  unless e.isAppOfArity ``Enc.log2Align 2 && !e.hasFVar && !e.hasMVar do return .continue
  let a ← whnfD (mkApp2 (mkConst ``Enc.align) (e.getArg! 0) (e.getArg! 1))
  let some a := a.nat? <|> a.rawNatLit? | return .continue
  return .done (mkNatLit a.log2)

/-! The default of a field that a specification does not name (a struct value `{ rest with … }` at
`rest := default`), as the constant that a program writes there. A field of a struct or enum type
reduces to these by its derived `Inhabited` instance. -/

@[fsym_arith] theorem default_bitVec {w : Nat} : (default : BitVec w) = 0#w := rfl

@[fsym_arith] theorem default_bool : (default : Bool) = false := rfl

@[fsym_arith] theorem default_option {α : Type} : (default : Option α) = none := rfl

/-- What a struct type gives for its grants at alignment `2 ^ k` to be its fields and the rest
(`FAllocInv.fieldsRest`): facts on the offsets that the translation wrote. -/
structure Enc.IsRecord.Fits (T : Type) [Enc T] [r : Enc.IsRecord T] (k : Nat) : Prop where
  /-- The fields lie in the struct and do not overlap. -/
  layout : LayoutOk (Enc.size T) r.parts.ranges = true
  /-- Each field is aligned in a grant at alignment `2 ^ k`. -/
  aligned : r.parts.Aligned (2 ^ k) = true

theorem Enc.IsRecord.Fits.lt {T : Type} [Enc T] [r : Enc.IsRecord T] {k : Nat}
    (hT : Enc.IsRecord.Fits T k) {i : Nat} (hi : inRanges r.parts.ranges i = true) :
    i < Enc.size T := by
  obtain ⟨y, hy, hi⟩ := List.any_eq_true.mp hi
  have := layoutOk_fit hT.layout hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  omega

/-- The bytes of a `T` at `p` that are in no field (its padding), of any content, with the labels
of their block: `p`'s address is a multiple of `a`. -/
def gapsIn (T : Type) [Enc T] [r : Enc.IsRecord T] (p : Ptr) (A S : Nat) (K : BlockKind) (a : Nat) : Assn :=
  fun h => (A + p.off.toNat) % a = 0 ∧ K ≠ .constGlobal ∧ ∃ f : Nat → Byte,
    bytesOn p A S K f (fun i => decide (i < Enc.size T) && !inRanges r.parts.ranges i) h

namespace FAllocInv

variable (I : FAllocInv)

/-- A grant (alignment `2 ^ k`, fee `φ`) whose bytes hold the fields of the struct value `v`. -/
def grantedAs {T : Type} [Enc T] [r : Enc.IsRecord T] (p : Ptr) (k : Nat) (φ : Frac) (v : T) : FAssn :=
  FAssn.ex fun bs : Array Byte =>
    ⟪bs.size = Enc.size T⟫ ⋆ r.parts.decoded bs (r.toFields v) ⋆ I.granted p k φ bs

/-- The rest of the grant of a struct `T` besides its fields (`ptsFields`): the labels of the grant's
block, which the token names and the fields hide (`blockLabels`), the bytes of no field, the
allocator's token, and the grant's extent share and claim. -/
def fieldsRest (T : Type) [Enc T] [Enc.IsRecord T] (k : Nat) (φ : Frac) (p : Ptr) : FAssn :=
  FAssn.ex fun A => FAssn.ex fun S => FAssn.ex fun K => FAssn.ex fun q =>
    blockLabels p (Enc.size T) A K ⋆ up (gapsIn T p A S K (2 ^ k)) ⋆ (I.tok p (Enc.size T) k A S K q φ ⋆
      (pshare p q (p.off.toNat + Enc.size T) I.tag ⋆
        pclaim p p.off.toNat (p.off.toNat + Enc.size T) I.tag))

-- the rest of a grant is handed on whole
attribute [fsym_atom] fieldsRest

variable {I} {T : Type} [Enc T] [r : Enc.IsRecord T] {p : Ptr} {k : Nat} {φ : Frac} {v : T}

/-- A grant that holds a value is a grant of its bytes. -/
theorem granted_of_grantedAs (hT : Enc.IsRecord.Fits T k) {s : Res} (h : I.grantedAs p k φ v s) :
    ∃ bs : Array Byte, bs.size = Enc.size T ∧ I.granted p k φ bs s := by
  obtain ⟨bs, h⟩ := h
  obtain ⟨hsz, h⟩ := sep_lift.mp h
  rw [show bs = bytesFrom (bs[·]!) 0 (Enc.size T) by rw [← hsz, bytesFrom_getElem!]] at h
  exact ⟨_, bytesFrom_size, ((Enc.Parts.decoded_iff hT.layout).mp h).2⟩

end FAllocInv

namespace EUpd

variable {I : FAllocInv} {T : Type} [Enc T] [r : Enc.IsRecord T] {p : Ptr} {k : Nat} {φ : Frac} {v : T}

/-- **The grant of a struct value is its fields and the rest** (an update in the memory: the rest
keeps the labels of the block, `blockLabels`, which the fields hide). -/
theorem fields_of_grantedAs (hT : Enc.IsRecord.Fits T k) :
    EUpd (I.grantedAs p k φ v) (ptsFields p v ⋆ I.fieldsRest T k φ p) := by
  intro m s rF hh h hs
  obtain ⟨bs, h⟩ := h
  obtain ⟨hsz, h⟩ := sep_lift.mp h
  have hbs : bs = bytesFrom (bs[·]!) 0 (Enc.size T) := by rw [← hsz, bytesFrom_getElem!]
  rw [hbs] at h
  obtain ⟨hg, h⟩ := (Enc.Parts.decoded_iff hT.layout).mp h
  rw [← hbs] at h
  obtain ⟨A, S, K, q, hr⟩ := h
  obtain ⟨s', hh', h⟩ := EUpd.frame blockLabels_intro m _ rF hh hr hs
  refine ⟨s', hh', ?_⟩
  rw [hsz] at h
  have h := sep_assoc h
  obtain ⟨_, _, -, -, -, _, _, -, -, ⟨⟨ha, hK, hb⟩, -⟩, -⟩ := id h
  have h1 : (blockLabels p (Enc.size T) A K ⋆ ((ptsFields p v ⋆ up (gapsIn T p A S K (2 ^ k))) ⋆
      (I.tok p (Enc.size T) k A S K q φ ⋆ (pshare p q (p.off.toNat + Enc.size T) I.tag ⋆
        pclaim p p.off.toNat (p.off.toNat + Enc.size T) I.tag)))) s' :=
    sep_mono_right (fun _ h => sep_mono_left (fun s (h : up (regionIn p A S K (2 ^ k) bs) s) =>
      sep_mono_right (fun _ h => ⟨⟨ha, hK, _, bytesOn_congr (fun _ _ => rfl)
          (fun i => by simp [inRanges]) h.1⟩, h.2⟩)
        (Enc.Parts.ptsAt_of_cells (f := (bs[·]!)) (P := inRanges [(0, Enc.size T)]) hK ha hT.layout
          hT.aligned (fun i hi => by have := hT.lt hi; simp [inRanges, this]) hg
          ⟨(bytesAt_iff_bytesOn (Region.bytesAt_pos_off hb)).mp (by
            rw [← hbs, show p.add ((0 : Nat) : Int) = p from Ptr.add_zero p]; exact h.1.2.2), h.2⟩)) h) h
  exact sep_mono_right (fun s h => ⟨A, S, K, q, h⟩) (ac_cast (Q := ptsFields p v ⋆
    (blockLabels p (Enc.size T) A K ⋆ up (gapsIn T p A S K (2 ^ k)) ⋆
      (I.tok p (Enc.size T) k A S K q φ ⋆ (pshare p q (p.off.toNat + Enc.size T) I.tag ⋆
        pclaim p p.off.toNat (p.off.toNat + Enc.size T) I.tag)))) h1 (by ac_rfl))

/-- **The fields of a struct and the rest of its grant are the grant again**, of the fields'
values, for every layout (an update in the memory: the fields' labels are the grant's, which the
rest keeps). -/
theorem grantedAs_of_fields (hT : Enc.IsRecord.Fits T k) :
    EUpd (ptsFields p v ⋆ I.fieldsRest T k φ p) (I.grantedAs p k φ v) := by
  refine (EUpd.of_imp (P' := FAssn.ex fun A => FAssn.ex fun S => FAssn.ex fun K => FAssn.ex fun q =>
    FAssn.ex fun f : Nat → Byte => ⟪(A + p.off.toNat) % 2 ^ k = 0 ∧ K ≠ .constGlobal ∧ 0 ≤ p.off⟫ ⋆
      ((blockLabels p (Enc.size T) A K ⋆ r.parts.ptsAt p (r.toFields v)) ⋆
        (up (bytesOn p A S K f fun i => decide (i < Enc.size T) && !inRanges r.parts.ranges i) ⋆
        (I.tok p (Enc.size T) k A S K q φ ⋆ (pshare p q (p.off.toNat + Enc.size T) I.tag ⋆
          pclaim p p.off.toNat (p.off.toNat + Enc.size T) I.tag)))) ) fun s h => ?_).trans ?_
  · obtain ⟨A, h⟩ := sep_ex.mp (sep_comm h)
    obtain ⟨S, h⟩ := sep_ex.mp h
    obtain ⟨K, h⟩ := sep_ex.mp h
    obtain ⟨q, h⟩ := sep_ex.mp h
    have h := sep_assoc h
    obtain ⟨r₁, _, hd, rfl, hL, _, r₃, hd', rfl, ⟨r₄, r₅, hd'', rfl, ⟨⟨ha, hK, f, hc⟩, hk⟩, ht⟩, hp⟩ := h
    exact ⟨A, S, K, q, f, sep_lift.mpr ⟨⟨ha, hK, hc.choose_spec.2.1⟩, ac_cast
      (P := blockLabels p (Enc.size T) A K ⋆ ((up (bytesOn p A S K f _) ⋆ _) ⋆ ptsFields p v))
      ⟨r₁, _, hd, rfl, hL, _, r₃, hd', rfl, ⟨r₄, r₅, hd'', rfl, ⟨hc, hk⟩, ht⟩, hp⟩
      (by unfold ptsFields; ac_rfl)⟩⟩
  refine EUpd.exAll fun A => EUpd.exAll fun S => EUpd.exAll fun K => EUpd.exAll fun q =>
    EUpd.exAll fun f => EUpd.lift fun ⟨ha, hK, h0⟩ => ?_
  refine (EUpd.frame (Enc.Parts.cells_of_ptsAt (S := S) h0 hT.layout)).trans
    ((EUpd.of_imp fun _ h => sep_assoc h).trans (Persistent.blockLabels.drop.trans
      (EUpd.of_imp fun s h => ?_)))
  obtain ⟨g, h⟩ := sep_ex.mp h
  obtain ⟨hg, h⟩ := sep_lift.mp (sep_assoc h)
  have h := sep_mono_left (fun _ h => (sep_up h : up (_ ∗ _) _)) (sep_assoc' h)
  refine ⟨bytesFrom (fun i => if inRanges r.parts.ranges i then g i else f i) 0 (Enc.size T),
    sep_lift.mpr ⟨bytesFrom_size, (Enc.Parts.decoded_iff hT.layout).mpr
      ⟨hg.congr fun i hi => ite_eq_left hi, A, S, K, q, ?_⟩⟩⟩
  rw [bytesFrom_size]
  refine sep_mono_left (fun s h => ⟨⟨ha, hK, ?_⟩, h.2⟩) h
  rw [← show p.add ((0 : Nat) : Int) = p from Ptr.add_zero p]
  refine (bytesAt_iff_bytesOn h0).mpr (bytesOn_congr (fun _ _ => rfl) (fun i => ?_) (bytesOn_join h.1))
  cases hi : inRanges r.parts.ranges i with
  | false => simp [inRanges]
  | true => simp [inRanges, hT.lt hi]

end EUpd

end Zig
