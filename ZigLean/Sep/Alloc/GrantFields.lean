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
  that the translation gives (`ptsFields`), and the rest of the grant: the bytes of no field, the
  allocator's token, and the grant's extent share and claim.

`FAllocInv.fields_of_grantedAs` and `EUpd.grantedAs_of_fields` convert between them. What an instance
gives is `Enc.IsRecord.Fits T k`, facts on its offsets that `decide` closes: the fields lie in the
struct without overlap, and each is aligned in a grant at alignment `2 ^ k`. The way back needs one
more, `Enc.IsRecord.Gap T`: some byte is no field's. A field's `pts` hides its cells' labels (block
address, size, kind), and they are read off the memory from the grant's other bytes. So a struct
without padding goes from its grant to its fields, but not back (fail closed).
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

theorem bytesOn_join (hP : ∀ i, P i = (Q i || R i))
    (hc : (bytesOn p A S K f Q ∗ bytesOn p A S K f R) h) : bytesOn p A S K f P h := by
  obtain ⟨h₁, h₂, -, rfl, ⟨b, hb, h0, hl⟩, ⟨b', hb', -, hl'⟩⟩ := hc
  rw [hb] at hb'; cases hb'
  refine ⟨b, hb, h0, fun l => ?_⟩
  show Option.or _ _ = _
  rw [hl, hl', hP]
  by_cases h1 : l.1 = b ∧ p.off.toNat ≤ l.2
  · generalize Q (l.2 - p.off.toNat) = x, R (l.2 - p.off.toNat) = y
    cases x <;> cases y <;> simp [h1]
  · have h2 (x : Prop) : ¬ (l.1 = b ∧ p.off.toNat ≤ l.2 ∧ x) := fun h => h1 ⟨h.1, h.2.1⟩
    rw [ite_eq_right (h2 _), ite_eq_right (h2 _), ite_eq_right (h2 _)]; rfl

/-- A cell of `bytesOn` is owned, with its labels (`Owns.region`). -/
theorem Owns.bytesOn {b : BlockId} (hb : p.block = some b) {i : Nat} (hi : P i = true) :
    Owns b (p.off.toNat + i) A K (up (Zig.bytesOn p A S K f P)) := by
  rintro r ⟨⟨b', hb', -, hl⟩, -⟩
  rw [hb] at hb'; cases hb'
  have := hl (b, p.off.toNat + i)
  simp only [FHeap.erase] at this
  rw [ite_eq_left (by simpa using hi)] at this
  cases e : r.heap (b, p.off.toNat + i) with
  | none => rw [e] at this; cases this
  | some fc =>
    rw [e] at this
    simp only [Option.map_some, Option.some.injEq] at this
    exact ⟨fc, rfl, by rw [this], by rw [this]⟩

/-- **A typed value joins cells of its block**: its labels are the block's, read off the memory
from one of the cells, and are relabelled (`EUpd.relabel`). -/
theorem EUpd.pts_bytesOn_join {T : Type} [Enc T] {o a : Nat} {v : T}
    (hne : ∃ i, P i = true) (hd : ∀ i, P i = true → inRanges [(o, Enc.size T)] i = false)
    (hQ : ∀ i, Q i = (inRanges [(o, Enc.size T)] i || P i)) :
    EUpd (up (pts (p.add o) a v) ⋆ up (bytesOn p A S K f P)) (FAssn.ex fun g : Nat → Byte =>
      ⟪(∀ i, P i = true → g i = f i) ∧ Enc.decode (bytesFrom g o (Enc.size T)) = pure v⟫ ⋆
        up (bytesOn p A S K g Q)) := by
  intro m r rF hh hr hs
  obtain ⟨r₁, r₂, hd', rfl, ⟨⟨A', S', K', bs, ha, hsz, hv, hbs, hK'⟩, hk⟩, h2⟩ := hr
  obtain ⟨b, hb, h0, -⟩ := id h2.1
  -- the value's bytes and the cells' own, as one function
  let g : Nat → Byte := fun i => if inRanges [(o, Enc.size T)] i then bs[i - o]! else f i
  have hgb : bytesFrom g o (Enc.size T) = bs := by
    refine (bytesFrom_congr (g := fun i => bs[i - o]!) fun i h1 h2 => ?_).trans ?_
    · exact ite_eq_left (by simp [inRanges, h1, h2])
    · apply Array.ext
      · simp [hsz]
      · intro i h1 h2; simp [bytesFrom, h2]
  have hgf : ∀ i, P i = true → g i = f i := fun i hi => ite_eq_right (by rw [hd i hi]; decide)
  have hpb : (p.add o).block = some b := hb
  suffices h : ∃ r₁', Holds m r₁' rF ∧ (up (bytesAt (p.add o) A S K bs) ⋆ up (bytesOn p A S K f P)) r₁' by
    obtain ⟨r', hh', hr'⟩ := h
    refine ⟨r', hh', g, sep_lift.mpr ⟨⟨hgf, by rw [hgb]; exact hv⟩, ?_⟩⟩
    obtain ⟨hj, hk'⟩ := sep_up hr'
    refine ⟨bytesOn_join hQ ?_, hk'⟩
    obtain ⟨h₁, h₂, hd, e, hb1, hc2⟩ := hj
    exact ⟨h₁, h₂, hd, e, (bytesAt_iff_bytesOn h0).mp (by rwa [hgb]),
      bytesOn_congr (fun i hi => (hgf i hi).symm) (fun _ => rfl) hc2⟩
  by_cases hz : bs.size = 0
  · refine ⟨_, hh, r₁, r₂, hd', rfl, ⟨?_, hk⟩, h2⟩
    obtain ⟨b', hb', h0', hl⟩ := hbs
    refine ⟨b', hb', h0', fun l => ?_⟩
    rw [hl, ite_eq_right (by omega), ite_eq_right (by omega)]
  · obtain ⟨i, hi⟩ := hne
    have hr : (up (regionIn (p.add o) A' S' K' a bs) ⋆ up (bytesOn p A S K f P)) _ :=
      ⟨r₁, r₂, hd', rfl, ⟨⟨ha, hK', hbs⟩, hk⟩, h2⟩
    obtain ⟨b1, e1, -, -, -, a1, k1⟩ :=
      (Owns.within (Owns.region (i := 0) hpb (by omega)) (Within.sepL (Within.refl _))).block hh hr
    obtain ⟨b2, e2, -, -, -, a2, k2⟩ :=
      (Owns.within (Owns.bytesOn hb hi) (Within.sepR (Within.refl _))).block hh hr
    rw [e1] at e2; cases e2
    obtain rfl : A' = A := a1.symm.trans a2
    obtain ⟨r', hh', hr'⟩ :=
      EUpd.frame (EUpd.relabel (S' := S) (K' := K) (k2.symm.trans k1)) m _ rF hh hr hs
    exact ⟨r', hh', sep_mono_left (fun _ h => ⟨h.1.2.2, h.2⟩) hr'⟩

end Cells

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

/-- **The fields back into the cells of a record** (`EUpd.pts_bytesOn_join`, field by field). -/
theorem cells_of_ptsAt (hK : K ≠ .constGlobal) :
    ∀ {τ : Type} {ps : Enc.Parts τ} {t : τ} {f : Nat → Byte} {P : Nat → Bool},
      LayoutOk N ps.ranges = true → (∃ i, P i = true) →
      (∀ i, P i = true → inRanges ps.ranges i = false) →
      EUpd (ps.ptsAt p t ⋆ up (bytesOn p A S K f P)) (FAssn.ex fun g : Nat → Byte =>
        ⟪ps.Gets g t⟫ ⋆ up (bytesOn p A S K g fun i => inRanges ps.ranges i || P i))
  | _, .last off enc, t, f, P, _, hne, hd =>
    (@EUpd.pts_bytesOn_join _ _ _ _ _ _ _ _ enc _ _ _ hne hd fun _ => rfl).trans
      (EUpd.exAll fun g => EUpd.lift fun hg => EUpd.of_imp fun _ h => ⟨g, sep_lift.mpr ⟨hg.2, h⟩⟩)
  | _, .cons off enc ps, t, f, P, hok, hne, hd => by
    have hd' (i : Nat) (hi : P i = true) := hd i hi
    simp only [ranges, inRanges_cons _ ps.ranges, Bool.or_eq_false_iff] at hd'
    refine (EUpd.of_imp fun _ h => sep_assoc h).trans ((EUpd.frameL (cells_of_ptsAt hK
      (layoutOk_cons hok).2.2 hne fun i hi => (hd' i hi).2)).trans ?_)
    refine (EUpd.of_imp fun _ h => sep_ex.mpr (sep_ex.mp (sep_comm h))).trans (EUpd.ex fun g => ?_)
    refine (EUpd.of_imp fun _ h => sep_assoc h).trans (EUpd.lift fun hg => ?_)
    refine (EUpd.of_imp fun _ h => sep_comm h).trans ((@EUpd.pts_bytesOn_join _ _ _ _ _ _
      (fun i => inRanges (ranges (.cons off enc ps)) i || P i) _ enc _ _ _ ?_ ?_ ?_).trans ?_)
    · obtain ⟨i, hi⟩ := hne; exact ⟨i, by rw [hi, Bool.or_true]⟩
    · intro i hi
      cases hr : inRanges ps.ranges i with
      | true => exact disjoint_ranges hok i hr
      | false => rw [hr, Bool.false_or] at hi; exact (hd' i hi).1
    · intro i; rw [ranges, inRanges_cons, Bool.or_assoc]
    · refine EUpd.exAll fun g' => EUpd.lift fun hg' => EUpd.of_imp fun _ h =>
        ⟨g', sep_lift.mpr ⟨⟨hg'.2, hg.congr fun i hi => hg'.1 i (by rw [hi]; rfl)⟩, h⟩⟩

end Enc.Parts

/-! ## The grant of a struct -/

/-- What a struct type gives for its grants at alignment `2 ^ k` to be its fields and the rest
(`FAllocInv.fieldsRest`): facts on the offsets that the translation wrote. -/
structure Enc.IsRecord.Fits (T : Type) [Enc T] [r : Enc.IsRecord T] (k : Nat) : Prop where
  /-- The fields lie in the struct and do not overlap. -/
  layout : LayoutOk (Enc.size T) r.parts.ranges = true
  /-- Each field is aligned in a grant at alignment `2 ^ k`. -/
  aligned : r.parts.Aligned (2 ^ k) = true

/-- Some byte of the struct is in no field: what the way from its fields to the grant needs besides
`Fits` (`EUpd.grantedAs_of_fields`). -/
abbrev Enc.IsRecord.Gap (T : Type) [Enc T] [r : Enc.IsRecord T] : Prop :=
  ((List.range (Enc.size T)).any fun i => !inRanges r.parts.ranges i) = true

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

/-- The rest of the grant of a struct `T` besides its fields (`ptsFields`): the bytes of no field,
the allocator's token, and the grant's extent share and claim. -/
def fieldsRest (T : Type) [Enc T] [Enc.IsRecord T] (k : Nat) (φ : Frac) (p : Ptr) : FAssn :=
  FAssn.ex fun A => FAssn.ex fun S => FAssn.ex fun K => FAssn.ex fun q =>
    up (gapsIn T p A S K (2 ^ k)) ⋆ (I.tok p (Enc.size T) k A S K q φ ⋆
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

/-- **The grant of a struct value is its fields and the rest.** -/
theorem fields_of_grantedAs (hT : Enc.IsRecord.Fits T k) {s : Res} (h : I.grantedAs p k φ v s) :
    (ptsFields p v ⋆ I.fieldsRest T k φ p) s := by
  obtain ⟨bs, h⟩ := h
  obtain ⟨hsz, h⟩ := sep_lift.mp h
  have hbs : bs = bytesFrom (bs[·]!) 0 (Enc.size T) := by rw [← hsz, bytesFrom_getElem!]
  rw [hbs] at h
  obtain ⟨hg, h⟩ := (Enc.Parts.decoded_iff hT.layout).mp h
  rw [← hbs] at h
  obtain ⟨A, S, K, q, hr⟩ := h
  rw [hsz] at hr
  obtain ⟨_, _, -, -, ⟨⟨ha, hK, hb⟩, -⟩, -⟩ := id hr
  have h1 := sep_mono_left (fun s (h : up (regionIn p A S K (2 ^ k) bs) s) =>
    Enc.Parts.ptsAt_of_cells (f := (bs[·]!)) (P := inRanges [(0, Enc.size T)]) hK ha hT.layout hT.aligned
      (fun i hi => by
        obtain ⟨y, hy, hi⟩ := List.any_eq_true.mp hi
        have := layoutOk_fit hT.layout hy
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
        simp [inRanges]; omega) hg
      ⟨(bytesAt_iff_bytesOn (Region.bytesAt_pos_off hb)).mp (by
        rw [← hbs, show p.add ((0 : Nat) : Int) = p from Ptr.add_zero p]; exact h.1.2.2), h.2⟩) hr
  exact sep_mono_right (fun s h => ⟨A, S, K, q, sep_mono_left (fun s h => ⟨⟨ha, hK, _,
    bytesOn_congr (fun _ _ => rfl) (fun i => by simp [inRanges]) h.1⟩, h.2⟩) h⟩) (sep_assoc h1)

end FAllocInv

/-- **The fields of a struct and the rest of its grant are the grant again**, of the fields'
values (an update in the memory: the fields' labels are the grant's). -/
theorem EUpd.grantedAs_of_fields {I : FAllocInv} {T : Type} [Enc T] [r : Enc.IsRecord T] {p : Ptr}
    {k : Nat} {φ : Frac} {v : T} (hT : Enc.IsRecord.Fits T k) (hG : Enc.IsRecord.Gap T) :
    EUpd (ptsFields p v ⋆ I.fieldsRest T k φ p) (I.grantedAs p k φ v) := by
  refine (EUpd.of_imp (P' := FAssn.ex fun A => FAssn.ex fun S => FAssn.ex fun K => FAssn.ex fun q =>
    FAssn.ex fun f : Nat → Byte => ⟪(A + p.off.toNat) % 2 ^ k = 0 ∧ K ≠ .constGlobal⟫ ⋆
      ((r.parts.ptsAt p (r.toFields v) ⋆ up (bytesOn p A S K f fun i =>
        decide (i < Enc.size T) && !inRanges r.parts.ranges i)) ⋆
        (I.tok p (Enc.size T) k A S K q φ ⋆ (pshare p q (p.off.toNat + Enc.size T) I.tag ⋆
          pclaim p p.off.toNat (p.off.toNat + Enc.size T) I.tag))) ) fun s h => ?_).trans ?_
  · obtain ⟨r₁, r₂, hd, e, h1, A, S, K, q, r₃, r₄, hd', e', ⟨⟨ha, hK, f, hc⟩, hk⟩, h4⟩ := h
    exact ⟨A, S, K, q, f, sep_lift.mpr ⟨⟨ha, hK⟩,
      sep_assoc' ⟨r₁, r₂, hd, e, h1, r₃, r₄, hd', e', ⟨hc, hk⟩, h4⟩⟩⟩
  refine EUpd.exAll fun A => EUpd.exAll fun S => EUpd.exAll fun K => EUpd.exAll fun q =>
    EUpd.exAll fun f => EUpd.lift fun ⟨ha, hK⟩ => ?_
  obtain ⟨i, hi, hgap⟩ := List.any_eq_true.mp hG
  refine (EUpd.frame (Enc.Parts.cells_of_ptsAt hK hT.layout
    ⟨i, by rw [hgap, decide_eq_true (List.mem_range.mp hi)]; rfl⟩ fun i hi => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi; exact hi.2)).trans ?_
  refine EUpd.ex fun g => (EUpd.of_imp fun _ h => sep_assoc h).trans (EUpd.lift fun hg => ?_)
  refine EUpd.of_imp fun s h => ?_
  refine ⟨bytesFrom g 0 (Enc.size T), sep_lift.mpr ⟨bytesFrom_size, (Enc.Parts.decoded_iff hT.layout).mpr
    ⟨hg, A, S, K, q, ?_⟩⟩⟩
  · rw [bytesFrom_size]
    refine sep_mono_left (fun s h => ⟨⟨ha, hK, ?_⟩, h.2⟩) h
    obtain ⟨-, -, h0, -⟩ := id h.1
    rw [← show p.add ((0 : Nat) : Int) = p from Ptr.add_zero p]
    refine (bytesAt_iff_bytesOn h0).mpr (bytesOn_congr (fun _ _ => rfl) (fun i => ?_) h.1)
    cases hi : inRanges r.parts.ranges i with
    | false => simp [inRanges]
    | true =>
      obtain ⟨y, hy, hi⟩ := List.any_eq_true.mp hi
      have := layoutOk_fit hT.layout hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      simp [inRanges]; omega

end Zig
