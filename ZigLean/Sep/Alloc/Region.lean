import ZigLean.Sep.Alloc.AllocSpec
import ZigLean.Sep.Mem.Ops
import ZigLean.Sep.Fsym.AutoRules
import ZigLean.Sep.Fsym.AutoThread
import ZigLean.Sep.Core.Strength
import ZigLean.Sep.Core.Stack
import ZigLean.Sep.Base.Ops

/-!
# Regions in the full-state logic (library `Alloc/Region`)

A region `up (regionIn p A S K a bs)` owns the bytes `bs` at `p` (`ZigLean/Sep/Base/Region.lean`):
the memory an allocator grants (`FAllocInv.granted`), a stack local, a buffer. This module has
what generated code that works on regions needs beyond the step rules of `AutoRules`:

* **Memory facts** (`MemFacts P φ`): a fact of every memory that holds `P` (not only of the
  resource, as `AtomFacts`; `@[fsym_facts]`, `fsym` adds them for a pair of atoms when it needs
  more facts). `MemFacts.bytes_apart`: two separately owned nonempty byte ranges, one of them no read-only global's
  (`regions_apart`, `bytes_region_apart`: a region on either side) lie at disjoint address
  ranges: in one block by separation, in two blocks because live blocks lie apart
  (`Holds.apart`). This is the `@memcpy` aliasing check of the generated `dupe` and `realloc`
  wrappers and of `std.Io.Writer.write` (`ptrLe(src + n, dst) or ptrLe(dst + n, src)`); no
  premise about the placement is needed. Opt-in (`local fsym_facts`): owned bytes lie below
  `2 ^ 63` (`bytesAt_bound`), two separately owned ranges hold at most `2 ^ 63` bytes together
  (`bytes_total` and its region forms).
* **Pointer order** (`@[fsym]`): `ptrLe`/`ptrLt` of two pointers into blocks with known addresses
  (`AddrOf` providers, `AddrOf.region` and `AddrOf.bytesAt`): the addresses compared
  (`docs/architecture-audit/memory-model.md`, MM-4).
* **Bounds checks** (`@[fsym]`): the model's item checks `checkIndex`, `checkSentinelIndex` in
  bounds.
* **Byte operations on regions** (`@[fsym]`): `@memset(_, undefined)` of a whole region
  (`memsetUndef`), the store of an item (`regionStore`, and `regionStoreAdd` through a pointer
  that `ptrProject` formed with `Ptr.add`), the load of an item that a store wrote
  (`regionLoadWritten`, `regionLoadWrittenAdd`), the same for an item of any encoding by facts
  about the one value (`regionStoreEnc`, `regionLoadEnc` and their `Add` forms; §Items of any
  encoding), and `@memcpy` between two separate regions (`memcpyRegions`; the model's
  overlap check passes by separation) or from owned bytes of any kind into a region
  (`memcpyBytes`: a `[]const u8` source that may be a constant global's). They are the native rules of owned bytes (`Ops.lean`)
  with the region's alignment and kind (`FTotalTriple.region_of`). Not `@[fsym]`: a store of a
  value over a whole region, relabelled with the store's alignment (`region_storeAll`).
* **Words over plain bytes**: an 8-byte region as a word with any tag constraint
  (`wpts_of_region`, `FTotalTriple.region_store_wpts`).
-/

namespace Zig

open FAssn

/-! ## Memory facts (`MemFacts`, `MemFacts.pre`: `ZigLean/Sep/Fsym/AutoRules.lean`) -/

section Apart

variable {p q : Ptr} {A S A' S' a a' : Nat} {K K' : BlockKind} {bs cs : Array Byte}

/-- Byte `i` of owned bytes is a cell of the resource, with their address and kind labels. -/
theorem bytes_cell {b : BlockId} {r : Res} (hb : p.block = some b) {i : Nat} (hi : i < bs.size)
    (hr : up (bytesAt p A S K bs) r) :
    ∃ fc, r.heap (b, p.off.toNat + i) = some fc ∧ fc.cell.addr = A ∧ fc.cell.kind = K := by
  obtain ⟨⟨b', hb', -, hl⟩, -⟩ := hr
  rw [hb] at hb'; cases hb'
  have := hl (b, p.off.toNat + i)
  simp only [FHeap.erase] at this
  rw [if_pos (by simp only [true_and]; omega)] at this
  cases e : r.heap (b, p.off.toNat + i) with
  | none => rw [e] at this; cases this
  | some fc =>
    rw [e] at this
    simp only [Option.map_some, Option.some.injEq] at this
    exact ⟨fc, rfl, by rw [this], by rw [this]⟩

/-- Byte `i` of a region is a cell of the resource, at the region's address label. -/
theorem region_cell {b : BlockId} {r : Res} (hb : p.block = some b) {i : Nat} (hi : i < bs.size)
    (hr : up (regionIn p A S K a bs) r) : ∃ fc, r.heap (b, p.off.toNat + i) = some fc ∧ fc.cell.addr = A :=
  let ⟨fc, h, ha, _⟩ := bytes_cell hb hi (up_imp (fun _ h => h.2.2) hr)
  ⟨fc, h, ha⟩

/-- **Two separately owned byte ranges lie at disjoint address ranges** (one of them may be
empty), if one of them is no read-only global's (`hk`; the bytes of two constants may have one
address, SEM-07). In one block their bytes are disjoint cells; in two blocks the blocks lie apart
(`Holds.apart`). -/
theorem MemFacts.bytes_apart (hk : K ≠ .constGlobal ∨ K' ≠ .constGlobal) :
    MemFacts (up (bytesAt p A S K bs) ⋆ up (bytesAt q A' S' K' cs))
      (bs.size = 0 ∨ cs.size = 0 ∨ (A : Int) + p.off + bs.size ≤ (A' : Int) + q.off ∨
        (A' : Int) + q.off + cs.size ≤ (A : Int) + p.off) := by
  intro m r rF hh hp hs
  rcases Nat.eq_zero_or_pos bs.size with h0 | hn
  · exact Or.inl h0
  rcases Nat.eq_zero_or_pos cs.size with h0 | hn'
  · exact Or.inr (Or.inl h0)
  right; right
  obtain ⟨r₁, r₂, hd, rfl, h1, h2⟩ := hp
  obtain ⟨b, hb, hp0, -⟩ := h1.1
  obtain ⟨b', hb', hq0, -⟩ := h2.1
  -- a cell of a part is a cell of the whole
  have inL : ∀ l fc, r₁.heap l = some fc → (r₁.heap ∪ r₂.heap) l = some fc := fun l fc e => by
    simp [e]
  have inR : ∀ l fc, r₂.heap l = some fc → (r₁.heap ∪ r₂.heap) l = some fc := fun l fc e => by
    rcases hd l with e' | e'
    · simp [e', e]
    · rw [e'] at e; cases e
  have ep : (p.off.toNat : Int) = p.off := Int.toNat_of_nonneg hp0
  have eq : (q.off.toNat : Int) = q.off := Int.toNat_of_nonneg hq0
  by_cases hbb : b = b'
  · subst hbb
    -- one block: the same address, and disjoint offsets
    obtain ⟨f1, e1, a1, -⟩ := bytes_cell hb (i := 0) hn h1
    obtain ⟨f2, e2, a2, -⟩ := bytes_cell hb' (i := 0) hn' h2
    obtain ⟨blk, hblk, -, -, -, ha1, -⟩ := hh.block (inL _ _ e1)
    obtain ⟨blk', hblk', -, -, -, ha2, -⟩ := hh.block (inR _ _ e2)
    rw [hblk] at hblk'; cases hblk'
    have hA : A = A' := by rw [← a1, ← a2, ha1, ha2]
    subst hA
    have hdis : p.off.toNat + bs.size ≤ q.off.toNat ∨ q.off.toNat + cs.size ≤ p.off.toNat := by
      refine Classical.byContradiction fun hc => ?_
      obtain ⟨x, hx1, hx2⟩ : ∃ x, (p.off.toNat ≤ x ∧ x < p.off.toNat + bs.size) ∧
          (q.off.toNat ≤ x ∧ x < q.off.toNat + cs.size) :=
        ⟨Nat.max p.off.toNat q.off.toNat, by simp only [Nat.max_def]; split <;> omega,
          by simp only [Nat.max_def]; split <;> omega⟩
      obtain ⟨g1, f1', -⟩ := bytes_cell hb (i := x - p.off.toNat) (by omega) h1
      obtain ⟨g2, f2', -⟩ := bytes_cell hb' (i := x - q.off.toNat) (by omega) h2
      rw [show p.off.toNat + (x - p.off.toNat) = x by omega] at f1'
      rw [show q.off.toNat + (x - q.off.toNat) = x by omega] at f2'
      rcases hd (b, x) with e | e
      · rw [e] at f1'; cases f1'
      · rw [e] at f2'; cases f2'
    omega
  · -- two blocks: the last byte of each lies before the first byte of the other
    obtain ⟨f1, e1, a1, k1⟩ := bytes_cell hb (i := bs.size - 1) (by omega) h1
    obtain ⟨f2, e2, a2, k2⟩ := bytes_cell hb' (i := cs.size - 1) (by omega) h2
    obtain ⟨g1, e1', -⟩ := bytes_cell hb (i := 0) hn h1
    obtain ⟨g2, e2', -⟩ := bytes_cell hb' (i := 0) hn' h2
    have := hh.apart hs hbb (inL _ _ e1) (inL _ _ e1') (inR _ _ e2) (inR _ _ e2')
      (by rw [k1, k2]; exact hk)
    rw [a1, a2] at this
    omega

/-- A region is no read-only global's. -/
private theorem region_kind {P : FAssn} {r : Res} (h : (P ⋆ up (regionIn q A' S' K' a' cs)) r) :
    K' ≠ .constGlobal :=
  let ⟨_, _, _, _, _, h⟩ := h
  h.1.2.1

/-- **Two separately owned regions lie at disjoint address ranges** (`bytes_apart`). -/
theorem MemFacts.regions_apart :
    MemFacts (up (regionIn p A S K a bs) ⋆ up (regionIn q A' S' K' a' cs))
      (bs.size = 0 ∨ cs.size = 0 ∨ (A : Int) + p.off + bs.size ≤ (A' : Int) + q.off ∨
        (A' : Int) + q.off + cs.size ≤ (A : Int) + p.off) :=
  fun m r rF hh hp hs => MemFacts.bytes_apart (.inr (region_kind hp)) m r rF hh
    (sep_mono (fun _ => up_imp fun _ h => h.2.2) (fun _ => up_imp fun _ h => h.2.2) hp) hs

/-- **Owned bytes and a separately owned region lie at disjoint address ranges** (`bytes_apart`;
the other order is the same lemma on the swapped pair). -/
theorem MemFacts.bytes_region_apart :
    MemFacts (up (bytesAt p A S K bs) ⋆ up (regionIn q A' S' K' a' cs))
      (bs.size = 0 ∨ cs.size = 0 ∨ (A : Int) + p.off + bs.size ≤ (A' : Int) + q.off ∨
        (A' : Int) + q.off + cs.size ≤ (A : Int) + p.off) :=
  fun m r rF hh hp hs => MemFacts.bytes_apart (.inr (region_kind hp)) m r rF hh
    (sep_mono (fun _ h => h) (fun _ => up_imp fun _ h => h.2.2) hp) hs

attribute [fsym_facts] MemFacts.bytes_apart MemFacts.regions_apart MemFacts.bytes_region_apart

/-- **Owned bytes lie below `2 ^ 63`** (`Mem.LiveBounded`, part of `Mem.FSeq`): a fact of every
memory that holds them. Not a default facts lemma (it would be tried at every owned atom of every
walk); a proof that needs it makes it `local fsym_facts`. -/
theorem MemFacts.bytesAt_bound (hpos : 0 < bs.size) :
    MemFacts (up (bytesAt p A S K bs)) (A + p.off.toNat + bs.size ≤ 2 ^ 63) := by
  intro _ _ _ hh hp hs
  obtain ⟨b, blk, -, hblk, hlive, -, -, hend, haddr, -, -⟩ := hh.bytesAt_block hp hpos
  have := hs.2.2.2 b blk hblk hlive
  omega

/-- The bound of owned bytes, for an owned region (`fsym_entail` may view owned bytes as the
region a postcondition names before it adds the state's facts). -/
theorem MemFacts.regionIn_bound (hpos : 0 < bs.size) :
    MemFacts (up (regionIn p A S K a bs)) (A + p.off.toNat + bs.size ≤ 2 ^ 63) :=
  fun m r rF hh hp hs => MemFacts.bytesAt_bound hpos m r rF hh (up_imp (fun _ h => h.2.2) hp) hs

/-- **Two separately owned byte ranges hold at most `2 ^ 63` bytes together**, if one of them is no
read-only global's (`hk`): they lie at disjoint address ranges (`bytes_apart`) below `2 ^ 63` (`bytesAt_bound`). So
the checked `end + len` of a copy from one into the other (`std.Io.Writer.write`'s copy into its
buffer) does not overflow a `usize`. Not a default facts lemma (as `bytesAt_bound`); a proof that
needs it makes it `local fsym_facts`. -/
theorem MemFacts.bytes_total (hk : K ≠ .constGlobal ∨ K' ≠ .constGlobal) :
    MemFacts (up (bytesAt p A S K bs) ⋆ up (bytesAt q A' S' K' cs)) (bs.size + cs.size ≤ 2 ^ 63) := by
  intro m r rF hh hp hs
  have ha := MemFacts.bytes_apart hk m r rF hh hp hs
  obtain ⟨_, _, _, _, ⟨⟨_, _, hp0, _⟩, _⟩, ⟨⟨_, _, hq0, _⟩, _⟩⟩ := id hp
  have ep : (p.off.toNat : Int) = p.off := Int.toNat_of_nonneg hp0
  have eq : (q.off.toNat : Int) = q.off := Int.toNat_of_nonneg hq0
  rcases Nat.eq_zero_or_pos bs.size with h0 | hn
  · rcases Nat.eq_zero_or_pos cs.size with h0' | hn'
    · omega
    have := (MemFacts.bytesAt_bound hn').sepL m r rF hh (sep_comm hp) hs
    omega
  have hb := (MemFacts.bytesAt_bound hn).sepL m r rF hh hp hs
  rcases Nat.eq_zero_or_pos cs.size with h0' | hn'
  · omega
  have hc := (MemFacts.bytesAt_bound hn').sepL m r rF hh (sep_comm hp) hs
  omega

/-- `bytes_total` for owned bytes and a separately owned region. -/
theorem MemFacts.bytes_region_total :
    MemFacts (up (bytesAt p A S K bs) ⋆ up (regionIn q A' S' K' a' cs)) (bs.size + cs.size ≤ 2 ^ 63) :=
  fun m r rF hh hp hs => MemFacts.bytes_total (.inr (region_kind hp)) m r rF hh
    (sep_mono (fun _ h => h) (fun _ => up_imp fun _ h => h.2.2) hp) hs

/-- `bytes_total` for two separately owned regions. -/
theorem MemFacts.regions_total :
    MemFacts (up (regionIn p A S K a bs) ⋆ up (regionIn q A' S' K' a' cs)) (bs.size + cs.size ≤ 2 ^ 63) :=
  fun m r rF hh hp hs => MemFacts.bytes_total (.inr (region_kind hp)) m r rF hh
    (sep_mono (fun _ => up_imp fun _ h => h.2.2) (fun _ => up_imp fun _ h => h.2.2) hp) hs

end Apart

/-- An untagged extent share reaches a live block inside the address space, including when
the requested bound is zero. Unlike a fact obtained from owned bytes, this needs no nonempty
region. Kept opt-in, like `MemFacts.regionIn_bound`. -/
theorem MemFacts.bshare_bound {b : BlockId} {q : Frac} {k : Nat} :
    MemFacts (bshare b q k) (k ≤ 2 ^ 63) := by
  intro m r rF hh hp hs
  obtain ⟨blk, hb, hlive, hk, -⟩ := hh.bshare (sep_emp.mpr hp)
  have := hs.2.2.2 b blk hb hlive
  omega

/-! ## Pointer order -/

/- The thread rules are the proofs (they read no byte); the sequential rules are read from them
(`FTTotalTriple.toFTotalTriple`). -/

namespace FTTotalTriple

variable {P : FAssn} {p q : Ptr} {b b' : BlockId} {A A' : Nat}

/-- **Pointer `<=`** of two pointers into blocks at known addresses: the addresses compared. -/
theorem ptrLe_of (hpb : p.block = some b) (hqb : q.block = some b') (h : AddrOf b A P)
    (h' : AddrOf b' A' P) :
    FTTotalTriple P (Zig.ptrLe p q) (fun r => ⟪r = decide ((A : Int) + p.off ≤ (A' : Int) + q.off)⟫ ⋆ P) := by
  unfold Zig.ptrLe
  refine bind (ptrAddr_of hpb h) fun x => lift fun hx => ?_
  refine bind (ptrAddr_of hqb h') fun y => lift fun hy => ?_
  subst hx hy
  exact conseq (ret (Q := fun r => ⟪r = decide ((A : Int) + p.off ≤ (A' : Int) + q.off)⟫ ⋆ P) _)
    (fun _ hh => sep_lift.mpr ⟨rfl, hh⟩) (fun _ _ h => h)

/-- **Pointer `<`** of two pointers into blocks at known addresses: the addresses compared. -/
theorem ptrLt_of (hpb : p.block = some b) (hqb : q.block = some b') (h : AddrOf b A P)
    (h' : AddrOf b' A' P) :
    FTTotalTriple P (Zig.ptrLt p q) (fun r => ⟪r = decide ((A : Int) + p.off < (A' : Int) + q.off)⟫ ⋆ P) := by
  unfold Zig.ptrLt
  refine bind (ptrAddr_of hpb h) fun x => lift fun hx => ?_
  refine bind (ptrAddr_of hqb h') fun y => lift fun hy => ?_
  subst hx hy
  exact conseq (ret (Q := fun r => ⟪r = decide ((A : Int) + p.off < (A' : Int) + q.off)⟫ ⋆ P) _)
    (fun _ hh => sep_lift.mpr ⟨rfl, hh⟩) (fun _ _ h => h)

/-- The model's bounds check of an item `s[i]` in bounds: no effect. -/
theorem checkIndex_of {w : Nat} {len i : BitVec w} (h : i.toNat < len.toNat) :
    FTTotalTriple P (checkIndex len i) (fun _ => P) := by
  unfold checkIndex; rw [if_pos h]; exact ret (Q := fun _ => P) ()

/-- The bounds check of an item of an operand with a sentinel (`i ≤ len`): no effect. -/
theorem checkSentinelIndex_of {w : Nat} {len i : BitVec w} (h : i.toNat ≤ len.toNat) :
    FTTotalTriple P (checkSentinelIndex len i) (fun _ => P) := by
  unfold checkSentinelIndex; rw [if_pos h]; exact ret (Q := fun _ => P) ()

end FTTotalTriple

namespace FTotalTriple

variable {P : FAssn} {p q : Ptr} {b b' : BlockId} {A A' : Nat}

/-- **Pointer `<=`** of two pointers into blocks at known addresses: the addresses compared. -/
theorem ptrLe_of (hpb : p.block = some b) (hqb : q.block = some b') (h : AddrOf b A P)
    (h' : AddrOf b' A' P) :
    FTotalTriple P (Zig.ptrLe p q) (fun r => ⟪r = decide ((A : Int) + p.off ≤ (A' : Int) + q.off)⟫ ⋆ P) :=
  (FTTotalTriple.ptrLe_of hpb hqb h h').toFTotalTriple

/-- **Pointer `<`** of two pointers into blocks at known addresses: the addresses compared. -/
theorem ptrLt_of (hpb : p.block = some b) (hqb : q.block = some b') (h : AddrOf b A P)
    (h' : AddrOf b' A' P) :
    FTotalTriple P (Zig.ptrLt p q) (fun r => ⟪r = decide ((A : Int) + p.off < (A' : Int) + q.off)⟫ ⋆ P) :=
  (FTTotalTriple.ptrLt_of hpb hqb h h').toFTotalTriple

end FTotalTriple

attribute [fsym] FTotalTriple.ptrLe_of FTotalTriple.ptrLt_of

/-! ## Bounds checks of item accesses -/

namespace FTotalTriple

variable {P : FAssn} {w : Nat} {len i : BitVec w}

/-- The model's bounds check of an item `s[i]` in bounds: no effect. -/
@[fsym] theorem checkIndex_of (h : i.toNat < len.toNat) : FTotalTriple P (checkIndex len i) (fun _ => P) :=
  (FTTotalTriple.checkIndex_of h).toFTotalTriple

/-- The bounds check of an item of an operand with a sentinel (`i ≤ len`): no effect. -/
@[fsym] theorem checkSentinelIndex_of (h : i.toNat ≤ len.toNat) :
    FTotalTriple P (checkSentinelIndex len i) (fun _ => P) :=
  (FTTotalTriple.checkSentinelIndex_of h).toFTotalTriple

end FTotalTriple

/-! ## Byte operations on regions

The native rules of owned bytes (`Ops.lean`: `load_bytesAt`, `store_bytesAt`, `memset_bytesAt`,
`memmove_bytesAt`) with the region's alignment and kind. -/

/-- Owned bytes may carry stale size labels and a kind with the same normal form. An
authority for their block supplies its physical metadata; relabelling preserves the bytes,
the authority and every frame. -/
theorem EUpd.region_extent {p : Ptr} {A S Sz a : Nat} {K Kactual : BlockKind}
    {bs : Array Byte} {b : BlockId} {q : Frac} (hpb : p.block = some b) (hpos : 0 < bs.size) :
    EUpd (up (regionIn p A S K a bs) ⋆ bauth b Sz Kactual q)
      (up (regionIn p A Sz Kactual a bs) ⋆ bauth b Sz Kactual q) := by
  intro m r rF hh hp hs
  obtain ⟨blk, hb, -, -, -, -, hkind⟩ :=
    (Owns.within (Owns.region (a := a) (S := S) hpb hpos)
      (Within.sepL (Within.refl _))).block hh hp
  obtain ⟨blk', hb', -, -, hactual, -⟩ := hh.bauth (sep_comm hp)
  rw [hb] at hb'; cases hb'
  exact EUpd.frame (EUpd.relabel (by rw [← hactual]; exact hkind)) m r rF hh hp hs

namespace FTotalTriple

variable {p : Ptr} {A S : Nat} {K : BlockKind} {a : Nat} {bs : Array Byte}

/-- **A rule on a region from the rule on its owned bytes** (`up_view`): the region's alignment
and kind are facts of its labels, which the bytes keep. -/
theorem region_of {α : Type} {c : MemM α} {φ : α → Prop} {Q : α → Array Byte}
    (ht : (A + p.off.toNat) % a = 0 → K ≠ .constGlobal →
      FTotalTriple (up (bytesAt p A S K bs)) c (fun v => ⟪φ v⟫ ⋆ up (bytesAt p A S K (Q v)))) :
    FTotalTriple (up (regionIn p A S K a bs)) c (fun v => ⟪φ v⟫ ⋆ up (regionIn p A S K a (Q v))) :=
  up_view fun _ ⟨hA, hK, hb⟩ => ⟨_, _, ht hA hK, hb, fun _ _ hb' => ⟨hA, hK, hb'⟩⟩

/-- `region_of` for a step without a returned fact. -/
theorem region_of' {α : Type} {c : MemM α} {Q : α → Array Byte}
    (ht : (A + p.off.toNat) % a = 0 → K ≠ .constGlobal →
      FTotalTriple (up (bytesAt p A S K bs)) c (fun v => up (bytesAt p A S K (Q v)))) :
    FTotalTriple (up (regionIn p A S K a bs)) c (fun v => up (regionIn p A S K a (Q v))) :=
  up_view' fun _ ⟨hA, hK, hb⟩ => ⟨_, _, ht hA hK, hb, fun _ _ hb' => ⟨hA, hK, hb'⟩⟩

/-- A whole byte region and its complete extent can be released. Typed pieces can expose
their regions and join before this rule; no struct type or module-specific rule is needed. -/
@[fsym] theorem free_region {b : BlockId} {Sz : Nat} {Kactual : BlockKind}
    (hpb : p.block = some b) (hS : bs.size = Sz) (h0 : p.off = 0) (hpos : 0 < Sz)
    (hK : Kactual ≠ .constGlobal) :
    FTotalTriple (up (regionIn p A S K a bs) ⋆ bext b Sz Kactual) (Zig.free p) (fun _ => emp) :=
  FTotalTriple.eupd (EUpd.region_extent hpb (by omega))
    ((FTotalTriple.free hpb hS h0 hpos hK).pre fun _ h =>
      sep_mono_left (fun _ hr => ⟨hr.1.2.2, hr.2⟩) h)

/-- The same region view of the native top-of-stack release, retaining its exact stack refund. -/
@[fsym] theorem free_sp_region {b : BlockId} {Sz t Stack D ℓ c : Nat} {Kactual : BlockKind}
    (hpb : p.block = some b) (hS : bs.size = Sz) (h0 : p.off = 0) (hpos : 0 < Sz)
    (hK : Kactual ≠ .constGlobal) (hD : D = ℓ + c) :
    FTotalTriple ((up (regionIn p A S K a bs) ⋆ bext b Sz Kactual) ⋆
      (ent t (some b) ℓ c ⋆ sp t Stack D)) (Zig.free p) (fun _ => sp t Stack ℓ) :=
  FTotalTriple.eupd (EUpd.frame (EUpd.region_extent hpb (by omega)))
    ((FTotalTriple.free_sp hpb hS h0 hpos hK hD).pre fun _ h =>
      sep_mono_left (fun _ hr => sep_mono_left (fun _ hb => ⟨hb.1.2.2, hb.2⟩) hr) h)

/-- The bytes of a defined-byte memset are a plain replicated byte array, for every count
and byte value. Read providers can use their ordinary array facts after this normalization. -/
@[fsym_arith] theorem _root_.Zig.memsetBytes_byte (n : Nat) (v : BitVec 8) :
    memsetBytes n (some v) = Array.replicate n (Byte.int v) := by
  simp only [memsetBytes, Enc.encode_byte]
  exact Region.flatten_replicate_single _ _

/-- The bytes of an undefined memset are undefined bytes, for every item type and count (the
twin of `memsetBytes_byte`): what `memsetRegion` leaves for `@memset(_, undefined)` at any
alignment. -/
@[fsym_arith] theorem _root_.Zig.memsetBytes_undef {T : Type} [Enc T] (n : Nat) :
    memsetBytes n (none : Option T) = Array.replicate (n * Enc.size T) .undef := by
  simp only [memsetBytes]
  exact Array.flatten_replicate_replicate

/-! ### Reads of bytes (the arithmetic normalization of a provider's `Enc.decode (bs.extract lo hi)`)

A read normalizes the bytes it reads: through a store that wrote other bytes, a memset's item, a
replicated byte, the prefix that a reallocation kept; and then decodes them. -/

/-- Bytes that a write did not touch are the old ones. -/
@[fsym_arith] theorem _root_.Zig.extract_writeBytes_other {a cs : Array Byte} {o lo hi : Nat}
    (h : o + cs.size ≤ a.size) (hlo : lo ≤ hi) (hhi : hi ≤ a.size)
    (hd : o + cs.size ≤ lo ∨ hi ≤ o) :
    (writeBytes a o cs).extract lo hi = a.extract lo hi := by
  have := extract_writeBytes_disjoint a o cs lo (hi - lo) h (by omega) (by omega)
  rwa [Nat.add_sub_cancel' hlo] at this

/-- The bytes that a write wrote are its bytes. A read of a struct's field after stores of
other fields goes through them (`extract_writeBytes_other`) to the field's write; when a part's
bytes are not closed (a `bool` of an abstract encoding, `BoolEnc`) this ends the read. -/
@[fsym_arith] theorem _root_.Zig.extract_writeBytes_written {a cs : Array Byte} {o lo hi : Nat}
    (h : o + cs.size ≤ a.size) (hlo : lo = o) (hhi : hi = o + cs.size) :
    (writeBytes a o cs).extract lo hi = cs := by
  subst lo hi; exact extract_writeBytes a o cs h

/-- Bytes strictly within a write are the written ones: a part of a stored value (its integer's
sub-word: `decode_extract_encode_bitVec`). `extract_writeBytes_written` is the whole write. -/
@[fsym_arith] theorem _root_.Zig.extract_writeBytes_inner {a cs : Array Byte} {o lo hi : Nat}
    (h : o + cs.size ≤ a.size) (hlo : o ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ o + cs.size)
    (_hlt : hi - lo < cs.size) :
    (writeBytes a o cs).extract lo hi = cs.extract (lo - o) (hi - o) := by
  have := extract_writeBytes_in a cs o lo (hi - lo) h hlo (by omega)
  rwa [Nat.add_sub_cancel' hle, show lo - o + (hi - lo) = hi - o by omega] at this

/-- An item of a defined-value memset is the value's encoding. -/
@[fsym_arith] theorem _root_.Zig.extract_memsetBytes_item {T : Type} [Enc T] [LawfulEnc T]
    {count lo hi : Nat} {v : T} (hpos : 0 < Enc.size T) (hitem : lo % Enc.size T = 0)
    (hhi : hi = lo + Enc.size T) (hfit : hi ≤ count * Enc.size T) :
    (memsetBytes count (some v)).extract lo hi = Enc.encode v := by
  have hw := LawfulEnc.size_encode v
  have hj : lo / Enc.size T < count := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
  have hk : Enc.size T * (lo / Enc.size T) = lo := by
    have := Nat.mod_add_div lo (Enc.size T); omega
  have he := Array.extract_flatten_replicate (Enc.encode v) count (lo / Enc.size T) hj
  subst hhi
  simpa only [memsetBytes, hw, hk] using he

/-- Bytes of a replicated byte within its extent. -/
@[fsym_arith] theorem _root_.Zig.extract_replicate_le {α : Type} {a : α} {n i j : Nat} (h : j ≤ n) :
    (Array.replicate n a).extract i j = Array.replicate (j - i) a := by
  simp [Array.extract_replicate, Nat.min_eq_left h]

/-- One byte decodes to itself (as the read of a replicated byte leaves it, `replicate 1`: a
singleton `#[b]` would not match `extract_replicate_le` when a one-byte memset is read). -/
@[fsym_arith] theorem _root_.Zig.decode_byte (v : BitVec 8) :
    (Enc.decode (Array.replicate 1 (Byte.int v)) : Result (BitVec 8)) = pure v := by
  rw [Array.replicate_one, ← Enc.encode_byte]; exact LawfulEnc.decode_encode v

attribute [fsym_arith] LawfulEnc.decode_encode

/-- Bytes within a kept prefix (`keepsPrefix old new`, a reallocation's) are the old ones. -/
theorem _root_.Zig.extract_of_keepsPrefix {old new : Array Byte} {lo hi : Nat}
    (hk : keepsPrefix old new) (h1 : hi ≤ old.size) (h2 : hi ≤ new.size) :
    new.extract lo hi = old.extract lo hi := by
  unfold keepsPrefix at hk
  have := congrArg (fun a => Array.extract a lo hi) hk
  simp only [Array.extract_extract, Nat.zero_add, Nat.min_eq_left h1, Nat.min_eq_left h2] at this
  exact this

open Lean Meta Simp in
/-- A read `x.extract lo hi` of bytes `x` that a fact `keepsPrefix old x` of the context relates to
`old` (a reallocation's kept bytes): `old.extract lo hi`, when `hi` is within both (by the
discharger). -/
simproc [fsym_arith] keptExtract (Array.extract _ _ _) := fun e => do
  unless e.isAppOfArity ``Array.extract 4 do return .continue
  let x := e.getArg! 1
  unless x.isFVar do return .continue
  let (lo, hi) := (e.getArg! 2, e.getArg! 3)
  for d in ← getLCtx do
    if d.isImplementationDetail || !d.type.isAppOfArity ``Zig.keepsPrefix 2 then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Zig.keepsPrefix 2 && ty.appArg! == x do continue
    let old := ty.appFn!.appArg!
    -- (no cycle: `old` mentions `x`, or a fact `keepsPrefix x old` leads back; a reallocation's
    -- facts form a chain, old to new)
    if old.containsFVar x.fvarId! then continue
    if old.isFVar && (← getLCtx).any fun d' => d'.type.isAppOfArity ``Zig.keepsPrefix 2 &&
        d'.type.appFn!.appArg! == x && d'.type.appArg! == old then continue
    let some p1 ← (← getMethods).discharge? (← mkAppM ``LE.le #[hi, ← mkAppM ``Array.size #[old]])
      | continue
    let some p2 ← (← getMethods).discharge? (← mkAppM ``LE.le #[hi, ← mkAppM ``Array.size #[x]])
      | continue
    let pf ← mkAppOptM ``Zig.extract_of_keepsPrefix #[old, x, lo, hi, d.toExpr, p1, p2]
    return .visit { expr := ← mkAppM ``Array.extract #[old, lo, hi], proof? := pf }
  return .continue

/-- Set a whole region to `n` copies of a lawful encoded value, or to undefined bytes. The
native byte rule handles zero-sized encodings and empty ranges as well. The count is a `usize`
of any width (`memsetOf`); `memsetRegion` is the 64-bit instance. -/
@[fsym] theorem memsetRegionOf {T : Type} [Enc T] [LawfulEnc T] {w : Nat} {n : BitVec w}
    {v : Option T} {al : Nat} (hn : n.toNat * Enc.size T = bs.size) (hal : al ∣ a) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.memsetOf al p n v)
      (fun _ => up (regionIn p A S K a (memsetBytes n.toNat v))) := by
  have hsz : (memsetBytes n.toNat v).size = n.toNat * Enc.size T := by
    cases v <;> simp [memsetBytes, LawfulEnc.size_encode]
  refine region_of' fun ha hK => ?_
  have t := memsetOf_bytesAt (q := p) (k := 0) (A := A) (S := S) (bs := bs)
    (n := n) (v := v) hsz (by omega)
    (by simpa using Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hal (Nat.dvd_of_mod_eq_zero ha))) hK
  simpa only [Int.natCast_zero, Ptr.add_zero, writeBytes_all (hsz.trans hn)] using t

@[fsym] theorem memsetRegion {T : Type} [Enc T] [LawfulEnc T] {n : BitVec 64}
    {v : Option T} {al : Nat} (hn : n.toNat * Enc.size T = bs.size) (hal : al ∣ a) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.memset al p n v)
      (fun _ => up (regionIn p A S K a (memsetBytes n.toNat v))) :=
  memsetRegionOf hn hal

/-- **`@memset`** of all of the owned bytes at `p`, of any block but a `const` global's: the
bytes that a contract hands over as bytes, not as a region (the slice of a fill function,
`randomFillPre`). The count is a `usize` of any width; `memset_bytesAt_all` is the 64-bit
instance. -/
@[fsym] theorem memsetOf_bytesAt_all {T : Type} [Enc T] [LawfulEnc T] {w : Nat} {n : BitVec w}
    {v : Option T} {al : Nat} (hn : n.toNat * Enc.size T = bs.size)
    (ha : (A + p.off.toNat) % al = 0) (hK : K ≠ .constGlobal) :
    FTotalTriple (up (bytesAt p A S K bs)) (Zig.memsetOf al p n v)
      (fun _ => up (bytesAt p A S K (memsetBytes n.toNat v))) := by
  have hsz : (memsetBytes n.toNat v).size = n.toNat * Enc.size T := by
    cases v <;> simp [memsetBytes, LawfulEnc.size_encode]
  have t := memsetOf_bytesAt (q := p) (k := 0) (A := A) (S := S) (K := K) (bs := bs)
    (n := n) (v := v) hsz (by omega) (by simpa using ha) hK
  simpa only [Int.natCast_zero, Ptr.add_zero, writeBytes_all (hsz.trans hn)] using t

@[fsym] theorem memset_bytesAt_all {T : Type} [Enc T] [LawfulEnc T] {n : BitVec 64}
    {v : Option T} {al : Nat} (hn : n.toNat * Enc.size T = bs.size)
    (ha : (A + p.off.toNat) % al = 0) (hK : K ≠ .constGlobal) :
    FTotalTriple (up (bytesAt p A S K bs)) (Zig.memset al p n v)
      (fun _ => up (bytesAt p A S K (memsetBytes n.toNat v))) :=
  memsetOf_bytesAt_all hn ha hK

/-- **`@memset(region, undefined)`** of all `n` bytes of a region: the region's bytes become
undefined (the `@memset` of `allocBytesWithAlignment` and of `free`). The count is a `usize` of
any width; `memsetUndef` is the 64-bit instance. -/
@[fsym] theorem memsetUndefOf {w : Nat} {n : BitVec w} (hn : n.toNat = bs.size) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.memsetOf (α := BitVec 8) 1 p n none)
      (fun _ => up (regionIn p A S K a (Array.replicate n.toNat .undef))) := by
  have e : memsetBytes n.toNat (none : Option (BitVec 8)) = Array.replicate n.toNat .undef := by
    rw [memsetBytes_undef, Region.enc_size_byte, Nat.mul_one]
  have t := memsetRegionOf (p := p) (A := A) (S := S) (K := K) (T := BitVec 8) (n := n) (v := none)
    (by simpa only [Region.enc_size_byte, Nat.mul_one] using hn) (Nat.one_dvd a)
  simpa only [e] using t

@[fsym] theorem memsetUndef {n : BitVec 64} (hn : n.toNat = bs.size) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.memset (α := BitVec 8) 1 p n none)
      (fun _ => up (regionIn p A S K a (Array.replicate n.toNat .undef))) :=
  memsetUndefOf hn

/-- **Store of an item** `v` at item `i` of a region (aligned to `al`): its bytes are `v`'s. The
index is a `usize` of any width; `regionStore` is the 64-bit instance. -/
@[fsym] theorem regionStoreOf {T : Type} [Enc T] [LawfulEnc T] {w : Nat} {i : BitVec w} {al : Nat}
    (v : T) (hpos : 0 < Enc.size T) (ho : Enc.size T * i.toNat + Enc.size T ≤ bs.size)
    (hal : al ∣ a) (halo : al ∣ Enc.size T * i.toNat) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.store al (p.elemOf (Enc.size T) i) v)
      (fun _ => up (regionIn p A S K a (writeBytes bs (Enc.size T * i.toNat) (Enc.encode v)))) := by
  rw [Ptr.elemOf_eq]
  exact region_of' fun hA hK => store_bytesAt v (by rw [LawfulEnc.size_encode]; exact hpos)
    (by rw [LawfulEnc.size_encode]; exact ho) (mod_add_dvd hA hal halo) hK

@[fsym] theorem regionStore {T : Type} [Enc T] [LawfulEnc T] {i : BitVec 64} {al : Nat} (v : T)
    (hpos : 0 < Enc.size T) (ho : Enc.size T * i.toNat + Enc.size T ≤ bs.size) (hal : al ∣ a)
    (halo : al ∣ Enc.size T * i.toNat) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.store al (p.elem (Enc.size T) i) v)
      (fun _ => up (regionIn p A S K a (writeBytes bs (Enc.size T * i.toNat) (Enc.encode v)))) :=
  regionStoreOf v hpos ho hal halo

/-! ### Loads of bytes whose decoding is known

A load at any place of a region whose bytes there decode to `v`, by the arithmetic normalization of
reads (`extract_writeBytes_inner`, `decode_extract_encode_bitVec`, …): a byte of an integer that a
store or an atomic store wrote. `fsym` finds `v`; when the bytes do not normalize to a value the
rule does not apply. The rules come before the more specific loads below, which are tried first,
and the one at the region's own pointer before the ones at a formed pointer, so it does not carve
a region out for them. -/

/-- The load at the region's own pointer. -/
@[fsym] theorem regionLoadDecode0 {T : Type} [Enc T] {al : Nat} {v : T}
    (hpos : 0 < Enc.size T) (ho : Enc.size T ≤ bs.size) (hal : al ∣ a)
    (hv : Enc.decode (bs.extract 0 (Enc.size T)) = pure v) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.load T al p)
      (fun r => ⟪r = v⟫ ⋆ up (regionIn p A S K a bs)) := by
  refine region_of fun hA _ => ?_
  have t := load_bytesAt (q := p) (k := 0) (al := al) (A := A) (S := S) (K := K) (bs := bs) (v := v)
    hpos (by simpa using ho) (by simpa using mod_add_dvd hA hal (Nat.dvd_zero al))
    (by simpa using hv)
  simpa only [Int.natCast_zero, Ptr.add_zero] using t

/-- The load through a pointer formed with `Ptr.add`. -/
@[fsym] theorem regionLoadDecodeAdd {T : Type} [Enc T] {k : Int} {al : Nat} {v : T}
    (hpos : 0 < Enc.size T) (h0 : 0 ≤ k) (ho : k.toNat + Enc.size T ≤ bs.size) (hal : al ∣ a)
    (halo : al ∣ k.toNat)
    (hv : Enc.decode (bs.extract k.toNat (k.toNat + Enc.size T)) = pure v) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.load T al (p.add k))
      (fun r => ⟪r = v⟫ ⋆ up (regionIn p A S K a bs)) := by
  have e : p.add k = p.add ((k.toNat : Nat) : Int) := by rw [Int.toNat_of_nonneg h0]
  rw [e]
  exact region_of fun hA _ => load_bytesAt hpos ho (mod_add_dvd hA hal halo) hv

/-- `regionLoadDecodeAdd` at item `i`. The index is a `usize` of any width; `regionLoadDecode` is
the 64-bit instance. -/
@[fsym] theorem regionLoadDecodeOf {T : Type} [Enc T] {w : Nat} {i : BitVec w} {al : Nat} {v : T}
    (hpos : 0 < Enc.size T) (ho : Enc.size T * i.toNat + Enc.size T ≤ bs.size) (hal : al ∣ a)
    (halo : al ∣ Enc.size T * i.toNat)
    (hv : Enc.decode (bs.extract (Enc.size T * i.toNat) (Enc.size T * i.toNat + Enc.size T)) =
      pure v) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.load T al (p.elemOf (Enc.size T) i))
      (fun r => ⟪r = v⟫ ⋆ up (regionIn p A S K a bs)) := by
  rw [Ptr.elemOf_eq]
  exact region_of fun hA _ => load_bytesAt hpos ho (mod_add_dvd hA hal halo) hv

@[fsym] theorem regionLoadDecode {T : Type} [Enc T] {i : BitVec 64} {al : Nat} {v : T}
    (hpos : 0 < Enc.size T) (ho : Enc.size T * i.toNat + Enc.size T ≤ bs.size) (hal : al ∣ a)
    (halo : al ∣ Enc.size T * i.toNat)
    (hv : Enc.decode (bs.extract (Enc.size T * i.toNat) (Enc.size T * i.toNat + Enc.size T)) =
      pure v) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.load T al (p.elem (Enc.size T) i))
      (fun r => ⟪r = v⟫ ⋆ up (regionIn p A S K a bs)) :=
  regionLoadDecodeOf hpos ho hal halo hv

/-- **Load of an item that a store wrote** (at item `i`, byte `o`): its value. The index is a
`usize` of any width; `regionLoadWritten` is the 64-bit instance. -/
@[fsym] theorem regionLoadWrittenOf {T : Type} [Enc T] [LawfulEnc T] {w : Nat} {i : BitVec w}
    {al o : Nat} {v : T}
    (hpos : 0 < Enc.size T) (ho : o + Enc.size T ≤ bs.size) (hoi : Enc.size T * i.toNat = o)
    (hal : al ∣ a) (halo : al ∣ o) :
    FTotalTriple (up (regionIn p A S K a (writeBytes bs o (Enc.encode v))))
      (Zig.load T al (p.elemOf (Enc.size T) i))
      (fun r => ⟪r = v⟫ ⋆ up (regionIn p A S K a (writeBytes bs o (Enc.encode v)))) := by
  have hw := LawfulEnc.size_encode v
  have hs : (writeBytes bs o (Enc.encode v)).size = bs.size := writeBytes_size _ _ _ (by omega)
  rw [Ptr.elemOf_eq, hoi]
  refine region_of fun hA _ => load_bytesAt hpos (by omega) (mod_add_dvd hA hal halo) ?_
  have e := extract_writeBytes bs o (Enc.encode v) (by omega)
  rw [hw] at e
  rw [e]; exact LawfulEnc.decode_encode v

@[fsym] theorem regionLoadWritten {T : Type} [Enc T] [LawfulEnc T] {i : BitVec 64} {al o : Nat} {v : T}
    (hpos : 0 < Enc.size T) (ho : o + Enc.size T ≤ bs.size) (hoi : Enc.size T * i.toNat = o)
    (hal : al ∣ a) (halo : al ∣ o) :
    FTotalTriple (up (regionIn p A S K a (writeBytes bs o (Enc.encode v))))
      (Zig.load T al (p.elem (Enc.size T) i))
      (fun r => ⟪r = v⟫ ⋆ up (regionIn p A S K a (writeBytes bs o (Enc.encode v)))) :=
  regionLoadWrittenOf hpos ho hoi hal halo

/-- **Store of an item** `v` at byte offset `k` of a region (a pointer formed by `ptrProject`
with `Ptr.add`). -/
@[fsym] theorem regionStoreAdd {T : Type} [Enc T] [LawfulEnc T] {k : Int} {al : Nat} (v : T)
    (hpos : 0 < Enc.size T) (h0 : 0 ≤ k) (ho : k.toNat + Enc.size T ≤ bs.size) (hal : al ∣ a)
    (halo : al ∣ k.toNat) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.store al (p.add k) v)
      (fun _ => up (regionIn p A S K a (writeBytes bs k.toNat (Enc.encode v)))) := by
  have e : p.add k = p.add ((k.toNat : Nat) : Int) := by rw [Int.toNat_of_nonneg h0]
  rw [e]
  exact region_of' fun hA hK => store_bytesAt v (by rw [LawfulEnc.size_encode]; exact hpos)
    (by rw [LawfulEnc.size_encode]; exact ho) (mod_add_dvd hA hal halo) hK

/-- **Load of an item that a store wrote**, through a pointer formed with `Ptr.add`. -/
@[fsym] theorem regionLoadWrittenAdd {T : Type} [Enc T] [LawfulEnc T] {k : Int} {al o : Nat} {v : T}
    (hpos : 0 < Enc.size T) (ho : o + Enc.size T ≤ bs.size) (hko : k = (o : Int))
    (hal : al ∣ a) (halo : al ∣ o) :
    FTotalTriple (up (regionIn p A S K a (writeBytes bs o (Enc.encode v))))
      (Zig.load T al (p.add k))
      (fun r => ⟪r = v⟫ ⋆ up (regionIn p A S K a (writeBytes bs o (Enc.encode v)))) := by
  have hw := LawfulEnc.size_encode v
  have hs : (writeBytes bs o (Enc.encode v)).size = bs.size := writeBytes_size _ _ _ (by omega)
  subst hko
  refine region_of fun hA _ => load_bytesAt hpos (by omega) (mod_add_dvd hA hal halo) ?_
  have e := extract_writeBytes bs o (Enc.encode v) (by omega)
  rw [hw] at e
  rw [e]; exact LawfulEnc.decode_encode v

/-- **Store of an item** `v` at the start of a region (the pointer itself: the first field).
Not `@[fsym]`: as a default rule it carves a region at a store through a formed pointer instead
of `regionStoreAdd`'s in-place update (`tests/roadmap/sep-auto/Region.lean`). -/
theorem regionStore0 {T : Type} [Enc T] [LawfulEnc T] {al : Nat} (v : T)
    (hpos : 0 < Enc.size T) (ho : Enc.size T ≤ bs.size) (hal : al ∣ a) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.store al p v)
      (fun _ => up (regionIn p A S K a (writeBytes bs 0 (Enc.encode v)))) := by
  have t := regionStoreAdd (p := p) (A := A) (S := S) (K := K) (a := a) (bs := bs) (k := 0)
    (al := al) v hpos (Int.le_refl 0) (by simpa using ho) hal (Nat.dvd_zero al)
  simpa only [Ptr.add_zero, Int.toNat_zero] using t

/-- **Load of an item that a store wrote** at the start of a region (with `regionStore0`). -/
theorem regionLoadWritten0 {T : Type} [Enc T] [LawfulEnc T] {al : Nat} {v : T}
    (hpos : 0 < Enc.size T) (ho : Enc.size T ≤ bs.size) (hal : al ∣ a) :
    FTotalTriple (up (regionIn p A S K a (writeBytes bs 0 (Enc.encode v)))) (Zig.load T al p)
      (fun r => ⟪r = v⟫ ⋆ up (regionIn p A S K a (writeBytes bs 0 (Enc.encode v)))) := by
  have t := regionLoadWrittenAdd (p := p) (A := A) (S := S) (K := K) (a := a) (bs := bs) (k := 0)
    (o := 0) (al := al) (v := v) hpos (by simpa using ho) (by simp) hal (Nat.dvd_zero al)
  simpa only [Ptr.add_zero] using t

/-- Two separately owned byte ranges (any kinds) do not overlap as the model's `@memcpy` check
sees them. -/
theorem _root_.Zig.Region.bytes_not_overlaps {d s : Ptr} {A' S' : Nat} {K' : BlockKind}
    {bd bsrc : Array Byte} {n : Nat} {h : Heap} (hnd : n ≤ bd.size) (hns : n ≤ bsrc.size)
    (hp : (bytesAt d A S K bd ∗ bytesAt s A' S' K' bsrc) h) : d.overlaps s n = false := by
  obtain ⟨h₁, h₂, hd, rfl, ⟨b, hb, h0, hl⟩, ⟨b', hb', h0', hl'⟩⟩ := hp
  unfold Ptr.overlaps
  rw [Bool.eq_false_iff]
  simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hb, hb', Option.some.injEq]
  rintro ⟨⟨⟨hn, rfl⟩, h1⟩, h2⟩
  obtain ⟨x, hx1, hx2⟩ : ∃ x, (d.off.toNat ≤ x ∧ x < d.off.toNat + n) ∧
      (s.off.toNat ≤ x ∧ x < s.off.toNat + n) :=
    ⟨Nat.max d.off.toNat s.off.toNat, by simp only [Nat.max_def]; split <;> omega,
      by simp only [Nat.max_def]; split <;> omega⟩
  have e1 := hl (b, x)
  have e2 := hl' (b, x)
  rw [if_pos ⟨rfl, hx1.1, by omega⟩] at e1
  rw [if_pos ⟨rfl, hx2.1, by omega⟩] at e2
  rcases hd (b, x) with e | e
  · rw [e] at e1; cases e1
  · rw [e] at e2; cases e2

/-- Two separate nonempty regions do not overlap as the model's `@memcpy` check sees them. -/
theorem _root_.Zig.Region.not_overlaps {d s : Ptr} {A' S' : Nat} {K' : BlockKind} {a' : Nat}
    {bd bsrc : Array Byte} {n : Nat} {h : Heap} (hnd : n ≤ bd.size) (hns : n ≤ bsrc.size)
    (hp : (regionIn d A S K a bd ∗ regionIn s A' S' K' a' bsrc) h) : d.overlaps s n = false := by
  obtain ⟨h₁, h₂, hd, rfl, ⟨-, -, hb₁⟩, ⟨-, -, hb₂⟩⟩ := hp
  exact Region.bytes_not_overlaps hnd hns ⟨h₁, h₂, hd, rfl, hb₁, hb₂⟩

/-- **`@memcpy`** of `n` items of `sz` bytes from the region `s` to the start of the separate
region `d`: the model's checks pass (equal counts; no overlap, by separation). -/
@[fsym] theorem memcpyRegionsOf {d s : Ptr} {A' S' : Nat} {K' : BlockKind} {a' sz da sa w : Nat}
    {bd bsrc : Array Byte} {n m : BitVec w} (hm : n.toNat = m.toNat) (hnd : n.toNat * sz ≤ bd.size)
    (hns : n.toNat * sz ≤ bsrc.size) (hda : da ∣ a) (hsa : sa ∣ a') :
    FTotalTriple (up (regionIn d A S K a bd) ⋆ up (regionIn s A' S' K' a' bsrc))
      (Zig.memcpyOf sz da sa d s n m)
      (fun _ => up (regionIn d A S K a (writeBytes bd 0 (bsrc.extract 0 (n.toNat * sz)))) ⋆
        up (regionIn s A' S' K' a' bsrc)) := by
  have e : n = m := BitVec.eq_of_toNat_eq hm
  subst e
  refine of_cases fun r hp => ?_
  have hov := Region.not_overlaps hnd hns (sep_up hp).1
  have ec : Zig.memcpyOf sz da sa d s n n = Zig.memmoveOf sz da sa d s n := by
    unfold Zig.memcpyOf; simp [hov]
  obtain ⟨r₁, r₂, hd, rfl, ⟨⟨hA, hK, hb₁⟩, hk₁, hg₁⟩, ⟨⟨hA', hK', hb₂⟩, hk₂, hg₂⟩⟩ := hp
  have t := memmoveOf_bytesAt (d := d) (s := s) (k := 0) (j := 0) (A := A) (S := S) (K := K)
    (A' := A') (S' := S') (K' := K') (bd := bd) (bsrc := bsrc) (sz := sz) (da := da) (sa := sa)
    (n := n) (by omega) (by omega) (mod_add_dvd hA hda (Nat.dvd_zero _))
    (mod_add_dvd hA' hsa (Nat.dvd_zero _)) hK
  simp only [Int.natCast_zero, Ptr.add_zero, Nat.zero_add] at t
  refine ⟨_, _, ec ▸ t, ⟨r₁, r₂, hd, rfl, ⟨hb₁, hk₁, hg₁⟩, ⟨hb₂, hk₂, hg₂⟩⟩, fun _ _ h => ?_⟩
  obtain ⟨q₁, q₂, hdq, rfl, ⟨hq₁, hk₁', hg₁'⟩, ⟨hq₂, hk₂', hg₂'⟩⟩ := h
  exact ⟨q₁, q₂, hdq, rfl, ⟨⟨hA, hK, hq₁⟩, hk₁', hg₁'⟩, ⟨⟨hA', hK', hq₂⟩, hk₂', hg₂'⟩⟩

/-- `@memcpy` of a whole region onto a separate one of the same size: a copy of its bytes. The
counts are `usize`s of any width. -/
@[fsym] theorem memcpyRegionsAllOf {d s : Ptr} {A' S' : Nat} {K' : BlockKind}
    {a' sz da sa w : Nat} {bd bsrc : Array Byte} {n m : BitVec w} (hm : n.toNat = m.toNat)
    (hnd : n.toNat * sz = bd.size) (hns : n.toNat * sz = bsrc.size) (hda : da ∣ a) (hsa : sa ∣ a') :
    FTotalTriple (up (regionIn d A S K a bd) ⋆ up (regionIn s A' S' K' a' bsrc))
      (Zig.memcpyOf sz da sa d s n m)
      (fun _ => up (regionIn d A S K a bsrc) ⋆ up (regionIn s A' S' K' a' bsrc)) := by
  have e : writeBytes bd 0 (bsrc.extract 0 (n.toNat * sz)) = bsrc := by
    rw [Array.extract_eq_self_of_le (by omega), writeBytes_all (by omega)]
  have t := memcpyRegionsOf (d := d) (s := s) (A := A) (S := S) (K := K) (a := a) (A' := A')
    (S' := S') (K' := K') (a' := a') (sz := sz) (da := da) (sa := sa) (bd := bd) (bsrc := bsrc)
    (n := n) (m := m) hm (by omega) (by omega) hda hsa
  rw [e] at t; exact t

/-! `memcpyRegionsOf` and `memcpyRegionsAllOf` at 64 bits (`Zig.memcpy`). -/

@[fsym] theorem memcpyRegions {d s : Ptr} {A' S' : Nat} {K' : BlockKind} {a' sz da sa : Nat}
    {bd bsrc : Array Byte} {n m : BitVec 64} (hm : n.toNat = m.toNat) (hnd : n.toNat * sz ≤ bd.size)
    (hns : n.toNat * sz ≤ bsrc.size) (hda : da ∣ a) (hsa : sa ∣ a') :
    FTotalTriple (up (regionIn d A S K a bd) ⋆ up (regionIn s A' S' K' a' bsrc))
      (Zig.memcpy sz da sa d s n m)
      (fun _ => up (regionIn d A S K a (writeBytes bd 0 (bsrc.extract 0 (n.toNat * sz)))) ⋆
        up (regionIn s A' S' K' a' bsrc)) :=
  memcpyRegionsOf hm hnd hns hda hsa

@[fsym] theorem memcpyRegionsAll {d s : Ptr} {A' S' : Nat} {K' : BlockKind} {a' sz da sa : Nat}
    {bd bsrc : Array Byte} {n m : BitVec 64} (hm : n.toNat = m.toNat) (hnd : n.toNat * sz = bd.size)
    (hns : n.toNat * sz = bsrc.size) (hda : da ∣ a) (hsa : sa ∣ a') :
    FTotalTriple (up (regionIn d A S K a bd) ⋆ up (regionIn s A' S' K' a' bsrc))
      (Zig.memcpy sz da sa d s n m)
      (fun _ => up (regionIn d A S K a bsrc) ⋆ up (regionIn s A' S' K' a' bsrc)) :=
  memcpyRegionsAllOf hm hnd hns hda hsa

/-- **`@memcpy`** of `n` items of `sz` bytes from owned bytes `s` of any kind (a `[]const u8`
argument, which may be a constant global's) to the start of the separate region `d`: the model's
checks pass (equal counts; no overlap, by separation; the source's alignment from its address). -/
@[fsym] theorem memcpyBytesOf {d s : Ptr} {A' S' : Nat} {K' : BlockKind} {sz da sa w : Nat}
    {bd bsrc : Array Byte} {n m : BitVec w} (hm : n.toNat = m.toNat) (hnd : n.toNat * sz ≤ bd.size)
    (hns : n.toNat * sz ≤ bsrc.size) (hda : da ∣ a) (hsa : (A' + s.off.toNat) % sa = 0) :
    FTotalTriple (up (regionIn d A S K a bd) ⋆ up (bytesAt s A' S' K' bsrc))
      (Zig.memcpyOf sz da sa d s n m)
      (fun _ => up (regionIn d A S K a (writeBytes bd 0 (bsrc.extract 0 (n.toNat * sz)))) ⋆
        up (bytesAt s A' S' K' bsrc)) := by
  have e : n = m := BitVec.eq_of_toNat_eq hm
  subst e
  refine of_cases fun r hp => ?_
  have hov : d.overlaps s (n.toNat * sz) = false := by
    obtain ⟨h₁, h₂, hd, he, ⟨-, -, hb₁⟩, hb₂⟩ := (sep_up hp).1
    exact Region.bytes_not_overlaps hnd hns ⟨h₁, h₂, hd, he, hb₁, hb₂⟩
  have ec : Zig.memcpyOf sz da sa d s n n = Zig.memmoveOf sz da sa d s n := by
    unfold Zig.memcpyOf; simp [hov]
  obtain ⟨r₁, r₂, hd, rfl, ⟨⟨hA, hK, hb₁⟩, hk₁, hg₁⟩, ⟨hb₂, hk₂, hg₂⟩⟩ := hp
  have t := memmoveOf_bytesAt (d := d) (s := s) (k := 0) (j := 0) (A := A) (S := S) (K := K)
    (A' := A') (S' := S') (K' := K') (bd := bd) (bsrc := bsrc) (sz := sz) (da := da) (sa := sa)
    (n := n) (by omega) (by omega) (mod_add_dvd hA hda (Nat.dvd_zero _))
    (by rw [Nat.add_zero]; exact hsa) hK
  simp only [Int.natCast_zero, Ptr.add_zero, Nat.zero_add] at t
  refine ⟨_, _, ec ▸ t, ⟨r₁, r₂, hd, rfl, ⟨hb₁, hk₁, hg₁⟩, ⟨hb₂, hk₂, hg₂⟩⟩, fun _ _ h => ?_⟩
  obtain ⟨q₁, q₂, hdq, rfl, ⟨hq₁, hk₁', hg₁'⟩, ⟨hq₂, hk₂', hg₂'⟩⟩ := h
  exact ⟨q₁, q₂, hdq, rfl, ⟨⟨hA, hK, hq₁⟩, hk₁', hg₁'⟩, ⟨hq₂, hk₂', hg₂'⟩⟩

/-- `@memcpy` of whole owned bytes of any kind onto a separate region of the same size. -/
@[fsym] theorem memcpyBytesAllOf {d s : Ptr} {A' S' : Nat} {K' : BlockKind} {sz da sa w : Nat}
    {bd bsrc : Array Byte} {n m : BitVec w} (hm : n.toNat = m.toNat)
    (hnd : n.toNat * sz = bd.size) (hns : n.toNat * sz = bsrc.size) (hda : da ∣ a)
    (hsa : (A' + s.off.toNat) % sa = 0) :
    FTotalTriple (up (regionIn d A S K a bd) ⋆ up (bytesAt s A' S' K' bsrc))
      (Zig.memcpyOf sz da sa d s n m)
      (fun _ => up (regionIn d A S K a bsrc) ⋆ up (bytesAt s A' S' K' bsrc)) := by
  have e : writeBytes bd 0 (bsrc.extract 0 (n.toNat * sz)) = bsrc := by
    rw [Array.extract_eq_self_of_le (by omega), writeBytes_all (by omega)]
  have t := memcpyBytesOf (d := d) (s := s) (A := A) (S := S) (K := K) (a := a) (A' := A')
    (S' := S') (K' := K') (sz := sz) (da := da) (sa := sa) (bd := bd) (bsrc := bsrc)
    (n := n) (m := m) hm (by omega) (by omega) hda hsa
  rw [e] at t; exact t

/-! `memcpyBytesOf` and `memcpyBytesAllOf` at 64 bits (`Zig.memcpy`). -/

@[fsym] theorem memcpyBytes {d s : Ptr} {A' S' : Nat} {K' : BlockKind} {sz da sa : Nat}
    {bd bsrc : Array Byte} {n m : BitVec 64} (hm : n.toNat = m.toNat) (hnd : n.toNat * sz ≤ bd.size)
    (hns : n.toNat * sz ≤ bsrc.size) (hda : da ∣ a) (hsa : (A' + s.off.toNat) % sa = 0) :
    FTotalTriple (up (regionIn d A S K a bd) ⋆ up (bytesAt s A' S' K' bsrc))
      (Zig.memcpy sz da sa d s n m)
      (fun _ => up (regionIn d A S K a (writeBytes bd 0 (bsrc.extract 0 (n.toNat * sz)))) ⋆
        up (bytesAt s A' S' K' bsrc)) :=
  memcpyBytesOf hm hnd hns hda hsa

@[fsym] theorem memcpyBytesAll {d s : Ptr} {A' S' : Nat} {K' : BlockKind} {sz da sa : Nat}
    {bd bsrc : Array Byte} {n m : BitVec 64} (hm : n.toNat = m.toNat) (hnd : n.toNat * sz = bd.size)
    (hns : n.toNat * sz = bsrc.size) (hda : da ∣ a) (hsa : (A' + s.off.toNat) % sa = 0) :
    FTotalTriple (up (regionIn d A S K a bd) ⋆ up (bytesAt s A' S' K' bsrc))
      (Zig.memcpy sz da sa d s n m)
      (fun _ => up (regionIn d A S K a bsrc) ⋆ up (bytesAt s A' S' K' bsrc)) :=
  memcpyBytesAllOf hm hnd hns hda hsa

/-- **A store of a value over a whole owned region** of the value's size at an address aligned
for the store: the region holds its encoding, labelled with the store's alignment (a fresh node's
`next` word). The region's size is a fact of the precondition, so the planner carves the region
out of a larger one, whatever alignment label that piece has. Not `@[fsym]`: a region keeps its
alignment label by default (`regionStore`). -/
theorem region_storeAll {T : Type} [Enc T] [LawfulEnc T] {al : Nat} (v : T) (hpos : 0 < Enc.size T)
    (hA : (A + p.off.toNat) % al = 0) :
    FTotalTriple (FAssn.ex fun bs : Array Byte => ⟪bs.size = Enc.size T⟫ ⋆ up (regionIn p A S K a bs))
      (Zig.store al p v) (fun _ => up (regionIn p A S K al (Enc.encode v))) := by
  refine FTotalTriple.ex fun bs => FTotalTriple.lift fun hs => ?_
  have hc : (Enc.encode v).size = bs.size := (LawfulEnc.size_encode v).trans hs.symm
  refine (region_of' (a := a) fun _ hK => ?_).post fun _ _ h => ⟨⟨hA, h.1.2.1, h.1.2.2⟩, h.2⟩
  have t := store_bytesAt (q := p) (k := 0) (al := al) (A := A) (S := S) (K := K) (bs := bs) v
    (by omega) (by omega) (by simpa using hA) hK
  simpa only [Int.natCast_zero, Ptr.add_zero, writeBytes_all hc] using t

/-- **Raw bytes stored over a whole owned region** of their size (`region_storeAll`, for a store of no value:
`storeUndef` of a fresh node's header word). -/
theorem region_storeBytesAll {al : Nat} {bs' : Array Byte} (hn : 0 < bs'.size) (hA : (A + p.off.toNat) % al = 0) :
    FTotalTriple (FAssn.ex fun bs : Array Byte => ⟪bs.size = bs'.size⟫ ⋆ up (regionIn p A S K a bs))
      (Zig.storeBytes p al bs') (fun _ => up (regionIn p A S K al bs')) := by
  refine FTotalTriple.ex fun bs => FTotalTriple.lift fun hs => ?_
  refine (region_of' (a := a) fun _ hK => ?_).post fun _ _ h => ⟨⟨hA, h.1.2.1, h.1.2.2⟩, h.2⟩
  have t := storeBytes_bytesAt (q := p) (k := 0) (al := al) (A := A) (S := S) (K := K) (bs := bs) hn
    (by omega) (by simpa using hA) hK
  simpa only [Int.natCast_zero, Ptr.add_zero, writeBytes_all hs.symm] using t

end FTotalTriple

/-! ## Words over plain bytes

Memory that an allocator hands out is plain bytes, whatever atomic layout an earlier user left
over them (`tests/roadmap/alloc-arena/HeaderTagCX.lean`): an 8-byte region of it is a word with
some tag constraint (`wpts`), on which the atomic thread rules and the plain rules of
`AtomicPlain.lean` apply. -/

/-- **A region of 8 bytes is a word** with any tag constraint: its constraints dropped
(`Holds.untag`). An update, not a view: a word is shown as a region by `wpts_view`. -/
theorem wpts_of_region {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte} {v : BitVec 64}
    (hsz : bs.size = 8) (hv : intOfBytes 64 bs = pure v) :
    EUpd (up (regionIn p A S K 8 bs)) (wpts p v) := fun _ r _ hh h _ =>
  ⟨r.untag, hh.untag, wpts_of_up h.1.1 h.1.2.1 hsz hv ⟨h.1.2.2, h.2⟩⟩

/-- **A word stored over an owned region of 8 bytes** is a word with any tag constraint
(`region_storeAll`, `wpts_of_region`): a header word of memory that an allocator granted. -/
theorem FTotalTriple.region_store_wpts {p : Ptr} {A S : Nat} {K : BlockKind} {a : Nat}
    (x : BitVec 64) (hA : (A + p.off.toNat) % 8 = 0) :
    FTotalTriple (FAssn.ex fun bs : Array Byte => ⟪bs.size = 8⟫ ⋆ up (regionIn p A S K a bs))
      (Zig.store 8 p x) (fun _ => wpts p x) :=
  (FTotalTriple.region_storeAll (a := a) x (by decide) hA).eupd_post fun _ =>
    wpts_of_region (LawfulEnc.size_encode x) (LawfulEnc.decode_encode x)

/-- **A packed struct stored over an owned region of 8 bytes** is a word of its bits with any tag
constraint (`region_store_wpts`; `he`: the generated `Enc` of a packed struct encodes its bits). -/
theorem FTotalTriple.region_storePacked_wpts {p : Ptr} {A S : Nat} {K : BlockKind} {a : Nat}
    {T : Type} [Enc T] [Packed T 64] (w : T)
    (he : (Enc.encode : T → Array Byte) = fun x => Enc.encode (Packed.toBits x))
    (hA : (A + p.off.toNat) % 8 = 0) :
    FTotalTriple (FAssn.ex fun bs : Array Byte => ⟪bs.size = 8⟫ ⋆ up (regionIn p A S K a bs))
      (Zig.store 8 p w) (fun _ => wpts p (Packed.toBits w)) := by
  have e : Zig.store 8 p w = Zig.store 8 p (Packed.toBits w) := by
    show Zig.storeBytes p 8 (Enc.encode w) = Zig.storeBytes p 8 (Enc.encode (Packed.toBits w))
    rw [he]
  rw [e]; exact FTotalTriple.region_store_wpts (a := a) _ hA

/-! ## Items of any encoding

The item rules above (`regionStore`, `regionLoadWritten` and their `Add` forms) ask for
`LawfulEnc T`: every value of `T` reads back from its bytes. Not every item type has that
instance: a float's NaN has undefined bytes (`Float.detMask`), so a load of them is
`.unspecified`. The rules here are stated for every `Enc T` and ask for what one step needs, as
facts about the one value:

* a **store** needs the size of the value's bytes (`regionStoreEnc`, `regionStoreAddEnc`): the
  region holds the bytes afterwards, whatever they are (as `Auto.storeEnc_region` at a region's
  start);
* a **load** of bytes a store wrote needs that this value reads back (`regionLoadEnc`,
  `regionLoadAddEnc`, `regionLoadEnc0` at the region's start).

Both facts hold for every value of a `LawfulEnc` type, so these rules and the ones above give the
same triple where both apply. For an item type without a `LawfulEnc` instance the rules above
leave that instance open and `fsym` takes these. For a float the two facts are
`Float.size_encode` and the decidable read-back `Float.decidableReadsBack`
(`ZigLean/ReprCast.lean`, which a proof about floats in memory imports): a float constant's
read-back is its NaN check. -/

namespace FTotalTriple

variable {p : Ptr} {A S : Nat} {K : BlockKind} {a : Nat} {bs : Array Byte}

/-- **Store an item** `v` of any encoding at the start of a region (the region's own pointer, as
a field at offset 0 is written): its bytes are `v`'s. Declared before `regionStoreAddEnc`, so a
store through `p.add k` takes that rule first (later rules are tried first) and is not carved
out of the region as a region of its own. -/
@[fsym] theorem regionStoreEnc0 {T : Type} [Enc T] {al : Nat} (v : T)
    (hsz : (Enc.encode v).size = Enc.size T) (hpos : 0 < Enc.size T) (ho : Enc.size T ≤ bs.size)
    (hal : al ∣ a) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.store al p v)
      (fun _ => up (regionIn p A S K a (writeBytes bs 0 (Enc.encode v)))) := by
  have t : FTotalTriple (up (regionIn p A S K a bs)) (Zig.store al (p.add ((0 : Nat) : Int)) v)
      (fun _ => up (regionIn p A S K a (writeBytes bs 0 (Enc.encode v)))) :=
    region_of' fun hA hK => store_bytesAt v (by rw [hsz]; exact hpos)
      (by rw [hsz]; simpa using ho) (mod_add_dvd hA hal (Nat.dvd_zero al)) hK
  simpa only [Int.natCast_zero, Ptr.add_zero] using t

/-- **Load an item a store wrote** at the start of a region (its own pointer), for a value `v`
that reads back from its bytes (`hdec`): its value (`regionStoreEnc0`'s store read back). Declared
before `regionLoadAddEnc`, so a load through `p.add k` takes that rule first, as a store does. -/
@[fsym] theorem regionLoadEnc0 {T : Type} [Enc T] {al : Nat} {v : T}
    (hsz : (Enc.encode v).size = Enc.size T) (hdec : Enc.decode (Enc.encode v) = pure v)
    (hpos : 0 < Enc.size T) (ho : Enc.size T ≤ bs.size) (hal : al ∣ a) :
    FTotalTriple (up (regionIn p A S K a (writeBytes bs 0 (Enc.encode v)))) (Zig.load T al p)
      (fun r => ⟪r = v⟫ ⋆ up (regionIn p A S K a (writeBytes bs 0 (Enc.encode v)))) := by
  have hs : (writeBytes bs 0 (Enc.encode v)).size = bs.size := writeBytes_size _ _ _ (by omega)
  have t : FTotalTriple (up (regionIn p A S K a (writeBytes bs 0 (Enc.encode v))))
      (Zig.load T al (p.add ((0 : Nat) : Int)))
      (fun r => ⟪r = v⟫ ⋆ up (regionIn p A S K a (writeBytes bs 0 (Enc.encode v)))) := by
    refine region_of fun hA _ => load_bytesAt hpos (by omega) (mod_add_dvd hA hal (Nat.dvd_zero al)) ?_
    have e := extract_writeBytes bs 0 (Enc.encode v) (by omega)
    rw [hsz] at e
    rw [e]; exact hdec
  simpa only [Int.natCast_zero, Ptr.add_zero] using t

/-- **Store an item** `v` of any encoding at the byte offset `k` of a region (a pointer formed
by `ptrProject` or `Ptr.add`, aligned to `al`): its bytes are `v`'s. `hsz` is the one fact about
`v`'s encoding the step needs. -/
@[fsym] theorem regionStoreAddEnc {T : Type} [Enc T] {k : Int} {al : Nat} (v : T)
    (hsz : (Enc.encode v).size = Enc.size T) (hpos : 0 < Enc.size T) (h0 : 0 ≤ k)
    (ho : k.toNat + Enc.size T ≤ bs.size) (hal : al ∣ a) (halo : al ∣ k.toNat) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.store al (p.add k) v)
      (fun _ => up (regionIn p A S K a (writeBytes bs k.toNat (Enc.encode v)))) := by
  have e : p.add k = p.add ((k.toNat : Nat) : Int) := by rw [Int.toNat_of_nonneg h0]
  rw [e]
  exact region_of' fun hA hK => store_bytesAt v (by rw [hsz]; exact hpos)
    (by rw [hsz]; exact ho) (mod_add_dvd hA hal halo) hK

/-- **Load an item a store wrote** at the byte offset `o`, through a pointer formed with
`Ptr.add`, for a value `v` that reads back from its bytes (`hdec`): its value. -/
@[fsym] theorem regionLoadAddEnc {T : Type} [Enc T] {k : Int} {al o : Nat} {v : T}
    (hsz : (Enc.encode v).size = Enc.size T) (hdec : Enc.decode (Enc.encode v) = pure v)
    (hpos : 0 < Enc.size T) (ho : o + Enc.size T ≤ bs.size) (hko : k = (o : Int))
    (hal : al ∣ a) (halo : al ∣ o) :
    FTotalTriple (up (regionIn p A S K a (writeBytes bs o (Enc.encode v))))
      (Zig.load T al (p.add k))
      (fun r => ⟪r = v⟫ ⋆ up (regionIn p A S K a (writeBytes bs o (Enc.encode v)))) := by
  have hs : (writeBytes bs o (Enc.encode v)).size = bs.size := writeBytes_size _ _ _ (by omega)
  subst hko
  refine region_of fun hA _ => load_bytesAt hpos (by omega) (mod_add_dvd hA hal halo) ?_
  have e := extract_writeBytes bs o (Enc.encode v) (by omega)
  rw [hsz] at e
  rw [e]; exact hdec

/-- **Store an item** `v` of any encoding at item `i` of a region (aligned to `al`): its bytes are
`v`'s. The index is a `usize` of any width; `regionStoreEnc` is the 64-bit instance. -/
@[fsym] theorem regionStoreEncOf {T : Type} [Enc T] {w : Nat} {i : BitVec w} {al : Nat} (v : T)
    (hsz : (Enc.encode v).size = Enc.size T) (hpos : 0 < Enc.size T)
    (ho : Enc.size T * i.toNat + Enc.size T ≤ bs.size) (hal : al ∣ a)
    (halo : al ∣ Enc.size T * i.toNat) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.store al (p.elemOf (Enc.size T) i) v)
      (fun _ => up (regionIn p A S K a (writeBytes bs (Enc.size T * i.toNat) (Enc.encode v)))) := by
  rw [Ptr.elemOf_eq]
  exact region_of' fun hA hK => store_bytesAt v (by rw [hsz]; exact hpos)
    (by rw [hsz]; exact ho) (mod_add_dvd hA hal halo) hK

@[fsym] theorem regionStoreEnc {T : Type} [Enc T] {i : BitVec 64} {al : Nat} (v : T)
    (hsz : (Enc.encode v).size = Enc.size T) (hpos : 0 < Enc.size T)
    (ho : Enc.size T * i.toNat + Enc.size T ≤ bs.size) (hal : al ∣ a)
    (halo : al ∣ Enc.size T * i.toNat) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.store al (p.elem (Enc.size T) i) v)
      (fun _ => up (regionIn p A S K a (writeBytes bs (Enc.size T * i.toNat) (Enc.encode v)))) :=
  regionStoreEncOf v hsz hpos ho hal halo

/-- **Load an item a store wrote** (at item `i`, byte `o`), for a value `v` that reads back from
its bytes (`hdec`): its value. The index is a `usize` of any width; `regionLoadEnc` is the 64-bit
instance. -/
@[fsym] theorem regionLoadEncOf {T : Type} [Enc T] {w : Nat} {i : BitVec w} {al o : Nat} {v : T}
    (hsz : (Enc.encode v).size = Enc.size T) (hdec : Enc.decode (Enc.encode v) = pure v)
    (hpos : 0 < Enc.size T) (ho : o + Enc.size T ≤ bs.size) (hoi : Enc.size T * i.toNat = o)
    (hal : al ∣ a) (halo : al ∣ o) :
    FTotalTriple (up (regionIn p A S K a (writeBytes bs o (Enc.encode v))))
      (Zig.load T al (p.elemOf (Enc.size T) i))
      (fun r => ⟪r = v⟫ ⋆ up (regionIn p A S K a (writeBytes bs o (Enc.encode v)))) := by
  rw [Ptr.elemOf_eq, hoi]
  exact regionLoadAddEnc hsz hdec hpos ho rfl hal halo

@[fsym] theorem regionLoadEnc {T : Type} [Enc T] {i : BitVec 64} {al o : Nat} {v : T}
    (hsz : (Enc.encode v).size = Enc.size T) (hdec : Enc.decode (Enc.encode v) = pure v)
    (hpos : 0 < Enc.size T) (ho : o + Enc.size T ≤ bs.size) (hoi : Enc.size T * i.toNat = o)
    (hal : al ∣ a) (halo : al ∣ o) :
    FTotalTriple (up (regionIn p A S K a (writeBytes bs o (Enc.encode v))))
      (Zig.load T al (p.elem (Enc.size T) i))
      (fun r => ⟪r = v⟫ ⋆ up (regionIn p A S K a (writeBytes bs o (Enc.encode v)))) :=
  regionLoadEncOf hsz hdec hpos ho hoi hal halo

end FTotalTriple

/-! ## In a thread

The byte operations above are their sequential rules with the locality of the access: `fsym`
applies them in a thread goal itself (`FTTotalTriple.ofSeq`, `Fsym/AutoThread.lean`), with the
region's owned bytes (`OwnsPtr.regionIn_in`). The pointer order and bounds checks are thread rules
by their proofs. -/

/-- The `n` bytes at `q`, inside a region at `p`. -/
theorem OwnsPtr.regionIn_in {p q : Ptr} {A S a n : Nat} {K : BlockKind} {bs : Array Byte}
    (hq : q.block = p.block) (h0 : p.off ≤ q.off) (hk : q.off.toNat + n ≤ p.off.toNat + bs.size) :
    OwnsPtr (up (regionIn p A S K a bs)) q n := by
  rintro b hb r ⟨⟨-, -, hbt⟩, hk', hg⟩
  exact OwnsPtr.bytesAt_in hq h0 hk b hb r ⟨hbt, hk', hg⟩

attribute [fsym_provider] OwnsPtr.regionIn_in

attribute [fsym] FTTotalTriple.ptrLe_of FTTotalTriple.ptrLt_of FTTotalTriple.checkIndex_of
  FTTotalTriple.checkSentinelIndex_of

end Zig
