import ZigLean.Sep.Sync.Mutex
import ZigLean.Sep.Sync.Word
import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Conc.Share
import ZigLean.Sep.Thread.WPSteps
import ZigLean.Sep.Sync.LockSteps

/-!
# A client's struct on the stack, with sync words in the protocol's rest

A client program of the sync objects (`handoff`, `gatePair`, …) keeps its shared struct in
block 0, a stack block of `main`: an `io` prefix (0.16.0 and 0.17.1 `std.Io`; length 0 when there
is none), the sync objects' words and the data their mutex owns. The protocol's rest holds the
bytes of `io` (read-shared) and the struct's full extent, which pins the block for every thread's
step, and the cells of the futex words that no thread owns (a condition's state and epoch, an
event's word), as the memory's cells (`cellsAt`).

`StructLo` is that layout: the size and alignment, the length of `io`, and the bytes `W` of the
words in the rest. This module states once, for every such layout and every lock `L` in block 0,
the facts each client protocol needs about its rest: `Rest.split` (one word's cells and the
others), `Rest.step` (after a step at one word), `Rest.congr`, `blk_of` (the extent in the rest
pins the block), `cells_same` (a step that keeps the rest keeps the words' cells) and
`BlkOk.lstep` (a step of the lock's code keeps the block), `Rest.word_cells` (after a step at one
word, the block and the other words' cells), and `BlkOk.freeable` / `BlkOk.freeable_races`
(`main` may free the struct after its joins). A client's family of futex words in the rest is
`Words` (`.box`, `.apart`, `.word`, `.fp`); an aligned address is aligned for a divisor (`mod_of_dvd`). The read of
`io` is one rule, `FLock.Fits.wp_readIo`: the protocol shows that its rest holds `io`'s part
(`Rest.ioPart`, or the rest itself when it is `io`'s part, `IoRest`), and `IoRest.io_rest` and
`io_cov` discharge `FLock.Fits.wp_readRest`'s obligations.

A struct with no `io` prefix has the extent alone as `io`'s part (`IoRest.of_bext`); a client's
padding is `main`'s part, not the rest's.

Its clients are the protocols of `gatePair` (`Proofs/Sync/Gate/Protocol.lean`), `handoff`
(`Proofs/Shared/Handoff/Protocol.lean`), `mutexCounter` (`Proofs/Shared/MutexCounter/Protocol.lean`),
`semaphoreCounter` (`Proofs/Sync/SemCounter/Protocol.lean`), the mailbox
(`Proofs/Sync/Mailbox/Protocol.lean`), the snapshot cache (`Proofs/Sync/SnapshotCache.lean`) and
the wait group (`Proofs/Threadsync/WaitGroup/Protocol.lean`, whose group state in the rest is a
64-bit word: `Rest.split` and `Rest.step` hold for a word of every width).
-/

namespace Zig

open Conc FAssn

/-- Two resources with the same heap, knowledge and ghost part are equal. -/
theorem Res.eq_of {a b : Res} (hh : a.heap = b.heap) (hk : a.know = b.know) (hg : a.gh = b.gh) :
    a = b := by
  cases a; cases b; simp only at hh hk hg; subst hh hk hg; rfl

/-- A client's struct in block 0 on the stack (module doc): its size and alignment, the length
of the `io` prefix, and the bytes `W` of the futex words in the protocol's rest, which lie in the
struct. -/
structure StructLo where
  size : Nat
  align : Nat
  io : Nat
  W : Zig.Loc → Prop
  [dec : DecidablePred W]
  w_in : ∀ l, W l → l.1 = 0 ∧ l.2 < size

attribute [instance] StructLo.dec

/-- The struct (block 0). -/
def sPtr : Ptr := ⟨some 0, 0⟩

namespace StructLo

variable (S : StructLo)

/-- The accesses to the bytes of `io` (`0 .. io` of the struct; a zero-length access touches
none). -/
def IoR (e : FootprintEntry) : Prop := e.block = 0 ∧ 0 < e.len ∧ e.off < S.io

/-- The bytes of `io` and the struct's full extent, in the protocol's rest. The extent pins the
block (its size and kind) for every thread's step, so the cells of the words in the rest are the
memory's at every stop (`Rest`, `cells_same`). -/
def IoRest (r : Res) : Prop :=
  ∃ A bs, A % S.align = 0 ∧ bs.size = S.io ∧
    (S.io = Enc.size Io → Enc.decode bs = pure (⟨⟩ : Io)) ∧
    (up (bytesAt sPtr A S.size .stack bs) ⋆ bext 0 S.size .stack) r

/-- The protocol's rest `rX`: the cells of the words `W`, and `io`. -/
def Rest (rX : Res) (m : Mem) : Prop :=
  ∃ rIO, S.IoRest rIO ∧ (∀ l, S.W l → rIO.heap l = none) ∧ rX = rsum (cellsAt S.W m) rIO

/-- Block 0 is the live struct, `size` bytes on the stack. -/
def BlkOk (m : Mem) : Prop :=
  ∃ blk, m.blocks[0]? = some blk ∧ blk.live = true ∧ blk.bytes.size = S.size ∧ blk.kind = .stack

variable {S}

/-- **A word of those in the rest**, of every width: its cells and the others. -/
theorem Rest.split {n nb : Nat} {rX : Res} {m : Mem} {V : Word n nb} (hV : ∀ l, V.In l → S.W l)
    (h : S.Rest rX m) : ∃ rY, rX = rsum (V.cellsR m) rY ∧ ∀ l, V.In l → rY.heap l = none := by
  obtain ⟨rIO, -, hIO, rfl⟩ := h
  refine ⟨rsum (cellsAt (fun l => S.W l ∧ ¬ V.In l) m) rIO, Res.eq_of ?_ ?_ ?_, fun l hl => ?_⟩
  · funext l
    simp only [FHeap.union_apply, Word.cellsR]
    by_cases hw : V.In l
    · rw [cellsAt_of hw, cellsAt_of (hV l hw), cellsAt_none (fun h => h.2 hw), hIO l (hV l hw)]
      simp
    · rw [cellsAt_none hw]
      by_cases hb : S.W l
      · rw [cellsAt_of hb, cellsAt_of (W := fun l => S.W l ∧ ¬ V.In l) ⟨hb, hw⟩]; simp
      · rw [cellsAt_none hb, cellsAt_none (W := fun l => S.W l ∧ ¬ V.In l) (fun h => hb h.1)]
        simp
  · simp [cellsAt, Word.cellsR, Know.none_union]
  · simp [cellsAt, Word.cellsR]
  · simp only [FHeap.union_apply]
    rw [cellsAt_none (W := fun l => S.W l ∧ ¬ V.In l) (fun h => h.2 hl), hIO l (hV l hl)]; rfl

/-- After a step that changes only the bytes of the word `V` among those in the rest (the others'
cells stay), the rest has `V`'s new cells. -/
theorem Rest.step {n nb : Nat} {rX rY : Res} {m m' : Mem} {V : Word n nb}
    (hV : ∀ l, V.In l → S.W l)
    (h : S.Rest rX m) (hX : rX = rsum (V.cellsR m) rY) (hY : ∀ l, V.In l → rY.heap l = none)
    (hm : ∀ l, S.W l → ¬ V.In l → m'.heap l = m.heap l) :
    S.Rest (rsum (V.cellsR m') rY) m' := by
  obtain ⟨rIO, hR, hIO, rfl⟩ := h
  have hk : rY.know = rIO.know := by
    have := congrArg Res.know hX; simpa [cellsAt, Word.cellsR, Know.none_union] using this.symm
  have hg : rY.gh = rIO.gh := by
    have := congrArg Res.gh hX; simpa [cellsAt, Word.cellsR] using this.symm
  refine ⟨rIO, hR, hIO, Res.eq_of ?_ ?_ ?_⟩
  · funext l
    have hl := congrFun (congrArg Res.heap hX) l
    simp only [FHeap.union_apply, Word.cellsR] at hl ⊢
    by_cases hw : V.In l
    · rw [cellsAt_of hw, cellsAt_of (hV l hw), hY l hw, hIO l (hV l hw)]
    · rw [cellsAt_none hw, Option.none_or] at hl ⊢
      rw [← hl]
      by_cases hb : S.W l
      · rw [cellsAt_of hb, cellsAt_of hb, hm l hb hw]
      · rw [cellsAt_none hb, cellsAt_none hb]
  · simp [cellsAt, Word.cellsR, Know.none_union, hk]
  · simp [cellsAt, Word.cellsR, hg]

/-- A step that keeps the cells of the words in the rest keeps the rest. -/
theorem Rest.congr {rX : Res} {m m' : Mem} (h : S.Rest rX m)
    (hm : ∀ l, S.W l → m'.heap l = m.heap l) : S.Rest rX m' := by
  obtain ⟨rIO, hR, hIO, rfl⟩ := h
  refine ⟨rIO, hR, hIO, Res.eq_of ?_ rfl rfl⟩
  funext l
  simp only [FHeap.union_apply]
  by_cases hb : S.W l
  · rw [cellsAt_of hb, cellsAt_of hb, hm l hb]
  · rw [cellsAt_none hb, cellsAt_none hb]

/-- **The struct is block 0**: live, `size` bytes on the stack (the extent in the rest), for
every lock whose invariant has the rest. -/
theorem blk_of {γ : Type} {L : FLock γ} {G : ThreadId → γ} {rX : Res} {m m₀ : Mem}
    (hi : L.Inv G rX m) (hr : S.Rest rX m₀) : S.BlkOk m := by
  obtain ⟨rL, ho, -⟩ := hi.rest
  obtain ⟨rT, -, hh⟩ := ho.holds
  have he := hh.swap.extTrue
  obtain ⟨rIO, ⟨A, bs, -, -, -, r₁, r₂, -, rfl, -, h2⟩, -, rfl⟩ := hr
  simp only at he
  rw [Ghost.add_comm] at he; replace he := ExtTrue.of_add he
  rw [Ghost.add_comm] at he; replace he := ExtTrue.of_add he
  rw [Ghost.add_comm] at he; replace he := ExtTrue.of_add he
  rw [Ghost.add_comm] at he; replace he := ExtTrue.of_add he
  rw [bauth_eq h2] at he
  obtain ⟨blk, h1, h2, h3, h4, -⟩ := (he 0).1 S.size .stack (by simp [Ghost.atExt, ECell.auth1])
  exact ⟨blk, h1, h2, h3, h4⟩

theorem heap_blk {m : Mem} {blk : Block} (hb : m.blocks[0]? = some blk) (hl : blk.live = true)
    (hk : blk.kind = .stack) {x : Nat} (hx : x < blk.bytes.size) :
    m.heap (0, x) = some ⟨blk.bytes[x], blk.addr, blk.bytes.size, blk.kind⟩ := by
  simp [Mem.heap, hb, hl, hx, hk, BlockKind.mappedLo]

/-- **A step that keeps the rest keeps the words' cells**: the lock's invariant after it has them
up to `Cell.norm`, and the extent in the rest pins the block. -/
theorem cells_same {γ : Type} {L : FLock γ} {G' : ThreadId → γ} {rX : Res} {m m' : Mem}
    (hbk : S.BlkOk m) (hi' : L.Inv G' rX m') (hr : S.Rest rX m) :
    ∀ l, S.W l → m'.heap l = m.heap l := by
  rintro ⟨b, x⟩ hl
  obtain ⟨h0, hx⟩ := S.w_in _ hl
  simp only at h0 hx; subst h0
  obtain ⟨blk, hb, hlv, hs, hk⟩ := hbk
  obtain ⟨blk', hb', hlv', hs', hk'⟩ := blk_of hi' hr
  have e := heap_blk hb hlv hk (by omega : x < blk.bytes.size)
  have e' := heap_blk hb' hlv' hk' (by omega : x < blk'.bytes.size)
  have hrc := hi'.restCell (l := (0, x))
    (fc := ⟨⟨blk.bytes[x], blk.addr, blk.bytes.size, blk.kind⟩, none⟩) (by
    obtain ⟨rIO, -, hIO, rfl⟩ := hr
    simp only [FHeap.union_apply, cellsAt_of hl, e, hIO (0, x) hl]
    rfl)
  rw [e', e]
  rw [e'] at hrc
  simp only [Option.map_some, Option.some.injEq, Cell.norm, Cell.mk.injEq] at hrc
  obtain ⟨hby, had, -⟩ := hrc
  simp only [Option.some.injEq, Cell.mk.injEq]
  exact ⟨hby, had, by omega, by rw [hk, hk']⟩

/-- `io`'s part of the rest has the bytes of `io` (a struct whose rest is `io`'s part alone, as
`mutexCounter`'s, uses it directly). -/
theorem IoRest.rest_io {r : Res} (h : S.IoRest r) {x : Nat} (hx : x < S.io) :
    r.heap (0, x) ≠ none := by
  obtain ⟨A, bs, -, hbs, -, r₁, r₂, -, rfl, h1, -⟩ := h
  exact rsum_heap_ne_l
    ((up_bytesAt_some h1 rfl (0, x)).mpr ⟨rfl, by simp [sPtr], by simp [sPtr, hbs]; omega⟩)

/-- **A struct with no `io` prefix**: `io`'s part of the rest is the struct's extent alone. -/
theorem IoRest.of_bext {r : Res} {A : Nat} (h0 : S.io = 0) (hA : A % S.align = 0)
    (h : bext 0 S.size .stack r) : S.IoRest r :=
  ⟨A, #[], hA, by rw [h0]; rfl, fun h => absurd (h0.symm.trans h) (by decide), rnil, r,
    (FHeap.disjoint_empty _).symm, (rnil_rsum r).symm,
    ⟨⟨0, rfl, Int.le_refl _, fun l => by simp [FHeap.erase, FHeap.empty]⟩, rfl, rfl⟩, h⟩

/-- The rest has the bytes of `io`. -/
theorem rest_io {rX : Res} {m : Mem} (hr : S.Rest rX m) {x : Nat} (hx : x < S.io) :
    rX.heap (0, x) ≠ none := by
  obtain ⟨rIO, hIO, -, rfl⟩ := hr
  exact rsum_heap_ne_r (hIO.rest_io hx)

/-- The rest has the cells of the words, where the memory has them. -/
theorem rest_W {rX : Res} {m : Mem} (hr : S.Rest rX m) (hw : ∀ l, S.W l → m.heap l ≠ none)
    {l : Zig.Loc} (hl : S.W l) : rX.heap.erase l ≠ none := by
  obtain ⟨rIO, -, -, rfl⟩ := hr
  have := cellsAt_some hl (hw l hl) (m := m)
  simp only [FHeap.erase, FHeap.union_apply, ne_eq, Option.map_eq_none_iff, Option.or_eq_none_iff,
    not_and]
  intro h; exact absurd h this

/-- `blk_of` for a rest whose ghost state is `io`'s. -/
theorem blk_ofG {γ : Type} {L : FLock γ} {G : ThreadId → γ} {rX rIO : Res} {m : Mem}
    (hi : L.Inv G rX m) (hIO : S.IoRest rIO) (hg : rX.gh = rIO.gh) : S.BlkOk m := by
  obtain ⟨rL, ho, -⟩ := hi.rest
  obtain ⟨rT, -, hh⟩ := ho.holds
  have he := hh.swap.extTrue
  obtain ⟨A, bs, -, -, -, r₁, r₂, -, rfl, -, h2⟩ := hIO
  simp only at he
  rw [Ghost.add_comm] at he; replace he := ExtTrue.of_add he
  rw [Ghost.add_comm] at he; replace he := ExtTrue.of_add he
  rw [hg, Ghost.add_comm] at he; replace he := ExtTrue.of_add he
  rw [bauth_eq h2] at he
  obtain ⟨blk, h1, h2, h3, h4, -⟩ := (he 0).1 S.size .stack (by simp [Ghost.atExt, ECell.auth1])
  exact ⟨blk, h1, h2, h3, h4⟩

/-- A byte of the struct that the rest after a step holds with its cell before it: the same cell
(the block is pinned). -/
theorem cell_eq {γ : Type} {L : FLock γ} {G' : ThreadId → γ} {rX' : Res} {m m' : Mem}
    (hbk : S.BlkOk m) (hbk' : S.BlkOk m') (hi' : L.Inv G' rX' m') {x : Nat} (hx : x < S.size)
    (hr : rX'.heap (0, x) = (m.heap (0, x)).map fun c => ⟨c, none⟩) :
    m'.heap (0, x) = m.heap (0, x) := by
  obtain ⟨blk, hb, hlv, hs, hk⟩ := hbk
  obtain ⟨blk', hb', hlv', hs', hk'⟩ := hbk'
  have e := heap_blk hb hlv hk (by omega : x < blk.bytes.size)
  have e' := heap_blk hb' hlv' hk' (by omega : x < blk'.bytes.size)
  rw [e] at hr
  have hrc := hi'.restCell (l := (0, x)) hr
  rw [e', e]
  rw [e'] at hrc
  simp only [Option.map_some, Option.some.injEq, Cell.norm, Cell.mk.injEq] at hrc
  obtain ⟨hby, had, -⟩ := hrc
  simp only [Option.some.injEq, Cell.mk.injEq]
  exact ⟨hby, had, by omega, by rw [hk, hk']⟩

/-- **After a step at a word `V` of the rest** (of every width), whose lock invariant has the
rest with `V`'s new cells: block 0 is the struct, and the cells of the other words in the rest
stay (the block is pinned, `cell_eq`). -/
theorem Rest.word_cells {γ : Type} {L : FLock γ} {G' : ThreadId → γ} {n nb : Nat} {V : Word n nb}
    {rY : Res} {m m' : Mem} (hr : S.Rest (rsum (V.cellsR m) rY) m) (hbk : S.BlkOk m)
    (hi' : L.Inv G' (rsum (V.cellsR m') rY) m') :
    S.BlkOk m' ∧ ∀ l, S.W l → ¬ V.In l → m'.heap l = m.heap l := by
  obtain ⟨rIO, hIO, hIOoff, hrX⟩ := hr
  have hg : rY.gh = rIO.gh := by
    have := congrArg Res.gh hrX; simpa [cellsAt, Word.cellsR] using this
  have hbk' := blk_ofG hi' hIO (by simp [cellsAt, Word.cellsR, hg])
  refine ⟨hbk', ?_⟩
  rintro ⟨b, x⟩ hl hw
  obtain ⟨h0, hx⟩ := S.w_in _ hl
  simp only at h0 hx; subst h0
  refine cell_eq hbk hbk' hi' hx ?_
  have := congrFun (congrArg Res.heap hrX) (0, x)
  simp only [FHeap.union_apply] at this ⊢
  rw [cellsAt_none hw, Option.none_or] at this ⊢
  rw [this, cellsAt_of hl, hIOoff (0, x) hl, Option.or_none]

/-- The frame of a step on a part with a lock's word and the rest `rX` (`FLock.Inv.wp_liftM`):
it has the rest's bytes, and the lock's. -/
theorem frame_rest {γ : Type} {L : FLock γ} {rX : Res} {m : Mem} {l : Zig.Loc}
    (h : rX.heap.erase l ≠ none) : (rsum (L.wordR m) rX).heap.erase l ≠ none := by
  simp only [rsum, FHeap.erase, FHeap.union_apply, ne_eq, Option.map_eq_none_iff,
    Option.or_eq_none_iff, not_and] at h ⊢
  intro _; exact h

theorem frame_word {γ : Type} {L : FLock γ} {G : ThreadId → γ} {rX : Res} {m : Mem}
    (hi : L.Inv G rX m) {x : Nat} (h1 : L.o ≤ x) (h2 : x < L.o + 4) :
    (rsum (L.wordR m) rX).heap.erase (L.b, x) ≠ none := by
  have := LockWord.wordR_some hi.w.blk (l := (L.b, x)) ⟨rfl, h1, h2⟩
  simp only [rsum, FHeap.erase, FHeap.union_apply, ne_eq, Option.map_eq_none_iff,
    Option.or_eq_none_iff, not_and]
  intro h; exact absurd h this

/-- A step of the code of a lock in the struct keeps the struct: it writes at most the lock's
bytes. -/
theorem BlkOk.lstep {γ : Type} {L : FLock γ} (hLb : L.b = 0) {t : ThreadId} {m m' : Mem}
    (hb : S.BlkOk m) (hs : L.Step t m m') : S.BlkOk m' := by
  obtain ⟨blk, hb, hl, hsz, hk⟩ := hb
  rcases hs.blocks with e | ⟨blk', bs, h1, -, h3, h4, h5⟩
  · exact ⟨blk, by rw [e]; exact hb, hl, hsz, hk⟩
  · rw [hLb] at h1
    rw [hb] at h1; cases h1
    refine ⟨{ blk with bytes := writeBytes blk.bytes L.o bs }, ?_, hl, ?_, hk⟩
    · rw [h5, hLb]; show (m.blocks.set! 0 _)[0]? = _
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt
        (Array.getElem?_eq_some_iff.mp hb).1]
    · show (writeBytes blk.bytes L.o bs).size = S.size
      rw [writeBytes_size _ _ _ (by rw [h3]; exact h4), hsz]

/-- The struct after a step that keeps each block as live, as large and of the same kind
(`FCond.MStep.block`, `FEvent.MStep.block`). -/
theorem BlkOk.of_block {m m' : Mem} (h : S.BlkOk m)
    (hb : ∀ (b : BlockId) (blk : Block), m.blocks[b]? = some blk → ∃ blk', m'.blocks[b]? = some blk' ∧
      blk'.live = blk.live ∧ blk'.bytes.size = blk.bytes.size ∧ blk'.kind = blk.kind) :
    S.BlkOk m' := by
  obtain ⟨blk, h1, h2, h3, h4⟩ := h
  obtain ⟨blk', e1, e2, e3, e4⟩ := hb _ _ h1
  exact ⟨blk', e1, by rw [e2]; exact h2, by rw [e3]; exact h3, by rw [e4]; exact h4⟩

/-- The struct after a step that keeps the blocks (a load). -/
theorem BlkOk.of_blocks {m m' : Mem} (h : S.BlkOk m) (e : m'.blocks = m.blocks) : S.BlkOk m' := by
  unfold BlkOk at h ⊢; rw [e]; exact h

/-- **The struct may be freed** once every clock is below the current thread's (`main` after its
joins): the premise of the library's free (`WP.liftMem_free`). -/
theorem BlkOk.freeable {m : Mem} (h : S.BlkOk m) (hc : m.ClocksLe) : m.Freeable 0 := by
  obtain ⟨blk, h1, h2, -, h4⟩ := h
  exact Mem.Freeable.of_clocksLe h1 h2 (by rw [h4]; nofun) hc

/-- **The struct may be freed** once no block's end races with an access (`main` after it joined
every thread: `freeRaces_of_joined`). -/
theorem BlkOk.freeable_races {m : Mem} (h : S.BlkOk m) (hr : ∀ b k, m.freeRaces b k = false) :
    m.Freeable 0 := by
  obtain ⟨blk, h1, h2, -, h4⟩ := h
  exact Mem.Freeable.intro h1 h2 (by rw [h4]; nofun) (hr _ _)

/-- Two words whose bytes are apart: the condition of `Word.keep_op` and `FCond.MStep.word`. -/
theorem apart_of {V V' : Word 32 4} (h : ∀ l, V'.In l → ¬ V.In l) :
    V.b ≠ V'.b ∨ V.o + 4 ≤ V'.o ∨ V'.o + 4 ≤ V.o := by
  by_cases hb : V.b = V'.b
  · refine .inr (Classical.byContradiction fun hc => ?_)
    by_cases h2 : V'.o ≤ V.o
    · exact h (V'.b, V.o) ⟨rfl, h2, by dsimp only; omega⟩
        ⟨hb.symm, Nat.le_refl _, by dsimp only; omega⟩
    · exact h (V'.b, V'.o) ⟨rfl, Nat.le_refl _, by dsimp only; omega⟩
        ⟨hb.symm, by dsimp only; omega, by dsimp only; omega⟩
  · exact .inl hb

/-- **A client's family `F` of futex words in the rest** (its condition's state and epoch, an
event's word): each in block 0, 4-aligned, with its bytes among the words `W`. -/
def Words (S : StructLo) (F : Word 32 4 → Prop) : Prop :=
  ∀ V, F V → V.b = 0 ∧ V.o % 4 = 0 ∧ ∀ l, V.In l → S.W l

theorem Words.b {F : Word 32 4 → Prop} (h : S.Words F) {V : Word 32 4} (hV : F V) : V.b = 0 :=
  (h V hV).1

/-- A word of the family is in the rest's words. -/
theorem Words.box {F : Word 32 4 → Prop} (h : S.Words F) {V : Word 32 4} (hV : F V) :
    ∀ l, V.In l → S.W l :=
  (h V hV).2.2

/-- Two words of the family: the same, or their bytes apart. -/
theorem Words.apart {F : Word 32 4 → Prop} (h : S.Words F) {V V' : Word 32 4} (hV : F V)
    (hV' : F V') : V' = V ∨ ∀ l, V'.In l → ¬ V.In l := by
  obtain ⟨hb, ho, -⟩ := h V hV
  obtain ⟨hb', ho', -⟩ := h V' hV'
  by_cases e : V'.o = V.o
  · left
    obtain ⟨b, o, _⟩ := V; obtain ⟨b', o', _⟩ := V'
    have e1 : b' = b := hb'.trans hb.symm
    have e2 : o' = o := e
    subst e1 e2; rfl
  · right; rintro l ⟨-, h2, h3⟩ ⟨-, h5, h6⟩; omega

/-- Two words of the family: the same, or apart as `Word.keep_op` and `FCond.MStep.word` state
it. -/
theorem Words.word {F : Word 32 4 → Prop} (h : S.Words F) {V V' : Word 32 4} (hV : F V)
    (hV' : F V') : V' = V ∨ V.b ≠ V'.b ∨ V.o + 4 ≤ V'.o ∨ V'.o + 4 ≤ V.o :=
  (h.apart hV hV').imp_right apart_of

/-- An access at a word of the family is in the struct at or past `lo`, for every `lo` below the
family's offsets (a client's lock lies before its words: `FCond.MStep`'s footprint). -/
theorem Words.fp {F : Word 32 4 → Prop} (h : S.Words F) {lo : Nat} (hlo : ∀ V, F V → lo ≤ V.o)
    {e : FootprintEntry} {V : Word 32 4} (hV : F V) (he : e.block = V.b ∧ e.off = V.o ∧ e.len = 4) :
    e.block = 0 ∧ lo ≤ e.off :=
  ⟨he.1.trans (h.b hV), he.2.1 ▸ hlo V hV⟩

/-- An address aligned for the struct is aligned for each `a` that divides the struct's
alignment. -/
theorem mod_of_dvd {a A : Nat} (ha : a ∣ S.align) (hA : A % S.align = 0) : A % a = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ha (Nat.dvd_of_mod_eq_zero hA))

/-! ## `io` and the field pointers -/

/-- **`io` is in `io`'s part of the rest**, for a struct with an `io` prefix of `Io`'s size whose
load alignment `a` divides the struct's: its bytes, which decode to `io`, at the struct's aligned
address. -/
theorem IoRest.io_rest {a : Nat} (hio : S.io = Enc.size Io) (ha : a ∣ S.align) {r : Res}
    (h : S.IoRest r) :
    ∃ r₁ A Z K' bs, up (bytesAt sPtr A Z K' bs) r₁ ∧
      (∀ l fc, r₁.heap l = some fc → r.heap l = some fc) ∧ bs.size = Enc.size Io ∧
      Enc.decode bs = pure (⟨⟩ : Io) ∧ (A + sPtr.off.toNat) % a = 0 ∧ K' ≠ .constGlobal := by
  obtain ⟨A, bs, hA, hbs, hdec, r₁, r₂, -, hr, h₁, -⟩ := h
  refine ⟨r₁, A, _, _, bs, h₁, fun l fc hl => by rw [hr]; simp [FHeap.union_apply, hl],
    by rw [hbs, hio], hdec hio, ?_, by decide⟩
  simpa [sPtr] using mod_of_dvd ha hA

/-- `io`'s part of the rest is in the rest (it has none of the words' cells). -/
theorem Rest.ioPart {rX : Res} {m : Mem} (hr : S.Rest rX m) :
    ∃ rIO, S.IoRest rIO ∧ ∀ l fc, rIO.heap l = some fc → rX.heap l = some fc := by
  obtain ⟨rIO, hIO, hIOoff, hrX⟩ := hr
  refine ⟨rIO, hIO, fun l fc hl => ?_⟩
  have hb : ¬ S.W l := fun hb => by rw [hIOoff l hb] at hl; cases hl
  rw [hrX]; simp [FHeap.union_apply, cellsAt_none hb, hl]

/-- `io`'s accesses cover its bytes (`FLock.Fits.wp_readRest`). -/
theorem io_cov (hio : S.io = Enc.size Io) : Conc.Covers S.IoR 0 sPtr.off.toNat (Enc.size Io) :=
  fun _ hb hl _ h2 => ⟨hb, hl, by simp [sPtr] at h2; omega⟩

/-- A field pointer of the struct (block 0) is formed (`ptrProject`, MM-3). -/
theorem proj {m : Mem} (hb : S.BlkOk m) {k : Nat} (hk : k ≤ S.size) :
    (ptrProject sPtr (·.add k)).run m = pure (sPtr.add k, m) := by
  obtain ⟨blk, hb, -, hsz, -⟩ := hb
  exact ptrProject_block_run hb rfl (by decide) (by simp [sPtr, hsz]; omega)

/-! ### The struct at `main`'s start -/

theorem off_add (k : Nat) : (sPtr.add k).off.toNat = k := by simp [sPtr, Ptr.add]

/-- A fork's clocks: no clock gets smaller. -/
theorem clk_fork {cs : Array VClock} {t : ThreadId} (ht : t < cs.size) (u : ThreadId) :
    VClock.le (cs[u]!) (((cs.set! t (VClock.bump (cs[t]!) t)).push
      (VClock.bump (cs[t]!) t))[u]!) = true := by
  by_cases hu : u < cs.size
  · exact (Conc.fork_clocks ht).1 u hu
  · rw [getElem!_neg cs u hu]; exact VClock.le_default _

/-- The bytes `a .. c` of `bs` at `a` are the bytes `a .. b` and `b .. c`. -/
theorem split_at {bs : Array Byte} {A Sz a b c : Nat} {r : Res}
    (h : up (bytesAt (sPtr.add a) A Sz .stack (bs.extract a c)) r) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ bs.size) :
    (up (bytesAt (sPtr.add a) A Sz .stack (bs.extract a b)) ⋆
      up (bytesAt (sPtr.add b) A Sz .stack (bs.extract b c))) r := by
  have hsz : (bs.extract a c).size = c - a := by simp; omega
  have := up_sep ⟨bytesAt_split h.1 (k := b - a) (by omega), h.2⟩
  have e1 : (bs.extract a c).extract 0 (b - a) = bs.extract a b := by
    rw [Array.extract_extract]; congr 1 <;> omega
  have e2 : (bs.extract a c).extract (b - a) (bs.extract a c).size = bs.extract b c := by
    rw [Array.extract_extract, hsz]; congr 1 <;> omega
  have e3 : (sPtr.add (a : Int)).add ((b - a : Nat) : Int) = sPtr.add (b : Int) := by
    rw [Ptr.add_add]; congr 1; omega
  rwa [e1, e2, e3] at this

/-- **A shared word at the start**, of every width: no atomic location, each access to it
happened before every thread, and the value 0, written at no clock (so before every clock). -/
theorem word_init {n nb : Nat} {W : Word n nb} {m : Mem} {blk : Block} (hW : W.b = 0)
    (hal : (blk.addr + W.o) % nb = 0) (hsz : W.o + nb ≤ blk.bytes.size)
    (hb : m.blocks[0]? = some blk) (hl : blk.live = true) (hk : blk.kind = .stack)
    (hat : m.atomics = #[])
    (hv : (intOfBytes n (blk.bytes.extract W.o (W.o + nb))).run = some (.ok 0))
    (hfp : ∀ e ∈ m.footprint, W.Hits e → AllLe m e.clock) :
    W.Ok m ∧ (W.hist m).size = 1 ∧ (W.hist m)[0]!.Val (0 : BitVec n) ∧
      ∀ c, VClock.le (W.hist m)[0]!.clock c = true := by
  have hno : ∀ i l, ¬ W.Loc m i l := fun i l hl => by
    have := (Word.loc_get hl).1; rw [hat] at this; simp at this
  have hu : W.Holds m 0 := by unfold Word.Holds Proto.curBytes; rw [hW, hb]; exact hv
  refine ⟨⟨⟨blk, by rw [hW]; exact hb, hl, hsz, hal, by rw [hk]; simp⟩,
    fun l hl' => by rw [hat] at hl'; simp at hl', fun i l h => absurd h (hno i l),
    fun e he hh => .inr ((hfp e he hh).on _), ⟨0, hu⟩, fun i l h => absurd h (hno i l)⟩, ?_, ?_, ?_⟩
  · rw [Word.hist_none hno]; rfl
  · rw [Word.hist_none hno]; exact hu
  · intro c; rw [Word.hist_none hno]; exact VClock.le_default c

end StructLo

/-- `Before` reads only the atomics (a client's step that keeps them keeps it). -/
theorem LockWord.before_atomics {L : LockWord} {m m' : Mem} (ha : m'.atomics = m.atomics)
    {c : VClock} (h : L.Before m c) : L.Before m' c := by
  obtain ⟨i, l, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨i, l, ⟨by rw [ha]; exact h1, by rw [ha]; exact h2⟩, h3⟩

/-- **A read of `io`** at the start of a struct `S` on the stack (`FLock.Fits.wp_readRest` with
its obligations discharged once: `StructLo.IoRest.io_rest`, `StructLo.io_cov`), for an `io` prefix of
`Io`'s size whose load alignment `a` divides the struct's. The protocol supplies where its `U`
keeps `io`'s part of the rest (`StructLo.Rest.ioPart`) and `io`'s read shares, and that a read's
record keeps `U`. -/
theorem FLock.Fits.wp_readIo {γ : Type} {L : FLock γ} {K : FPrim γ} {Tgt : Type}
    {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}
    (hF : L.Fits K P U ok) (S : StructLo) {a : Nat} (hio : S.io = Enc.size Io) (ha : a ∣ S.align)
    (hrest : ∀ G rX m, U G rX m →
      ∃ rIO, S.IoRest rIO ∧ ∀ l fc, rIO.heap l = some fc → rX.heap l = some fc)
    (hsh : ∀ G rX m, U G rX m → ReadShared S.IoR m)
    (hrec : ∀ G rX m, U G rX m → m.current < m.threads.size → joinedB m m.current = false →
      m.clocks.size = m.threads.size → U G rX (m.recordAt 0 0 (Enc.size Io) .read))
    {G G' : ThreadId → γ} {t : ThreadId} {m : Mem} {d : Nat}
    {Q : Io → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv G' m) (hc : m.current = t) (hg : L.ph (G' t) ≠ .gone)
    (h : ∀ m', m'.current = t → m'.threads = m.threads → P.inv G' m' → Q ⟨⟩ G m' d) :
    P.WP t (ConcM.liftMem (load Io a sPtr) : ConcM Tgt Io) Q G m d :=
  hF.wp_readRest rfl (by decide) (fun G rX m hu => by
      obtain ⟨rIO, hIO, hsub⟩ := hrest G rX m hu
      obtain ⟨r, A, Z, K', bs, h₁, hr₁, h₃⟩ := hIO.io_rest hio ha
      exact ⟨r, A, Z, K', bs, h₁, fun l fc hl => hsub l fc (hr₁ l fc hl), h₃⟩)
    hsh (StructLo.io_cov hio) hrec hi hc hg h

/-- Zig up to 0.16.0's `bool` (`store i1`, bit 0 defined) as a client struct's `bool` encoding
(`BoolEnc`, `Mem/Typed.lean`): `boolEncLoose` (premise TRU-07). -/
def BoolEnc.loose : BoolEnc := ⟨boolEncLoose, rfl⟩

end Zig
