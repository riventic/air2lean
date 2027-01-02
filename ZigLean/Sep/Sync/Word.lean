import ZigLean.Conc.Base.Word
import ZigLean.Sep.Sync.LockRules

/-!
# A shared atomic word, over full-state resources

A word of a sync object that no thread owns (the state and the epoch of a condition, the state
of an event; `ZigLean/Conc/Base/Word.lean`) is a part of the protocol's rest: its bytes are in the
rest as the memory's cells (`Word.cellsR W m = cellsAt W.In m`, `ZigLean/Sep/Thread/ThreadRest.lean`),
so no thread's part has them and no step of a thread on its own part touches them. The facts about
the word's values and clocks (`Word.Ok`, `Word.hist`) are facts of the memory model and stay in
`ZigLean/Conc/Base/Word.lean`. This file connects them to the full-state lock (`FLock`,
`ZigLean/Sep/Sync/Lock.lean`):

- **Actual primitive runs expose native state effects** (`RestStep`, `FStepIn`) and their
  validity, history and result facts. They preserve every part and the rest of the rest
  (`FOwned.restStep`), and the apart lock's invariant (`FLock.Inv.wordStep`).
- **A step of the lock's code preserves validity and history** (`Word.Ok.lockStep`).
- **A step on a thread's own part preserves a framed word** (`Word.Ok.fstep`, `hist_fstep`):
  its frame has the word's cells, which stay up to `Cell.norm` (`FLock.Inv.cellsN`).
- **A futex wait at the word** by a thread out of the lock's code (`away`) keeps the lock's
  invariant (`FLock.Inv.waitOff`, `FLock.Inv.spuriousOff`), and so does one by a holder at
  `holdsAway` when the word is in the lock's nest (`FLock.Inv.waitNest`); so does a futex wake at
  it (`FLock.Inv.wakeOff`).

A rest that has the word's cells of an older memory, the same up to `Cell.norm`, is the rest with
the word's cells of the new memory (`FLock.Inv.congrX`).

The native producers feed WordRules and both Event/Cond step families directly. The old
`Word.Op` contract and its full-state roots (`Op.rest`, `Op.word`, `FLock.Inv.wordOp`, …) live in
`ZigLean/Conc/Word.lean`, retirement debt in the `seen-floor-sync-retirement` engine-ledger row.
Native paths do not construct those packets or call their preservation wrappers.
-/

namespace Zig

namespace Conc


namespace Proto

/-- The complete memory equation of a newest-message RMW. The optional acquire
precedes the actual array replacement, byte write and observation. -/
theorem rmwM_last_eq {m : Mem} {li pos : Nat} {l : ALoc} {blk : Block} {n : Nat}
    (hl : m.atomics[li]! = l) (hpos : pos + 1 = l.msgs.size)
    (hb : m.blocks[l.block]? = some blk) (ord : AtomicOrder) (rd : Msg) (new : BitVec n) :
    let m₁ := m.leaveSc (m.weakRead ord rd)
    let m₂ := if ord.isAcq then acqM m₁ rd.relClock else m₁
    rmwM m li pos ord rd new = observeM { m₂ with
      atomics := m₂.atomics.set! li {l with msgs := l.msgs.push (rmwMsg m₂ ord rd new)},
      nextMsg := m₂.nextMsg + 1,
      blocks := m₂.blocks.set! l.block
        {blk with bytes := writeBytes blk.bytes l.off (rmwMsg m₂ ord rd new).bytes} }
      li m₂.nextMsg := by
  let m₁ := m.leaveSc (m.weakRead ord rd)
  let m₂ := if ord.isAcq then acqM m₁ rd.relClock else m₁
  have ha₂ : m₂.atomics = m.atomics := by
    simp only [m₂]
    split <;> rfl
  have hb₂ : m₂.blocks = m.blocks := by
    simp only [m₂]
    split <;> rfl
  have hl₂ : m₂.atomics[li]! = l := by rw [ha₂]; exact hl
  have hblk₂ : m₂.blocks[(m₂.atomics[li]!).block]? = some blk := by
    rw [hl₂, hb₂]
    exact hb
  have hp₂ : pos + 1 = (m₂.atomics[li]!).msgs.size := by
    rw [hl₂]
    exact hpos
  change observeM (insertM m₂ li (pos + 1) (rmwMsg m₂ ord rd new)) li m₂.nextMsg = _
  rw [hp₂, insertM_last hblk₂]
  simp only [hl₂]
  rfl

end Proto

namespace Word

open Zig

variable {n nb : Nat} (W : Word n nb)

/-- The byte `l` is a byte of the word. -/
def In (l : Zig.Loc) : Prop := l.1 = W.b ∧ W.o ≤ l.2 ∧ l.2 < W.o + nb

instance (l : Zig.Loc) : Decidable (W.In l) := by unfold In; infer_instance

/-- The word's cells, as a resource of the protocol's rest. -/
abbrev cellsR (m : Mem) : Res := cellsAt W.In m

/-- The lock's word and `W` do not overlap. -/
def ApartL (L : LockWord) : Prop := L.b ≠ W.b ∨ L.o + 4 ≤ W.o ∨ W.o + nb ≤ L.o

variable {W} {A : ThreadId → Prop} {D : (VClock → Prop) → ALoc → Prop} {DV : Array Byte → Prop}

/-- A typed shared word's invariant gives actual numeric alignment, for every supported
word width rather than a particular event or condition implementation. -/
theorem Ok.ptrAddr_aligned {m : Mem} (h : W.Ok m A D DV) :
    ∃ a, (Zig.ptrAddr W.ptr).run m = pure (a, m) ∧ a % (nb : Int) = 0 := by
  obtain ⟨blk, hb, -, -, ha, -, -⟩ := h.blk
  exact Zig.ptrAddr_aligned hb ha

/-- The word's cells depend only on the blocks. -/
theorem cellsR_congr {m m' : Mem} (h : m'.blocks = m.blocks) : W.cellsR m' = W.cellsR m := by
  have : m'.heap = m.heap := by funext ⟨b, x⟩; simp only [Mem.heap, h]
  simp only [cellsR, cellsAt, this]

/-- A word apart from the lock's is at another place. -/
theorem ApartL.ne {L : LockWord} (hap : W.ApartL L) : L.b ≠ W.b ∨ L.o ≠ W.o := by
  have := W.sz_pos
  rcases hap with h | h | h
  · exact .inl h
  · exact .inr (by omega)
  · exact .inr (by omega)

/-- A byte of a word apart from the lock's is not a byte of the lock's word. -/
theorem ApartL.not_in {L : LockWord} (hap : W.ApartL L) {l : Zig.Loc} (hl : W.In l) :
    ¬ L.In l := by
  obtain ⟨b, x⟩ := l
  rintro ⟨hb', h3, h4⟩
  obtain ⟨hb, h1, h2⟩ := hl
  rcases hap with h | h | h
  · exact h (hb'.symm.trans hb)
  · omega
  · omega

/-- The word's private futex key is `Word.key`. -/
theorem Ok.keyAt {m : Mem} (hW : W.Ok m A D DV) : m.keyAt W.ptr false = some (W.key m) := by
  obtain ⟨blk, hb, -⟩ := hW.blk
  exact Mem.keyAt_wordKey hb W.o false

/-- The word's key stays in a memory with the same block addresses (`Mem.SameAddrs.wordKey`;
`LockWord.key_of_addrs`). -/
theorem Ok.key_of_addrs {m m' : Mem} (hW : W.Ok m A D DV) (h : m.SameAddrs m') : W.key m' = W.key m := by
  obtain ⟨blk, hb, -⟩ := hW.blk
  exact h.wordKey hb W.o false

/-- A word apart from the lock's has another futex key, in either domain, in a memory with the live
layout: two live bytes have different keys (`Mem.keyAt_ne`, premise OSF-02). -/
theorem ApartL.keyAt_ne {L : LockWord} {m : Mem} (hap : W.ApartL L) (hl : m.LiveLayout)
    (hW : W.Ok m A D DV) (hL : [L.HasWord] → L.BlkOk m) (sh : Bool) :
    m.keyAt W.ptr sh ≠ some (L.key m) := by
  by_cases hw : L.HasWord
  case neg => exact fun e => L.keyAt_ne_key hw m e rfl
  have hL := hL
  rw [← hL.keyAt]
  obtain ⟨blk, hb, hv, hs, -, hk, ho⟩ := hW.blk
  obtain ⟨blk', hb', hv', hs', -, -, ho'⟩ := hL
  have := W.sz_pos
  have hne : W.b ≠ L.b ∨ W.o ≠ L.o := by
    rcases hap.ne with h | h
    · exact .inl (Ne.symm h)
    · exact .inr (Ne.symm h)
  exact Mem.keyAt_ne hl hb hb' hv hv' (by omega) (by omega) hne (.inl hk) sh false ho ho'

theorem cellKey_norm (c : Cell) : cellKey c.norm = cellKey c := by
  obtain ⟨b, a, s, k⟩ := c
  cases k <;> rfl

theorem keys_toList (m : Mem) : (keys m).toList = shapes m := by
  simp [keys, shapes, ALoc.shape]

/-- The bytes of the word are live in a memory where it is `Ok`. -/
theorem Ok.cellIn {m : Mem} (hw : W.Ok m A D DV) {l : Zig.Loc} (hl : W.In l) : m.heap l ≠ none := by
  obtain ⟨b, x⟩ := l
  obtain ⟨h1, h2, h3⟩ := hl
  simp only at h1 h2 h3; subst h1
  exact hw.cell h2 h3

/-- The word's location stays under an atomic-location map whose frame has the word's bytes. -/
theorem loc_amap {m m' : Mem} {hF : Heap} {σ : Nat → Option Nat} (ha : AMap hF m m' σ)
    (hwF : ∀ l, W.In l → hF l ≠ none) (hok : ∀ i l, W.Loc m i l → l.len = nb) (l : ALoc) :
    (∃ i, W.Loc m' i l) ↔ (∃ i, W.Loc m i l) := by
  have := W.sz_pos
  refine (ha.first_iff (p := fun l => l.block == W.b && l.off == W.o)
    (fun l l' hb ho _ => by simp [hb, ho]) (fun i l hfi hl x h1 h2 => ?_)
    (fun l hp hpos => ⟨l.off, Nat.le_refl _, by omega, ?_⟩) l).symm
  · have hlen := hok i l ⟨hfi, hl⟩
    have hp : (l.block == W.b && l.off == W.o) = true := by
      have := Array.of_findIdx?_eq_some hfi; rw [hl] at this; exact this
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨hb, ho⟩ := hp
    rw [hb]; exact hwF _ ⟨rfl, by omega, by omega⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rw [hp.1, hp.2]; exact hwF _ ⟨rfl, Nat.le_refl _, by omega⟩

/-- **The word's location stays** over a step whose frame `hF` has the word (`FStepIn`): the
word's location (if any) has the word's bytes (`hok`), so it is in the frame. -/
theorem loc_fstep {m m' : Mem} {hF : Heap} (hs : FStepIn hF m m')
    (hwF : ∀ l, W.In l → hF l ≠ none) (hok : ∀ i l, W.Loc m i l → l.len = nb) (l : ALoc) :
    (∃ i, W.Loc m' i l) ↔ (∃ i, W.Loc m i l) := by
  obtain ⟨σ, ha⟩ := hs.atomics
  exact loc_amap ha hwF hok l

/-- A native step whose frame contains the word preserves its validity when
the word's heap cells agree up to normalization. -/
theorem Ok.fstep [LocDisc D] {m m' : Mem} {hF : Heap} (hw : W.Ok m A D DV)
    (hs : FStepIn hF m m') (hwF : ∀ l, W.In l → hF l ≠ none)
    (hcells : ∀ l, W.In l →
      (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm) : W.Ok m' A D DV := by
  have hsz0 := W.sz_pos
  have hkeys : ∀ x, W.o ≤ x → x < W.o + nb →
      (m'.heap (W.b, x)).map cellKey = (m.heap (W.b, x)).map cellKey := by
    intro x h1 h2
    have h := congrArg (Option.map cellKey) (hcells (W.b, x) ⟨rfl, h1, h2⟩)
    simpa [Option.map_map, Function.comp_def, cellKey_norm] using h
  obtain ⟨hb', hcur⟩ := Word.congr hkeys hw.blk
  have hloc := loc_fstep hs hwF (fun i l hl => (hw.loc i l hl).1)
  obtain ⟨σ, ha⟩ := hs.atomics
  refine ⟨hb', fun l hl hb h1 h2 => ?_, fun i l hl => ?_, fun e he hh => ?_, ?_,
    fun i l hl => ?_⟩
  · rcases ha.mem hl with ⟨l₀, hl₀, eb, eo, el⟩ | ⟨hpos, hoff⟩
    · have := hw.only l₀ hl₀ (eb.symm.trans hb) (by omega) (by omega)
      omega
    · exfalso
      have hx : ∃ x, l.off ≤ x ∧ x < l.off + l.len ∧ W.o ≤ x ∧ x < W.o + nb :=
        ⟨if W.o ≤ l.off then l.off else W.o, by split <;> omega,
          by split <;> omega, by split <;> omega, by split <;> omega⟩
      obtain ⟨x, hx1, hx2, hx3, hx4⟩ := hx
      have hf := hoff x hx1 hx2
      rw [hb] at hf
      exact hwF (W.b, x) ⟨rfl, hx3, hx4⟩ hf
  · obtain ⟨j, hj⟩ := (hloc l).mp ⟨i, hl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hw.loc j l hj
    exact ⟨h1, h2, LocDisc.mono (fun _ hc u hu hA =>
      VClock.le_trans (hc u (hs.threads ▸ hu) hA) (hs.clock u)) h3, by rw [h4, hcur], h5⟩
  · rcases hs.fp e he with ⟨e₀, he₀, hn⟩ | ⟨-, hnt, -⟩
    · rcases hw.wfp e₀ he₀ (hits_narrows hn hh) with ⟨ha, u, hu, hle⟩ | ha
      · exact .inl ⟨by rw [hn.2.2.1]; exact ha, u, by rw [hs.threads]; exact hu,
          VClock.le_trans (VClock.le_trans hn.clock hle) (hs.clock u)⟩
      · exact .inr fun u hu hA =>
          VClock.le_trans (VClock.le_trans hn.clock (ha u (hs.threads ▸ hu) hA)) (hs.clock u)
    · exact absurd (touches_of hh fun x h1 h2 => hwF (W.b, x) ⟨rfl, h1, h2⟩) hnt.empty
  · rw [hcur]; exact hw.val
  · obtain ⟨j, hj⟩ := (hloc l).mp ⟨i, hl⟩
    exact (hw.plain j l hj).fstep hs fun x h1 h2 => hwF (W.b, x) ⟨rfl, h1, h2⟩

/-- An atomic-location map framed by a valid word preserves its complete history
when its normalized cells agree, including the initial plain singleton history. -/
theorem hist_amap {m m' : Mem} {hF : Heap} {σ : Nat → Option Nat} (hw : W.Ok m A D DV)
    (ha : AMap hF m m' σ) (hwF : ∀ l, W.In l → hF l ≠ none)
    (hcells : ∀ l, W.In l →
      (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm) :
    W.hist m' = W.hist m := by
  have hloc := loc_amap ha hwF (fun i l hl => (hw.loc i l hl).1)
  cases hf : m.atomics.findIdx? (fun l => l.block == W.b && l.off == W.o) with
  | some i =>
    have hl := loc_of_find hf
    obtain ⟨j, hj⟩ := (hloc _).mpr ⟨i, hl⟩
    rw [hist_loc hl, hist_loc hj]
  | none =>
    have hn : ∀ i l, ¬ W.Loc m i l := fun i l hl => by rw [hl.1] at hf; cases hf
    have hn' : ∀ i l, ¬ W.Loc m' i l := fun i l hl => by
      obtain ⟨j, hj⟩ := (hloc l).mp ⟨i, hl⟩
      exact hn j l hj
    have hkeys : ∀ x, W.o ≤ x → x < W.o + nb →
        (m'.heap (W.b, x)).map cellKey = (m.heap (W.b, x)).map cellKey := by
      intro x h1 h2
      have h := congrArg (Option.map cellKey) (hcells (W.b, x) ⟨rfl, h1, h2⟩)
      simpa [Option.map_map, Function.comp_def, cellKey_norm] using h
    rw [hist_none hn, hist_none hn', (Word.congr hkeys hw.blk).2]


/-- A native framed step preserves the word's exact history, including the
plain singleton history before an atomic location exists. -/
theorem hist_fstep {m m' : Mem} {hF : Heap} (hw : W.Ok m A D DV)
    (hs : FStepIn hF m m') (hwF : ∀ l, W.In l → hF l ≠ none)
    (hcells : ∀ l, W.In l →
      (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm) :
    W.hist m' = W.hist m := by
  obtain ⟨σ, ha⟩ := hs.atomics
  exact hist_amap hw ha hwF hcells

/-- A cell of a word is not a cell of a word apart from it. -/
theorem notIn_apart {n' nb' : Nat} {V : Word n' nb'}
    (h : W.b ≠ V.b ∨ W.o + nb ≤ V.o ∨ V.o + nb' ≤ W.o)
    {l : Zig.Loc} (hl : V.In l) : ¬ W.In l := by
  rintro ⟨h1, h2, h3⟩
  obtain ⟨h1', h2', h3'⟩ := hl
  rcases h with h | h | h
  · exact h (h1.symm.trans h1')
  · have : W.o + nb ≤ V.o := h
    have h3 : l.2 < W.o + nb := h3
    have h2' : V.o ≤ l.2 := h2'
    omega
  · have : V.o + nb' ≤ W.o := h
    have h3' : l.2 < V.o + nb' := h3'
    have h2 : W.o ≤ l.2 := h2
    omega

/-- **A word before its first atomic op** (the start of a protocol), for any discipline and value
clause: its block is live with the word's bytes aligned in it, no atomic location overlaps it or is
at its offset (`hat`), its bytes satisfy the value clause, and each access to it happened before every
thread of the live set `A`. It has one write, of no clock (below every clock). -/
theorem Ok.initD [LocDisc D] {m : Mem}
    (hblk : ∃ blk, m.blocks[W.b]? = some blk ∧ blk.live = true ∧ W.o + nb ≤ blk.bytes.size ∧
      (blk.addr + W.o) % nb = 0 ∧ blk.kind ≠ .constGlobal ∧ blk.kind.mappedLo ≤ W.o)
    (hat : ∀ l ∈ m.atomics, l.block = W.b →
      W.o + nb ≤ l.off ∨ (l.off < W.o ∧ l.off + l.len ≤ W.o))
    (hv : DV (Proto.curBytes m W.b W.o nb))
    (hfp : ∀ e ∈ m.footprint, W.Hits e → AllLeOn A m e.clock) :
    W.Ok m A D DV ∧ W.hist m = #[⟨Proto.curBytes m W.b W.o nb, #[], #[]⟩] := by
  have hnb : 0 < nb := W.sz_pos
  have hno : ∀ i l, ¬ W.Loc m i l := fun i l hl => by
    obtain ⟨hi, e, -⟩ := loc_get hl
    obtain ⟨hb, ho⟩ := loc_at hl
    have := hat l (e ▸ Array.getElem_mem hi) hb
    omega
  refine ⟨⟨hblk, fun l hl hb h1 h2 => ?_, fun i l h => absurd h (hno i l),
    fun e he hh => .inr (hfp e he hh), hv, fun i l h => absurd h (hno i l)⟩, hist_none hno⟩
  have := hat l hl hb
  omega

/-- **`Ok.initD` of an integer word** that holds `v`. -/
theorem Ok.init {m : Mem} {v : BitVec n}
    (hblk : ∃ blk, m.blocks[W.b]? = some blk ∧ blk.live = true ∧ W.o + nb ≤ blk.bytes.size ∧
      (blk.addr + W.o) % nb = 0 ∧ blk.kind ≠ .constGlobal ∧ blk.kind.mappedLo ≤ W.o)
    (hat : ∀ l ∈ m.atomics, l.block = W.b →
      W.o + nb ≤ l.off ∨ (l.off < W.o ∧ l.off + l.len ≤ W.o))
    (hv : W.Holds m v) (hfp : ∀ e ∈ m.footprint, W.Hits e → AllLeOn A m e.clock) :
    W.Ok m A ∧ (W.hist m).size = 1 ∧ (W.hist m)[0]!.Val v ∧
      ∀ c, VClock.le (W.hist m)[0]!.clock c = true := by
  obtain ⟨hok, hh⟩ := Ok.initD (W := W) (D := ALoc.Rounds) (DV := IntVal n) hblk hat ⟨v, hv⟩ hfp
  rw [hh]
  exact ⟨hok, rfl, hv, fun c => VClock.le_default c⟩

end Word
end Conc

section

open FAssn Conc Proto

namespace FLock

variable {γ : Type} {L : FLock γ} {n nb : Nat} {W : Word n nb} {A : ThreadId → Prop}

/-- The memory of the lock's invariant has the live layout (its `FOwned`). -/
theorem Inv.layout {G : ThreadId → γ} {rX : Res} {m : Mem} (hi : L.Inv G rX m) : m.LiveLayout := by
  obtain ⟨_, ho, -⟩ := hi.rest
  exact ho.conc.2.1

/-- A word apart from the lock's has another futex key than the lock's word (`ApartL.keyAt_ne`). -/
theorem Inv.keyAt_ne {G : ThreadId → γ} {rX : Res} {m : Mem} (hi : L.Inv G rX m) (hW : W.Ok m A D DV)
    (hap : W.ApartL L.toLockWord) (sh : Bool) : m.keyAt W.ptr sh ≠ some (L.key m) :=
  hap.keyAt_ne hi.layout hW hi.w.blk sh

/-- A word apart from the lock's has another private key (`Inv.keyAt_ne`). -/
theorem Inv.key_ne {G : ThreadId → γ} {rX : Res} {m : Mem} (hi : L.Inv G rX m) (hW : W.Ok m A D DV)
    (hap : W.ApartL L.toLockWord) : W.key m ≠ L.key m := fun e =>
  hi.keyAt_ne hW hap false (by rw [hW.keyAt, e])

/-- A rest with the same bytes up to `Cell.norm` and the same knowledge and ghost state. -/
theorem Inv.congrX {G : ThreadId → γ} {rX rX' : Res} {m : Mem} (hi : L.Inv G rX m)
    (hs : FHeap.Sim rX'.heap rX.heap) (hk : rX'.know = rX.know) (hg : rX'.gh = rX.gh) :
    L.Inv G rX' m := by
  obtain ⟨rL, ho, hLoff, hLX, hF, hnF⟩ := hi.rest
  have hn : ∀ l, rX'.heap l = none ↔ rX.heap l = none := fun l => hs.none
  refine ⟨hi.w, ⟨rL, ho.congrRest (fun l => ?_) (by simp [hk]) (by simp [hg]), hLoff,
    fun l => (hLX l).imp id (fun h => (hn l).mpr h), hF, hnF⟩,
    LockWord.off_erase.mpr fun l hl => (hn l).mpr (LockWord.off_erase.mp hi.xoff l hl), hi.pdisj,
    hi.idle, hi.res⟩
  have := hs l
  simp only [FHeap.union_apply]
  cases (L.wordR m).heap l <;> cases rL.heap l <;> simp_all

/-- `Inv.congrX` at a rest alike to the old one (`Res.Sim`). -/
theorem Inv.congrSim {G : ThreadId → γ} {rX rX' : Res} {m : Mem} (hi : L.Inv G rX m)
    (h : Res.Sim rX' rX) : L.Inv G rX' m :=
  hi.congrX h.heap h.know h.gh

/-- The word's cells are apart from a resource off the word. -/
theorem wordR_none {r : Res} {m : Mem} (hoff : L.Off r.heap.erase) {l : Zig.Loc} {fc : FCell}
    (hl : r.heap l = some fc) : (L.wordR m).heap l = none := by
  by_cases hin : L.In l
  · have := LockWord.off_erase.mp hoff l hin
    simp [hl] at this
  · exact cellsAt_none hin

/-- The protocol's rest is in the lock's complete rest (with the word's cells and the free lock's
resource). -/
theorem Inv.restIn {G : ThreadId → γ} {rX : Res} {m : Mem} (hi : L.Inv G rX m) :
    ∃ rL, FOwned (L.own G m) (rsum (L.wordR m) (rsum rL rX)) m ∧
      ∀ l fc, rX.heap l = some fc → (rsum (L.wordR m) (rsum rL rX)).heap l = some fc := by
  obtain ⟨rL, ho, -, hLX, -⟩ := hi.rest
  refine ⟨rL, ho, fun l fc hl => ?_⟩
  have hrL : rL.heap l = none := (hLX l).resolve_right (by simp [hl])
  simp only [rsum, FHeap.union_apply, hl, wordR_none hi.xoff hl, hrL, Option.none_or]

/-- The free lock's resource is in the lock's complete rest (apart from the word's cells): the
`rL` counterpart of `Inv.restIn`. -/
theorem Inv.lockResIn {G : ThreadId → γ} {rX : Res} {m : Mem} (hi : L.Inv G rX m) :
    ∃ rL, FOwned (L.own G m) (rsum (L.wordR m) (rsum rL rX)) m ∧ (L.Free G → L.R G rL) ∧
      ∀ l fc, rL.heap l = some fc → (rsum (L.wordR m) (rsum rL rX)).heap l = some fc := by
  obtain ⟨rL, ho, hLoff, -, hF, -⟩ := hi.rest
  refine ⟨rL, ho, fun h => (hF h).1, fun l fc hl => ?_⟩
  simp only [rsum, FHeap.union_apply, hl, wordR_none hLoff hl, Option.none_or, Option.some_or]

/-- A byte of the rest is the memory's, up to `Cell.norm`. -/
theorem Inv.restCell {G : ThreadId → γ} {rX : Res} {m : Mem} (hi : L.Inv G rX m) {l : Zig.Loc}
    {fc : FCell} (hl : rX.heap l = some fc) : (m.heap l).map Cell.norm = some fc.cell.norm := by
  obtain ⟨rL, ho, hin⟩ := hi.restIn
  exact ho.rest_cell (hin _ _ hl)

/-- The word's cells of the rest are the memory's, up to `Cell.norm`. -/
theorem Inv.cellsN {G : ThreadId → γ} {rY : Res} {m₀ m : Mem}
    (hi : L.Inv G (rsum (W.cellsR m₀) rY) m) {l : Zig.Loc} (hl : W.In l)
    (h0 : m₀.heap l ≠ none) : (m.heap l).map Cell.norm = (m₀.heap l).map Cell.norm := by
  cases e : m₀.heap l with
  | none => exact absurd e h0
  | some c =>
    rw [hi.restCell (fc := ⟨c, none⟩) (by simp [FHeap.union_apply, cellsAt_of hl, e])]; rfl

/-- An actual native step at a shared word preserves an apart lock and the rest of its
resources. The lock's framed location may move to its mapped index. -/
theorem Inv.wordStep {G : ThreadId → γ} {rY : Res} {m m' : Mem}
    (hi : L.Inv G (rsum (W.cellsR m) rY) m) (hWY : ∀ l, W.In l → rY.heap l = none)
    (hw : W.Ok m A D DV) (hr : RestStep W.In m m')
    (hs : ∀ hF, (∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none) → FStepIn hF m m')
    (hap : W.ApartL L.toLockWord) : L.Inv G (rsum (W.cellsR m') rY) m' := by
  have hjb : joinedB m' = joinedB m := LockWord.joinedB_congr hr.threads
  have hown : L.own G m' = L.own G m := by funext u; unfold FLock.own; rw [hjb]
  have hnw : ∀ l, L.In l → ¬ W.In l := fun _ hL hW => hap.not_in hW hL
  have hLcells : ∀ [L.HasWord] (x), L.o ≤ x → x < L.o + 4 → m'.heap (L.b, x) = m.heap (L.b, x) :=
    fun x h1 h2 => hr.heap _ (hnw _ ⟨rfl, h1, h2, ‹_›⟩)
  obtain ⟨rL, ho, hLoff, hLX, hF, hnF⟩ := hi.rest
  have hXY := FHeap.disjoint_union_right.mp hLX
  have hLW : ∀ l, W.In l → rL.heap l = none := fun l hl =>
    (hXY.1 l).resolve_right (cellsAt_some hl (hw.cellIn hl))
  -- `rL` owns no byte of `W`: the rest has them as cells (`rest_owned_off`)
  have hframe := hs (rsum (L.wordR m) rL).owned (fun x h1 h2 => by
    have hin : W.In (W.b, x) := ⟨rfl, h1, h2⟩
    refine Classical.byContradiction fun hn => ((Res.owned_sep rfl rfl).mp hn).elim
      (· (cellsAt_owned_none fun h => hnw _ h hin)) (· (rest_owned_off ho ?_ (hLW _ hin)))
    intro e
    simp only [rsum, FHeap.union_apply, Option.or_eq_none_iff] at e
    exact cellsAt_some hin (hw.cellIn hin) e.2.2.1)
  have hframeL : ∀ [L.HasWord] (x), L.o ≤ x → x < L.o + 4 →
      (rsum (L.wordR m) rL).owned (L.b, x) ≠ none := fun x h1 h2 => Res.owned_of_heap fun he => by
    simp only [rsum, FHeap.union_apply, Option.or_eq_none_iff] at he
    exact cellsAt_some (m := m) (W := L.In) ⟨rfl, h1, h2, ‹_›⟩ (hi.w.blk.cell h1 h2) he.1
  have hwi := hi.w.stepIn hframe hframeL (fun _ _ _ => rfl) (fun x h1 h2 => by rw [hLcells x h1 h2])
  have hWw : FHeap.Disjoint (W.cellsR m).heap (L.wordR m).heap := fun l => by
    by_cases hl : W.In l
    · exact .inr (cellsAt_none fun h => hnw l h hl)
    · exact .inl (cellsAt_none hl)
  have hLW' : FHeap.Disjoint rL.heap (W.cellsR m').heap := fun l => by
    by_cases hl : W.In l
    · exact .inl (hLW l hl)
    · exact .inr (cellsAt_none hl)
  have hWw' : FHeap.Disjoint (W.cellsR m').heap (L.wordR m).heap := fun l => by
    by_cases hl : W.In l
    · exact .inr (cellsAt_none fun h => hnw l h hl)
    · exact .inl (cellsAt_none hl)
  have regroup : ∀ C : Res, FHeap.Disjoint C.heap (L.wordR m).heap →
      FHeap.Disjoint rL.heap C.heap →
      rsum (L.wordR m) (rsum rL (rsum C rY)) = rsum C (rsum (L.wordR m) (rsum rL rY)) := by
    intro C h1 h2
    rw [← rsum_assoc (a := rL), rsum_comm h2, rsum_assoc, ← rsum_assoc (a := L.wordR m),
      rsum_comm h1.symm, rsum_assoc]
  have hwR : L.wordR m' = L.wordR m := by
    simp only [LockWord.wordR, cellsAt]
    congr 1; funext ⟨b, x⟩
    split
    · rename_i hl
      obtain ⟨h1, h2, h3, _⟩ := hl
      simp only at h1 h2 h3; subst h1
      rw [hLcells x h2 h3]
    · rfl
  rw [regroup _ hWw hXY.1] at ho
  have ho' := ho.restStep hr (fun l hl => hw.cellIn hl) (fun l hl => by
    simp only [FHeap.union_apply, cellsAt_none (fun h => hnw l h hl), hLW l hl, hWY l hl]
    rfl)
  rw [← regroup _ hWw' hLW', ← hwR, ← hown] at ho'
  refine ⟨hwi, ⟨rL, ho', hLoff, FHeap.disjoint_union_right.mpr ⟨hLW', hXY.2⟩,
    fun hfree => ?_, hnF⟩, LockWord.off_erase.mpr fun l hl => ?_, hi.pdisj, hi.idle, hi.res⟩
  · obtain ⟨hR, hO⟩ := hF hfree
    exact ⟨hR, hO.stepIn hframe (fun _ hl => (Res.owned_sep rfl rfl).mpr (.inr hl)) hframeL
      (fun i l hl => (hi.w.loc.ok i l hl).1) fun _ _ => rfl⟩
  · have hoff := LockWord.off_erase.mp hi.xoff l hl
    simp only [FHeap.union_apply, Option.or_eq_none_iff] at hoff ⊢
    exact ⟨cellsAt_none fun h => hnw l hl h, hoff.2⟩

/-! ## A futex wait and a futex wake at the word -/

/-- The same memory, but `current`, the futex queue, the woken threads and the SC order, with ghost values `G'`
whose word invariant holds there and that have the same parts, resources and holders. -/
theorem Inv.requeue {G G' : ThreadId → γ} {rX : Res} {m : Mem} (hi : L.Inv G rX m)
    (c : ThreadId) (ws : Array (ThreadId × FutexKey)) (wk : Array ThreadId)
    {so : Array ThreadId} {cp : Array (ThreadId × BlockId × Nat)}
    (hw : L.WInv (L.pl G')
      { m with current := c, waiters := ws, woken := wk, scOff := so, compared := cp })
    (hpart : ∀ u, L.part (G' u) = L.part (G u)) (hheld : ∀ u, L.held (G' u) = L.held (G u))
    (hholds : ∀ u, (L.ph (G' u)).held = true ↔ (L.ph (G u)).held = true)
    (hg : ∀ u, L.ph (G' u) ≠ .gone → L.ph (G u) ≠ .gone) (hR : ∀ r, L.R G r ↔ L.R G' r) :
    L.Inv G' rX
      { m with current := c, waiters := ws, woken := wk, scOff := so, compared := cp } := by
  obtain ⟨rL, ho, hLoff, hLX, hF, hnF⟩ := hi.rest
  have hown : L.own G'
    { m with current := c, waiters := ws, woken := wk, scOff := so, compared := cp } = L.own G m := by
    funext u; unfold FLock.own; rw [hpart, hheld]; rfl
  have hfree := free_iff_of (L := L) hholds
  refine ⟨hw, ⟨rL, ?_, hLoff, hLX, fun hF' => ?_, fun h => hnF fun h' => h (hfree.mpr h')⟩,
    hi.xoff, fun u => by rw [hpart, hheld]; exact hi.pdisj u,
    fun u hu => by rw [hheld]; exact hi.idle u (held_false_of_iff (hholds u) hu),
    fun u hu => by rw [hheld]; exact (hR _).mp (hi.res u ((hholds u).mp hu))⟩
  · rw [hown]
    have : LockWord.wordR L.toLockWord
      { m with current := c, waiters := ws, woken := wk, scOff := so, compared := cp } =
        L.wordR m := rfl
    rw [this]; exact ho.keep rfl rfl rfl rfl rfl
  · obtain ⟨h1, h2⟩ := hF (hfree.mp hF')
    exact ⟨(hR _).mp h1, (h2.weaken hg).mono rfl rfl rfl (fun _ => VClock.le_refl _)
      fun e he => .inl he⟩

/-- The kernel's compare of a futex word by the current thread `t` at bytes of the protocol's own
rest: the lock's invariant holds (`Inv.recordX`). -/
theorem Inv.compareX {G : ThreadId → γ} {rX : Res} {m : Mem} {t : ThreadId} {b : BlockId} {o : Nat}
    (hi : L.Inv G rX m) (hc : m.current = t) (ht : t < m.threads.size) (hb : b < m.blocks.size)
    (hX : ∀ x, o ≤ x → x < o + 4 → rX.heap (b, x) ≠ none) : L.Inv G rX (m.futexCompare b o) :=
  have hr := hi.recordX (k := .atomicRead) (n := 4) (by decide) hc ht hb (by decide) hX
  hr.requeue _ _ _ (hr.w.sc _ _) (fun _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl) (fun _ h => h)
    (fun _ => Iff.rfl)

/-- Thread `t`, which does not hold the lock, goes to `out` at a stop (`current := t`) where the
word's invariant holds with `t` at `out`. -/
theorem Inv.toOut {G : ThreadId → γ} {rX : Res} {m : Mem} {t : ThreadId} (hi : L.Inv G rX m)
    (hc : m.current = t) (hnh : (L.ph (G t)).held = false) (hng : L.ph (G t) ≠ .gone)
    (hw : L.WInv (upd (L.pl G) t .out) m) :
    L.Inv (upd G t (L.set (G t) .out rnil)) rX m := by
  have hupd : ∀ u, L.ph (upd G t (L.set (G t) .out rnil) u) = if u = t then .out else L.ph (G u) :=
    fun u => by unfold upd; split <;> simp [L.ph_set]
  have := hi.requeue m.current m.waiters m.woken (G' := upd G t (L.set (G t) .out rnil))
    (by rw [pl_upd_set]; exact hw)
    (fun u => by
      unfold upd; split
      · rename_i e; subst e; rw [L.part_set]
      · rfl)
    (fun u => by
      unfold upd; split
      · rename_i e; subst e; rw [L.held_set, hi.idle _ hnh]
      · rfl)
    (fun u => by rw [hupd]; split <;> simp_all [LPh.held])
    (fun u hu => by rw [hupd] at hu; split at hu <;> simp_all)
    (fun r => by rw [L.R_set])
  exact this

/-- The futex access at a shared word apart from the lock's word misses the word's bytes (the
`hoff` of `LockWord.WInv.waitOff`/`waitNest`). -/
private theorem access_apart {W : Word 32 4} {m : Mem} {t : ThreadId} (hW : W.Ok m A D DV)
    (hap : W.ApartL L.toLockWord) : ∀ bid blk o,
      ({ m with current := t } : Mem).access W.ptr 4 4 = pure (bid, blk, o) →
      bid ≠ L.b ∨ o + 4 ≤ L.o ∨ L.o + 4 ≤ o := fun bid blk o ha => by
  obtain ⟨blk₀, -, -, -, ha₀, -⟩ := hW.access
  cases access_unique (m := m) (m' := { m with current := t }) rfl ha₀ ha
  rcases hap with h | h | h
  · exact .inl (Ne.symm h)
  · exact .inr (.inr h)
  · exact .inr (.inl h)

/-- A futex wait of thread `t` (`away`, not in the queue) at a shared word `W` (its bytes in the
protocol's rest, apart from the lock's word). If it sleeps, the lock's invariant holds with `t` in
the queue; else `t` goes to `out`. -/
theorem Inv.waitOff {W : Word 32 4} {G : ThreadId → γ} {rX : Res} {m m' : Mem} {t : ThreadId}
    {e : BitVec 32} {sh b : Bool} (hi : L.Inv G rX m) (hph : L.ph (G t) = .away) (hW : W.Ok m A D DV)
    (hap : W.ApartL L.toLockWord) (hX : ∀ l, W.In l → rX.heap l ≠ none)
    (hq : m.waiters.any (·.1 == t) = false)
    (h : ((Thread.futexWait W.ptr e sh).run { m with current := t }).run = some (.ok (b, m'))) :
    if b then L.Inv G rX m' else
      (m'.current = t ∧ L.Inv (upd G t (L.set (G t) .out rnil)) rX m') := by
  have hng : L.ph (G t) ≠ .gone := by rw [hph]; decide
  have hnh : (L.ph (G t)).held = false := by rw [hph]; rfl
  obtain ⟨ht, -⟩ := hi.ht hng
  obtain ⟨blk₀, hb₀, -, -, ha₀, -⟩ := hW.access
  have hWb : W.b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb₀).1
  have hoff := access_apart (L := L) (t := t) hW hap
  have hw := hi.w.waitOff (t := t) (by exact hph) (hi.keyAt_ne hW hap sh) hoff hq h
  -- the relabel of `t` from `away` to `out`, at a memory with the same parts
  have hrel : ∀ M : Mem, L.Inv G rX M → M.current = t →
      L.WInv (upd (L.pl G) t .out) M → L.Inv (upd G t (L.set (G t) .out rnil)) rX M :=
    fun _ hiM hc hwM => hiM.toOut hc hnh hng hwM
  rcases futexWait_eq h with ⟨-, rfl, rfl⟩ | ⟨-, bid, blk, o, v, ha, -, -, hc⟩
  · simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
    exact ⟨by first | rfl | trivial, hrel _ (hi.requeue t m.waiters _ (hi.w.same t m.seen m.nextMsg _ |>.groups m.groups)
      (fun _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl) (fun _ h => h) (fun _ => Iff.rfl)) rfl hw.2⟩
  cases access_unique (m := m) (m' := { m with current := t }) rfl ha₀ ha
  have hiR : L.Inv G rX (({ m with current := t } : Mem).futexCompare W.b W.o) :=
    (hi.cur t).compareX rfl ht hWb fun x h1 h2 => hX _ ⟨rfl, h1, h2⟩
  rcases hc with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · simp only [↓reduceIte] at hw ⊢
    exact hiR.requeue t _ _ hw (fun _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl) (fun _ h => h)
      (fun _ => Iff.rfl)
  · simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
    exact ⟨hw.1, hrel _ hiR rfl hw.2⟩

/-- **A holder's futex wait at a nest futex** (`LockWord.WInv.waitNest`; ledger #two-lock-product
item (3)): thread `t` holds the lock at `holdsAway` and waits, in the private domain, at a shared
word `W` of the lock's nest (its bytes in the protocol's rest, apart from the lock's word; e.g. a
semaphore's condition epoch). The invariant holds with the same places, with `t` in the queue if
it sleeps. A nest futex that is another lock's word is that lock's code (`Pair.otherInv`). -/
theorem Inv.waitNest {W : Word 32 4} {G : ThreadId → γ} {rX : Res} {m m' : Mem} {t : ThreadId}
    {e : BitVec 32} {b : Bool} (hi : L.Inv G rX m) (hph : L.ph (G t) = .holdsAway) (hW : W.Ok m A D DV)
    (hap : W.ApartL L.toLockWord) (hn : L.nest W.ptr) (hX : ∀ l, W.In l → rX.heap l ≠ none)
    (h : ((Thread.futexWait W.ptr e false).run { m with current := t }).run =
      some (.ok (b, m'))) :
    L.Inv G rX m' := by
  obtain ⟨ht, -⟩ := hi.ht (by rw [hph]; decide)
  obtain ⟨blk₀, hb₀, -, -, ha₀, -⟩ := hW.access
  have hWb : W.b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb₀).1
  have hoff := access_apart (L := L) (t := t) hW hap
  have hw := hi.w.waitNest (t := t) (by exact hph) (hi.keyAt_ne hW hap false) hn hoff h
  rcases futexWait_eq h with ⟨-, rfl, rfl⟩ | ⟨-, bid, blk, o, v, ha, -, -, hc⟩
  · exact hi.requeue t m.waiters _ hw (fun _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl)
      (fun _ h => h) (fun _ => Iff.rfl)
  cases access_unique (m := m) (m' := { m with current := t }) rfl ha₀ ha
  have hiR : L.Inv G rX (({ m with current := t } : Mem).futexCompare W.b W.o) :=
    (hi.cur t).compareX rfl ht hWb fun x h1 h2 => hX _ ⟨rfl, h1, h2⟩
  rcases hc with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · exact hiR.requeue t _ _ hw (fun _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl) (fun _ h => h)
      (fun _ => Iff.rfl)
  · exact hiR

/-- A spurious return of a futex wait of thread `t` (`away`, not in the queue) at a shared word:
`t` goes to `out` with the memory before the wait. -/
theorem Inv.spuriousOff {G : ThreadId → γ} {rX : Res} {m : Mem} {t : ThreadId}
    (hi : L.Inv G rX m) (hph : L.ph (G t) = .away) (hq : m.waiters.any (·.1 == t) = false) :
    L.Inv (upd G t (L.set (G t) .out rnil)) rX { m with current := t } :=
  (hi.cur t).toOut rfl (by rw [hph]; decide) (by rw [hph]; decide) (hi.w.spuriousOff (t := t) (by exact hph) hq).2

/-- A futex wake by thread `t` at a key other than the lock word's: the lock's invariant holds. -/
theorem Inv.wakeOffKey {G : ThreadId → γ} {rX : Res} {m m' : Mem} {t : ThreadId} {k : FutexKey}
    {n : Nat} {cs : List Nat} (hi : L.Inv G rX m) (hk : k ≠ L.key m)
    (h : ((Thread.futexWake k n cs).run { m with current := t }).run = some (.ok ((), m'))) :
    L.Inv G rX m' := by
  have hw := hi.w.wakeOff hk h
  have hm' := Proto.modify_ok h
  subst hm'
  exact hi.requeue t _ _ hw (fun _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl) (fun _ h => h)
    (fun _ => Iff.rfl)

/-- A futex wake by thread `t` at a shared word apart from the lock's (`futexWakeC`, at the word's
private key in the memory of the wake): the lock's invariant holds. -/
theorem Inv.wakeOff {W : Word 32 4} {G : ThreadId → γ} {rX : Res} {m m' : Mem} {t : ThreadId}
    {k : Nat} {cs : List Nat} (hi : L.Inv G rX m) (hW : W.Ok m A D DV) (hap : W.ApartL L.toLockWord)
    (h : ((Thread.futexWakePtr W.ptr k cs).run { m with current := t }).run =
      some (.ok ((), m'))) :
    L.Inv G rX m' := by
  rw [Thread.futexWakePtr_eq (m := { m with current := t }) hW.keyAt] at h
  exact hi.wakeOffKey (hi.key_ne hW hap) h

end FLock

end
end Zig

/-! ## Release clocks of RMWs

An RMW of the newest write continues the release sequence: its release clock covers the one of
the write it read, and a release RMW's covers its writer's clock. A protocol that keeps these
facts for a word's history (`FEvent.Inv.rel`, `FEvent.Inv.relMono`) keeps them after each push. -/

namespace Zig.Conc.Word

variable {n : Nat}

/-- An RMW's release clock covers the release clock of the write it read. -/
theorem rmwEnt_relLe {M : Mem} {t : ThreadId} {ord : AtomicOrder} {last : Entry}
    {v : BitVec n} : VClock.le last.relClock (rmwEnt M t ord last v).relClock = true := by
  unfold rmwEnt
  dsimp only
  split
  · exact VClock.le_merge_left _ _
  · exact VClock.le_refl _

/-- A release RMW's release clock covers its writer's clock. -/
theorem rmwEnt_rel {M : Mem} {t : ThreadId} {ord : AtomicOrder} {last : Entry}
    {v : BitVec n} (h : ord.isRel = true) :
    VClock.le (rmwEnt M t ord last v).clock (rmwEnt M t ord last v).relClock = true := by
  simp only [rmwEnt, h, ↓reduceIte]; exact VClock.le_merge_right _ _

/-- The release sequence (each write's release clock covers every earlier one's) after a push of
an entry whose release clock covers the newest one's (an RMW of the newest write: `rmwEnt_relLe`). -/
theorem relMono_push {h : Array Entry} {x : Entry}
    (hm : ∀ i j, i ≤ j → j < h.size → VClock.le h[i]!.relClock h[j]!.relClock = true)
    (hx : VClock.le h[h.size - 1]!.relClock x.relClock = true) :
    ∀ i j, i ≤ j → j < (h.push x).size →
      VClock.le (h.push x)[i]!.relClock (h.push x)[j]!.relClock = true := fun i j hij hj => by
  rw [Array.size_push] at hj
  rw [Proto.getElem!_push, Proto.getElem!_push]
  rcases (by omega : j < h.size ∨ j = h.size) with hj' | rfl
  · simp only [hj', Nat.lt_of_le_of_lt hij hj', ↓reduceIte]; exact hm i j hij hj'
  · rcases (by omega : i < h.size ∨ i = h.size) with hi | rfl
    · simp only [hi, Nat.lt_irrefl, ↓reduceIte]
      exact VClock.le_trans (hm i (h.size - 1) (by omega) (by omega)) hx
    · simp only [Nat.lt_irrefl, ↓reduceIte]; exact VClock.le_refl _

/-- Every write of value `a` is a release write (its release clock covers its writer's clock)
after a push of `x`, which is one if it has the value `a`. -/
theorem rel_push {h : Array Entry} {x : Entry} {a : BitVec n}
    (hm : ∀ j < h.size, h[j]!.Val a → VClock.le h[j]!.clock h[j]!.relClock = true)
    (hx : x.Val a → VClock.le x.clock x.relClock = true) :
    ∀ j < (h.push x).size, (h.push x)[j]!.Val a →
      VClock.le (h.push x)[j]!.clock (h.push x)[j]!.relClock = true := fun j hj hv => by
  rw [Array.size_push] at hj
  rw [Proto.getElem!_push] at hv ⊢
  rcases (by omega : j < h.size ∨ j = h.size) with hj' | rfl
  · simp only [hj', ↓reduceIte] at hv ⊢; exact hm j hj' hv
  · simp only [Nat.lt_irrefl, ↓reduceIte] at hv ⊢; exact hx hv

end Zig.Conc.Word

/-! ## Per-thread observed-message floors

The floor is a position in the word's history, derived from `Mem.seen` and distinct
message ids. Reads may advance it; steps disjoint from the framed word preserve it,
including when retiring another location reindexes the word. These are memory-model
facts for the full-state protocol library, not additional client assumptions. -/

namespace Zig
namespace Conc
namespace Word

open Proto Zig

/-- A write of a word's history below a push. -/
theorem get_push_lt {h : Array Entry} {x : Entry} {k : Nat} (hk : k < h.size) :
    (h.push x)[k]! = h[k]! := by
  have h1 : k < (h.push x).size := by simp; omega
  rw [getElem!_pos (h.push x) k h1, getElem!_pos h k hk, Array.getElem_push_lt hk]

/-- The pushed write of a word's history. -/
theorem get_push_eq {h : Array Entry} {x : Entry} : (h.push x)[h.size]! = x := by
  rw [getElem!_pos _ _ (by simp)]; simp

variable {n nb : Nat} {W : Word n nb} {A : ThreadId → Prop}

variable (W) in
/-- Thread `u`'s floor at the word (module doc): the position of the message of the word's
location that `u` read or wrote last (`Mem.seenAt`); `0` without one. -/
def ownPos (m : Mem) (u : ThreadId) : Nat :=
  match m.atomics.findIdx? (fun l => l.block == W.b && l.off == W.o) with
  | some i => ((m.seenAt u i).bind (m.atomics[i]!).pos).getD 0
  | none => 0

variable (W) in
/-- The word's messages have distinct ids, each below the message counter. -/
def Fresh (m : Mem) : Prop :=
  ∀ i l, W.Loc m i l → ∀ j (hj : j < l.msgs.size),
    l.msgs[j].id < m.nextMsg ∧ l.pos l.msgs[j].id = some j

theorem ownPos_loc {m : Mem} {i : Nat} {l : ALoc} (hl : W.Loc m i l) (u : ThreadId) :
    W.ownPos m u = ((m.seenAt u i).bind l.pos).getD 0 := by
  unfold ownPos; rw [hl.1]; simp only; rw [(loc_get hl).2.2]

theorem ownPos_none {m : Mem} (h : ∀ i l, ¬ W.Loc m i l) (u : ThreadId) : W.ownPos m u = 0 := by
  unfold ownPos
  cases hf : m.atomics.findIdx? (fun l => l.block == W.b && l.off == W.o) with
  | none => rfl
  | some i => exact absurd (loc_of_find hf) (h _ _)

/-- The same locations and views: the same floors. -/
theorem ownPos_of_eq {m m' : Mem} (ha : m'.atomics = m.atomics) (hs : m'.seen = m.seen)
    (u : ThreadId) : W.ownPos m' u = W.ownPos m u := by
  unfold ownPos Mem.seenAt; rw [ha, hs]

theorem Fresh.of_eq {m m' : Mem} (hf : W.Fresh m) (ha : m'.atomics = m.atomics)
    (hn : m.nextMsg ≤ m'.nextMsg) : W.Fresh m' := fun i l hl j hj =>
  let ⟨h1, h2⟩ := hf i l (by unfold Loc at hl ⊢; rwa [ha] at hl) j hj
  ⟨Nat.lt_of_lt_of_le h1 hn, h2⟩

/-- **Thread `t`'s floor is at most where its next read may read** (`floorPos`). -/
theorem ownPos_le_floor {m : Mem} {i : Nat} {l : ALoc} (hl : W.Loc m i l) :
    W.ownPos m m.current ≤ floorPos m i := by
  rw [ownPos_loc hl]
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_max_right _ _)
  rw [← (loc_get hl).2.2]
  split
  · rename_i id heq
    have hs : m.seenAt m.current i = some id := by
      unfold Mem.seenAt; exact (congrArg (Option.map (·.2.2)) heq : _)
    rw [hs]; rfl
  · rename_i heq
    have hs : m.seenAt m.current i = none := by
      unfold Mem.seenAt; exact (congrArg (Option.map (·.2.2)) heq : _)
    rw [hs]; rfl

/-! ## Steps that keep the word -/

/-- The word's location is found by its block and offset alone. -/
theorem pred_congr (l l' : ALoc) (hb : l.block = l'.block) (ho : l.off = l'.off)
    (_ : l.len = l'.len) :
    (l.block == W.b && l.off == W.o) = (l'.block == W.b && l'.off == W.o) := by
  simp [hb, ho]

/-- The word's location (of the word's size, `hok`) lies in a frame that has the word's bytes,
and every location at the word has a byte of it. -/
theorem frame_has {m : Mem} {hF : Heap}
    (hwF : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) ≠ none)
    (hok : ∀ i l, W.Loc m i l → l.len = nb) :
    (∀ i l, m.atomics.findIdx? (fun l => l.block == W.b && l.off == W.o) = some i →
      m.atomics[i]? = some l → l.In hF) ∧
    (∀ l : ALoc, (l.block == W.b && l.off == W.o) = true → 0 < l.len →
      ∃ x, l.off ≤ x ∧ x < l.off + l.len ∧ hF (l.block, x) ≠ none) := by
  have := W.sz_pos
  refine ⟨fun i l hfi hl x h1 h2 => ?_, fun l hp hpos => ⟨l.off, Nat.le_refl _, by omega, ?_⟩⟩
  · have hL : W.Loc m i l := ⟨hfi, hl⟩
    obtain ⟨hb, ho⟩ := loc_at hL
    have hlen := hok i l hL
    rw [hb]; exact hwF x (by omega) (by omega)
  · simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rw [hp.1, hp.2]; exact hwF W.o (Nat.le_refl _) (by omega)

/-- Atomic-location transport keeps every thread's floor at a fully framed word, independently
of changes to queues, the OS state or the selected current thread. -/
theorem ownPos_amap {m m' : Mem} {hF : Heap} {σ : Nat → Option Nat} (ha : AMap hF m m' σ)
    (hwF : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) ≠ none)
    (hok : ∀ i l, W.Loc m i l → l.len = nb) (u : ThreadId) : W.ownPos m' u = W.ownPos m u := by
  obtain ⟨hin, hcov⟩ := frame_has hwF hok
  cases hf : m.atomics.findIdx? (fun l => l.block == W.b && l.off == W.o) with
  | some i =>
    have hl := loc_of_find hf
    obtain ⟨j, hij, hl'⟩ := ha.frame i _ hl.2 (hin i _ hf hl.2)
    have hL' : W.Loc m' j (m.atomics[i]!) := ⟨ha.first_eq pred_congr hin hcov hf hij, hl'⟩
    rw [ownPos_loc hl, ownPos_loc hL', ha.seenAt_frame hl.2 (hin i _ hf hl.2) hij u]
  | none =>
    have hn : ∀ i l, ¬ W.Loc m i l := fun i l hl => by rw [hl.1] at hf; cases hf
    refine (ownPos_none (fun j l hl => ?_) u).trans (ownPos_none hn u).symm
    obtain ⟨i, hi⟩ := (ha.first_iff pred_congr hin hcov l).mpr ⟨j, hl⟩
    exact hn i l hi

/-- **A step of a thread on its own part keeps every thread's floor** at a word whose bytes its
frame has (`FStepIn`; `hok`: the word's location has the word's size, as under `Word.Ok`). -/
theorem ownPos_fstep {m m' : Mem} {hF : Heap} (hs : FStepIn hF m m')
    (hwF : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) ≠ none)
    (hok : ∀ i l, W.Loc m i l → l.len = nb) (u : ThreadId) : W.ownPos m' u = W.ownPos m u := by
  obtain ⟨σ, ha⟩ := hs.atomics
  exact ownPos_amap ha hwF hok u

/-- Atomic-location transport and a nondecreasing message counter preserve framed freshness. -/
theorem Fresh.amap {m m' : Mem} {hF : Heap} {σ : Nat → Option Nat} (hf : W.Fresh m)
    (ha : AMap hF m m' σ) (hn : m.nextMsg ≤ m'.nextMsg)
    (hwF : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) ≠ none)
    (hok : ∀ i l, W.Loc m i l → l.len = nb) : W.Fresh m' := by
  intro j l hl k hk
  obtain ⟨i, hi⟩ := (loc_amap ha
    (fun ⟨b, x⟩ hx => by
      obtain ⟨hb, h1, h2⟩ := hx
      change b = W.b at hb
      change hF (b, x) ≠ none
      rw [hb]
      exact hwF x h1 h2) hok l).mp ⟨j, hl⟩
  obtain ⟨h1, h2⟩ := hf i l hi k hk
  exact ⟨Nat.lt_of_lt_of_le h1 hn, h2⟩

theorem Fresh.fstep {m m' : Mem} {hF : Heap} (hf : W.Fresh m) (hs : FStepIn hF m m')
    (hwF : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) ≠ none)
    (hok : ∀ i l, W.Loc m i l → l.len = nb) : W.Fresh m' := by
  obtain ⟨σ, ha⟩ := hs.atomics
  exact hf.amap ha hs.nextMsg hwF hok

/-! ## The ops at the word -/

/-- A floor is a position of a nonempty location, including the default position zero. -/
theorem ownPos_lt {m : Mem} {i : Nat} {l : ALoc} (hl : W.Loc m i l)
    (h0 : 0 < l.msgs.size) (u : ThreadId) : W.ownPos m u < l.msgs.size := by
  rw [ownPos_loc hl]
  cases hs : m.seenAt u i with
  | none => exact h0
  | some id =>
    simp only [Option.bind_some]
    cases hp : l.pos id with
    | none => exact h0
    | some j =>
      exact ALoc.pos_lt hp

/-- Actual preparation at a valid word either keeps its location or creates its singleton
history. Its shape and floors do not require fresh ids; freshness, when present, is preserved. -/
theorem prepare [LocDisc D] {m m' : Mem} {li : Nat} {k : AccessKind} (hw : W.Ok m A D DV)
    (hk : k.isAtomic = true)
    (h : ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb k)).run = some (.ok (li, m'))) :
    ∃ l, W.Loc m' li l ∧ l.len = nb ∧ 0 < l.msgs.size ∧ D (AllLeOn A m') l ∧ (W.Fresh m → W.Fresh m') ∧
      (∀ u, W.ownPos m' u = W.ownPos m u) ∧ m.nextMsg ≤ m'.nextMsg ∧ m'.current = m.current := by
  let mr := m.recordAt W.b W.o nb k
  have hfr (hf : W.Fresh m) : W.Fresh mr := hf.of_eq rfl (Nat.le_refl _)
  have hpos (u : ThreadId) : W.ownPos mr u = W.ownPos m u := ownPos_of_eq rfl rfl u
  cases he : mr.atomics.findIdx? (fun l => l.block == W.b && l.off == W.o) with
  | some i =>
    have hl := loc_of_find he
    have hl0 : W.Loc m i (mr.atomics[i]!) := hl
    obtain ⟨hlen, h0, hc, hlast, _⟩ := hw.loc i _ hl0
    have hpl : PlainLe mr W.b W.o nb (mr.atomics[i]!).lastClock :=
      (hw.plain i _ hl0).of_fp fun e he => by
        simp only [mr, Mem.recordAt, Array.mem_push] at he
        rcases he with he | rfl
        · exact .inl he
        · exact .inr (plainHit_atomic hk)
    obtain ⟨rfl, rfl⟩ := locIdx_found he hlen hlast hpl h
    exact ⟨_, hl, hlen, h0, LocDisc.mono
      (fun _ => allLeOn_mono (m := m) (m' := mr) rfl (fun u _ => recordAt_le m _ _ _ _ u)) hc,
      hfr, hpos, Nat.le_refl _, rfl⟩
  | none =>
    obtain ⟨rfl, rfl⟩ := locIdx_new he (noOverlap_of_only he hw.only) h
    let nl := firstLoc mr W.b W.o nb
    have hnl : W.Loc { mr with atomics := mr.atomics.push nl, nextMsg := mr.nextMsg + 1 }
        mr.atomics.size nl := by
      refine ⟨?_, by simp⟩
      show (mr.atomics.push nl).findIdx? _ = _
      rw [Array.findIdx?_push, he]; simp [nl, firstLoc]
    have h0 : 0 < nl.msgs.size := by simp [nl, firstLoc]
    refine ⟨nl, hnl, rfl, h0, ?_, ?_, ?_, Nat.le_succ _, rfl⟩
    · exact LocDisc.first (x := firstMsg mr W.b W.o nb) rfl rfl
    · intro _ i l hl j hj
      obtain ⟨rfl, rfl⟩ := loc_unique hl hnl
      have : j = 0 := by simpa [nl, firstLoc] using hj
      subst j
      simp [nl, firstLoc, firstMsg, ALoc.pos]
    · intro u
      have hnew := ownPos_lt hnl h0 u
      have hold : W.ownPos mr u = 0 := ownPos_none (fun i l hl => by rw [hl.1] at he; cases he) u
      have : W.ownPos { mr with atomics := mr.atomics.push nl, nextMsg := mr.nextMsg + 1 } u = 0 := by
        simpa [nl, firstLoc] using hnew
      change W.ownPos { mr with atomics := mr.atomics.push nl, nextMsg := mr.nextMsg + 1 } u = _
      exact this.trans (hold.symm.trans (hpos u))

/-- Preparation preserves every floor and freshness without an operation-transport judgment. -/
theorem prepare_seen [LocDisc D] {m m' : Mem} {li : Nat} {k : AccessKind} (hw : W.Ok m A D DV)
    (hf : W.Fresh m) (hk : k.isAtomic = true)
    (h : ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb k)).run = some (.ok (li, m'))) :
    ∃ l, W.Loc m' li l ∧ l.len = nb ∧ 0 < l.msgs.size ∧ D (AllLeOn A m') l ∧ W.Fresh m' ∧
      (∀ u, W.ownPos m' u = W.ownPos m u) ∧ m.nextMsg ≤ m'.nextMsg ∧ m'.current = m.current := by
  obtain ⟨l, hl, hlen, h0, hch, hfr, hpos, hn, hc⟩ := prepare hw hk h
  exact ⟨l, hl, hlen, h0, hch, hfr hf, hpos, hn, hc⟩

/-- The valid word cannot be contained in a frame disjoint from its bytes. -/
theorem loc_notIn {m : Mem} {i : Nat} {l : ALoc} {hF : Heap} (hl : W.Loc m i l)
    (hlen : l.len = nb) (hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none) :
    ¬ (m.atomics[i]!).In hF := by
  rw [(loc_get hl).2.2]
  intro hin
  obtain ⟨hb, ho⟩ := loc_at hl
  have hx := hin W.o (by omega) (by have := W.sz_pos; omega)
  rw [hb] at hx
  exact hx (hoff W.o (Nat.le_refl _) (by have := W.sz_pos; omega))

/-- The actual preparation carries the existing atomic-location map. Recording the access
does not change atomic locations or views, so it composes with the actual `locIdx` map. -/
theorem prepare_amap {m m' : Mem} {li : Nat} {k : AccessKind} {hF : Heap} (hw : W.Ok m A D DV)
    (hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none)
    (h : ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb k)).run = some (.ok (li, m'))) :
    m.nextMsg ≤ m'.nextMsg ∧ ∃ σ, AMap hF m m' σ := by
  obtain ⟨blk, hb, _, hsz, _⟩ := hw.blk
  have hs := FStepIn.locIdx (m := m.recordAt W.b W.o nb k) (hR := Heap.empty) W.sz_pos hoff ⟨blk, hb, hsz⟩ h
  obtain ⟨σ, ha⟩ := hs.atomics
  have hr : AMap hF m (m.recordAt W.b W.o nb k) some := AMap.of_eq rfl rfl
  exact ⟨hs.nextMsg, _, hr.trans ha rfl⟩

/-- Recording an access at the valid word is a native full-state step of every disjoint frame.
Its existing non-constant block discharges the recorded access's constant-write condition. -/
theorem record_fstep {m : Mem} {k : AccessKind} {hF : Heap} (hw : W.Ok m A D DV)
    (hc : m.current < m.clocks.size)
    (hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none) :
    FStepIn hF m (m.recordAt W.b W.o nb k) := by
  obtain ⟨blk, hb, _, _, _, hk, _⟩ := hw.blk
  have hnot : ¬ m.IsConst W.b := by
    rintro ⟨blk', hb', hk'⟩
    rw [hb] at hb'
    cases hb'
    exact hk hk'
  exact FStepIn.recordAt_of hc hoff (Array.getElem?_eq_some_iff.mp hb).1 (fun _ => hnot)

/-- The kernel's compare of the word in a futex wait. -/
theorem compare_fstep {W : Word 32 4} {m : Mem} {hF : Heap} (hw : W.Ok m A D DV)
    (hc : m.current < m.clocks.size)
    (hoff : ∀ x, W.o ≤ x → x < W.o + 4 → hF (W.b, x) = none) :
    FStepIn hF m (m.futexCompare W.b W.o) :=
  (record_fstep (k := .atomicRead) hw hc hoff).trans (.kernelCompare hoff)

/-- Actual preparation composes the native recorded-access and location-index steps. -/
theorem prepare_fstep {m m' : Mem} {li : Nat} {k : AccessKind} {hF : Heap} (hw : W.Ok m A D DV)
    (hc : m.current < m.clocks.size)
    (hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none)
    (h : ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb k)).run = some (.ok (li, m'))) :
    FStepIn hF m m' := by
  obtain ⟨blk, hb, _, hsz, _⟩ := hw.blk
  exact (record_fstep hw hc hoff).trans
    (FStepIn.locIdx (m := m.recordAt W.b W.o nb k) W.sz_pos hoff ⟨blk, hb, hsz⟩ h)

/-- A recorded access to live word bytes preserves every resource outside them. -/
theorem record_rest_of {m : Mem} {k : AccessKind} (hc : m.current < m.clocks.size)
    (hb : W.b < m.blocks.size) (hk : k.isWrite = true → ¬ m.IsConst W.b)
    (hlive : ∀ l, W.In l → m.heap l ≠ none) :
    RestStep W.In m (m.recordAt W.b W.o nb k) := by
  refine RestStep.of_blocks (FStepIn.recordAt_of (hF := fun _ => none)
    hc (fun _ _ _ => rfl) hb hk) rfl ⟨rfl, rfl, rfl, rfl⟩ hlive (fun _ _ _ => rfl) id ?_
  intro e he
  simp only [Mem.recordAt, Array.mem_push] at he
  rcases he with he | rfl
  · exact .inl he
  · exact .inr ⟨fun _ h1 h2 => ⟨rfl, h1, h2⟩, hb⟩

/-- The actual recorded access at a valid word preserves its resource rest. -/
theorem record_rest {m : Mem} {k : AccessKind} (hw : W.Ok m A D DV)
    (hc : m.current < m.clocks.size) : RestStep W.In m (m.recordAt W.b W.o nb k) := by
  obtain ⟨blk, hb, _, _, _, hk, _⟩ := hw.blk
  refine record_rest_of hc (Array.getElem?_eq_some_iff.mp hb).1 (fun _ => ?_)
    (fun l hl => hw.cellIn hl)
  rintro ⟨blk', hb', hk'⟩
  rw [hb] at hb'; cases hb'
  exact hk hk'

/-- Actual preparation keeps the resource rest. A fresh location is appended only at the
word; a previously existing location and its complete record stay unchanged. -/
theorem prepare_rest {m m₁ : Mem} {li : Nat} {k : AccessKind} (hw : W.Ok m A D DV)
    (hc : m.current < m.clocks.size) (hk : k.isAtomic = true)
    (h : ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb k)).run = some (.ok (li, m₁))) :
    RestStep W.In m m₁ := by
  let mr := m.recordAt W.b W.o nb k
  have hr := record_rest (k := k) hw hc
  cases hf : mr.atomics.findIdx? (fun l => l.block == W.b && l.off == W.o) with
  | some i =>
    have hl := loc_of_find hf
    have hl₀ : W.Loc m i (mr.atomics[i]!) := hl
    obtain ⟨hlen, _, _, hlast, _⟩ := hw.loc i _ hl₀
    have hpl : PlainLe mr W.b W.o nb (mr.atomics[i]!).lastClock :=
      (hw.plain i _ hl₀).of_fp fun e he => by
        simp only [mr, Mem.recordAt, Array.mem_push] at he
        rcases he with he | rfl
        · exact .inl he
        · exact .inr (plainHit_atomic hk)
    obtain ⟨rfl, rfl⟩ := locIdx_found hf hlen hlast hpl h
    exact hr
  | none =>
    have hs := FStepIn.locIdx (m := mr) (hF := fun _ => none) (hR := Heap.empty) W.sz_pos
      (fun _ _ _ => rfl) (by obtain ⟨blk, hb, _, hsz, _⟩ := hw.blk; exact ⟨blk, hb, hsz⟩) h
    obtain ⟨rfl, rfl⟩ := locIdx_new hf (noOverlap_of_only hf hw.only) h
    refine hr.trans (RestStep.of_blocks hs rfl ⟨rfl, rfl, rfl, rfl⟩
      (fun l hl => hw.cellIn hl) (fun b x hx => ?_) (fun hwf => ?_)
      (fun _ he => .inl he))
    · simp only [shapes, Array.toList_push, List.map_append, List.map_cons, List.map_nil,
        firstLoc, ALoc.shape]
      rw [tagOf_append_single]
      have hn : ¬ Covers b x (W.b, W.o, nb) := fun ⟨h1, h2, h3⟩ => hx ⟨h1.symm, h2, h3⟩
      simp [hn]
      rfl
    · simp only [shapes, Array.toList_push, List.map_append, List.map_cons, List.map_nil,
        firstLoc, ALoc.shape]
      refine ⟨fun s hs => ?_, List.pairwise_append.mpr
        ⟨hwf.2, by simp, fun a ha b hb => ?_⟩⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact hwf.1 s hs
        · simp at hs; subst hs; exact W.sz_pos
      · simp at hb; subst hb
        obtain ⟨l, hlm, rfl⟩ : ∃ l ∈ mr.atomics, ALoc.shape l = a := by
          simpa [shapes] using ha
        intro hlb
        simp only [ALoc.shape] at hlb ⊢
        by_cases h1 : l.off < W.o + nb
        · by_cases h2 : W.o < l.off + l.len
          · have heq := hw.only l hlm hlb h1 h2
            have hn := Array.findIdx?_eq_none_iff.mp hf l hlm
            simp [hlb, heq] at hn
          · exact .inl (by omega)
        · exact .inr (by omega)

/-- Validity and history under unchanged memory-model data, as many threads (their records may
change: a join) and growing clocks. This proves the word's fields directly rather than
constructing a legacy preservation summary. -/
theorem Ok.fields_size [LocDisc D] {m m' : Mem} (hw : W.Ok m A D DV) (hb : m'.blocks = m.blocks)
    (ha : m'.atomics = m.atomics) (hf : m'.footprint = m.footprint)
    (ht : m'.threads.size = m.threads.size)
    (hcl : ∀ u : Nat, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) :
    W.Ok m' A D DV ∧ W.hist m' = W.hist m := by
  have hl : ∀ i l, W.Loc m' i l ↔ W.Loc m i l := by
    intro i l; unfold Loc; rw [ha]
  refine ⟨⟨by rw [hb]; exact hw.blk, fun l h hb' h1 h2 =>
    hw.only l (ha ▸ h) hb' h1 h2, fun i l h => ?_, fun e he hh => ?_, ?_,
    fun i l h => ?_⟩, hist_congr ha hb⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hw.loc i l ((hl i l).mp h)
    exact ⟨h1, h2, LocDisc.mono (fun _ hc u hu ha => VClock.le_trans (hc u (ht ▸ hu) ha) (hcl u)) h3,
      by rw [h4, curBytes_congr hb], h5⟩
  · rw [hf] at he
    rcases hw.wfp e he hh with ⟨hk, u, hu, hle⟩ | hle
    · exact .inl ⟨hk, u, ht ▸ hu, VClock.le_trans hle (hcl u)⟩
    · exact .inr fun u hu ha => VClock.le_trans (hle u (ht ▸ hu) ha) (hcl u)
  · rw [curBytes_congr hb]; exact hw.val
  · exact (hw.plain i l ((hl i l).mp h)).of_fp fun e he => .inl (hf ▸ he)

/-- `Ok.fields_size` with the same threads. -/
theorem Ok.fields_native [LocDisc D] {m m' : Mem} (hw : W.Ok m A D DV) (hb : m'.blocks = m.blocks)
    (ha : m'.atomics = m.atomics) (hf : m'.footprint = m.footprint)
    (ht : m'.threads = m.threads)
    (hcl : ∀ u : Nat, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) :
    W.Ok m' A D DV ∧ W.hist m' = W.hist m :=
  hw.fields_size hb ha hf (congrArg Array.size ht) hcl

/-- The kernel's compare of a futex word keeps every word's validity and history. -/
theorem Ok.kernelCompare [LocDisc D] {m : Mem} {b : BlockId} {o : Nat} (hw : W.Ok m A D DV) :
    W.Ok (m.kernelCompare b o) A D DV ∧ W.hist (m.kernelCompare b o) = W.hist m :=
  hw.fields_native rfl rfl rfl rfl fun _ => VClock.le_refl _

/-- Recording an access apart from the word preserves its validity and history.
The footprint and clocks are checked directly, for every access kind and word width. -/
theorem Ok.record_apart_native [LocDisc D] {m : Mem} {b o len : Nat} {k : AccessKind}
    (hw : W.Ok m A D DV) (hnw : b ≠ W.b ∨ o + len ≤ W.o ∨ W.o + nb ≤ o) :
    W.Ok (m.recordAt b o len k) A D DV ∧ W.hist (m.recordAt b o len k) = W.hist m := by
  have hfp : ∀ e ∈ (m.recordAt b o len k).footprint,
      e ∈ m.footprint ∨ ¬ W.Hits e := by
    intro e he
    simp only [Mem.recordAt, Array.mem_push] at he
    rcases he with he | rfl
    · exact .inl he
    · right
      rintro ⟨hb, x, h1, h2, h3, h4⟩
      dsimp only at hb h1 h2
      rcases hnw with hn | hn | hn
      · exact hn hb
      · omega
      · omega
  have hcl := Conc.recordAt_le m b o len k
  refine ⟨⟨hw.blk, hw.only, fun i l hl => (hw.loc i l hl).imp_right fun h => ⟨h.1, LocDisc.mono
      (fun _ => Conc.allLeOn_mono (m := m) (m' := m.recordAt b o len k) rfl (fun u _ => hcl u)) h.2.1,
      h.2.2⟩, fun e he hh => ?_, hw.val,
    fun i l hl => (hw.plain i l hl).of_fp fun e he => ?_⟩, hist_congr rfl rfl⟩
  · rcases hfp e he with he | hn
    · rcases hw.wfp e he hh with ⟨hk, hs⟩ | ha
      · exact .inl ⟨hk, Conc.someLe_mono (m := m) (m' := m.recordAt b o len k)
          rfl (fun u _ => hcl u) hs⟩
      · exact .inr (Conc.allLeOn_mono (m := m) (m' := m.recordAt b o len k)
          rfl (fun u _ => hcl u) ha)
    · exact absurd hh hn
  · exact (hfp e he).imp id fun hn => Bool.eq_false_iff.mpr fun hp => hn (hits_of_plain hp)

/-- **A read by the only thread of the live set** (`hA`) preserves the word's validity and
history, wherever it reads (a whole struct read over the word): its record happened before every
thread of the live set (the reader's own new clock), and it writes nothing. -/
theorem Ok.record_sole_native [LocDisc D] {m : Mem} {t : ThreadId} {b o len : Nat} {k : AccessKind}
    (hw : W.Ok m A D DV) (hc : m.current = t) (hcs : t < m.clocks.size)
    (hA : ∀ u < m.threads.size, A u → u = t) (hk : k.isWrite = false) :
    W.Ok (m.recordAt b o len k) A D DV ∧ W.hist (m.recordAt b o len k) = W.hist m := by
  subst hc
  have hcl := Conc.recordAt_le m b o len k
  refine ⟨⟨hw.blk, hw.only, fun i l hl => (hw.loc i l hl).imp_right fun h => ⟨h.1, LocDisc.mono
      (fun _ => Conc.allLeOn_mono (m := m) (m' := m.recordAt b o len k) rfl (fun u _ => hcl u)) h.2.1,
      h.2.2⟩, fun e he hh => ?_, hw.val,
    fun i l hl => (hw.plain i l hl).of_fp fun e he => ?_⟩, hist_congr rfl rfl⟩
  · simp only [Mem.recordAt, Array.mem_push] at he
    rcases he with he | rfl
    · rcases hw.wfp e he hh with ⟨hk', hs⟩ | ha
      · exact .inl ⟨hk', Conc.someLe_mono (m := m) (m' := m.recordAt b o len k)
          rfl (fun u _ => hcl u) hs⟩
      · exact .inr (Conc.allLeOn_mono (m := m) (m' := m.recordAt b o len k)
          rfl (fun u _ => hcl u) ha)
    · refine .inr fun u hu ha => ?_
      obtain rfl := hA u hu ha
      show VClock.le _ ((m.recordAt b o len k).clocks[m.current]!) = true
      rw [Zig.recordAt_clock hcs]; exact VClock.le_refl _
  · simp only [Mem.recordAt, Array.mem_push] at he
    rcases he with he | rfl
    · exact .inl he
    · right; cases k <;> simp_all [plainHit, AccessKind.isWrite]

/-- **A spawn keeps a word's validity at a live set that takes the new thread in**
(`Ok.fork_native` with a new live set `A'`): each old thread of `A'` was in `A`, and with the new
thread in `A'` its parent was in `A` (the new thread's clock is above its parent's). -/
theorem Ok.forkLive [LocDisc D] {A' : ThreadId → Prop} {m m' : Mem} {t c : ThreadId} {gt : Bool}
    (hw : W.Ok m A D DV) (ht : t < m.threads.size) (hcs : m.clocks.size = m.threads.size)
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m')))
    (hA : ∀ u, u < m.threads.size → A' u → A u) (hAt : A' m.threads.size → A t) :
    W.Ok m' A' D DV ∧ W.hist m' = W.hist m := by
  obtain ⟨hclk, hnew⟩ := fork_mem_clocks ht hcs hf
  rw [Proto.forkWith_run] at hf
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨-, hm'⟩ := hf
  have hsz : m'.threads.size = m.threads.size + 1 := by rw [← hm']; simp
  -- a clock below the old live set is below the new one
  have hall : ∀ c, AllLeOn A m c → AllLeOn A' m' c := by
    intro c hall u hu hu₁
    rw [hsz] at hu
    by_cases hu' : u < m.threads.size
    · exact VClock.le_trans (hall u hu' (hA u hu' hu₁)) (hclk u)
    · have heq : u = m.threads.size := by omega
      subst u
      exact VClock.le_trans (hall t ht (hAt hu₁)) hnew
  subst hm'
  refine ⟨⟨hw.blk, hw.only, fun i l hl => (hw.loc i l hl).imp_right fun h =>
    ⟨h.1, LocDisc.mono hall h.2.1, h.2.2⟩, ?_, hw.val, hw.plain⟩, hist_congr rfl rfl⟩
  intro e he hh
  rcases hw.wfp e he hh with ⟨ha, u, hu, hle⟩ | hle
  · exact .inl ⟨ha, u, by simpa only [Array.size_push] using Nat.lt_succ_of_lt hu,
      VClock.le_trans hle (hclk u)⟩
  · exact .inr (hall _ hle)

/-- A fork preserves every word's validity and history. The new thread's clock inherits its
parent's bound, so the premise `hA` asks: if the new thread is in the live set, so is its parent
(trivial for the default live set); no thread-preservation summary is required
(`Ok.forkLive` at the same live set). -/
theorem Ok.fork_native [LocDisc D] {m m' : Mem} {t c : ThreadId} {gt : Bool}
    (hw : W.Ok m A D DV) (ht : t < m.threads.size) (hcs : m.clocks.size = m.threads.size)
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m')))
    (hA : A m.threads.size → A t := by exact fun _ => trivial) :
    W.Ok m' A D DV ∧ W.hist m' = W.hist m :=
  hw.forkLive ht hcs hf (fun _ _ h => h) hA

/-- A lock step preserves the validity and exact history of any apart word. The
proof uses its native array effect and frame facts, without a preservation packet. -/
theorem Ok.lockStep [LocDisc D] {L : LockWord} {t : ThreadId} {m m' : Mem} (hw : W.Ok m A D DV)
    (hs : L.Step t m m') (hap : W.ApartL L) : W.Ok m' A D DV ∧ W.hist m' = W.hist m := by
  have hcells : ∀ l, W.In l → m'.heap l = m.heap l :=
    fun l hl => hs.heap (hap.not_in hl)
  obtain ⟨hb', hcur⟩ := Word.congr
    (fun x h1 h2 => congrArg (Option.map cellKey) (hcells (W.b, x) ⟨rfl, h1, h2⟩)) hw.blk
  have hloc : ∀ i l, W.Loc m' i l ↔ W.Loc m i l :=
    fun i l => hs.first_iff W.b W.o (hap.ne.imp Ne.symm Ne.symm) i l
  have hfp : ∀ e ∈ m'.footprint, e ∉ m.footprint → ¬ W.Hits e := by
    intro e he hn ⟨hb, x, h1, h2, h3, h4⟩
    rcases hs.fp e he with hold | ⟨hb', ho, hlen, -⟩
    · exact hn hold
    · rw [hb'] at hb
      rw [ho] at h1
      rw [ho, hlen] at h2
      rcases hap with h | h | h
      · exact h hb
      · omega
      · omega
  have hw' : W.Ok m' A D DV := by
    refine ⟨hb', fun l hl hb h1 h2 => ?_, fun i l hl => ?_, fun e he hh => ?_, ?_,
      fun i l hl => ?_⟩
    · rcases hs.atomic_mem hl with hold | hshape
      · exact hw.only l hold hb h1 h2
      · obtain ⟨hbl, ho, hlen⟩ : l.block = L.b ∧ l.off = L.o ∧ l.len = 4 := by
          simpa only [ALoc.shape, LockWord.shape, Prod.mk.injEq] using hshape
        rw [hbl] at hb
        rw [ho] at h1
        rw [ho, hlen] at h2
        rcases hap with h | h | h
        · exact absurd hb h
        · omega
        · omega
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hw.loc i l ((hloc i l).mp hl)
      exact ⟨h1, h2, LocDisc.mono (fun _ => hs.allLeOn) h3, by rw [h4, hcur], h5⟩
    · by_cases hold : e ∈ m.footprint
      · rcases hw.wfp e hold hh with ⟨hk, hle⟩ | hle
        · exact .inl ⟨hk, hs.someLe hle⟩
        · exact .inr (hs.allLeOn hle)
      · exact absurd hh (hfp e he hold)
    · rw [hcur]; exact hw.val
    · exact (hw.plain i l ((hloc i l).mp hl)).of_fp fun e he =>
        (hs.fp e he).imp id fun h => plainHit_atomic h.2.2.2.1
  have hoff : L.Off (W.cellsR m).heap.erase := by
    intro _ x h1 h2
    have hn : ¬ W.In (L.b, x) := by
      rintro ⟨hb, h3, h4⟩
      rcases hap with h | h | h
      · exact h hb
      · omega
      · omega
    simp [FHeap.erase, Word.cellsR, cellsAt_none hn]
  obtain ⟨σ, ha⟩ := hs.atomics (W.cellsR m).heap.erase hoff
  have hw₀ : W.Ok { m with current := t } A D DV :=
    (hw.fields_native (m' := { m with current := t }) rfl rfl rfl rfl
      (fun _ => VClock.le_refl _)).1
  have hh := hist_amap (m := { m with current := t }) (m' := { m' with current := t })
    hw₀ ha (fun l hl => by
      have hc := cellsAt_some (W := W.In) hl (hw.cellIn hl) (m := m)
      intro hn
      exact hc (Option.map_eq_none_iff.mp hn))
    (fun l hl => congrArg (Option.map Cell.norm) (hcells l hl))
  exact ⟨hw', hh⟩

/-- A permitted load of an actual message preserves validity and gives the original reader's
floor and acquire facts. The preparation is the existing native relation. -/
theorem Ok.read_native [LocDisc D] {m m₁ : Mem} {t li pos : Nat} {l : ALoc} {ord : AtomicOrder}
    (hw₁ : W.Ok m₁ A D DV) (hl : W.Loc m₁ li l) (hc : m.current = t)
    (hs : FStepIn (fun _ => none) m m₁) (hct : t < m₁.clocks.size)
    (hlt : pos < l.msgs.size) (hfl : floorPos m₁ li ≤ pos) :
    Floor (W.hist m₁) (m.clocks[t]!) pos ∧
      (ord.isAcq = true → VClock.le (W.hist m₁)[pos]!.relClock
        ((loadM m₁ li ord (l.msgs[pos]!)).clocks[t]!) = true) ∧
      W.hist (loadM m₁ li ord (l.msgs[pos]!)) = W.hist m₁ ∧
      W.Ok (loadM m₁ li ord (l.msgs[pos]!)) A D DV := by
  have hl0 := (loc_get hl).2.2
  have hc₁ : m₁.current = t := hs.current.trans hc
  have hcs₁ : m₁.current < m₁.clocks.size := by rw [hc₁]; exact hct
  have hr := FStepIn.loadM (hF := fun _ => none) (hR := Heap.empty) hcs₁ ord (l.msgs[pos]!)
    (loc_notIn hl (hw₁.loc li l hl).1 (fun _ _ _ => rfl))
  have hb : (loadM m₁ li ord (l.msgs[pos]!)).blocks = m₁.blocks := by
    unfold loadM; split <;> rfl
  have ha : (loadM m₁ li ord (l.msgs[pos]!)).atomics = m₁.atomics := by
    unfold loadM; split <;> rfl
  have hfp : (loadM m₁ li ord (l.msgs[pos]!)).footprint = m₁.footprint := by
    unfold loadM; split <;> rfl
  obtain ⟨hw', hh⟩ := hw₁.fields_native hb ha hfp hr.threads hr.clock
  refine ⟨fun k hk hle => ?_, fun hq => ?_, hh, hw'⟩
  · by_cases hk0 : k = 0
    · omega
    · rw [hist_size hl] at hk
      rw [hist_get hl hk] at hle
      simp only [ent, hk0, ↓reduceIte] at hle
      have hk' : k < (m₁.atomics[li]!).msgs.size := by rw [hl0]; exact hk
      have he : ((m₁.atomics[li]!).msgs[k]'hk').clock = l.msgs[k].clock := by simp [hl0]
      have : k ≤ floorPos m₁ li := le_floorPos hk'
        (by rw [he, hc₁]; exact VClock.le_trans hle (hs.clock t))
      omega
  · rw [hist_get hl hlt]
    simp only [ent]
    rw [← getElem!_pos l.msgs _ hlt, loadM, if_pos hq, ← hc₁]
    exact (congrArg (VClock.le _) (Proto.acqM_clock
      ((observeM m₁ li (l.msgs[pos]!).id).leaveSc _) _ hcs₁)).trans (VClock.le_merge_right _ _)

/-- All completed loads expose their actual value, floor, acquire, history and validity facts
without a legacy operation premise or conclusion. -/
theorem Ok.load_native [LocDisc D] {m m' : Mem} {t c : Nat} {ord : AtomicOrder} {v : BitVec n}
    (hw : W.Ok m A D DV) (hc : m.current = t) (ht : t < m.threads.size)
    (hcs : m.clocks.size = m.threads.size)
    (h : ((atomicLoadAt c ord nb W.ptr : MemM (BitVec n)).run m).run = some (.ok (v, m'))) :
    ∃ j, j < (W.hist m).size ∧ (W.hist m)[j]!.Val v ∧ Floor (W.hist m) (m.clocks[t]!) j ∧
      (ord.isAcq = true → VClock.le (W.hist m)[j]!.relClock (m'.clocks[t]!) = true) ∧
      W.hist m' = W.hist m ∧ W.Ok m' A D DV := by
  obtain ⟨b, blk, o, li, m₁, pos, hacc, _, hp, hpos, hv, rfl⟩ := atomicLoadAt_ok h
  obtain ⟨blk₀, _, _, _, hacc₀, _⟩ := hw.access
  rw [W.sz_eq, hacc₀] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, hw₁, hh₁, _, _⟩ := hw.prep_native hc ht hcs rfl hp
  have hs := prepare_fstep (hF := fun _ => none) hw (by rw [hc, hcs]; exact ht)
    (fun _ _ _ => rfl) hp
  have hl0 := (loc_get hl).2.2
  obtain ⟨_, hj⟩ := loadOpts_read hpos
  have hlt := readOpts_lt hj
  rw [hl0] at hlt hv
  rw [hl0]
  have hct : t < m₁.clocks.size := by rw [hs.size, hcs]; exact ht
  obtain ⟨hfloor, hacq, hh, hw'⟩ := hw₁.read_native (ord := ord) hl hc hs hct hlt (floor_le hj)
  exact ⟨pos, by rw [← hh₁, hist_size hl]; exact hlt,
    by rw [← hh₁]; exact val_of hl hlt hv,
    by rw [← hh₁]; exact hfloor, by rw [← hh₁]; exact hacq,
    by rw [hh, hh₁], hw'⟩

/-- The actual load of a selected message only changes the actor's view and clock. -/
theorem loadM_rest {m : Mem} {li : Nat} {l : ALoc}
    (hlive : ∀ l, W.In l → m.heap l ≠ none) (hl : W.Loc m li l) (hlen : l.len = nb)
    (hc : m.current < m.clocks.size) (ord : AtomicOrder) (msg : Msg) :
    RestStep W.In m (loadM m li ord msg) := by
  have hs := FStepIn.loadM (hF := fun _ => none) (hR := Heap.empty) hc ord msg
    (loc_notIn hl hlen (fun _ _ _ => rfl))
  refine RestStep.of_blocks hs (by unfold loadM; split <;> rfl)
    (by unfold Mem.Aux loadM acqM observeM; split <;> simp)
    hlive (fun _ _ _ => ?_) (fun h => ?_) (fun _ he => ?_)
  · unfold loadM; split <;> rfl
  · unfold loadM; split <;> exact h
  · exact .inl (by unfold loadM at he; split at he <;> exact he)

/-- A native write of exactly the word's bytes preserves the resource rest. All block,
layout and authority obligations are discharged from the actual write equation. -/
theorem write_rest {m m' : Mem} {blk : Block} {bs : Array Byte} {hF : Heap}
    (hs : FStepIn hF m m') (hb : m.blocks[W.b]? = some blk) (hl : blk.live = true)
    (hsize : W.o + nb ≤ blk.bytes.size) (hk : blk.kind ≠ .constGlobal)
    (hlo : blk.kind.mappedLo ≤ W.o) (hbs : bs.size = nb)
    (hblocks : m'.blocks = (m.write W.b blk W.o bs).blocks)
    (hshape : shapes m' = shapes m) (hfp : m'.footprint = m.footprint)
    (ha : m.Aux m') : RestStep W.In m m' := by
  have hn : W.o + bs.size ≤ blk.bytes.size := by omega
  have hset : m'.blocks = m.blocks.set! W.b {blk with bytes := writeBytes blk.bytes W.o bs} :=
    hblocks
  have hheap := heap_of_blocks hblocks
  obtain ⟨hkn, hext, hauth⟩ := kmono_write hb hset hn hlo hk ha hs.current
  refine ⟨hs.threads, hs.size, hs.clock, by rw [hset]; simp, fun l hl' => ?_,
    fun l hl' => ?_, hkn, hext,
    ld_write hb hn hset,
    fun b x _ => by rw [hshape], fun h => by rw [hshape]; exact h,
    fun e he => .inl (hfp ▸ he), ?_, hs.msgCov⟩
  · rw [hheap]
    exact Mem.heap_write_out hb hn l (by simpa only [hbs, In] using hl')
  · rw [hheap, Mem.heap_write hb hl hn hlo l, if_pos (by simpa only [hbs, In] using hl')]
    simp
  · have heq : {m' with current := m.current} = m' := by rw [← hs.current]
    rw [heq]
    exact hauth

/-- Every completed load preserves the full resource rest, for every order and selector. -/
theorem atomicLoad_rest [LocDisc D] {m m' : Mem} {c : Nat} {ord : AtomicOrder} {v : BitVec n}
    (hw : W.Ok m A D DV) (hc : m.current < m.clocks.size)
    (h : ((atomicLoadAt c ord nb W.ptr : MemM (BitVec n)).run m).run = some (.ok (v, m'))) :
    RestStep W.In m m' := by
  obtain ⟨b, blk, o, li, m₁, pos, hacc, _, hp, _, _, rfl⟩ := atomicLoadAt_ok h
  obtain ⟨blk₀, _, _, _, hacc₀, _⟩ := hw.access
  rw [W.sz_eq, hacc₀] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, hlen, _⟩ := prepare hw rfl hp
  have hs := prepare_fstep (hF := fun _ => none) hw hc (fun _ _ _ => rfl) hp
  have hr := prepare_rest hw hc rfl hp
  rw [(loc_get hl).2.2]
  exact hr.trans (loadM_rest hr.live hl hlen (hs.cur hc) ord _)

/-- Native preparation supplies a nonempty message chain and every selected value decoder. -/
theorem Ok.opts_native [LocDisc D] {m m₁ : Mem} {li : Nat} {k : AccessKind} (hw : W.Ok m A D DV)
    (ht : m.current < m.threads.size) (hcs : m.clocks.size = m.threads.size)
    (hk : k.isAtomic = true)
    (hl : ((locIdx W.b W.o (intSize n)).run (m.recordAt W.b W.o (intSize n) k)).run =
      some (.ok (li, m₁))) :
    0 < (m₁.atomics[li]!).msgs.size ∧ D (AllLeOn A m₁) (m₁.atomics[li]!) ∧
      ∀ pos < (m₁.atomics[li]!).msgs.size,
        DV ((m₁.atomics[li]!).msgs[pos]!).bytes := by
  rw [W.sz_eq] at hl
  obtain ⟨l, hl', hw₁, _⟩ := hw.prep_native rfl ht hcs hk hl
  obtain ⟨_, h0, hchain, _, hval⟩ := hw₁.loc li l hl'
  rw [(loc_get hl').2.2]
  exact ⟨h0, hchain, fun pos hp => by
    rw [getElem!_pos l.msgs _ hp]; exact hval pos hp⟩

/-- All admitted load selectors are error-free, using native preparation validity. -/
theorem Ok.load_noErr_native [LocDisc D] {m : Mem} {c : Nat} {ord : AtomicOrder} (hw : W.Ok m A D)
    (ht : m.current < m.threads.size) (hA : A m.current) (hcs : m.clocks.size = m.threads.size)
    (hcr : c < loadCount n ord nb W.ptr m ∨ loadCount n ord nb W.ptr m = 0 ∧ c = 0)
    (e : Error) : ((atomicLoadAt (n := n) c ord nb W.ptr).run m).run ≠ some (.error e) := by
  obtain ⟨blk, ha, _, hnr, hloc⟩ := hw.prep_ok ht hA (k := .atomicRead) rfl
  refine atomicLoadAt_noErr (loadPrep_noErr (by simpa using ha) (by simpa using hnr)
    (by simpa using hloc)) (fun li opts m₁ hp => ?_) e
  obtain ⟨b, blk', o, ha', _, hl, rfl⟩ := loadPrep_ok hp
  simp only [Bool.false_eq_true, ↓reduceIte] at ha' hl
  rw [ha] at ha'; cases ha'
  obtain ⟨h0, _, hval⟩ := hw.opts_native ht hcs rfl hl
  have hne := loadOpts_ne (li := li) (ord := ord) (rmw := false) h0
  have hcnt : loadCount n ord nb W.ptr m = (loadOpts m₁ li ord false).size := by
    unfold loadCount; rw [optCount_eq hp]
  have hc : c < (loadOpts m₁ li ord false).size := by rw [hcnt] at hcr; omega
  exact ⟨_, Array.getElem?_eq_getElem hc,
    hval _ (loadOpts_lt (Array.getElem?_eq_getElem hc))⟩

/-- All admitted RMW selectors and signed operations are error-free natively. -/
theorem Ok.rmw_noErr_native [LocDisc D] {m : Mem} {c : Nat} {op : RmwOp} {signed : Bool}
    {ord : AtomicOrder} {v : BitVec n} (hw : W.Ok m A D) (ht : m.current < m.threads.size)
    (hA : A m.current) (hcs : m.clocks.size = m.threads.size)
    (hcr : c < rmwCount n ord nb W.ptr m ∨ rmwCount n ord nb W.ptr m = 0 ∧ c = 0)
    (e : Error) : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run ≠ some (.error e) := by
  obtain ⟨blk, _, haw, hnr, hloc⟩ := hw.prep_ok ht hA (k := .atomicWrite) rfl
  refine atomicRmwAt_noErr (loadPrep_noErr (by simpa using haw) (by simpa using hnr)
    (by simpa using hloc)) (fun li opts m₁ hp => ?_) e
  obtain ⟨b, blk', o, ha', _, hl, rfl⟩ := loadPrep_ok hp
  simp only [↓reduceIte] at ha' hl
  rw [haw] at ha'; cases ha'
  obtain ⟨h0, -, hval⟩ := hw.opts_native ht hcs rfl hl
  have hne := loadOpts_ne (li := li) (ord := ord) (rmw := true) h0
  have hcnt : rmwCount n ord nb W.ptr m = (loadOpts m₁ li ord true).size := by
    unfold rmwCount; rw [optCount_eq hp]
  have hc : c < (loadOpts m₁ li ord true).size := by rw [hcnt] at hcr; omega
  exact ⟨_, Array.getElem?_eq_getElem hc, hval _ (loadOpts_lt (Array.getElem?_eq_getElem hc))⟩

/-- All admitted store places are error-free natively. -/
theorem Ok.store_noErr_native [LocDisc D] {m : Mem} {c : Nat} {ord : AtomicOrder} {v : BitVec n}
    (hw : W.Ok m A D DV) (ht : m.current < m.threads.size) (hA : A m.current)
    (hcs : m.clocks.size = m.threads.size)
    (hcr : c < storeCount n ord nb W.ptr m ∨ storeCount n ord nb W.ptr m = 0 ∧ c = 0)
    (e : Error) : ((atomicStoreAt c ord nb W.ptr v).run m).run ≠ some (.error e) := by
  obtain ⟨blk, _, haw, hnr, hloc⟩ := hw.prep_ok ht hA (k := .atomicWrite) rfl
  refine atomicStoreAt_noErr (storePrep_noErr haw hnr hloc) (fun li slots m₁ hp => ?_) e
  obtain ⟨b, blk', o, ha', _, hl, rfl⟩ := storePrep_ok hp
  rw [haw] at ha'; cases ha'
  obtain ⟨h0, -, -⟩ := hw.opts_native ht hcs rfl hl
  have hne := storeSlots_ne (ord := ord) h0
  have hcnt : storeCount n ord nb W.ptr m = (storeSlots m₁ li ord).size := by
    unfold storeCount; rw [optCount_eq hp]
  omega

/-- All admitted strong-CAS selectors are error-free, including the write marking step. -/
theorem Ok.cas_noErr_native [LocDisc D] {m : Mem} {c : Nat} {succ fail : AtomicOrder}
    {exp new : BitVec n} (hw : W.Ok m A D) (ht : m.current < m.threads.size)
    (hA : A m.current) (hcs : m.clocks.size = m.threads.size)
    (hcr : c < casCount n succ fail nb W.ptr exp m ∨ casCount n succ fail nb W.ptr exp m = 0 ∧ c = 0)
    (e : Error) : ((cmpxchgAt c succ fail nb W.ptr exp new).run m).run ≠ some (.error e) := by
  obtain ⟨blk, _, haw, hnr, hloc⟩ := hw.prep_ok ht hA (k := .atomicRead) rfl
  have hprep : ∀ e, ((casPrep n succ fail nb W.ptr exp).run m).run ≠ some (.error e) :=
    casPrep_noErr haw hnr hloc
  refine cmpxchgAt_noErr hprep (fun li opts m₁ hp => ?_)
    (fun li opts m₁ hp e he => ?_) e
  · obtain ⟨b, blk', o, ha, _, hl, rfl⟩ := casPrep_ok hp
    rw [haw] at ha; cases ha
    obtain ⟨h0, _, hval⟩ := hw.opts_native ht hcs rfl hl
    have hne := casOpts_ne (succ := succ) (fail := fail) (e := exp) (m := m₁) (li := li) h0
    have hcnt : casCount n succ fail nb W.ptr exp m = (casOpts m₁ li succ fail exp).size := by
      unfold casCount; rw [optCount_eq hp]
    have hc : c < (casOpts m₁ li succ fail exp).size := by rw [hcnt] at hcr; omega
    exact ⟨_, Array.getElem?_eq_getElem hc,
      hval _ (casOpts_pos (Array.getElem?_eq_getElem hc)).1⟩
  · obtain ⟨b, blk', o, ha, _, hl, _⟩ := casPrep_ok hp
    rw [haw] at ha; cases ha
    rw [W.sz_eq] at hl
    obtain ⟨l, hl', hw₁, _⟩ := hw.prep_native rfl ht hcs rfl hl
    have hs := prepare_fstep (hF := fun _ => none) hw (by rw [hcs]; exact ht)
      (fun _ _ _ => rfl) hl
    obtain ⟨blk₁, _, ha₁, hnr₁, _⟩ := hw₁.prep_ok
      (by rw [hs.current, hs.threads]; exact ht) (by rw [hs.current]; exact hA)
      (k := .atomicWrite) rfl
    rw [casMarkWrite_run ha₁ hnr₁] at he
    cases he

/-- Weak-CAS selectors, including all spurious failures, are error-free natively. -/
theorem Ok.weakCas_noErr_native [LocDisc D] {m : Mem} {c : Nat} {succ fail : AtomicOrder}
    {exp new : BitVec n} (hw : W.Ok m A D) (ht : m.current < m.threads.size)
    (hA : A m.current) (hcs : m.clocks.size = m.threads.size)
    (hcr : c < weakCasCount n succ fail nb W.ptr exp m ∨
      weakCasCount n succ fail nb W.ptr exp m = 0 ∧ c = 0)
    (e : Error) : ((cmpxchgWeakAt c succ fail nb W.ptr exp new).run m).run ≠ some (.error e) := by
  obtain ⟨blk, _, haw, hnr, hloc⟩ := hw.prep_ok ht hA (k := .atomicRead) rfl
  have hprep : ∀ e, ((weakCasPrep n succ fail nb W.ptr exp).run m).run ≠ some (.error e) :=
    weakCasPrep_noErr (casPrep_noErr haw hnr hloc)
  refine cmpxchgWeakAt_noErr hprep (fun li opts m₁ hp => ?_)
    (fun li opts m₁ hp e he => ?_) e
  · obtain ⟨b, blk', o, ha, _, hl, rfl⟩ := weakCasPrep_ok hp
    rw [haw] at ha; cases ha
    obtain ⟨h0, _, hval⟩ := hw.opts_native ht hcs rfl hl
    have hne := casOpts_ne (succ := succ) (fail := fail) (e := exp) (m := m₁) (li := li) h0
    have hcnt := weakOptCount_eq (succ := succ) hp
    have hsz : 0 < (weakCasOpts m₁ li fail exp (casOpts m₁ li succ fail exp)).size := by
      simp only [weakCasOpts_eq, Array.size_append, Array.size_map]
      omega
    have hc : c < (weakCasOpts m₁ li fail exp (casOpts m₁ li succ fail exp)).size := by rw [hcnt] at hcr; omega
    let choice := (weakCasOpts m₁ li fail exp (casOpts m₁ li succ fail exp))[c]
    have hchoice : (weakCasOpts m₁ li fail exp (casOpts m₁ li succ fail exp))[c]? = some choice :=
      Array.getElem?_eq_getElem hc
    obtain ⟨j, hread⟩ := weakCasOpts_read hchoice
    exact ⟨choice.1, choice.2, hchoice, hval _ (readOpts_lt hread)⟩
  · obtain ⟨b, blk', o, ha, _, hl, _⟩ := weakCasPrep_ok hp
    rw [haw] at ha; cases ha
    rw [W.sz_eq] at hl
    obtain ⟨l, hl', hw₁, _⟩ := hw.prep_native rfl ht hcs rfl hl
    have hs := prepare_fstep (hF := fun _ => none) hw (by rw [hcs]; exact ht)
      (fun _ _ _ => rfl) hl
    obtain ⟨blk₁, _, ha₁, hnr₁, _⟩ := hw₁.prep_ok
      (by rw [hs.current, hs.threads]; exact ht) (by rw [hs.current]; exact hA)
      (k := .atomicWrite) rfl
    rw [casMarkWrite_run ha₁ hnr₁] at he
    cases he

/-- A completed load is a native full-state step of every disjoint frame, at every order.
Its actual preparation and read supply the whole relation, not only its map projection. -/
theorem atomicLoad_fstep [LocDisc D] {m m' : Mem} {c : Nat} {ord : AtomicOrder} {v : BitVec n} {hF : Heap}
    (hw : W.Ok m A D DV) (hc : m.current < m.clocks.size)
    (hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none)
    (h : ((atomicLoadAt c ord nb W.ptr).run m).run = some (.ok (v, m'))) :
    FStepIn hF m m' := by
  obtain ⟨b, blk, o, li, m₁, pos, hacc, _, hp, _, _, rfl⟩ := atomicLoadAt_ok h
  obtain ⟨blk₀, _, _, _, ha, _⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, hlen, _, _, _, _, _, _⟩ := prepare hw rfl hp
  have hs := prepare_fstep hw hc hoff hp
  have hcs := hs.cur hc
  exact hs.trans
    (FStepIn.loadM hcs ord ((m₁.atomics[li]!).msgs[pos]!) (loc_notIn hl hlen hoff))

/-- A completed load carries the frame's atomic locations and views. This is obtained from
its actual preparation and read, for every memory order, without an `Op` transport premise. -/
theorem atomicLoad_amap [LocDisc D] {m m' : Mem} {c : Nat} {ord : AtomicOrder} {v : BitVec n} {hF : Heap}
    (hw : W.Ok m A D DV) (hc : m.current < m.clocks.size)
    (hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none)
    (h : ((atomicLoadAt c ord nb W.ptr).run m).run = some (.ok (v, m'))) :
    m.nextMsg ≤ m'.nextMsg ∧ ∃ σ, AMap hF m m' σ := by
  have hs := atomicLoad_fstep hw hc hoff h
  exact ⟨hs.nextMsg, hs.atomics⟩

/-- The recorded access remains at the current clock after actual preparation. -/
theorem prepare_rec {m m' : Mem} {li : Nat} {k : AccessKind}
    (hc : m.current < m.clocks.size)
    (h : ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb k)).run = some (.ok (li, m'))) :
    W.Rec m' m'.current ∧ m'.current < m'.clocks.size ∧ m'.blocks = m.blocks := by
  obtain ⟨a, sn, next, rfl⟩ := locIdx_updates h
  exact ⟨rec_recordAt rfl hc, by simpa [Mem.recordAt] using hc, rfl⟩

/-- The actual newest-message RMW is a native full-state step of a disjoint frame. -/
theorem rmwM_fstep {m : Mem} {li pos : Nat} {l : ALoc} {hF : Heap}
    (hl : W.Loc m li l) (hlen : l.len = nb) (hpos : pos + 1 = l.msgs.size)
    (hc : m.current < m.clocks.size) (hrec : W.Rec m m.current)
    (hb : ∃ blk, m.blocks[W.b]? = some blk)
    (hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none)
    (ord : AtomicOrder) (new : BitVec n) :
    FStepIn hF m (rmwM m li pos ord ((m.atomics[li]!).msgs[pos]!) new) := by
  obtain ⟨blk, hb⟩ := hb
  obtain ⟨e, he, heb, heo, hel, hec⟩ := hrec
  obtain ⟨hlb, hlo⟩ := loc_at hl
  have hl0 := (loc_get hl).2.2
  exact FStepIn.rmwM (hF := hF) (li := li) (pos := pos) (blk := blk) (e := e)
    ord ((m.atomics[li]!).msgs[pos]!) new hc
    (by rw [hl0]; exact hpos) (by rw [hl0, hlb]; exact hb) (loc_notIn hl hlen hoff)
    he (by rw [hl0, hlb]; exact heb) (by rw [hl0, hlo]; exact heo) hel hec
    (by rw [hl0, getElem!_pos l.msgs pos (by omega)]; exact Array.getElem_mem _)

/-- **A new newest message preserves the full resource rest**: the common part of the stores and
the RMWs. `m₂` is the memory after the op's read part. The block write and the location replacement
are obtained from `insertM_last`. -/
theorem pushM_rest {m m₂ M : Mem} {li : Nat} {l : ALoc} {blk : Block} {msg : Msg}
    (hl : W.Loc m li l) (hb : m.blocks[W.b]? = some blk) (hlive : blk.live = true)
    (hsize : W.o + nb ≤ blk.bytes.size) (hk : blk.kind ≠ .constGlobal)
    (hlo : blk.kind.mappedLo ≤ W.o) (ha₂ : m₂.atomics = m.atomics) (hb₂ : m₂.blocks = m.blocks)
    (hf₂ : m₂.footprint = m.footprint) (hx₂ : m.Aux m₂) (hbs : msg.bytes.size = nb)
    (hM : M = observeM (insertM m₂ li l.msgs.size msg) li m₂.nextMsg)
    (hs : FStepIn (fun _ => none) m M) : RestStep W.In m M := by
  have hl₂ : m₂.atomics[li]! = l := by rw [ha₂]; exact (loc_get hl).2.2
  obtain ⟨hlb, hlo'⟩ := loc_at hl
  have hins := insertM_last (m := m₂) (li := li) (msg := msg) (blk := blk)
    (by rw [hl₂, hlb, hb₂]; exact hb)
  rw [hl₂] at hins
  rw [hins] at hM
  have hMa : M.atomics = m.atomics.set! li {l with msgs := l.msgs.push msg} := by
    rw [hM]; simp only [observeM, ha₂]
  have hMb : M.blocks = (m.write W.b blk W.o msg.bytes).blocks := by
    rw [hM]; simp only [observeM, Mem.write, hb₂, hlb, hlo']
  have hMf : M.footprint = m.footprint := by rw [hM]; exact hf₂
  have hMx : m.Aux M := by rw [hM]; exact hx₂.trans ⟨rfl, rfl, rfl, rfl⟩
  have hsh : shapes M = shapes m := by
    rw [← keys_toList, keys_set (l' := {l with msgs := l.msgs.push msg}) hl.2 rfl hMa, keys_toList]
  exact write_rest hs hb hlive hsize hk hlo hbs hMb hsh hMf hMx

/-- The actual newest-message RMW preserves the full resource rest (`pushM_rest`), at every width
and order. -/
theorem rmwM_rest {m : Mem} {li pos : Nat} {l : ALoc} {blk : Block}
    (hl : W.Loc m li l) (hlen : l.len = nb) (hpos : pos + 1 = l.msgs.size)
    (hc : m.current < m.clocks.size) (hrec : W.Rec m m.current)
    (hb : m.blocks[W.b]? = some blk) (hlive : blk.live = true)
    (hsize : W.o + nb ≤ blk.bytes.size) (hk : blk.kind ≠ .constGlobal)
    (hlo : blk.kind.mappedLo ≤ W.o) (ord : AtomicOrder) (new : BitVec n) :
    RestStep W.In m (rmwM m li pos ord ((m.atomics[li]!).msgs[pos]!) new) := by
  let rd := (m.atomics[li]!).msgs[pos]!
  let m₁ := m.leaveSc (m.weakRead ord rd)
  let m₂ := if ord.isAcq then acqM m₁ rd.relClock else m₁
  have h2 : m₂.atomics = m.atomics ∧ m₂.blocks = m.blocks ∧
      m₂.footprint = m.footprint ∧ m.Aux m₂ := by
    simp only [m₂]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ha₂, hb₂, hf₂, hx₂⟩ := h2
  exact pushM_rest (m₂ := m₂) (msg := rmwMsg m₂ ord rd new) hl hb hlive hsize hk hlo ha₂ hb₂ hf₂ hx₂
    (W.enc_size new) (by rw [← hpos]; rfl)
    (rmwM_fstep hl hlen hpos hc hrec ⟨blk, hb⟩ (fun _ _ _ => rfl) ord new)

/-- An atomic store at the end of the word's location, after its recorded access, is a native
full-state step of a disjoint frame. -/
theorem storeM_fstep {m : Mem} {li : Nat} {l : ALoc} {hF : Heap}
    (hl : W.Loc m li l) (hlen : l.len = nb) (hrec : W.Rec m m.current)
    (hb : ∃ blk, m.blocks[W.b]? = some blk)
    (hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none)
    (ord : AtomicOrder) (new : BitVec n) :
    FStepIn hF m (storeM m li l.msgs.size ord new) := by
  obtain ⟨blk, hb⟩ := hb
  obtain ⟨e, he, heb, heo, hel, hec⟩ := hrec
  obtain ⟨hlb, hlo⟩ := loc_at hl
  have hl0 := (loc_get hl).2.2
  have := FStepIn.storeM (hF := hF) (hR := Heap.empty) (li := li) (blk := blk) ord new
    (by rw [hl0, hlb]; exact hb) (loc_notIn hl hlen hoff)
    (Mem.MsgCovAt.of_entry (X := #[]) he (by rw [hl0, hlb]; exact heb) (by rw [hl0, hlo]; exact heo)
      hel (fun _ _ _ => ALoc.CovBy.empty) (.inl hec.symm) (by
        simp only [storeMsg]; cases ord.isRel <;> simp))
  rwa [hl0] at this

/-- An atomic store at the end of the word's location preserves the resource rest. -/
theorem storeM_rest {m : Mem} {li : Nat} {l : ALoc} {blk : Block}
    (hl : W.Loc m li l) (hlen : l.len = nb) (hrec : W.Rec m m.current)
    (hb : m.blocks[W.b]? = some blk) (hlive : blk.live = true)
    (hsize : W.o + nb ≤ blk.bytes.size) (hk : blk.kind ≠ .constGlobal)
    (hlo : blk.kind.mappedLo ≤ W.o) (ord : AtomicOrder) (new : BitVec n) :
    RestStep W.In m (storeM m li l.msgs.size ord new) :=
  pushM_rest (m₂ := m) (msg := storeMsg m ord new) hl hb hlive hsize hk hlo rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl⟩ (W.enc_size new) rfl
    (storeM_fstep hl hlen hrec ⟨blk, hb⟩ (fun _ _ _ => rfl) ord new)

/-- The location `i` with another location of the same place. -/
theorem loc_set {m : Mem} {i : Nat} {l l' : ALoc} (hl : W.Loc m i l) (hb : l'.block = l.block)
    (ho : l'.off = l.off) :
    (m.atomics.set! i l').findIdx? (fun l => l.block == W.b && l.off == W.o) = some i ∧
      (m.atomics.set! i l')[i]? = some l' := by
  obtain ⟨hi, -, -⟩ := loc_get hl
  refine ⟨(Conc.findIdx?_set_address hl.2 hb ho W.b W.o).trans hl.1, ?_⟩
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; simp [hi]

/-! ### Rounds of RMWs (`ALoc.Rounds`): an RMW of a live thread reads the newest message -/

variable (A) in
/-- The current thread is one that may still access the word: a thread of the live set `A`. -/
def Acts (m : Mem) : Prop := m.current < m.threads.size ∧ A m.current

/-- A thread that exists acts for the live set of itself alone. -/
theorem Acts.self {m : Mem} {t : ThreadId} (hc : t < m.clocks.size)
    (hcs : m.clocks.size = m.threads.size) : Acts (· = t) { m with current := t } :=
  ⟨hcs ▸ hc, rfl⟩

/-- A message that an RMW of a live thread may read, at a location in rounds, is the newest one:
no RMW read it before, so a newer one would start a round, and the thread's floor would be above
the message. -/
theorem rounds_next {m : Mem} {li pos : Nat} (hA : Acts A m)
    (hD : (m.atomics[li]!).Rounds (AllLeOn A m)) (hlt : pos < (m.atomics[li]!).msgs.size)
    (hr : (m.atomics[li]!).hasRmwAfter pos = false) (hf : floorPos m li ≤ pos) :
    pos + 1 = (m.atomics[li]!).msgs.size := by
  by_cases hne : pos + 1 < (m.atomics[li]!).msgs.size
  · rcases hD pos hne with h | h
    · unfold ALoc.hasRmwAfter at hr
      rw [Array.getElem?_eq_getElem hne, Array.getElem?_eq_getElem hlt] at hr
      simp [h] at hr
    · have := le_floorPos hne (h _ hA.1 hA.2)
      omega
  · omega

/-- An RMW of a live thread reads the newest message. -/
theorem rounds_rmw_pos {m : Mem} {li c pos : Nat} {ord : AtomicOrder} (hA : Acts A m)
    (hD : (m.atomics[li]!).Rounds (AllLeOn A m)) (h : (loadOpts m li ord true)[c]? = some pos) :
    pos + 1 = (m.atomics[li]!).msgs.size := by
  obtain ⟨j, hj⟩ := loadOpts_read h
  refine rounds_next hA hD (loadOpts_lt h) ?_ (floor_le hj)
  have hm := Array.mem_of_getElem? hj
  unfold readOpts at hm
  simpa using (Array.mem_filter.mp hm).2

/-- A CAS of a live thread that reads the expected value reads the newest message. -/
theorem rounds_cas_pos {m : Mem} {li c pos : Nat} {succ fail : AtomicOrder} {e : BitVec n}
    (hA : Acts A m) (hD : (m.atomics[li]!).Rounds (AllLeOn A m))
    (h : (casOpts m li succ fail e)[c]? = some pos)
    (hv : (intOfBytes n ((m.atomics[li]!).msgs[pos]!).bytes).run = some (.ok e)) :
    pos + 1 = (m.atomics[li]!).msgs.size :=
  let ⟨hlt, hr⟩ := casOpts_pos h
  rounds_next hA hD hlt (hr hv) (casOpts_floor h)

/-- A preparation keeps the current thread and the threads. -/
theorem Acts.prepare {m m₁ : Mem} {li : Nat} {k : AccessKind} (hA : Acts A m)
    (h : ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb k)).run = some (.ok (li, m₁))) :
    Acts A m₁ := by
  obtain ⟨_, _, _, rfl⟩ := locIdx_updates h
  exact hA

/-- A new newest message that is an RMW of the one before it, or that starts a round. -/
theorem _root_.Zig.ALoc.Rounds.push {B : VClock → Prop} {l : ALoc} {msg : Msg} (hD : l.Rounds B)
    (h : msg.rmwOf = some (l.msgs[l.msgs.size - 1]!).id ∨ B msg.clock) :
    ({ l with msgs := l.msgs.push msg } : ALoc).Rounds B := by
  intro j hj
  simp only [Array.size_push] at hj
  simp only [Array.getElem_push]
  split
  · split
    · exact hD j (by assumption)
    · omega
  · have : j = l.msgs.size - 1 := by omega
    subst this
    simp only [show l.msgs.size - 1 < l.msgs.size by omega, dite_true]
    rwa [getElem!_pos l.msgs _ (by omega)] at h

/-- **A new newest message** keeps the word's validity if its discipline allows the message, and
appends its entry: the common part of the stores and the RMWs. `m₂` is the memory after the op's
read part (its clocks may have grown). -/
theorem Ok.pushBytes_native [LocDisc D] {m₁ m₂ M : Mem} {t li : Nat} {l : ALoc} {msg : Msg}
    (hw : W.Ok m₁ A D DV) (hl : W.Loc m₁ li l) (ht : t < m₁.threads.size) (hA : A t)
    (ha₂ : m₂.atomics = m₁.atomics) (hb₂ : m₂.blocks = m₁.blocks)
    (hf₂ : m₂.footprint = m₁.footprint) (ht₂ : m₂.threads = m₁.threads)
    (hcl : ∀ u : Nat, VClock.le (m₁.clocks[u]!) (m₂.clocks[u]!) = true)
    (hbs : msg.bytes.size = nb) (hv : DV msg.bytes) (hmc : msg.clock = m₂.clocks[t]!)
    (hD : D (AllLeOn A m₂) { l with msgs := l.msgs.push msg })
    (hM : M = observeM (insertM m₂ li l.msgs.size msg) li m₂.nextMsg) :
    W.Ok M A D DV ∧ curBytes M W.b W.o nb = msg.bytes ∧
      W.hist M = (W.hist m₁).push ⟨msg.bytes, msg.clock, msg.relClock⟩ ∧ M.clocks = m₂.clocks := by
  obtain ⟨hlen, h0, _, _, hval⟩ := hw.loc li l hl
  obtain ⟨hlb, hlo⟩ := loc_at hl
  obtain ⟨hli, _, hl0⟩ := loc_get hl
  obtain ⟨blk, hb, hlv, hsz, ha4, hk⟩ := hw.blk
  have hl₂ : m₂.atomics[li]! = l := by rw [ha₂]; exact hl0
  have hblk₂ : m₂.blocks[(m₂.atomics[li]!).block]? = some blk := by
    rw [hl₂, hlb, hb₂]; exact hb
  have hins := insertM_last (msg := msg) hblk₂
  rw [hl₂] at hins
  have hMe : M = observeM { m₂ with
      atomics := m₂.atomics.set! li { l with msgs := l.msgs.push msg },
      nextMsg := m₂.nextMsg + 1,
      blocks := m₂.blocks.set! l.block { blk with bytes := writeBytes blk.bytes l.off msg.bytes } }
      li m₂.nextMsg := by
    rw [hM, hins]
  have hMc : M.clocks = m₂.clocks := by rw [hMe]; rfl
  have hMt : M.threads = m₁.threads := by rw [hMe]; exact ht₂
  have hMa : M.atomics = m₁.atomics.set! li { l with msgs := l.msgs.push msg } := by
    rw [hMe]; simp only [observeM, ha₂]
  have hMb : M.blocks[W.b]? = some
      { blk with bytes := writeBytes blk.bytes W.o msg.bytes } := by
    rw [hMe]; simp only [observeM, hb₂, hlb, hlo]
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt
      (Array.getElem?_eq_some_iff.mp hb).1]
  have hcur : curBytes M W.b W.o nb = msg.bytes := by
    unfold curBytes; rw [hMb]
    simp only [Option.map_some, Option.getD_some]
    have := extract_writeBytes blk.bytes W.o msg.bytes (by omega)
    rwa [hbs] at this
  let l' : ALoc := { l with msgs := l.msgs.push msg }
  have hl' : W.Loc M li l' := by
    unfold Loc
    rw [hMa]
    exact loc_set hl rfl rfl
  have hsz' : W.o + nb ≤
      (writeBytes blk.bytes W.o msg.bytes).size := by
    rw [writeBytes_size _ _ _ (by omega)]; exact hsz
  have hMf : M.footprint = m₁.footprint := by rw [hMe]; exact hf₂
  have hcl' : ∀ u : Nat, VClock.le (m₁.clocks[u]!) (M.clocks[u]!) = true := by rw [hMc]; exact hcl
  refine ⟨⟨⟨_, hMb, hlv, hsz', ha4, hk⟩,
    fun l₀ hl₀ hb' h1 h2 => ?_, fun i l₀ hl₀ => ?_, fun e he hh => ?_,
    by rw [hcur]; exact hv, fun i l₀ hl₀ => ?_⟩, hcur, ?_, hMc⟩
  · rw [hMa, Array.set!_eq_setIfInBounds] at hl₀
    rcases Array.mem_or_eq_of_mem_set (w := hli)
      (by simpa [Array.setIfInBounds, hli] using hl₀) with h | rfl
    · exact hw.only l₀ h hb' h1 h2
    · exact hlo
  · obtain ⟨rfl, rfl⟩ := loc_unique hl₀ hl'
    refine ⟨hlen, by simp [l'], LocDisc.mono (fun _ => Conc.allLeOn_mono (hMt.trans ht₂.symm)
      (fun u _ => by rw [hMc]; exact VClock.le_refl _)) hD, ?_, fun j hj => ?_⟩
    · unfold ALoc.lastBytes; simp [l', hcur]
    · simp only [l', Array.size_push] at hj
      simp only [l', Array.getElem_push]
      split
      · exact hval j (by assumption)
      · exact hv
  · have he' : e ∈ m₁.footprint := hMf ▸ he
    rcases hw.wfp e he' hh with ⟨ha', hle⟩ | hle
    · exact .inl ⟨ha', Conc.someLe_mono hMt (fun u _ => hcl' u) hle⟩
    · exact .inr (Conc.allLeOn_mono hMt (fun u _ => hcl' u) hle)
  · obtain ⟨rfl, rfl⟩ := loc_unique hl₀ hl'
    intro e he hh
    have he' : e ∈ m₁.footprint := hMf ▸ he
    have hlc : l'.lastClock = m₂.clocks[t]! := by simp [l', ALoc.lastClock, hmc]
    rw [hlc]
    rcases hw.wfp e he' (hits_of_plain hh) with ⟨ha', _⟩ | hle
    · rw [plainHit_atomic ha'] at hh; cases hh
    · exact VClock.le_trans (hle _ ht hA) (hcl t)
  · rw [hist_loc hl', hist_loc hl, Array.mapIdx_push]
    simp only [ent, if_neg (by omega : l.msgs.size ≠ 0)]

/-- `Ok.pushBytes_native` for a message with an integer's bytes. -/
theorem Ok.pushAt_native [LocDisc D] {m₁ m₂ M : Mem} {t li : Nat} {l : ALoc} {msg : Msg} {new : BitVec n}
    (hw : W.Ok m₁ A D) (hl : W.Loc m₁ li l) (ht : t < m₁.threads.size) (hA : A t)
    (ha₂ : m₂.atomics = m₁.atomics) (hb₂ : m₂.blocks = m₁.blocks)
    (hf₂ : m₂.footprint = m₁.footprint) (ht₂ : m₂.threads = m₁.threads)
    (hcl : ∀ u : Nat, VClock.le (m₁.clocks[u]!) (m₂.clocks[u]!) = true)
    (hbs : msg.bytes = padTo (intSize n) (intBytes new)) (hmc : msg.clock = m₂.clocks[t]!)
    (hD : D (AllLeOn A m₂) { l with msgs := l.msgs.push msg })
    (hM : M = observeM (insertM m₂ li l.msgs.size msg) li m₂.nextMsg) :
    W.Ok M A D ∧ W.Holds M new ∧
      W.hist M = (W.hist m₁).push ⟨msg.bytes, msg.clock, msg.relClock⟩ ∧ M.clocks = m₂.clocks :=
  have ⟨h1, h2, h3, h4⟩ := hw.pushBytes_native hl ht hA ha₂ hb₂ hf₂ ht₂ hcl
    (by rw [hbs]; exact W.enc_size new) ⟨new, by rw [hbs]; exact W.enc_val new⟩ hmc hD hM
  ⟨h1, by unfold Word.Holds; rw [h2, hbs]; exact W.enc_val new, h3, h4⟩

/-- A newest-message RMW preserves validity and appends its actual result entry, if the word's
discipline allows its message (`hD`; rounds of RMWs allow every order, `Ok.rmwAt_native`). -/
theorem Ok.rmwAtD_native [LocDisc D] {m₁ M : Mem} {t li : Nat} {l : ALoc} {ord : AtomicOrder} {new : BitVec n}
    (hw : W.Ok m₁ A D) (hl : W.Loc m₁ li l) (hc : m₁.current = t) (ht : t < m₁.threads.size)
    (hA : A t) (hcs : m₁.clocks.size = m₁.threads.size)
    (hD : ∀ m₂ : Mem, m₂.current = t →
      m₂.scOff = m₁.scOffIf (m₁.weakRead ord (l.msgs[l.msgs.size - 1]!)) →
      D (AllLeOn A m₁) { l with msgs := l.msgs.push (rmwMsg m₂ ord (l.msgs[l.msgs.size - 1]!) new) })
    (hM : M = rmwM m₁ li (l.msgs.size - 1) ord (l.msgs[l.msgs.size - 1]!) new) :
    W.Ok M A D ∧ W.Holds M new ∧
      W.hist M = (W.hist m₁).push (rmwEnt M t ord (W.hist m₁)[(W.hist m₁).size - 1]! new) ∧
      (ord.isAcq = true →
        VClock.le (W.hist m₁)[(W.hist m₁).size - 1]!.relClock (M.clocks[t]!) = true) := by
  subst hc
  obtain ⟨_, h0, _, _, _⟩ := hw.loc li l hl
  have hct : m₁.current < m₁.clocks.size := by rw [hcs]; exact ht
  let rd := l.msgs[l.msgs.size - 1]!
  let m₀ := m₁.leaveSc (m₁.weakRead ord rd)
  let m₂ := if ord.isAcq then acqM m₀ rd.relClock else m₀
  have h2 : m₂.atomics = m₁.atomics ∧ m₂.blocks = m₁.blocks ∧ m₂.footprint = m₁.footprint ∧
      m₂.current = m₁.current ∧ m₂.threads = m₁.threads ∧
      m₂.scOff = m₁.scOffIf (m₁.weakRead ord rd) := by
    simp only [m₂]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ha₂, hb₂, hf₂, hc₂, ht₂, hs₂⟩ := h2
  have hcl : ∀ u : Nat, VClock.le (m₁.clocks[u]!) (m₂.clocks[u]!) = true := by
    intro u
    simp only [m₂]
    split
    · exact (FStepIn.acq (hF := fun _ => none) (hR := Heap.empty) (m := m₀) hct rd.relClock).clock u
    · exact VClock.le_refl _
  have hp : l.msgs.size - 1 + 1 = l.msgs.size := by omega
  obtain ⟨hw', hh, hist, hMc⟩ := hw.pushAt_native (m₂ := m₂) (M := M) (msg := rmwMsg m₂ ord rd new) (new := new)
    hl ht hA ha₂ hb₂ hf₂ ht₂ hcl rfl (by rw [← hc₂]; rfl)
    (LocDisc.mono (fun _ => Conc.allLeOn_mono ht₂ (fun u _ => hcl u)) (hD m₂ hc₂ hs₂))
    (by rw [hM]; unfold rmwM; simp only; rw [hp])
  refine ⟨hw', hh, ?_, fun hq => ?_⟩
  · rw [hist, hist_loc hl]
    congr 1
    have hk : (l.msgs.mapIdx ent).size - 1 = l.msgs.size - 1 := by simp
    have hrd : rd = l.msgs[l.msgs.size - 1] := getElem!_pos l.msgs _ (by omega)
    rw [hk, getElem!_pos _ _ (by simp; omega), Array.getElem_mapIdx]
    simp only [ent, rmwEnt, rmwMsg, hMc, hc₂, ← hrd]
  · have : ord.isAcq = true := hq
    have hk : (l.msgs.mapIdx ent).size - 1 = l.msgs.size - 1 := by simp
    rw [hist_loc hl, hk, getElem!_pos _ _ (by simp; omega)]
    simp only [Array.getElem_mapIdx, ent]
    rw [hMc]; simp only [m₂, this, ↓reduceIte]
    rw [← getElem!_pos l.msgs _ (by omega)]
    exact (congrArg (VClock.le _) (Proto.acqM_clock m₀ _ hct)).trans (VClock.le_merge_right _ _)

/-- `Ok.rmwAtD_native` at rounds of RMWs, which allow every RMW. -/
theorem Ok.rmwAt_native {m₁ M : Mem} {t li : Nat} {l : ALoc} {ord : AtomicOrder} {new : BitVec n}
    (hw : W.Ok m₁ A) (hl : W.Loc m₁ li l) (hc : m₁.current = t) (ht : t < m₁.threads.size)
    (hA : A t) (hcs : m₁.clocks.size = m₁.threads.size)
    (hM : M = rmwM m₁ li (l.msgs.size - 1) ord (l.msgs[l.msgs.size - 1]!) new) :
    W.Ok M A ∧ W.Holds M new ∧
      W.hist M = (W.hist m₁).push (rmwEnt M t ord (W.hist m₁)[(W.hist m₁).size - 1]! new) ∧
      (ord.isAcq = true →
        VClock.le (W.hist m₁)[(W.hist m₁).size - 1]!.relClock (M.clocks[t]!) = true) :=
  hw.rmwAtD_native hl hc ht hA hcs (fun _ _ _ => ALoc.Rounds.push (hw.loc li l hl).2.2.1 (.inl rfl)) hM

/-- A completed RMW reads the newest value and appends the actual signed/unsigned result. -/
theorem Ok.rmw_native {m m' : Mem} {t c : Nat} {op : RmwOp} {signed : Bool} {ord : AtomicOrder}
    {v old : BitVec n} (hw : W.Ok m A) (hc : m.current = t) (ht : t < m.threads.size)
    (hA : A t) (hcs : m.clocks.size = m.threads.size)
    (h : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run = some (.ok (old, m'))) :
    (W.hist m)[(W.hist m).size - 1]!.Val old ∧ W.Ok m' A ∧
      W.Holds m' (op.apply signed old v) ∧
      W.hist m' = (W.hist m).push
        (rmwEnt m' t ord (W.hist m)[(W.hist m).size - 1]! (op.apply signed old v)) ∧
      (ord.isAcq = true →
        VClock.le (W.hist m)[(W.hist m).size - 1]!.relClock (m'.clocks[t]!) = true) := by
  obtain ⟨b, blk, o, li, m₁, pos, hacc, _, hp, hpos, hold, hm'⟩ := atomicRmwAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha₀⟩ := hw.access
  rw [W.sz_eq, ha₀] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, hw₁, hh₁, _, _, hrec⟩ := hw.prep_native hc ht hcs rfl hp
  have hs := prepare_fstep (hF := fun _ => none) hw (by rw [hc, hcs]; exact ht)
    (fun _ _ _ => rfl) hp
  obtain ⟨_, h0, hch, _, _⟩ := hw₁.loc li l hl
  have hl0 := (loc_get hl).2.2
  have hpl : pos = (m₁.atomics[li]!).msgs.size - 1 := by
    have := rounds_rmw_pos (Acts.prepare (W := W) ⟨hc ▸ ht, hc ▸ hA⟩ hp) (by rw [hl0]; exact hch) hpos
    omega
  rw [hl0] at hpl hold hm'
  rw [hpl] at hold hm'
  obtain ⟨hw', hU, hh, hacq⟩ := hw₁.rmwAt_native hl (hs.current.trans hc)
    (by rw [hs.threads]; exact ht) hA (by rw [hs.size, hs.threads]; exact hcs) hm'
  have hsz := hist_size hl
  refine ⟨?_, hw', hU, by rw [hh, hh₁], by rw [← hh₁]; exact hacq⟩
  rw [← hh₁, hsz]; exact val_of hl (by omega) hold

/-- Strong CAS has the original newest-write success and mismatching-read failure facts. -/
theorem Ok.cas_native {m m' : Mem} {t c : Nat} {succ fail : AtomicOrder} {exp new : BitVec n}
    {r : Option (BitVec n)} (hw : W.Ok m A) (hc : m.current = t) (ht : t < m.threads.size)
    (hA : A t) (hcs : m.clocks.size = m.threads.size)
    (h : ((cmpxchgAt c succ fail nb W.ptr exp new).run m).run = some (.ok (r, m'))) :
    W.Ok m' A ∧
    ((r = none ∧ (W.hist m)[(W.hist m).size - 1]!.Val exp ∧ W.Holds m' new ∧
      W.hist m' = (W.hist m).push (rmwEnt m' t succ (W.hist m)[(W.hist m).size - 1]! new) ∧
      (succ.isAcq = true →
        VClock.le (W.hist m)[(W.hist m).size - 1]!.relClock (m'.clocks[t]!) = true)) ∨
     (∃ j old, r = some old ∧ old ≠ exp ∧ j < (W.hist m).size ∧ (W.hist m)[j]!.Val old ∧
      Floor (W.hist m) (m.clocks[t]!) j ∧
      (fail.isAcq = true → VClock.le (W.hist m)[j]!.relClock (m'.clocks[t]!) = true) ∧
      W.hist m' = W.hist m)) := by
  obtain ⟨b, blk, o, li, m₁, pos, old, hacc, _, hp, hpos, hold, hcase⟩ := cmpxchgAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha₀⟩ := hw.access
  rw [W.sz_eq, ha₀] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, hw₁, hh₁, _, _, _⟩ := hw.prep_native hc ht hcs rfl hp
  have hs := prepare_fstep (hF := fun _ => none) hw (by rw [hc, hcs]; exact ht)
    (fun _ _ _ => rfl) hp
  have hc₁ : m₁.current = t := hs.current.trans hc
  have ht₁ : t < m₁.threads.size := by rw [hs.threads]; exact ht
  have hcs₁ : m₁.clocks.size = m₁.threads.size := by rw [hs.size, hs.threads]; exact hcs
  have hct : t < m₁.clocks.size := by rw [hs.size, hcs]; exact ht
  obtain ⟨_, h0, hch, _, _⟩ := hw₁.loc li l hl
  have hl0 := (loc_get hl).2.2
  have hsz := hist_size hl
  rcases hcase with ⟨rfl, rfl, _, hm'⟩ | ⟨hne, rfl, hm'⟩
  · have hpl : pos = (m₁.atomics[li]!).msgs.size - 1 := by
      have := rounds_cas_pos (A := A) ⟨hc₁ ▸ ht₁, hc₁ ▸ hA⟩ (by rw [hl0]; exact hch) hpos hold
      omega
    rw [hl0] at hpl hold hm'
    rw [hpl] at hold hm'
    rw [W.sz_eq] at hm'
    obtain ⟨hw₂, hh₂⟩ := hw₁.record_native hc₁ ht₁ hcs₁ (k := .atomicWrite) rfl
    have hl₂ : W.Loc (m₁.recordAt W.b W.o nb .atomicWrite) li l := hl
    obtain ⟨hw', hU, hh, hacq⟩ := hw₂.rmwAt_native (M := m') (ord := succ) (new := new)
      hl₂ hc₁ ht₁ hA (by simpa [Mem.recordAt] using hcs₁) hm'
    refine ⟨hw', .inl ⟨rfl, ?_, hU,
      by rw [hh, hh₂, hh₁], by rw [← hh₁]; exact hacq⟩⟩
    rw [← hh₁, hsz]; exact val_of hl (by omega) hold
  · have hlt := (casOpts_pos hpos).1
    have hfl := casOpts_floor hpos
    rw [hl0] at hlt hold hm'
    rw [hm']
    obtain ⟨hfl', hacq, hh, hw'⟩ := hw₁.read_native (ord := fail) hl hc hs hct hlt hfl
    refine ⟨hw', .inr ⟨pos, old, rfl, hne, by rw [← hh₁, hsz]; exact hlt,
      by rw [← hh₁]; exact val_of hl hlt hold, by rw [← hh₁]; exact hfl',
      by rw [← hh₁]; exact hacq, by rw [hh, hh₁]⟩⟩

/-- Weak CAS retains both successful newest writes and failures that may read the expected
value. The latter includes the matching-value spurious branch. -/
theorem Ok.weakCas_native {m m' : Mem} {t c : Nat} {succ fail : AtomicOrder} {exp new : BitVec n}
    {r : Option (BitVec n)} (hw : W.Ok m A) (hc : m.current = t) (ht : t < m.threads.size)
    (hA : A t) (hcs : m.clocks.size = m.threads.size)
    (h : ((cmpxchgWeakAt c succ fail nb W.ptr exp new).run m).run = some (.ok (r, m'))) :
    W.Ok m' A ∧
    ((r = none ∧ (W.hist m)[(W.hist m).size - 1]!.Val exp ∧ W.Holds m' new ∧
      W.hist m' = (W.hist m).push (rmwEnt m' t succ (W.hist m)[(W.hist m).size - 1]! new) ∧
      (succ.isAcq = true →
        VClock.le (W.hist m)[(W.hist m).size - 1]!.relClock (m'.clocks[t]!) = true)) ∨
     (∃ j old, r = some old ∧ j < (W.hist m).size ∧ (W.hist m)[j]!.Val old ∧
      Floor (W.hist m) (m.clocks[t]!) j ∧
      (fail.isAcq = true → VClock.le (W.hist m)[j]!.relClock (m'.clocks[t]!) = true) ∧
      W.hist m' = W.hist m)) := by
  obtain ⟨b, blk, o, li, m₁, pos, spurious, old, hacc, _, hp, hpos, hold, hcase⟩ := cmpxchgWeakAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha₀⟩ := hw.access
  rw [W.sz_eq, ha₀] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, hw₁, hh₁, _, _, _⟩ := hw.prep_native hc ht hcs rfl hp
  have hs := prepare_fstep (hF := fun _ => none) hw (by rw [hc, hcs]; exact ht)
    (fun _ _ _ => rfl) hp
  have hc₁ : m₁.current = t := hs.current.trans hc
  have ht₁ : t < m₁.threads.size := by rw [hs.threads]; exact ht
  have hcs₁ : m₁.clocks.size = m₁.threads.size := by rw [hs.size, hs.threads]; exact hcs
  have hct : t < m₁.clocks.size := by rw [hs.size, hcs]; exact ht
  obtain ⟨_, h0, hch, _, _⟩ := hw₁.loc li l hl
  have hl0 := (loc_get hl).2.2
  have hsz := hist_size hl
  rcases hcase with ⟨rfl, hsp, rfl, _, hm'⟩ | ⟨_, rfl, hm'⟩
  · obtain ⟨j, hstrong⟩ := weakCasOpts_strong (by simpa [hsp] using hpos)
    have hpl : pos = (m₁.atomics[li]!).msgs.size - 1 := by
      have := rounds_cas_pos (A := A) ⟨hc₁ ▸ ht₁, hc₁ ▸ hA⟩ (by rw [hl0]; exact hch) hstrong hold
      omega
    rw [hl0] at hpl hold hm'
    rw [hpl] at hold hm'
    rw [W.sz_eq] at hm'
    obtain ⟨hw₂, hh₂⟩ := hw₁.record_native hc₁ ht₁ hcs₁ (k := .atomicWrite) rfl
    have hl₂ : W.Loc (m₁.recordAt W.b W.o nb .atomicWrite) li l := hl
    obtain ⟨hw', hU, hh, hacq⟩ := hw₂.rmwAt_native (M := m') (ord := succ) (new := new)
      hl₂ hc₁ ht₁ hA (by simpa [Mem.recordAt] using hcs₁) hm'
    refine ⟨hw', .inl ⟨rfl, ?_, hU,
      by rw [hh, hh₂, hh₁], by rw [← hh₁]; exact hacq⟩⟩
    rw [← hh₁, hsz]; exact val_of hl (by omega) hold
  · obtain ⟨j, hread⟩ := weakCasOpts_read hpos
    have hlt := readOpts_lt hread
    have hfl := floor_le hread
    rw [hl0] at hlt hold hm'
    rw [hm']
    obtain ⟨hfl', hacq, hh, hw'⟩ := hw₁.read_native (ord := fail) hl hc hs hct hlt hfl
    refine ⟨hw', .inr ⟨pos, old, rfl, by rw [← hh₁, hsz]; exact hlt,
      by rw [← hh₁]; exact val_of hl hlt hold, by rw [← hh₁]; exact hfl',
      by rw [← hh₁]; exact hacq, by rw [hh, hh₁]⟩⟩

variable (W) in
/-- Every read that an RMW of order `ord` may do at the word from `m` is of the newest message:
at a chain (`Ok.rmwNew`), and for a `seq_cst` RMW at an all-`seq_cst` word (`Ok.scRmwNew`). -/
def RmwNew (m : Mem) (ord : AtomicOrder) : Prop :=
  ∀ ⦃li c pos : Nat⦄ ⦃m₁ : Mem⦄,
    ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb .atomicWrite)).run = some (.ok (li, m₁)) →
    (loadOpts m₁ li ord true)[c]? = some pos → pos + 1 = (m₁.atomics[li]!).msgs.size

variable (W) in
/-- Every read of the expected value that a strong CAS may do at the word from `m` is of the
newest message: at a chain (`Ok.casNew`), and for a `seq_cst` CAS at an all-`seq_cst` word
(`Ok.scCasNew`). -/
def CasNew (m : Mem) (succ fail : AtomicOrder) (expected : BitVec n) : Prop :=
  ∀ ⦃li c pos : Nat⦄ ⦃m₁ : Mem⦄,
    ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb .atomicRead)).run = some (.ok (li, m₁)) →
    (casOpts m₁ li succ fail expected)[c]? = some pos →
    (intOfBytes n ((m₁.atomics[li]!).msgs[pos]!).bytes).run = some (.ok expected) →
    pos + 1 = (m₁.atomics[li]!).msgs.size

theorem Ok.rmwNew {m : Mem} (hw : W.Ok m A) (hA : Acts A m) (ord : AtomicOrder) :
    W.RmwNew m ord := by
  intro li c pos m₁ hp hr
  obtain ⟨l, hl, _, _, hD, _⟩ := prepare hw rfl hp
  exact rounds_rmw_pos (hA.prepare hp) (by rwa [(loc_get hl).2.2]) hr

theorem Ok.casNew {m : Mem} (hw : W.Ok m A) (hA : Acts A m) (succ fail : AtomicOrder)
    (expected : BitVec n) : W.CasNew m succ fail expected := by
  intro li c pos m₁ hp hr hv
  obtain ⟨l, hl, _, _, hD, _⟩ := prepare hw rfl hp
  exact rounds_cas_pos (hA.prepare hp) (by rwa [(loc_get hl).2.2]) hr hv

/-- **A completed RMW is the actual preparation and the newest-message write** at the word's
location: the facts every RMW rule (`atomicRmwD_fstep`, `atomicRmwD_rest`, `atomicRmw_fpNew`)
starts from. -/
theorem atomicRmwD_prep [LocDisc D] {m m' : Mem} {c : Nat} {op : RmwOp} {signed : Bool}
    {ord : AtomicOrder} {v old : BitVec n} (hw : W.Ok m A D DV) (hnew : W.RmwNew m ord)
    (hc : m.current < m.clocks.size)
    (h : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run = some (.ok (old, m'))) :
    ∃ li m₁ pos l,
      ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb .atomicWrite)).run = some (.ok (li, m₁)) ∧
      W.Loc m₁ li l ∧ l.len = nb ∧ pos + 1 = l.msgs.size ∧ W.Rec m₁ m₁.current ∧
      m₁.current < m₁.clocks.size ∧ m₁.blocks = m.blocks ∧
      m' = rmwM m₁ li pos ord ((m₁.atomics[li]!).msgs[pos]!) (op.apply signed old v) := by
  obtain ⟨b, blk, o, li, m₁, pos, hacc, _, hp, hr, _, rfl⟩ := atomicRmwAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, hlen, _⟩ := prepare hw rfl hp
  obtain ⟨hrec, hcs, hblocks⟩ := prepare_rec hc hp
  have hpos := hnew hp hr
  rw [(loc_get hl).2.2] at hpos
  exact ⟨li, m₁, pos, l, hp, hl, hlen, hpos, hrec, hcs, hblocks, rfl⟩

/-- `atomicRmwD_prep` at an RMW chain. -/
theorem atomicRmw_prep {m m' : Mem} {c : Nat} {op : RmwOp} {signed : Bool} {ord : AtomicOrder}
    {v old : BitVec n} (hw : W.Ok m A) (hA : Acts A m) (hc : m.current < m.clocks.size)
    (h : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run = some (.ok (old, m'))) :
    ∃ li m₁ pos l,
      ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb .atomicWrite)).run = some (.ok (li, m₁)) ∧
      W.Loc m₁ li l ∧ l.len = nb ∧ pos + 1 = l.msgs.size ∧ W.Rec m₁ m₁.current ∧
      m₁.current < m₁.clocks.size ∧ m₁.blocks = m.blocks ∧
      m' = rmwM m₁ li pos ord ((m₁.atomics[li]!).msgs[pos]!) (op.apply signed old v) :=
  atomicRmwD_prep hw (hw.rmwNew hA ord) hc h

/-- Every completed RMW operation and signedness that reads the newest message (`RmwNew`) is a
native full-state step, using actual preparation and the newest-message write. -/
theorem atomicRmwD_fstep [LocDisc D] {m m' : Mem} {c : Nat} {op : RmwOp} {signed : Bool}
    {ord : AtomicOrder} {v old : BitVec n} {hF : Heap} (hw : W.Ok m A D DV) (hnew : W.RmwNew m ord)
    (hc : m.current < m.clocks.size)
    (hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none)
    (h : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run = some (.ok (old, m'))) :
    FStepIn hF m m' := by
  obtain ⟨li, m₁, pos, l, hp, hl, hlen, hpos, hrec, hcs, hblocks, rfl⟩ :=
    atomicRmwD_prep hw hnew hc h
  obtain ⟨blk₀, hb, _, _, _, _⟩ := hw.access
  exact (prepare_fstep hw hc hoff hp).trans
    (rmwM_fstep hl hlen hpos hcs hrec
      ⟨_, by rw [hblocks]; exact hb⟩ hoff ord (op.apply signed old v))

/-- `atomicRmwD_fstep` at an RMW chain. -/
theorem atomicRmw_fstep {m m' : Mem} {c : Nat} {op : RmwOp} {signed : Bool} {ord : AtomicOrder}
    {v old : BitVec n} {hF : Heap} (hw : W.Ok m A) (hA : Acts A m) (hc : m.current < m.clocks.size)
    (hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none)
    (h : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run = some (.ok (old, m'))) :
    FStepIn hF m m' :=
  atomicRmwD_fstep hw (hw.rmwNew hA ord) hc hoff h

/-- Every completed signed or unsigned RMW that reads the newest message (`RmwNew`) preserves the
resource rest. -/
theorem atomicRmwD_rest [LocDisc D] {m m' : Mem} {c : Nat} {op : RmwOp} {signed : Bool}
    {ord : AtomicOrder} {v old : BitVec n} (hw : W.Ok m A D DV) (hnew : W.RmwNew m ord)
    (hc : m.current < m.clocks.size)
    (h : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run = some (.ok (old, m'))) :
    RestStep W.In m m' := by
  obtain ⟨li, m₁, pos, l, hp, hl, hlen, hpos, hrec, hcs, hblocks, rfl⟩ :=
    atomicRmwD_prep hw hnew hc h
  obtain ⟨blk₁, hb, hlive, hsize, _, hk, hlo⟩ := hw.blk
  exact (prepare_rest hw hc rfl hp).trans
    (rmwM_rest hl hlen hpos hcs hrec (by rw [hblocks]; exact hb)
      hlive hsize hk hlo ord (op.apply signed old v))

/-- `atomicRmwD_rest` at an RMW chain. -/
theorem atomicRmw_rest {m m' : Mem} {c : Nat} {op : RmwOp} {signed : Bool} {ord : AtomicOrder}
    {v old : BitVec n} (hw : W.Ok m A) (hA : Acts A m) (hc : m.current < m.clocks.size)
    (h : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run = some (.ok (old, m'))) :
    RestStep W.In m m' :=
  atomicRmwD_rest hw (hw.rmwNew hA ord) hc h

/-- A completed store at the end of the word's location (`hend`) is the actual preparation and the
new newest message. -/
theorem atomicStoreD_prep [LocDisc D] {m m' : Mem} {c : Nat} {ord : AtomicOrder} {v : BitVec n}
    {x : Unit} (hw : W.Ok m A D DV) (hc : m.current < m.clocks.size)
    (hend : ∀ ⦃li c slot : Nat⦄ ⦃m₁ : Mem⦄,
      ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb .atomicWrite)).run = some (.ok (li, m₁)) →
      (storeSlots m₁ li ord)[c]? = some slot → slot = (m₁.atomics[li]!).msgs.size)
    (h : ((atomicStoreAt c ord nb W.ptr v).run m).run = some (.ok (x, m'))) :
    ∃ li m₁ l,
      ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb .atomicWrite)).run = some (.ok (li, m₁)) ∧
      W.Loc m₁ li l ∧ l.len = nb ∧ W.Rec m₁ m₁.current ∧ m₁.blocks = m.blocks ∧
      m' = storeM m₁ li l.msgs.size ord v := by
  obtain ⟨b, blk, o, li, m₁, slot, hacc, _, hp, hslot, rfl⟩ := atomicStoreAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, hlen, _⟩ := prepare hw rfl hp
  obtain ⟨hrec, _, hblocks⟩ := prepare_rec hc hp
  have := hend hp hslot
  rw [(loc_get hl).2.2] at this
  exact ⟨li, m₁, l, hp, hl, hlen, hrec, hblocks, by rw [this]⟩

/-- A completed store at the end of the word's location is a native full-state step of every
disjoint frame. -/
theorem atomicStoreD_fstep [LocDisc D] {m m' : Mem} {c : Nat} {ord : AtomicOrder} {v : BitVec n}
    {x : Unit} {hF : Heap} (hw : W.Ok m A D DV) (hc : m.current < m.clocks.size)
    (hend : ∀ ⦃li c slot : Nat⦄ ⦃m₁ : Mem⦄,
      ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb .atomicWrite)).run = some (.ok (li, m₁)) →
      (storeSlots m₁ li ord)[c]? = some slot → slot = (m₁.atomics[li]!).msgs.size)
    (hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none)
    (h : ((atomicStoreAt c ord nb W.ptr v).run m).run = some (.ok (x, m'))) : FStepIn hF m m' := by
  obtain ⟨li, m₁, l, hp, hl, hlen, hrec, hblocks, rfl⟩ := atomicStoreD_prep hw hc hend h
  obtain ⟨blk, hb, _⟩ := hw.access
  exact (prepare_fstep hw hc hoff hp).trans
    (storeM_fstep hl hlen hrec ⟨blk, by rw [hblocks]; exact hb⟩ hoff ord v)

/-- A completed store at the end of the word's location keeps the resource rest. -/
theorem atomicStoreD_rest [LocDisc D] {m m' : Mem} {c : Nat} {ord : AtomicOrder} {v : BitVec n}
    {x : Unit} (hw : W.Ok m A D DV) (hc : m.current < m.clocks.size)
    (hend : ∀ ⦃li c slot : Nat⦄ ⦃m₁ : Mem⦄,
      ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb .atomicWrite)).run = some (.ok (li, m₁)) →
      (storeSlots m₁ li ord)[c]? = some slot → slot = (m₁.atomics[li]!).msgs.size)
    (h : ((atomicStoreAt c ord nb W.ptr v).run m).run = some (.ok (x, m'))) :
    RestStep W.In m m' := by
  obtain ⟨li, m₁, l, hp, hl, hlen, hrec, hblocks, rfl⟩ := atomicStoreD_prep hw hc hend h
  obtain ⟨blk, hb, hlive, hsize, _, hk, hlo⟩ := hw.blk
  exact (prepare_rest hw hc rfl hp).trans
    (storeM_rest hl hlen hrec (by rw [hblocks]; exact hb) hlive hsize hk hlo ord v)

/-! ### A store that starts a round

A store by a thread that the newest write happened before goes to the end of the word's writes. By
the one live thread of the word it starts a round (`ALoc.Rounds`): a reset of a futex event or of a
wait group. -/

variable (W) in
/-- The newest write of the word happened before the current thread. -/
def Last (m : Mem) : Prop :=
  VClock.le (W.hist m)[(W.hist m).size - 1]!.clock (m.clocks[m.current]!) = true

/-- The write of a store by `t` with the value `new`; `M` is the memory after it. -/
def storeEnt (M : Mem) (t : ThreadId) (ord : AtomicOrder) (new : BitVec n) : Entry :=
  ⟨padTo (intSize n) (intBytes new), M.clocks[t]!, if ord.isRel then M.clocks[t]! else #[]⟩

theorem storeEnt_val {M : Mem} {t : ThreadId} {ord : AtomicOrder} (W : Word n nb)
    {new : BitVec n} : (storeEnt M t ord new).Val new := W.enc_val new

/-- A store of a thread that the newest write happened before goes to the end. -/
theorem Ok.storeEnd [LocDisc D] {m : Mem} {ord : AtomicOrder} (hw : W.Ok m A D DV) (hn : W.Last m)
    ⦃li c slot : Nat⦄ ⦃m₁ : Mem⦄
    (hp : ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb .atomicWrite)).run = some (.ok (li, m₁)))
    (h : (storeSlots m₁ li ord)[c]? = some slot) : slot = (m₁.atomics[li]!).msgs.size := by
  obtain ⟨_, hs⟩ := storeSlots_write h
  obtain ⟨hf, hle⟩ := writeSlots_bounds hs
  let mr := m.recordAt W.b W.o nb .atomicWrite
  cases he : mr.atomics.findIdx? (fun l => l.block == W.b && l.off == W.o) with
  | some i =>
    have hl : W.Loc m i (mr.atomics[i]!) := loc_of_find he
    obtain ⟨hlen, h0, _, hlast, _⟩ := hw.loc i _ hl
    have hpl : PlainLe mr W.b W.o nb (mr.atomics[i]!).lastClock :=
      (hw.plain i _ hl).of_fp fun e he => by
        simp only [mr, Mem.recordAt, Array.mem_push] at he
        rcases he with he | rfl
        · exact .inl he
        · exact .inr (plainHit_atomic rfl)
    obtain ⟨rfl, rfl⟩ := locIdx_found he hlen hlast hpl hp
    by_cases h1 : (mr.atomics[li]!).msgs.size ≤ 1
    · omega
    have hj : (mr.atomics[li]!).msgs.size - 1 < (mr.atomics[li]!).msgs.size := by omega
    unfold Last at hn
    rw [hist_size hl, hist_get hl hj] at hn
    simp only [ent, if_neg (by omega : (mr.atomics[li]!).msgs.size - 1 ≠ 0)] at hn
    have := le_floorPos (m := mr) hj (VClock.le_trans hn (recordAt_le m _ _ _ _ m.current))
    omega
  | none =>
    obtain ⟨rfl, rfl⟩ := locIdx_new he (noOverlap_of_only he hw.only) hp
    have h1 : ((mr.atomics.push (firstLoc mr W.b W.o nb))[mr.atomics.size]!).msgs.size = 1 := by
      simp [firstLoc]
    change floorPos _ _ < slot at hf
    change slot ≤ ((mr.atomics.push (firstLoc mr W.b W.o nb))[mr.atomics.size]!).msgs.size at hle
    change slot = ((mr.atomics.push (firstLoc mr W.b W.o nb))[mr.atomics.size]!).msgs.size
    omega

/-- **A completed store by a thread that the newest write happened before** makes its value the word's
value and is the word's newest write, for any discipline that admits the write (`hD`) and any value
clause that its bytes satisfy (`hv`). -/
theorem Ok.storeD_native [LocDisc D] {m m' : Mem} {t c : Nat} {ord : AtomicOrder} {v : BitVec n}
    {x : Unit} (hw : W.Ok m A D DV) (hc : m.current = t) (ht : t < m.threads.size) (hA : A t)
    (hcs : m.clocks.size = m.threads.size) (hn : W.Last m)
    (hD : ∀ (m₁ : Mem) (l : ALoc), m₁.current = t → D (AllLeOn A m₁) l →
      D (AllLeOn A m₁) { l with msgs := l.msgs.push (storeMsg m₁ ord v) })
    (hv : DV (padTo (intSize n) (intBytes v)))
    (h : ((atomicStoreAt c ord nb W.ptr v).run m).run = some (.ok (x, m'))) :
    W.Holds m' v ∧ W.Ok m' A D DV ∧ W.hist m' = (W.hist m).push (storeEnt m' t ord v) := by
  subst hc
  obtain ⟨li, m₁, l, hp, hl, -, -, -, hm'⟩ :=
    atomicStoreD_prep hw (by rw [hcs]; exact ht) (hw.storeEnd hn) h
  obtain ⟨l', hl', hw₁, hh₁, -⟩ := hw.prep_native rfl ht hcs rfl hp
  obtain ⟨-, rfl⟩ := loc_unique hl hl'
  have hst := prepare_fstep (hF := fun _ => none) hw (by rw [hcs]; exact ht) (fun _ _ _ => rfl) hp
  obtain ⟨hw', hh, hist, hcl⟩ := hw₁.pushBytes_native (m₂ := m₁) (M := m')
    (msg := storeMsg m₁ ord v) hl (by rw [hst.threads]; exact ht) hA rfl rfl rfl rfl
    (fun _ => VClock.le_refl _) (W.enc_size v) hv (by rw [← hst.current]; rfl)
    (hD m₁ l hst.current (hw₁.loc li l hl).2.2.1) hm'
  refine ⟨by unfold Holds; rw [hh]; exact W.enc_val v, hw', ?_⟩
  rw [hist, hh₁]
  simp only [storeMsg, storeEnt, hcl, hst.current]

/-- **A completed store by the word's one live thread**, that the newest write happened before: it
starts a round (`Ok.storeD_native`). -/
theorem Ok.store_native {m m' : Mem} {t c : Nat} {ord : AtomicOrder} {v : BitVec n} {x : Unit}
    (hw : W.Ok m A) (hc : m.current = t) (ht : t < m.threads.size) (hA : A t)
    (hcs : m.clocks.size = m.threads.size) (hs : ∀ u, A u → u = t) (hn : W.Last m)
    (h : ((atomicStoreAt c ord nb W.ptr v).run m).run = some (.ok (x, m'))) :
    W.Holds m' v ∧ W.Ok m' A ∧ W.hist m' = (W.hist m).push (storeEnt m' t ord v) :=
  hw.storeD_native hc ht hA hcs hn (fun m₁ l hc₁ hl => hl.push (.inr fun u _ hu => by
    rw [hs u hu, ← hc₁]; exact VClock.le_refl _)) ⟨v, W.enc_val v⟩ h

/-- A CAS that read the newest message records its actual write and performs a native
newest-message RMW. The non-constant block is supplied by the valid source word, not a client
admission. -/
theorem casRmwD_fstep {m : Mem} {li pos : Nat} {l : ALoc} {hF : Heap}
    {new : BitVec n} (hl : W.Loc m li l) (hlen : l.len = nb)
    (hp : pos + 1 = (m.atomics[li]!).msgs.size) (hc : m.current < m.clocks.size)
    (hb : ∃ blk, m.blocks[W.b]? = some blk ∧ blk.kind ≠ .constGlobal)
    (hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none) (ord : AtomicOrder) :
    FStepIn hF m (rmwM (m.recordAt W.b W.o nb .atomicWrite) li pos ord
      ((m.atomics[li]!).msgs[pos]!) new) := by
  obtain ⟨blk, hb, hk⟩ := hb
  have hnot : ¬ m.IsConst W.b := by
    rintro ⟨blk', hb', hk'⟩
    rw [hb] at hb'
    cases hb'
    exact hk hk'
  rw [(loc_get hl).2.2] at hp
  have hlr : W.Loc (m.recordAt W.b W.o nb .atomicWrite) li l := hl
  have hs : FStepIn hF m (m.recordAt W.b W.o nb .atomicWrite) :=
    FStepIn.recordAt_of hc hoff (Array.getElem?_eq_some_iff.mp hb).1 (fun _ => hnot)
  exact hs.trans (rmwM_fstep (pos := pos) hlr hlen hp
    (hs.cur hc) (rec_recordAt rfl hc) ⟨blk, hb⟩ hoff ord new)

/-- A CAS that read the newest message preserves the resource rest through its actual write record
and RMW. -/
theorem casRmwD_rest {m : Mem} {li pos : Nat} {l : ALoc} {blk : Block}
    {new : BitVec n} (hl : W.Loc m li l) (hlen : l.len = nb)
    (hp : pos + 1 = (m.atomics[li]!).msgs.size)
    (hc : m.current < m.clocks.size) (hb : m.blocks[W.b]? = some blk)
    (hlive : blk.live = true) (hsize : W.o + nb ≤ blk.bytes.size)
    (hk : blk.kind ≠ .constGlobal) (hlo : blk.kind.mappedLo ≤ W.o) (ord : AtomicOrder) :
    RestStep W.In m (rmwM (m.recordAt W.b W.o nb .atomicWrite) li pos ord
      ((m.atomics[li]!).msgs[pos]!) new) := by
  have hnot : ¬ m.IsConst W.b := by
    rintro ⟨blk', hb', hk'⟩
    rw [hb] at hb'; cases hb'
    exact hk hk'
  rw [(loc_get hl).2.2] at hp
  have hrest := record_rest_of (W := W) hc (Array.getElem?_eq_some_iff.mp hb).1
    (fun _ => hnot) (k := .atomicWrite) (fun ⟨b, x⟩ ⟨heq, h1, h2⟩ => by
      simp only at heq h1 h2; subst b
      simp only [Mem.heap, hb]
      rw [dite_eq_left_of_eq_true (eq_true ⟨hlive, by omega, by omega⟩)]
      simp)
  have hlr : W.Loc (m.recordAt W.b W.o nb .atomicWrite) li l := hl
  exact hrest.trans (rmwM_rest (pos := pos) hlr hlen hp (by simpa [Mem.recordAt] using hc)
    (rec_recordAt rfl hc) hb hlive hsize hk hlo ord new)

/-- Both branches of a completed strong CAS whose success reads the newest message (`CasNew`) are
native full-state steps of a disjoint frame. -/
theorem cmpxchgD_fstep [LocDisc D] {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} {hF : Heap}
    (hw : W.Ok m A D DV) (hnew : W.CasNew m succ fail expected) (hc : m.current < m.clocks.size)
    (hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none)
    (h : ((cmpxchgAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m'))) :
    FStepIn hF m m' := by
  obtain ⟨b, blk, o, li, m₁, pos, old, hacc, _, hp, hr, hv, hcase⟩ := cmpxchgAt_ok h
  obtain ⟨blk₀, hblk, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, hlen, _⟩ := prepare hw rfl hp
  obtain ⟨_, hcs, hblocks⟩ := prepare_rec hc hp
  obtain ⟨wordBlk, hword, _, _, _, hkind, _⟩ := hw.blk
  have hs := prepare_fstep hw hc hoff hp
  rcases hcase with ⟨rfl, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · rw [W.sz_eq]
    exact hs.trans (casRmwD_fstep (new := new) hl hlen (hnew hp hr hv) hcs
      ⟨wordBlk, by rw [hblocks]; exact hword, hkind⟩ hoff succ)
  · exact hs.trans
      (FStepIn.loadM hcs fail ((m₁.atomics[li]!).msgs[pos]!) (loc_notIn hl hlen hoff))

/-- `cmpxchgD_fstep` at an RMW chain. -/
theorem cmpxchg_fstep {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} {hF : Heap}
    (hw : W.Ok m A) (hA : Acts A m) (hc : m.current < m.clocks.size)
    (hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none)
    (h : ((cmpxchgAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m'))) :
    FStepIn hF m m' :=
  cmpxchgD_fstep hw (hw.casNew hA succ fail expected) hc hoff h

/-- Both strong-CAS branches preserve the resource rest. -/
theorem cmpxchgD_rest [LocDisc D] {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} (hw : W.Ok m A D DV)
    (hnew : W.CasNew m succ fail expected) (hc : m.current < m.clocks.size)
    (h : ((cmpxchgAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m'))) :
    RestStep W.In m m' := by
  obtain ⟨b, blk, o, li, m₁, pos, old, hacc, _, hp, hr, hv, hcase⟩ := cmpxchgAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, hlen, _⟩ := prepare hw rfl hp
  obtain ⟨_, hcs, hblocks⟩ := prepare_rec hc hp
  obtain ⟨wordBlk, hb, hlive, hsize, _, hk, hlo⟩ := hw.blk
  have hs := prepare_rest hw hc rfl hp
  rcases hcase with ⟨rfl, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · rw [W.sz_eq]
    exact hs.trans (casRmwD_rest (new := new) hl hlen (hnew hp hr hv) hcs
      (by rw [hblocks]; exact hb) hlive hsize hk hlo succ)
  · exact hs.trans (loadM_rest hs.live hl hlen hcs fail _)

/-- `cmpxchgD_rest` at an RMW chain. -/
theorem cmpxchg_rest {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} (hw : W.Ok m A)
    (hA : Acts A m) (hc : m.current < m.clocks.size)
    (h : ((cmpxchgAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m'))) :
    RestStep W.In m m' :=
  cmpxchgD_rest hw (hw.casNew hA succ fail expected) hc h

/-- Success, mismatch and matching-value spurious failure of weak CAS are native full-state
steps. The success branch uses the same newest-message write as strong CAS. -/
theorem cmpxchgWeakD_fstep [LocDisc D] {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} {hF : Heap}
    (hw : W.Ok m A D DV) (hnew : W.CasNew m succ fail expected) (hc : m.current < m.clocks.size)
    (hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none)
    (h : ((cmpxchgWeakAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m'))) :
    FStepIn hF m m' := by
  obtain ⟨b, blk, o, li, m₁, pos, spurious, old, hacc, _, hp, hr, hv, hb⟩ := cmpxchgWeakAt_ok h
  obtain ⟨blk₀, hblk, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, hlen, _⟩ := prepare hw rfl hp
  obtain ⟨_, hcs, hblocks⟩ := prepare_rec hc hp
  obtain ⟨wordBlk, hword, _, _, _, hkind, _⟩ := hw.blk
  have hs := prepare_fstep hw hc hoff hp
  rcases hb with ⟨rfl, rfl, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · obtain ⟨j, hj⟩ := weakCasOpts_strong hr
    rw [W.sz_eq]
    exact hs.trans (casRmwD_fstep (new := new) hl hlen (hnew hp hj hv) hcs
      ⟨wordBlk, by rw [hblocks]; exact hword, hkind⟩ hoff succ)
  · exact hs.trans
      (FStepIn.loadM hcs fail ((m₁.atomics[li]!).msgs[pos]!) (loc_notIn hl hlen hoff))

/-- `cmpxchgWeakD_fstep` at an RMW chain. -/
theorem cmpxchgWeak_fstep {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} {hF : Heap}
    (hw : W.Ok m A) (hA : Acts A m) (hc : m.current < m.clocks.size)
    (hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none)
    (h : ((cmpxchgWeakAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m'))) :
    FStepIn hF m m' :=
  cmpxchgWeakD_fstep hw (hw.casNew hA succ fail expected) hc hoff h

/-- Weak-CAS success, mismatch and matching-value spurious failure preserve the resource rest. -/
theorem cmpxchgWeakD_rest [LocDisc D] {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} (hw : W.Ok m A D DV)
    (hnew : W.CasNew m succ fail expected) (hc : m.current < m.clocks.size)
    (h : ((cmpxchgWeakAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m'))) :
    RestStep W.In m m' := by
  obtain ⟨b, blk, o, li, m₁, pos, spurious, old, hacc, _, hp, hr, hv, hcase⟩ := cmpxchgWeakAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, hlen, _⟩ := prepare hw rfl hp
  obtain ⟨_, hcs, hblocks⟩ := prepare_rec hc hp
  obtain ⟨wordBlk, hb, hlive, hsize, _, hk, hlo⟩ := hw.blk
  have hs := prepare_rest hw hc rfl hp
  rcases hcase with ⟨rfl, rfl, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · obtain ⟨j, hj⟩ := weakCasOpts_strong hr
    rw [W.sz_eq]
    exact hs.trans (casRmwD_rest (new := new) hl hlen (hnew hp hj hv) hcs
      (by rw [hblocks]; exact hb) hlive hsize hk hlo succ)
  · exact hs.trans (loadM_rest hs.live hl hlen hcs fail _)

/-- `cmpxchgWeakD_rest` at an RMW chain. -/
theorem cmpxchgWeak_rest {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} (hw : W.Ok m A)
    (hA : Acts A m) (hc : m.current < m.clocks.size)
    (h : ((cmpxchgWeakAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m'))) :
    RestStep W.In m m' :=
  cmpxchgWeakD_rest hw (hw.casNew hA succ fail expected) hc h

variable (W) in
/-- **An actual op at the word** `W`, from the memory `m` to `m'`: an atomic read, an RMW, a strong
or a weak CAS (every width, order, signedness and CAS result), the compare of a scheduler's futex
wait, or the read and the compare of an OS futex wait (`Os.futexWord`). A protocol that allows a
store that starts a round (`Ok.store_native`) says with `S` when; `S` must give that no other
thread is live (`actualRun_ok`). By default there is no store. -/
inductive Run (m m' : Mem) (S : Prop := False) : Prop
  | load {c : Nat} {ord : AtomicOrder} {v : BitVec n}
      (h : ((atomicLoadAt c ord nb W.ptr).run m).run = some (.ok (v, m')))
  | rmw {c : Nat} {op : RmwOp} {signed : Bool} {ord : AtomicOrder} {v old : BitVec n}
      (h : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run = some (.ok (old, m')))
  | cas {c : Nat} {succ fail : AtomicOrder} {expected new : BitVec n} {r : Option (BitVec n)}
      (h : ((cmpxchgAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m')))
  | weakCas {c : Nat} {succ fail : AtomicOrder} {expected new : BitVec n} {r : Option (BitVec n)}
      (h : ((cmpxchgWeakAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m')))
  | compare (h : m' = (m.recordAt W.b W.o nb .atomicRead).kernelCompare W.b W.o)
  | osCompare {c : Nat} {ord : AtomicOrder} {v : BitVec n} {M : Mem}
      (h : ((atomicLoadAt c ord nb W.ptr).run m).run = some (.ok (v, M)))
      (hm : m' = M.kernelCompare W.b W.o)
  | store {c : Nat} {ord : AtomicOrder} {v : BitVec n} {x : Unit} (hs : S) (hl : W.Last m)
      (h : ((atomicStoreAt c ord nb W.ptr v).run m).run = some (.ok (x, m')))

/-- A run without a store is a run of a protocol that allows one. -/
theorem Run.of_noStore {m m' : Mem} {S : Prop} : W.Run m m' → W.Run m m' S
  | .load h => .load h
  | .rmw h => .rmw h
  | .cas h => .cas h
  | .weakCas h => .weakCas h
  | .compare h => .compare h
  | .osCompare h hm => .osCompare h hm
  | .store hs _ _ => hs.elim

/-- Actual primitive runs at a valid word preserve every disjoint full-state frame.
The alternatives retain every width, order, signedness and strong/weak CAS result. -/
theorem actualRun_fstep {m m' : Mem} {S : Prop} {hF : Heap} (hw : W.Ok m A)
    (hA : Acts A m) (hc : m.current < m.clocks.size)
    (hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none)
    (hop : W.Run m m' S)
    (h4 : 4 ≤ nb := by decide) :
    FStepIn hF m m' := by
  rcases hop with ⟨hr⟩ | ⟨hr⟩ | ⟨hr⟩ | ⟨hr⟩ | hr | ⟨hr, rfl⟩ | ⟨-, hl, hr⟩
  · exact atomicLoad_fstep hw hc hoff hr
  · exact atomicRmw_fstep hw hA hc hoff hr
  · exact cmpxchg_fstep hw hA hc hoff hr
  · exact cmpxchgWeak_fstep hw hA hc hoff hr
  · rw [hr]
    exact (record_fstep (k := .atomicRead) hw hc hoff).trans
      (.kernelCompare fun x h1 h2 => hoff x h1 (by omega))
  · exact (atomicLoad_fstep hw hc hoff hr).trans
      (.kernelCompare fun x h1 h2 => hoff x h1 (by omega))
  · exact atomicStoreD_fstep hw hc (hw.storeEnd hl) hoff hr

/-- **An actual primitive run at the word keeps the word** for a live set of the stepping thread:
an op of a live thread does not race. A store takes that it is the only live thread (`hS`). -/
theorem actualRun_ok {m m' : Mem} {S : Prop} (hw : W.Ok m A) (ht : m.current < m.threads.size)
    (hA : A m.current) (hcs : m.clocks.size = m.threads.size)
    (hop : W.Run m m' S) (hS : S → ∀ u, A u → u = m.current := by exact fun h => h.elim) :
    W.Ok m' A := by
  rcases hop with ⟨hr⟩ | ⟨hr⟩ | ⟨hr⟩ | ⟨hr⟩ | hr | ⟨hr, rfl⟩ | ⟨hs, hl, hr⟩
  · obtain ⟨-, -, -, -, -, -, hw'⟩ := hw.load_native rfl ht hcs hr; exact hw'
  · exact (hw.rmw_native rfl ht hA hcs hr).2.1
  · exact (hw.cas_native rfl ht hA hcs hr).1
  · exact (hw.weakCas_native rfl ht hA hcs hr).1
  · rw [hr]; exact (hw.record_native rfl ht hcs rfl).1.kernelCompare.1
  · obtain ⟨-, -, -, -, -, -, hw'⟩ := hw.load_native rfl ht hcs hr; exact hw'.kernelCompare.1
  · exact (hw.store_native rfl ht hA hcs (hS hs) hl hr).2.1

/-- `actualRun_ok` for every live set `B`, given the word for the singleton live set of the
stepping thread (its op does not race): the step adds no plain access, so a thread of `B` that
is not the stepper keeps its bound. -/
theorem actualRun_okOf {m m' : Mem} {S : Prop} {B : ThreadId → Prop} (hw : W.Ok m (· = m.current))
    (hB : W.Ok m B) (ht : m.current < m.threads.size) (hcs : m.clocks.size = m.threads.size)
    (hop : W.Run m m' S) (hS : S → ∀ u, B u → u = m.current := by exact fun h => h.elim) :
    W.Ok m' B :=
  (actualRun_ok (hB.union hw) ht (.inr rfl) hcs hop fun hs u hu => hu.elim (hS hs u) id).anti
    fun _ => .inl

/-- Normalize a whole family of actual disjoint-frame maps to the explicitly named actor.
The counter fact follows at the empty frame; no destination `current` fact is needed. -/
theorem amap_for_actor {m m' : Mem} {t : ThreadId} (hc : m.current = t)
    (h : ∀ hF, (∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none) →
      m.nextMsg ≤ m'.nextMsg ∧ ∃ σ, AMap hF m m' σ) :
    m.nextMsg ≤ m'.nextMsg ∧ ∀ hF,
      (∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none) →
      ∃ σ, AMap hF { m with current := t } { m' with current := t } σ := by
  refine ⟨(h (fun _ => none) (fun _ _ _ => rfl)).1, fun hF hoff => ?_⟩
  obtain ⟨_, σ, ha⟩ := h hF hoff
  exact ⟨σ, ha.withCurrent hc⟩

/-- The scheduler's futex compare/sleep records an access and changes only its queue or woken
set. Unlike an atomic-load operation, it does not select an atomic-history message. -/
theorem futexWait_fields {m m' : Mem} {p : Ptr} {e : BitVec 32} {sh b : Bool}
    (h : ((Thread.futexWait p e sh).run m).run = some (.ok (b, m'))) :
    m'.atomics = m.atomics ∧ m'.seen = m.seen ∧ m'.nextMsg = m.nextMsg := by
  rcases futexWait_eq h with ⟨_, rfl, rfl⟩ | ⟨_, bid, blk, o, v, _, _, _, hcase⟩
  · exact ⟨rfl, rfl, rfl⟩
  rcases hcase with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩

/-- The current thread observes message `id` of the word's location. -/
theorem ownPos_observe {m : Mem} {i : Nat} {l : ALoc} (hl : W.Loc m i l) (id u : Nat) :
    W.ownPos (observeM m i id) u = if u = m.current then (l.pos id).getD 0 else W.ownPos m u := by
  have hl' : W.Loc (observeM m i id) i l := hl
  rw [ownPos_loc hl', ownPos_loc hl, seenAt_observe]
  by_cases hu : u = m.current <;> simp [hu]

/-- A read of message `j` of the word's location (`loadM`): the reader's floor is `j`, the
other floors stay. -/
theorem loadM_seen {m : Mem} {i : Nat} {l : ALoc} (hl : W.Loc m i l) (hf : W.Fresh m) {j : Nat}
    (hj : j < l.msgs.size) (ord : AtomicOrder) :
    W.ownPos (loadM m i ord (l.msgs[j]!)) m.current = j ∧
      (∀ u, u ≠ m.current → W.ownPos (loadM m i ord (l.msgs[j]!)) u = W.ownPos m u) ∧
      W.Fresh (loadM m i ord (l.msgs[j]!)) := by
  have hobs : ∀ u, W.ownPos (loadM m i ord (l.msgs[j]!)) u =
      W.ownPos (observeM m i (l.msgs[j]!).id) u := by
    intro u; unfold loadM; dsimp only; split
    · exact ownPos_of_eq rfl rfl u
    · rfl
  refine ⟨?_, fun u hu => ?_, hf.of_eq (by unfold loadM; split <;> rfl)
    (by unfold loadM; split <;> exact Nat.le_refl _)⟩
  · rw [hobs, ownPos_observe hl, if_pos rfl, getElem!_pos l.msgs j hj, (hf i l hl j hj).2]; rfl
  · rw [hobs, ownPos_observe hl, ite_eq_right hu]

/-- Every admitted read choice, at every atomic order, preserves freshness and advances only
the reader's floor. An unconstrained `observeM` does not have this property. -/
theorem loadM_read_seen {m : Mem} {i c j : Nat} {l : ALoc} (hl : W.Loc m i l)
    (hf : W.Fresh m) (hr : (readOpts m i false)[c]? = some j) (ord : AtomicOrder) :
    W.Fresh (loadM m i ord (l.msgs[j]!)) ∧
      ∀ u, W.ownPos m u ≤ W.ownPos (loadM m i ord (l.msgs[j]!)) u := by
  have hj := readOpts_lt hr
  rw [(loc_get hl).2.2] at hj
  obtain ⟨ha, ho, hf'⟩ := loadM_seen hl hf hj ord
  refine ⟨hf', fun u => ?_⟩
  by_cases hu : u = m.current
  · subst u; rw [ha]; exact Nat.le_trans (ownPos_le_floor hl) (floor_le hr)
  · rw [ho u hu]; exact Nat.le_refl _

/-- The bytes returned by a read belong to the message at its resulting caller-local floor. -/
theorem loadM_seen_val {m : Mem} {i j : Nat} {l : ALoc} {v : BitVec n}
    (hl : W.Loc m i l) (hf : W.Fresh m) (hj : j < l.msgs.size)
    (hv : (intOfBytes n (l.msgs[j]!).bytes).run = some (.ok v)) (ord : AtomicOrder) :
    j < (W.hist (loadM m i ord (l.msgs[j]!))).size ∧
      (W.hist (loadM m i ord (l.msgs[j]!)))[j]!.Val v ∧
      W.ownPos (loadM m i ord (l.msgs[j]!)) m.current = j := by
  have ha : (loadM m i ord (l.msgs[j]!)).atomics = m.atomics := by
    unfold loadM; split <;> rfl
  have hL : W.Loc (loadM m i ord (l.msgs[j]!)) i l := by
    unfold Loc; rw [ha]; exact hl
  exact ⟨by rw [hist_size hL]; exact hj, val_of hL hj hv, (loadM_seen hl hf hj ord).1⟩

/-- A completed load at the word satisfies the floor property for its actual selected message. -/
theorem atomicLoad_seen [LocDisc D] {m m' : Mem} {c : Nat} {ord : AtomicOrder} {v : BitVec n}
    (hw : W.Ok m A D DV) (hf : W.Fresh m)
    (h : ((atomicLoadAt c ord nb W.ptr).run m).run = some (.ok (v, m'))) :
    W.Fresh m' ∧ (∀ u, W.ownPos m u ≤ W.ownPos m' u) ∧
      m.nextMsg ≤ m'.nextMsg ∧ m'.current = m.current := by
  obtain ⟨b, blk, o, li, m₁, pos, hacc, _, hp, hr, _, rfl⟩ := atomicLoadAt_ok h
  obtain ⟨blk₀, _, _, _, ha, _⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, _, _, _, hf₁, he, hn, hc⟩ := prepare_seen hw hf rfl hp
  rw [(loc_get hl).2.2]
  obtain ⟨_, hr⟩ := loadOpts_read hr
  obtain ⟨hf', hm⟩ := loadM_read_seen hl hf₁ hr ord
  refine ⟨hf', fun u => by rw [← he u]; exact hm u, ?_, (loadM_current _ _ _ _).trans hc⟩
  exact Nat.le_trans hn (by unfold loadM; split <;> exact Nat.le_refl _)

/-- The actual selected message of a load is the reader's new floor. The witness uses the
resulting history, so it composes with any existing rule that preserves that history. -/
theorem atomicLoad_read_seen [LocDisc D] {m m' : Mem} {c : Nat} {ord : AtomicOrder} {v : BitVec n}
    (hw : W.Ok m A D DV) (hf : W.Fresh m)
    (h : ((atomicLoadAt c ord nb W.ptr).run m).run = some (.ok (v, m'))) :
    W.Fresh m' ∧ (∀ u, W.ownPos m u ≤ W.ownPos m' u) ∧
      ∃ j < (W.hist m').size, (W.hist m')[j]!.Val v ∧ W.ownPos m' m.current = j := by
  obtain ⟨hf', hm, _, _⟩ := atomicLoad_seen hw hf h
  refine ⟨hf', hm, ?_⟩
  obtain ⟨b, blk, o, li, m₁, pos, hacc, _, hp, hr, hv, rfl⟩ := atomicLoadAt_ok h
  obtain ⟨blk₀, _, _, _, ha, _⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, _, _, _, hf₁, _, _, hc⟩ := prepare_seen hw hf rfl hp
  have hj := loadOpts_lt hr
  rw [(loc_get hl).2.2] at hj hv ⊢
  refine ⟨pos, ?_⟩
  rw [← hc]
  exact loadM_seen_val hl hf₁ hj hv ord

/-- A message with a fresh id at the end of the word's location keeps the ids fresh and no floor
smaller, and it is at the end. -/
theorem fresh_push {m M : Mem} {i : Nat} {l : ALoc} {x : Msg} (hl : W.Loc m i l)
    (hf : W.Fresh m) (hL : W.Loc M i { l with msgs := l.msgs.push x }) (hx : x.id = m.nextMsg)
    (hn : M.nextMsg = m.nextMsg + 1) (hs : M.seen = m.seen) :
    W.Fresh M ∧ (∀ u, W.ownPos m u ≤ W.ownPos M u) ∧
      ({ l with msgs := l.msgs.push x } : ALoc).pos x.id = some l.msgs.size := by
  have hold : ∀ id k, l.pos id = some k →
      ({ l with msgs := l.msgs.push x } : ALoc).pos id = some k := by
    intro id k h
    unfold ALoc.pos at h ⊢
    rw [Array.findIdx?_push, h]; rfl
  have hnew : ({ l with msgs := l.msgs.push x } : ALoc).pos x.id = some l.msgs.size := by
    have hnone : l.msgs.findIdx? (·.id == x.id) = none := by
      rw [Array.findIdx?_eq_none_iff]
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem hy
      have := (hf i l hl k hk).1
      simpa using (by omega : l.msgs[k].id ≠ x.id)
    unfold ALoc.pos
    rw [Array.findIdx?_push, hnone]; simp
  refine ⟨fun i' l' hl' k hk => ?_, fun u => ?_, hnew⟩
  · obtain ⟨e1, e2⟩ := loc_unique hL hl'
    subst e1 e2
    rw [hn]
    simp only [Array.size_push] at hk
    by_cases hk' : k < l.msgs.size
    · simp only [Array.getElem_push, hk', ↓reduceDIte]
      obtain ⟨h1, h2⟩ := hf i l hl k hk'
      exact ⟨by omega, hold _ _ h2⟩
    · obtain rfl : k = l.msgs.size := by omega
      simp only [Array.getElem_push, Nat.lt_irrefl, ↓reduceDIte]
      exact ⟨by omega, hnew⟩
  · have hsa : M.seenAt u i = m.seenAt u i := by unfold Mem.seenAt; rw [hs]
    rw [ownPos_loc hl, ownPos_loc hL, hsa]
    cases m.seenAt u i with
    | none => exact Nat.le_refl _
    | some id =>
      show (l.pos id).getD 0 ≤ (({ l with msgs := l.msgs.push x } : ALoc).pos id).getD 0
      cases hp : l.pos id with
      | none => exact Nat.zero_le _
      | some k => rw [hold _ _ hp]; exact Nat.le_refl _

/-- Inserting immediately after the newest message keeps the word at the same location. -/
theorem loc_insert_last {m : Mem} {i pos : Nat} {l : ALoc} (hl : W.Loc m i l)
    (hp : pos + 1 = l.msgs.size) (msg : Msg) :
    W.Loc (insertM m i (pos + 1) msg) i { l with msgs := l.msgs.push msg } := by
  unfold Loc
  rw [insertM_atomics, (loc_get hl).2.2, hp, Conc.Proto.insertIdxIfInBounds_size_self]
  exact loc_set hl rfl rfl

/-- A new newest message of the word's location: the writer's floor is the new message, at the end;
no other floor gets smaller. -/
theorem pushM_seen {m : Mem} {i : Nat} {l : ALoc} (hl : W.Loc m i l) (hf : W.Fresh m) {msg : Msg}
    (hid : msg.id = m.nextMsg) :
    W.ownPos (observeM (insertM m i l.msgs.size msg) i m.nextMsg) m.current = l.msgs.size ∧
      (∀ u, u ≠ m.current →
        W.ownPos m u ≤ W.ownPos (observeM (insertM m i l.msgs.size msg) i m.nextMsg) u) ∧
      W.Fresh (observeM (insertM m i l.msgs.size msg) i m.nextMsg) := by
  have hMa : (insertM m i l.msgs.size msg).atomics =
      m.atomics.set! i { l with msgs := l.msgs.push msg } := by
    rw [insertM_atomics, (loc_get hl).2.2, Conc.Proto.insertIdxIfInBounds_size_self]
  generalize hM : insertM m i l.msgs.size msg = M at hMa ⊢
  have hL : W.Loc M i { l with msgs := l.msgs.push msg } := by
    unfold Loc; rw [hMa]; exact loc_set hl rfl rfl
  have hMs : M.seen = m.seen := by rw [← hM]; exact insertM_seen
  have hMn : M.nextMsg = m.nextMsg + 1 := by rw [← hM]; exact insertM_nextMsg
  have hMc : M.current = m.current := by rw [← hM]; exact insertM_current
  obtain ⟨hfM, hle, hend⟩ := fresh_push hl hf hL hid hMn hMs
  rw [← hid]
  refine ⟨?_, fun u hu => ?_, hfM.of_eq rfl (Nat.le_refl _)⟩
  · rw [ownPos_observe hL, ← hMc, ite_eq_left rfl, hend]; rfl
  · rw [ownPos_observe hL, ite_eq_right (by rw [hMc]; exact hu)]
    exact hle u

/-- A completed store at the end of the word's location (`hend`) keeps the ids fresh and no floor
gets smaller. -/
theorem atomicStoreD_seen [LocDisc D] {m m' : Mem} {c : Nat} {ord : AtomicOrder} {v : BitVec n}
    {x : Unit} (hw : W.Ok m A D DV) (hc : m.current < m.clocks.size) (hf : W.Fresh m)
    (hend : ∀ ⦃li c slot : Nat⦄ ⦃m₁ : Mem⦄,
      ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb .atomicWrite)).run = some (.ok (li, m₁)) →
      (storeSlots m₁ li ord)[c]? = some slot → slot = (m₁.atomics[li]!).msgs.size)
    (h : ((atomicStoreAt c ord nb W.ptr v).run m).run = some (.ok (x, m'))) :
    W.Fresh m' ∧ ∀ u, W.ownPos m u ≤ W.ownPos m' u := by
  obtain ⟨li, m₁, l, hp, hl, -, -, -, rfl⟩ := atomicStoreD_prep hw hc hend h
  obtain ⟨l', hl', -, h0, -, hf₁, he, -, -⟩ := prepare_seen hw hf rfl hp
  obtain ⟨-, rfl⟩ := loc_unique hl hl'
  obtain ⟨ha, ho, hf'⟩ := pushM_seen (msg := storeMsg m₁ ord v) hl hf₁ rfl
  refine ⟨hf', fun u => ?_⟩
  rw [← he u]
  by_cases hu : u = m₁.current
  · subst u; exact Nat.le_trans (Nat.le_of_lt (ownPos_lt hl h0 _)) (Nat.le_of_eq ha.symm)
  · exact ho u hu

/-- An RMW of the newest message of the word's location (`rmwM`): the writer's floor is the new
message, at the end; no other floor gets smaller. -/
theorem rmwM_seen {m : Mem} {i : Nat} {l : ALoc} (hl : W.Loc m i l) (hf : W.Fresh m) {pos : Nat}
    (hpos : pos + 1 = l.msgs.size) (ord : AtomicOrder) (rd : Msg) (new : BitVec n) :
    W.ownPos (rmwM m i pos ord rd new) m.current = l.msgs.size ∧
      (∀ u, u ≠ m.current → W.ownPos m u ≤ W.ownPos (rmwM m i pos ord rd new) u) ∧
      W.Fresh (rmwM m i pos ord rd new) := by
  obtain ⟨m₂, ha₂, hs₂, hn₂, hc₂, e⟩ : ∃ m₂ : Mem, m₂.atomics = m.atomics ∧ m₂.seen = m.seen ∧
      m₂.nextMsg = m.nextMsg ∧ m₂.current = m.current ∧
      rmwM m i pos ord rd new = observeM (insertM m₂ i (pos + 1) (rmwMsg m₂ ord rd new)) i
        m₂.nextMsg := by
    unfold rmwM; dsimp only; split
    · exact ⟨acqM (m.leaveSc (m.weakRead ord rd)) rd.relClock, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨m.leaveSc (m.weakRead ord rd), rfl, rfl, rfl, rfl, rfl⟩
  rw [e]
  have hl₂ : W.Loc m₂ i l := by unfold Loc; rw [ha₂]; exact hl
  have hf₂ : W.Fresh m₂ := hf.of_eq ha₂ (Nat.le_of_eq hn₂.symm)
  obtain ⟨ha, ho, hf'⟩ := pushM_seen (msg := rmwMsg m₂ ord rd new) hl₂ hf₂ rfl
  rw [hpos, ← hc₂]
  exact ⟨ha, fun u hu => by rw [← ownPos_of_eq ha₂ hs₂ u]; exact ho u hu, hf'⟩

/-- Appending an RMW to the newest message preserves freshness and every thread's floor. -/
theorem rmwM_latest_seen {m : Mem} {i pos : Nat} {l : ALoc} (hl : W.Loc m i l)
    (hf : W.Fresh m) (hp : pos + 1 = l.msgs.size) (ord : AtomicOrder) (rd : Msg) (new : BitVec n) :
    W.Fresh (rmwM m i pos ord rd new) ∧
      ∀ u, W.ownPos m u ≤ W.ownPos (rmwM m i pos ord rd new) u := by
  obtain ⟨ha, ho, hf'⟩ := rmwM_seen hl hf hp ord rd new
  refine ⟨hf', fun u => ?_⟩
  by_cases hu : u = m.current
  · subst u; rw [ha]; exact Nat.le_of_lt (ownPos_lt hl (by omega) _)
  · exact ho u hu

/-- A successful newest-message RMW leaves its caller's floor at the new last write. -/
theorem rmwM_seen_last {m : Mem} {i pos : Nat} {l : ALoc} (hl : W.Loc m i l)
    (hf : W.Fresh m) (hp : pos + 1 = l.msgs.size) (ord : AtomicOrder) (rd : Msg) (new : BitVec n) :
    W.ownPos (rmwM m i pos ord rd new) m.current =
      (W.hist (rmwM m i pos ord rd new)).size - 1 := by
  have hs : (W.hist (rmwM m i pos ord rd new)).size = l.msgs.size + 1 := by
    have hl' : ∀ M : Mem, M.atomics = m.atomics → ∀ msg,
        (W.hist (observeM (insertM M i (pos + 1) msg) i M.nextMsg)).size = l.msgs.size + 1 :=
      fun M hM msg => by
        have hlM : W.Loc M i l := by unfold Loc; rw [hM]; exact hl
        change (W.hist (insertM M i (pos + 1) msg)).size = _
        rw [hist_size (loc_insert_last hlM hp _)]; simp
    unfold rmwM
    dsimp only
    split
    · exact hl' (acqM (m.leaveSc (m.weakRead ord rd)) rd.relClock) rfl _
    · exact hl' (m.leaveSc (m.weakRead ord rd)) rfl _
  rw [hs, Nat.add_sub_cancel]
  exact (rmwM_seen hl hf hp ord rd new).1

/-- Every completed RMW operation and signedness uses the same floor/freshness rule. -/
theorem atomicRmw_seen {m m' : Mem} {c : Nat} {op : RmwOp} {signed : Bool} {ord : AtomicOrder}
    {v old : BitVec n} (hw : W.Ok m A) (hA : Acts A m) (hf : W.Fresh m)
    (h : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run = some (.ok (old, m'))) :
    W.Fresh m' ∧ (∀ u, W.ownPos m u ≤ W.ownPos m' u) ∧
      m.nextMsg ≤ m'.nextMsg ∧ m'.current = m.current := by
  obtain ⟨b, blk, o, li, m₁, pos, hacc, _, hp, hr, _, rfl⟩ := atomicRmwAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, _, _, _, hf₁, he, hn, hc⟩ := prepare_seen hw hf rfl hp
  have hp' := hw.rmwNew hA ord hp hr
  rw [(loc_get hl).2.2] at hp' ⊢
  obtain ⟨hf', hm⟩ := rmwM_latest_seen hl hf₁ hp' ord (l.msgs[pos]!) (op.apply signed old v)
  refine ⟨hf', fun u => by rw [← he u]; exact hm u, Nat.le_trans hn ?_, ?_⟩
  · unfold rmwM
    split <;> dsimp only [observeM] <;> rw [insertM_nextMsg] <;> exact Nat.le_succ _
  · unfold rmwM
    split <;> exact insertM_current.trans hc

/-- Every completed RMW leaves its caller at the new last write, for every operation, order
and signedness. -/
theorem atomicRmw_write_seen {m m' : Mem} {c : Nat} {op : RmwOp} {signed : Bool} {ord : AtomicOrder}
    {v old : BitVec n} (hw : W.Ok m A) (hA : Acts A m) (hf : W.Fresh m)
    (h : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run = some (.ok (old, m'))) :
    W.ownPos m' m.current = (W.hist m').size - 1 := by
  obtain ⟨b, blk, o, li, m₁, pos, hacc, _, hp, hr, _, rfl⟩ := atomicRmwAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, _, _, _, hf₁, _, _, hc⟩ := prepare_seen hw hf rfl hp
  have hp' := hw.rmwNew hA ord hp hr
  rw [(loc_get hl).2.2] at hp' ⊢
  rw [← hc]
  exact rmwM_seen_last hl hf₁ hp' ord _ _

/-- Success of a CAS uses the newest message (`hp`, `Ok.casNew`). Recording its write does not
change the floors or freshness before the RMW. -/
theorem casRmw_seen {m : Mem} {i pos : Nat} {l : ALoc} {new : BitVec n}
    (hl : W.Loc m i l) (hf : W.Fresh m) (hp : pos + 1 = (m.atomics[i]!).msgs.size)
    (ord : AtomicOrder) :
    W.Fresh (rmwM (m.recordAt W.b W.o nb .atomicWrite) i pos ord (l.msgs[pos]!) new) ∧
      ∀ u, W.ownPos m u ≤
        W.ownPos (rmwM (m.recordAt W.b W.o nb .atomicWrite) i pos ord (l.msgs[pos]!) new) u := by
  rw [(loc_get hl).2.2] at hp
  have hlr : W.Loc (m.recordAt W.b W.o nb .atomicWrite) i l := hl
  exact rmwM_latest_seen (pos := pos) hlr (hf.of_eq rfl (Nat.le_refl _)) hp ord _ new

/-- Strong CAS preserves freshness and nondecreasing floors in both its successful RMW and
its failure-order read branch. -/
theorem cmpxchg_seen {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} (hw : W.Ok m A) (hA : Acts A m) (hf : W.Fresh m)
    (h : ((cmpxchgAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m'))) :
    W.Fresh m' ∧ (∀ u, W.ownPos m u ≤ W.ownPos m' u) ∧
      m.nextMsg ≤ m'.nextMsg ∧ m'.current = m.current := by
  obtain ⟨b, blk, o, li, m₁, pos, old, hacc, _, hp, hr, hv, hb⟩ := cmpxchgAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, _, _, hchain, hf₁, he, hn, hc⟩ := prepare_seen hw hf rfl hp
  rcases hb with ⟨rfl, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · rw [W.sz_eq, (loc_get hl).2.2]
    obtain ⟨hf', hm⟩ := casRmw_seen hl hf₁ (hw.casNew hA succ fail _ hp hr hv) succ
    refine ⟨hf', fun u => by rw [← he u]; exact hm u, Nat.le_trans hn ?_, ?_⟩
    · unfold rmwM
      split <;> dsimp only [observeM] <;> rw [insertM_nextMsg] <;> exact Nat.le_succ _
    · unfold rmwM
      split <;> exact insertM_current.trans hc
  · have hread : ∃ j : Nat, (readOpts m₁ li false)[j]? = some pos := by
      exact Array.mem_iff_getElem?.mp (Array.mem_filter.mp (Array.mem_of_getElem? hr)).1
    obtain ⟨j, hj⟩ := hread
    rw [(loc_get hl).2.2]
    obtain ⟨hf', hm⟩ := loadM_read_seen hl hf₁ hj fail
    refine ⟨hf', fun u => by rw [← he u]; exact hm u, Nat.le_trans hn ?_, (loadM_current _ _ _ _).trans hc⟩
    unfold loadM; split <;> exact Nat.le_refl _

/-- A failed strong CAS reads the message at its resulting floor, at its failure order. -/
theorem cmpxchg_read_seen {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new old : BitVec n} (hw : W.Ok m A) (hA : Acts A m) (hf : W.Fresh m)
    (h : ((cmpxchgAt c succ fail nb W.ptr expected new).run m).run =
      some (.ok (some old, m'))) :
    W.Fresh m' ∧ (∀ u, W.ownPos m u ≤ W.ownPos m' u) ∧
      ∃ j < (W.hist m').size, (W.hist m')[j]!.Val old ∧ W.ownPos m' m.current = j := by
  obtain ⟨hf', hm, _, _⟩ := cmpxchg_seen hw hA hf h
  refine ⟨hf', hm, ?_⟩
  obtain ⟨b, blk, o, li, m₁, pos, rd, hacc, _, hp, hr, hv, hb⟩ := cmpxchgAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, _, _, _, hf₁, _, _, hc⟩ := prepare_seen hw hf rfl hp
  rcases hb with ⟨_, he, _, _⟩ | ⟨_, he, rfl⟩
  · cases he
  · cases he
    have hj := (casOpts_pos hr).1
    rw [(loc_get hl).2.2] at hj hv ⊢
    refine ⟨pos, ?_⟩
    rw [← hc]
    exact loadM_seen_val hl hf₁ hj hv fail

/-- A successful strong CAS leaves the caller at its new last message. -/
theorem cmpxchg_write_seen {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} (hw : W.Ok m A) (hA : Acts A m) (hf : W.Fresh m)
    (h : ((cmpxchgAt c succ fail nb W.ptr expected new).run m).run =
      some (.ok (none, m'))) :
    W.ownPos m' m.current = (W.hist m').size - 1 := by
  obtain ⟨b, blk, o, li, m₁, pos, old, hacc, _, hp, hr, hv, hb⟩ := cmpxchgAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, _, _, hchain, hf₁, _, _, hc⟩ := prepare_seen hw hf rfl hp
  rcases hb with ⟨rfl, _, _, rfl⟩ | ⟨_, he, _⟩
  · have hp' := hw.casNew hA succ fail _ hp hr hv
    rw [(loc_get hl).2.2] at hp'
    have hlr : W.Loc (m₁.recordAt W.b W.o nb .atomicWrite) li l := hl
    rw [W.sz_eq, (loc_get hl).2.2, ← hc]
    exact rmwM_seen_last hlr (hf₁.of_eq rfl (Nat.le_refl _)) hp' succ _ new
  · cases he

/-- Weak CAS includes every matching-value spurious failure. Each permitted branch uses the
same preparation, read and RMW facts as strong CAS. -/
theorem cmpxchgWeak_seen {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} (hw : W.Ok m A) (hA : Acts A m) (hf : W.Fresh m)
    (h : ((cmpxchgWeakAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m'))) :
    W.Fresh m' ∧ (∀ u, W.ownPos m u ≤ W.ownPos m' u) ∧
      m.nextMsg ≤ m'.nextMsg ∧ m'.current = m.current := by
  obtain ⟨b, blk, o, li, m₁, pos, spurious, old, hacc, _, hp, hr, hv, hb⟩ := cmpxchgWeakAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, _, _, hchain, hf₁, he, hn, hc⟩ := prepare_seen hw hf rfl hp
  rcases hb with ⟨rfl, rfl, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · obtain ⟨j, hj⟩ := weakCasOpts_strong hr
    rw [W.sz_eq, (loc_get hl).2.2]
    obtain ⟨hf', hm⟩ := casRmw_seen hl hf₁ (hw.casNew hA succ fail _ hp hj hv) succ
    refine ⟨hf', fun u => by rw [← he u]; exact hm u, Nat.le_trans hn ?_, ?_⟩
    · unfold rmwM
      split <;> dsimp only [observeM] <;> rw [insertM_nextMsg] <;> exact Nat.le_succ _
    · unfold rmwM
      split <;> exact insertM_current.trans hc
  · obtain ⟨j, hj⟩ := weakCasOpts_read hr
    rw [(loc_get hl).2.2]
    obtain ⟨hf', hm⟩ := loadM_read_seen hl hf₁ hj fail
    refine ⟨hf', fun u => by rw [← he u]; exact hm u, Nat.le_trans hn ?_, (loadM_current _ _ _ _).trans hc⟩
    unfold loadM; split <;> exact Nat.le_refl _

/-- The same actual-message fact includes matching-value spurious weak-CAS failures. -/
theorem cmpxchgWeak_read_seen {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new old : BitVec n} (hw : W.Ok m A) (hA : Acts A m) (hf : W.Fresh m)
    (h : ((cmpxchgWeakAt c succ fail nb W.ptr expected new).run m).run =
      some (.ok (some old, m'))) :
    W.Fresh m' ∧ (∀ u, W.ownPos m u ≤ W.ownPos m' u) ∧
      ∃ j < (W.hist m').size, (W.hist m')[j]!.Val old ∧ W.ownPos m' m.current = j := by
  obtain ⟨hf', hm, _, _⟩ := cmpxchgWeak_seen hw hA hf h
  refine ⟨hf', hm, ?_⟩
  obtain ⟨b, blk, o, li, m₁, pos, spurious, rd, hacc, _, hp, hr, hv, hb⟩ := cmpxchgWeakAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, _, _, _, hf₁, _, _, hc⟩ := prepare_seen hw hf rfl hp
  rcases hb with ⟨_, _, he, _, _⟩ | ⟨_, he, rfl⟩
  · cases he
  · cases he
    obtain ⟨j, hj⟩ := weakCasOpts_read hr
    have hpos := readOpts_lt hj
    rw [(loc_get hl).2.2] at hpos hv ⊢
    refine ⟨pos, ?_⟩
    rw [← hc]
    exact loadM_seen_val hl hf₁ hpos hv fail

/-- A successful weak CAS has the same newest-write floor as a successful strong CAS. -/
theorem cmpxchgWeak_write_seen {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} (hw : W.Ok m A) (hA : Acts A m) (hf : W.Fresh m)
    (h : ((cmpxchgWeakAt c succ fail nb W.ptr expected new).run m).run =
      some (.ok (none, m'))) :
    W.ownPos m' m.current = (W.hist m').size - 1 := by
  obtain ⟨b, blk, o, li, m₁, pos, spurious, old, hacc, _, hp, hr, hv, hb⟩ := cmpxchgWeakAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, _, _, hchain, hf₁, _, _, hc⟩ := prepare_seen hw hf rfl hp
  rcases hb with ⟨rfl, rfl, _, _, rfl⟩ | ⟨_, he, _⟩
  · obtain ⟨j, hj⟩ := weakCasOpts_strong hr
    have hp' := hw.casNew hA succ fail _ hp hj hv
    rw [(loc_get hl).2.2] at hp'
    have hlr : W.Loc (m₁.recordAt W.b W.o nb .atomicWrite) li l := hl
    rw [W.sz_eq, (loc_get hl).2.2, ← hc]
    exact rmwM_seen_last hlr (hf₁.of_eq rfl (Nat.le_refl _)) hp' succ _ new
  · cases he

/-! ## Every step extends the writes (`Word.Extends`)

The instances of `Extends` for the native steps: a snapshot of the writes stays a prefix across
each of them (`Prefix.extend`). -/

/-- A framed step of any thread. -/
theorem Extends.fstep {m m' : Mem} {hF : Heap} (hw : W.Ok m A D DV) (hs : FStepIn hF m m')
    (hwF : ∀ l, W.In l → hF l ≠ none)
    (hcells : ∀ l, W.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm) :
    W.Extends m m' :=
  .of_eq (hist_fstep hw hs hwF hcells)

/-- A step of the lock's code (the word apart from the lock's). -/
theorem Extends.lockStep [LocDisc D] {L : LockWord} {t : ThreadId} {m m' : Mem} (hw : W.Ok m A D DV)
    (hs : L.Step t m m') (hap : W.ApartL L) : W.Extends m m' :=
  .of_eq (hw.lockStep hs hap).2

/-- A fork. -/
theorem Extends.fork [LocDisc D] {m m' : Mem} {t c : ThreadId} {gt : Bool} (hw : W.Ok m A D DV)
    (ht : t < m.threads.size) (hcs : m.clocks.size = m.threads.size)
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m'))) :
    W.Extends m m' :=
  .of_eq ((hw.anti (B := fun _ => False) fun _ => False.elim).fork_native ht hcs hf
    False.elim).2

/-- An atomic load at the word. -/
theorem Extends.load [LocDisc D] {m m' : Mem} {t c : Nat} {ord : AtomicOrder} {v : BitVec n} (hw : W.Ok m A D DV)
    (hc : m.current = t) (ht : t < m.threads.size) (hcs : m.clocks.size = m.threads.size)
    (h : ((atomicLoadAt c ord nb W.ptr : MemM (BitVec n)).run m).run = some (.ok (v, m'))) :
    W.Extends m m' :=
  let ⟨_, _, _, _, _, he, _⟩ := hw.load_native hc ht hcs h
  .of_eq he

/-- An atomic RMW at the word. -/
theorem Extends.rmw {m m' : Mem} {t c : Nat} {op : RmwOp} {signed : Bool} {ord : AtomicOrder}
    {v old : BitVec n} (hw : W.Ok m A) (hc : m.current = t) (ht : t < m.threads.size)
    (hA : A t) (hcs : m.clocks.size = m.threads.size)
    (h : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run = some (.ok (old, m'))) :
    W.Extends m m' :=
  .of_push (hw.rmw_native hc ht hA hcs h).2.2.2.1

/-- A strong `cmpxchg` at the word. -/
theorem Extends.cas {m m' : Mem} {t c : Nat} {succ fail : AtomicOrder} {exp new : BitVec n}
    {r : Option (BitVec n)} (hw : W.Ok m A) (hc : m.current = t) (ht : t < m.threads.size)
    (hA : A t) (hcs : m.clocks.size = m.threads.size)
    (h : ((cmpxchgAt c succ fail nb W.ptr exp new).run m).run = some (.ok (r, m'))) :
    W.Extends m m' := by
  rcases (hw.cas_native hc ht hA hcs h).2 with ⟨-, -, -, he, -⟩ | ⟨-, -, -, -, -, -, -, -, he⟩
  · exact .of_push he
  · exact .of_eq he

/-- A weak `cmpxchg` at the word. -/
theorem Extends.weakCas {m m' : Mem} {t c : Nat} {succ fail : AtomicOrder} {exp new : BitVec n}
    {r : Option (BitVec n)} (hw : W.Ok m A) (hc : m.current = t) (ht : t < m.threads.size)
    (hA : A t) (hcs : m.clocks.size = m.threads.size)
    (h : ((cmpxchgWeakAt c succ fail nb W.ptr exp new).run m).run = some (.ok (r, m'))) :
    W.Extends m m' := by
  rcases (hw.weakCas_native hc ht hA hcs h).2 with ⟨-, -, -, he, -⟩ | ⟨-, -, -, -, -, -, -, he⟩
  · exact .of_push he
  · exact .of_eq he

end Word
end Conc
end Zig




namespace Zig.Conc.Proto

/-- A selected atomic read changes neither the blocks nor the ordered atomic array. -/
theorem loadM_fields {m : Mem} {li : Nat} {ord : AtomicOrder} {msg : Msg} :
    (loadM m li ord msg).blocks = m.blocks ∧
      (loadM m li ord msg).atomics = m.atomics := by
  unfold loadM
  split <;> exact ⟨rfl, rfl⟩

end Zig.Conc.Proto

namespace Zig.Conc.Word

open Proto Zig

variable {n nb : Nat} {W : Word n nb} {A : ThreadId → Prop}

/-- The actual valid-word preparation is exactly the found case or the append
case, including its returned index and complete destination memory. -/
theorem prepare_run_eq {m m' : Mem} {li : Nat} {k : AccessKind} (hw : W.Ok m A D DV)
    (hk : k.isAtomic = true)
    (h : ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb k)).run = some (.ok (li, m'))) :
    (li, m') = match m.atomics.findIdx? (fun l => l.block == W.b && l.off == W.o) with
      | some i => (i, m.recordAt W.b W.o nb k)
      | none => (m.atomics.size, { m.recordAt W.b W.o nb k with
          atomics := m.atomics.push (firstLoc (m.recordAt W.b W.o nb k) W.b W.o nb),
          nextMsg := m.nextMsg + 1 }) := by
  let mr := m.recordAt W.b W.o nb k
  change (li, m') = match mr.atomics.findIdx? (fun l => l.block == W.b && l.off == W.o) with
    | some i => (i, mr)
    | none => (mr.atomics.size, { mr with
        atomics := mr.atomics.push (firstLoc mr W.b W.o nb), nextMsg := mr.nextMsg + 1 })
  cases hf : mr.atomics.findIdx? (fun l => l.block == W.b && l.off == W.o) with
  | some i =>
    have hl := loc_of_find hf
    have hl₀ : W.Loc m i (mr.atomics[i]!) := hl
    obtain ⟨hlen, _, _, hlast, _⟩ := hw.loc i _ hl₀
    have hpl : PlainLe mr W.b W.o nb (mr.atomics[i]!).lastClock :=
      (hw.plain i _ hl₀).of_fp fun e he => by
        simp only [mr, Mem.recordAt, Array.mem_push] at he
        rcases he with he | rfl
        · exact .inl he
        · exact .inr (plainHit_atomic hk)
    obtain ⟨rfl, rfl⟩ := locIdx_found hf hlen hlast hpl h
    rfl
  | none =>
    obtain ⟨rfl, rfl⟩ := locIdx_new hf (noOverlap_of_only hf hw.only) h
    rfl

end Zig.Conc.Word

namespace Zig.Mem

/-- The primitive fixed-size byte write preserves every old block's live flag,
byte-array size and kind, including blocks that were already dead. -/
theorem write_block_fields {m : Mem} {b o : Nat} {blk : Block} {bs : Array Byte}
    (hb : m.blocks[b]? = some blk) (hbound : o + bs.size ≤ blk.bytes.size)
    {q : BlockId} {old : Block} (hq : m.blocks[q]? = some old) :
    ∃ new, (m.write b blk o bs).blocks[q]? = some new ∧ new.live = old.live ∧
      new.bytes.size = old.bytes.size ∧ new.kind = old.kind := by
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  by_cases he : b = q
  · subst q
    rw [hb] at hq
    cases hq
    refine ⟨{blk with bytes := writeBytes blk.bytes o bs}, ?_, rfl,
      writeBytes_size _ _ _ hbound, rfl⟩
    simp only [Mem.write, Array.set!_eq_setIfInBounds]
    exact Array.getElem?_setIfInBounds_self_of_lt hlt
  · refine ⟨old, ?_, rfl, rfl, rfl⟩
    simp only [Mem.write, Array.set!_eq_setIfInBounds]
    rw [Array.getElem?_setIfInBounds_ne he]
    exact hq

end Zig.Mem


/-!
Private source corollaries of AtomicArray.native.lean and WordRunFields.native.lean.
Each conclusion is a concrete ordered-array query of the actual primitive memory.
-/

namespace Zig.Conc.Word

open Proto Zig

variable {n nb : Nat} {W : Word n nb} {A : ThreadId → Prop}

/-- Valid-word preparation retains every existing first-address match, at its
original index with its complete original atomic record. -/
theorem prepare_first {m m' : Mem} {li : Nat} {k : AccessKind} (hw : W.Ok m A D DV)
    (hk : k.isAtomic = true)
    (h : ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb k)).run = some (.ok (li, m')))
    {b o i : Nat} {l : ALoc}
    (hf : m.atomics.findIdx? (fun a => a.block == b && a.off == o) = some i)
    (hi : m.atomics[i]? = some l) :
    m'.atomics.findIdx? (fun a => a.block == b && a.off == o) = some i ∧
      m'.atomics[i]? = some l := by
  have he := prepare_run_eq hw hk h
  cases hfind : m.atomics.findIdx? (fun a => a.block == W.b && a.off == W.o) with
  | some j =>
    rw [hfind] at he
    obtain ⟨_, hm⟩ := Prod.mk.inj he
    rw [hm]
    exact ⟨hf, hi⟩
  | none =>
    rw [hfind] at he
    obtain ⟨_, hm⟩ := Prod.mk.inj he
    rw [hm]
    exact Zig.Conc.first_push hf hi (firstLoc (m.recordAt W.b W.o nb k) W.b W.o nb)

end Zig.Conc.Word

namespace Zig.Conc.Proto

/-- A selected read retains every complete first-address record at its old index. -/
theorem loadM_first {m : Mem} {li : Nat} {ord : AtomicOrder} {msg : Msg}
    {b o i : Nat} {l : ALoc}
    (hf : m.atomics.findIdx? (fun a => a.block == b && a.off == o) = some i)
    (hi : m.atomics[i]? = some l) :
    (loadM m li ord msg).atomics.findIdx? (fun a => a.block == b && a.off == o) = some i ∧
      (loadM m li ord msg).atomics[i]? = some l := by
  rw [(loadM_fields (m := m) (li := li) (ord := ord) (msg := msg)).2]
  exact ⟨hf, hi⟩

/-- A newest-message RMW retains another address's complete first record at the
same index, without any premise about the queried location's width or validity. -/
theorem rmwM_first_ne {m : Mem} {li pos : Nat} {active : ALoc} {blk : Block} {n : Nat}
    (hl : m.atomics[li]? = some active) (hpos : pos + 1 = active.msgs.size)
    (hb : m.blocks[active.block]? = some blk) (ord : AtomicOrder) (rd : Msg) (new : BitVec n)
    {b o i : Nat} {saved : ALoc} (hne : active.block ≠ b ∨ active.off ≠ o)
    (hf : m.atomics.findIdx? (fun a => a.block == b && a.off == o) = some i)
    (hi : m.atomics[i]? = some saved) :
    (rmwM m li pos ord rd new).atomics.findIdx? (fun a => a.block == b && a.off == o) = some i ∧
      (rmwM m li pos ord rd new).atomics[i]? = some saved := by
  have hlt : li < m.atomics.size := (Array.getElem?_eq_some_iff.mp hl).1
  have hl0 : m.atomics[li]! = active := by
    rw [getElem!_pos m.atomics li hlt, (Array.getElem?_eq_some_iff.mp hl).2]
  let m₁ := m.leaveSc (m.weakRead ord rd)
  let m₂ := if ord.isAcq then acqM m₁ rd.relClock else m₁
  have ha₂ : m₂.atomics = m.atomics := by
    simp only [m₂]
    split <;> rfl
  rw [rmwM_last_eq hl0 hpos hb ord rd new]
  change (m₂.atomics.set! li {active with msgs := active.msgs.push (rmwMsg m₂ ord rd new)}).findIdx?
      (fun a => a.block == b && a.off == o) = some i ∧
    (m₂.atomics.set! li {active with msgs := active.msgs.push (rmwMsg m₂ ord rd new)})[i]? = some saved
  rw [ha₂]
  exact Zig.Conc.first_set_address_ne hl rfl rfl hne hf hi

/-- A newest-message RMW's actual bounded write preserves the required fields
of every old block, even if the queried block is dead. -/
theorem rmwM_block_fields {m : Mem} {li pos : Nat} {active : ALoc} {blk : Block} {n : Nat}
    (hl : m.atomics[li]! = active) (hpos : pos + 1 = active.msgs.size)
    (hb : m.blocks[active.block]? = some blk)
    (ord : AtomicOrder) (rd : Msg) (new : BitVec n)
    (hbound : active.off + (padTo (intSize n) (intBytes new)).size ≤ blk.bytes.size)
    {b : BlockId} {old : Block} (hlookup : m.blocks[b]? = some old) :
    ∃ next, (rmwM m li pos ord rd new).blocks[b]? = some next ∧
      next.live = old.live ∧ next.bytes.size = old.bytes.size ∧ next.kind = old.kind := by
  let m₁ := m.leaveSc (m.weakRead ord rd)
  let m₂ := if ord.isAcq then acqM m₁ rd.relClock else m₁
  have hb₂ : m₂.blocks = m.blocks := by
    simp only [m₂]
    split <;> rfl
  rw [rmwM_last_eq hl hpos hb ord rd new]
  change ∃ next, (m₂.blocks.set! active.block
      {blk with bytes := writeBytes blk.bytes active.off (rmwMsg m₂ ord rd new).bytes})[b]? =
        some next ∧ next.live = old.live ∧ next.bytes.size = old.bytes.size ∧ next.kind = old.kind
  rw [hb₂]
  exact Mem.write_block_fields hb
    (by simpa only [rmwMsg] using hbound) hlookup

end Zig.Conc.Proto


/-!
Private operation wrappers for WordRunFields.native.lean, AtomicArray.native.lean
and WordQueries.native.lean. Conclusions are raw block fields and the exact
existing LockWord.Loc, derived from actual primitive runs. No import is added.
-/

namespace Zig.Conc.Word

open Proto Zig

variable {n nb : Nat} {W : Word n nb} {A : ThreadId → Prop}

/-- Actual preparation retains the complete block array. -/
theorem prepare_blocks {m m' : Mem} {li : Nat} {k : AccessKind}
    (h : ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb k)).run = some (.ok (li, m'))) :
    m'.blocks = m.blocks := by
  obtain ⟨a, s, next, rfl⟩ := locIdx_updates h
  rfl

/-- The actual newest-message RMW has the required block fields at every old
lookup. The query itself has no liveness premise. -/
theorem rmwM_block {m : Mem} {li pos : Nat} {active : ALoc} {wordBlk : Block}
    (hl : W.Loc m li active) (hpos : pos + 1 = active.msgs.size)
    (hw : m.blocks[W.b]? = some wordBlk) (hsize : W.o + nb ≤ wordBlk.bytes.size)
    (ord : AtomicOrder) (rd : Msg) (new : BitVec n)
    {b : BlockId} {blk : Block} (hb : m.blocks[b]? = some blk) :
    ∃ blk', (rmwM m li pos ord rd new).blocks[b]? = some blk' ∧ blk'.live = blk.live ∧
      blk'.bytes.size = blk.bytes.size ∧ blk'.kind = blk.kind := by
  obtain ⟨hblock, hoff⟩ := loc_at hl
  exact Proto.rmwM_block_fields (loc_get hl).2.2 hpos
    (by rw [hblock]; exact hw) ord rd new
    (by rw [hoff, W.enc_size new]; exact hsize) hb

/-- The actual newest-message replacement leaves an apart lock's first record
at the same index, including its entire history and metadata. -/
theorem rmwM_lockLoc {m : Mem} {li pos : Nat} {active : ALoc} {wordBlk : Block}
    (hl : W.Loc m li active) (hpos : pos + 1 = active.msgs.size)
    (hw : m.blocks[W.b]? = some wordBlk) (ord : AtomicOrder) (rd : Msg) (new : BitVec n)
    {L : LockWord} (hap : W.ApartL L) {i : Nat} {l : ALoc} (hL : L.Loc m i l) :
    L.Loc (rmwM m li pos ord rd new) i l := by
  obtain ⟨hblock, hoff⟩ := loc_at hl
  have hne : active.block ≠ L.b ∨ active.off ≠ L.o := by
    rw [hblock, hoff]
    rcases hap.ne with hb | ho
    · exact .inl (Ne.symm hb)
    · exact .inr (Ne.symm ho)
  exact Proto.rmwM_first_ne hl.2 hpos (by rw [hblock]; exact hw)
    ord rd new hne hL.1 hL.2

/-- Every actual load preserves every old block's required fields. -/
theorem atomicLoad_block {m m' : Mem} {c : Nat} {ord : AtomicOrder} {v : BitVec n}
    (hw : W.Ok m A D DV)
    (h : ((atomicLoadAt c ord nb W.ptr).run m).run = some (.ok (v, m')))
    {b : BlockId} {blk : Block} (hb : m.blocks[b]? = some blk) :
    ∃ blk', m'.blocks[b]? = some blk' ∧ blk'.live = blk.live ∧
      blk'.bytes.size = blk.bytes.size ∧ blk'.kind = blk.kind := by
  obtain ⟨b₀, blk₀, o, li, m₁, pos, hacc, _, hp, _, _, rfl⟩ := atomicLoadAt_ok h
  obtain ⟨wordBlk, _, _, _, ha, _⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  rw [(Proto.loadM_fields (m := m₁) (li := li) (ord := ord)
    (msg := (m₁.atomics[li]!).msgs[pos]!)).1, prepare_blocks (W := W) hp]
  exact ⟨blk, hb, rfl, rfl, rfl⟩

/-- Loads retain every old first-address record, even without an apartness
premise on the queried lock. -/
theorem atomicLoad_lockLoc {m m' : Mem} {c : Nat} {ord : AtomicOrder} {v : BitVec n}
    (hw : W.Ok m A D DV)
    (h : ((atomicLoadAt c ord nb W.ptr).run m).run = some (.ok (v, m')))
    {L : LockWord} {i : Nat} {l : ALoc} (hL : L.Loc m i l) : L.Loc m' i l := by
  obtain ⟨b₀, blk₀, o, li, m₁, pos, hacc, _, hp, _, _, rfl⟩ := atomicLoadAt_ok h
  obtain ⟨wordBlk, _, _, _, ha, _⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨hf, hi⟩ := prepare_first hw rfl hp hL.1 hL.2
  exact Proto.loadM_first (li := li) (ord := ord)
    (msg := (m₁.atomics[li]!).msgs[pos]!) hf hi

/-- An actual signed or unsigned RMW supplies arbitrary block preservation and
exact apart-lock location preservation from one preparation and newest-message proof. -/
theorem atomicRmw_block_lockLoc {m m' : Mem} {c : Nat} {op : RmwOp} {signed : Bool}
    {ord : AtomicOrder} {v old : BitVec n} (hw : W.Ok m A) (hA : Acts A m)
    (h : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run = some (.ok (old, m'))) :
    (∀ {b : BlockId} {blk : Block}, m.blocks[b]? = some blk →
      ∃ blk', m'.blocks[b]? = some blk' ∧ blk'.live = blk.live ∧
        blk'.bytes.size = blk.bytes.size ∧ blk'.kind = blk.kind) ∧
    (∀ {L : LockWord}, W.ApartL L → ∀ {i : Nat} {l : ALoc},
      L.Loc m i l → L.Loc m' i l) := by
  obtain ⟨b₀, blk₀, o, li, m₁, pos, hacc, _, hp, hr, _, rfl⟩ := atomicRmwAt_ok h
  obtain ⟨wordBlk, hword, _, hsize, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨active, hl, _, h0, hchain, _⟩ := prepare hw rfl hp
  have hpos := hw.rmwNew hA ord hp hr
  rw [(loc_get hl).2.2] at hpos
  have hblocks := prepare_blocks (W := W) hp
  have hword₁ := hword
  rw [← hblocks] at hword₁
  constructor
  · intro b blk hb
    exact rmwM_block (W := W) hl hpos hword₁ hsize ord
      ((m₁.atomics[li]!).msgs[pos]!) (op.apply signed old v)
      (by rw [hblocks]; exact hb)
  · intro L hap i l hL
    have hL₁ : L.Loc m₁ i l := prepare_first hw rfl hp hL.1 hL.2
    exact rmwM_lockLoc (W := W) hl hpos hword₁ ord
      ((m₁.atomics[li]!).msgs[pos]!) (op.apply signed old v) hap hL₁

/-- Every actual signed or unsigned RMW preserves every old block's required
fields through its actual bounded word write. -/
theorem atomicRmw_block {m m' : Mem} {c : Nat} {op : RmwOp} {signed : Bool}
    {ord : AtomicOrder} {v old : BitVec n} (hw : W.Ok m A) (hA : Acts A m)
    (h : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run = some (.ok (old, m')))
    {b : BlockId} {blk : Block} (hb : m.blocks[b]? = some blk) :
    ∃ blk', m'.blocks[b]? = some blk' ∧ blk'.live = blk.live ∧
      blk'.bytes.size = blk.bytes.size ∧ blk'.kind = blk.kind := by
  exact (atomicRmw_block_lockLoc hw hA h).1 hb

/-- Every actual signed or unsigned RMW retains an apart lock's exact old
first-address record and its original index. -/
theorem atomicRmw_lockLoc {m m' : Mem} {c : Nat} {op : RmwOp} {signed : Bool}
    {ord : AtomicOrder} {v old : BitVec n} (hw : W.Ok m A) (hA : Acts A m)
    (h : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run = some (.ok (old, m')))
    {L : LockWord} (hap : W.ApartL L) {i : Nat} {l : ALoc} (hL : L.Loc m i l) :
    L.Loc m' i l := by
  exact (atomicRmw_block_lockLoc hw hA h).2 hap hL

/-- A completed store at the end of the word's location (`hend`) preserves every old block's fields
and an apart lock's exact location. -/
theorem atomicStoreD_block_lockLoc [LocDisc D] {m m' : Mem} {c : Nat} {ord : AtomicOrder}
    {v : BitVec n} {x : Unit} (hw : W.Ok m A D DV)
    (hend : ∀ ⦃li c slot : Nat⦄ ⦃m₁ : Mem⦄,
      ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb .atomicWrite)).run = some (.ok (li, m₁)) →
      (storeSlots m₁ li ord)[c]? = some slot → slot = (m₁.atomics[li]!).msgs.size)
    (h : ((atomicStoreAt c ord nb W.ptr v).run m).run = some (.ok (x, m'))) :
    (∀ {b : BlockId} {blk : Block}, m.blocks[b]? = some blk →
      ∃ blk', m'.blocks[b]? = some blk' ∧ blk'.live = blk.live ∧
        blk'.bytes.size = blk.bytes.size ∧ blk'.kind = blk.kind) ∧
    (∀ {L : LockWord}, W.ApartL L → ∀ {i : Nat} {l : ALoc},
      L.Loc m i l → L.Loc m' i l) := by
  obtain ⟨b₀, blk₀, o, li, m₁, slot, hacc, _, hp, hs, rfl⟩ := atomicStoreAt_ok h
  obtain ⟨wordBlk, hword, _, hsize, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨active, hl, _⟩ := prepare hw rfl hp
  have hl0 := (loc_get hl).2.2
  obtain ⟨hblock, hoff⟩ := loc_at hl
  have hblocks := prepare_blocks (W := W) hp
  have hb₁ : m₁.blocks[(m₁.atomics[li]!).block]? = some blk₀ := by
    rw [hl0, hblock, hblocks]; exact hword
  have hins := insertM_last (msg := storeMsg m₁ ord v) hb₁
  rw [hend hp hs]
  unfold storeM
  rw [hins, hl0]
  constructor
  · intro b blk hb
    change ∃ blk', (m₁.blocks.set! active.block { blk₀ with
      bytes := writeBytes blk₀.bytes active.off (padTo (intSize n) (intBytes v)) })[b]? =
        some blk' ∧ _
    rw [hl0] at hb₁
    exact Mem.write_block_fields hb₁ (by rw [hoff, W.enc_size v]; exact hsize)
      (by rw [hblocks]; exact hb)
  · intro L hap i l hL
    have hL₁ : L.Loc m₁ i l := prepare_first hw rfl hp hL.1 hL.2
    exact Zig.Conc.first_set_address_ne hl.2 rfl rfl (by
      rw [hblock, hoff]; exact hap.ne.imp Ne.symm Ne.symm) hL₁.1 hL₁.2

/-- Both strong-CAS branches supply block fields and exact apart-lock locations
from a single actual preparation and newest-message proof. -/
theorem cmpxchg_block_lockLoc {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} (hw : W.Ok m A) (hA : Acts A m)
    (h : ((cmpxchgAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m'))) :
    (∀ {b : BlockId} {blk : Block}, m.blocks[b]? = some blk →
      ∃ blk', m'.blocks[b]? = some blk' ∧ blk'.live = blk.live ∧
        blk'.bytes.size = blk.bytes.size ∧ blk'.kind = blk.kind) ∧
    (∀ {L : LockWord}, W.ApartL L → ∀ {i : Nat} {l : ALoc},
      L.Loc m i l → L.Loc m' i l) := by
  obtain ⟨b₀, blk₀, o, li, m₁, pos, old, hacc, _, hp, hr, hv, hcase⟩ := cmpxchgAt_ok h
  obtain ⟨wordBlk, hword, _, hsize, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨active, hl, _, h0, hchain, _⟩ := prepare hw rfl hp
  have hblocks := prepare_blocks (W := W) hp
  have hword₁ := hword
  rw [← hblocks] at hword₁
  have hfirst {L : LockWord} {i : Nat} {l : ALoc} (hL : L.Loc m i l) :
      L.Loc m₁ i l := prepare_first hw rfl hp hL.1 hL.2
  rcases hcase with ⟨rfl, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · have hpos := hw.casNew hA succ fail _ hp hr hv
    rw [(loc_get hl).2.2] at hpos
    have hlr : W.Loc (m₁.recordAt W.b W.o nb .atomicWrite) li active := hl
    constructor
    · intro b blk hb
      rw [W.sz_eq]
      exact rmwM_block (W := W) hlr hpos hword₁ hsize succ
        ((m₁.atomics[li]!).msgs[pos]!) new
        (by change m₁.blocks[b]? = _; rw [hblocks]; exact hb)
    · intro L hap i l hL
      rw [W.sz_eq]
      exact rmwM_lockLoc (W := W) hlr hpos hword₁
        succ ((m₁.atomics[li]!).msgs[pos]!) new hap (hfirst hL)
  · constructor
    · intro b blk hb
      rw [(Proto.loadM_fields (m := m₁) (li := li) (ord := fail)
        (msg := (m₁.atomics[li]!).msgs[pos]!)).1, hblocks]
      exact ⟨blk, hb, rfl, rfl, rfl⟩
    · intro L hap i l hL
      exact Proto.loadM_first (li := li) (ord := fail)
        (msg := (m₁.atomics[li]!).msgs[pos]!) (hfirst hL).1 (hfirst hL).2

/-- Strong CAS preserves arbitrary old block fields in both its actual branches. -/
theorem cmpxchg_block {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} (hw : W.Ok m A) (hA : Acts A m)
    (h : ((cmpxchgAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m')))
    {b : BlockId} {blk : Block} (hb : m.blocks[b]? = some blk) :
    ∃ blk', m'.blocks[b]? = some blk' ∧ blk'.live = blk.live ∧
      blk'.bytes.size = blk.bytes.size ∧ blk'.kind = blk.kind := by
  exact (cmpxchg_block_lockLoc hw hA h).1 hb

/-- Strong CAS retains an apart lock's exact old first-address record in its
newest-message success and failure-order read branches. -/
theorem cmpxchg_lockLoc {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} (hw : W.Ok m A) (hA : Acts A m)
    (h : ((cmpxchgAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m')))
    {L : LockWord} (hap : W.ApartL L) {i : Nat} {l : ALoc} (hL : L.Loc m i l) :
    L.Loc m' i l := by
  exact (cmpxchg_block_lockLoc hw hA h).2 hap hL

/-- Weak-CAS success, mismatch and matching-value spurious failure share the
same preparation proof for block fields and exact apart-lock locations. -/
theorem cmpxchgWeak_block_lockLoc {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} (hw : W.Ok m A) (hA : Acts A m)
    (h : ((cmpxchgWeakAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m'))) :
    (∀ {b : BlockId} {blk : Block}, m.blocks[b]? = some blk →
      ∃ blk', m'.blocks[b]? = some blk' ∧ blk'.live = blk.live ∧
        blk'.bytes.size = blk.bytes.size ∧ blk'.kind = blk.kind) ∧
    (∀ {L : LockWord}, W.ApartL L → ∀ {i : Nat} {l : ALoc},
      L.Loc m i l → L.Loc m' i l) := by
  obtain ⟨b₀, blk₀, o, li, m₁, pos, spurious, old, hacc, _, hp, hr, hv, hcase⟩ := cmpxchgWeakAt_ok h
  obtain ⟨wordBlk, hword, _, hsize, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨active, hl, _, h0, hchain, _⟩ := prepare hw rfl hp
  have hblocks := prepare_blocks (W := W) hp
  have hword₁ := hword
  rw [← hblocks] at hword₁
  have hfirst {L : LockWord} {i : Nat} {l : ALoc} (hL : L.Loc m i l) :
      L.Loc m₁ i l := prepare_first hw rfl hp hL.1 hL.2
  rcases hcase with ⟨rfl, rfl, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · obtain ⟨j, hj⟩ := weakCasOpts_strong hr
    have hpos := hw.casNew hA succ fail _ hp hj hv
    rw [(loc_get hl).2.2] at hpos
    have hlr : W.Loc (m₁.recordAt W.b W.o nb .atomicWrite) li active := hl
    constructor
    · intro b blk hb
      rw [W.sz_eq]
      exact rmwM_block (W := W) hlr hpos hword₁ hsize succ
        ((m₁.atomics[li]!).msgs[pos]!) new
        (by change m₁.blocks[b]? = _; rw [hblocks]; exact hb)
    · intro L hap i l hL
      rw [W.sz_eq]
      exact rmwM_lockLoc (W := W) hlr hpos hword₁
        succ ((m₁.atomics[li]!).msgs[pos]!) new hap (hfirst hL)
  · constructor
    · intro b blk hb
      rw [(Proto.loadM_fields (m := m₁) (li := li) (ord := fail)
        (msg := (m₁.atomics[li]!).msgs[pos]!)).1, hblocks]
      exact ⟨blk, hb, rfl, rfl, rfl⟩
    · intro L hap i l hL
      exact Proto.loadM_first (li := li) (ord := fail)
        (msg := (m₁.atomics[li]!).msgs[pos]!) (hfirst hL).1 (hfirst hL).2

/-- Weak-CAS block preservation includes matching-value spurious failures. -/
theorem cmpxchgWeak_block {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} (hw : W.Ok m A) (hA : Acts A m)
    (h : ((cmpxchgWeakAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m')))
    {b : BlockId} {blk : Block} (hb : m.blocks[b]? = some blk) :
    ∃ blk', m'.blocks[b]? = some blk' ∧ blk'.live = blk.live ∧
      blk'.bytes.size = blk.bytes.size ∧ blk'.kind = blk.kind := by
  exact (cmpxchgWeak_block_lockLoc hw hA h).1 hb

/-- Weak CAS retains the same complete apart record at the same index on
success, mismatch and matching-value spurious failure. -/
theorem cmpxchgWeak_lockLoc {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} (hw : W.Ok m A) (hA : Acts A m)
    (h : ((cmpxchgWeakAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m')))
    {L : LockWord} (hap : W.ApartL L) {i : Nat} {l : ALoc} (hL : L.Loc m i l) :
    L.Loc m' i l := by
  exact (cmpxchgWeak_block_lockLoc hw hA h).2 hap hL

end Zig.Conc.Word


namespace Zig.Conc.Proto

theorem loadM_footprint (m : Mem) (li : Nat) (ord : AtomicOrder) (msg : Msg) :
    (loadM m li ord msg).footprint = m.footprint := by
  unfold loadM
  dsimp only
  split <;> rfl

theorem insertM_footprint (m : Mem) (li pos : Nat) (msg : Msg) :
    (insertM m li pos msg).footprint = m.footprint := by
  unfold insertM
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem rmwM_footprint {n : Nat} (m : Mem) (li pos : Nat) (ord : AtomicOrder)
    (rd : Msg) (new : BitVec n) : (rmwM m li pos ord rd new).footprint = m.footprint := by
  unfold rmwM
  split <;> exact insertM_footprint _ li (pos + 1) _

end Zig.Conc.Proto

namespace Zig.Conc.Word

open Proto

variable {n nb : Nat} {W : Word n nb} {A : ThreadId → Prop}

/-- The actual recorded access is the word's exact bytes, not just a subrange. -/
theorem record_fpAt {m : Mem} {k : AccessKind} {e : FootprintEntry}
    (he : e ∈ (m.recordAt W.b W.o nb k).footprint) :
    e ∈ m.footprint ∨ (e.block = W.b ∧ e.off = W.o ∧ e.len = nb) := by
  simp only [Mem.recordAt, Array.mem_push] at he
  rcases he with he | rfl
  · exact .inl he
  · exact .inr ⟨rfl, rfl, rfl⟩

/-- Location preparation changes no footprint entry after the recorded access. -/
theorem prepare_fpAt {m m' : Mem} {li : Nat} {k : AccessKind} {e : FootprintEntry}
    (h : ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb k)).run = some (.ok (li, m')))
    (he : e ∈ m'.footprint) : e ∈ m.footprint ∨ (e.block = W.b ∧ e.off = W.o ∧ e.len = nb) := by
  obtain ⟨a, s, next, rfl⟩ := locIdx_updates h
  exact record_fpAt he

theorem atomicLoad_fpAt {m m' : Mem} {c : Nat} {ord : AtomicOrder} {v : BitVec n}
    (hw : W.Ok m A D DV)
    (h : ((atomicLoadAt c ord nb W.ptr).run m).run = some (.ok (v, m')))
    {e : FootprintEntry} (he : e ∈ m'.footprint) :
    e ∈ m.footprint ∨ (e.block = W.b ∧ e.off = W.o ∧ e.len = nb) := by
  obtain ⟨b, blk, o, li, m₁, pos, hacc, _, hp, _, _, rfl⟩ := atomicLoadAt_ok h
  obtain ⟨blk₀, _, _, _, ha, _⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  rw [loadM_footprint] at he
  exact prepare_fpAt hp he

theorem atomicRmw_fpAt {m m' : Mem} {c : Nat} {op : RmwOp} {signed : Bool}
    {ord : AtomicOrder} {v old : BitVec n} (hw : W.Ok m A D DV)
    (h : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run = some (.ok (old, m')))
    {e : FootprintEntry} (he : e ∈ m'.footprint) :
    e ∈ m.footprint ∨ (e.block = W.b ∧ e.off = W.o ∧ e.len = nb) := by
  obtain ⟨b, blk, o, li, m₁, pos, hacc, _, hp, _, _, rfl⟩ := atomicRmwAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  rw [rmwM_footprint] at he
  exact prepare_fpAt hp he

theorem atomicStore_fpAt {m m' : Mem} {c : Nat} {ord : AtomicOrder} {v : BitVec n} {x : Unit}
    (hw : W.Ok m A D DV)
    (h : ((atomicStoreAt c ord nb W.ptr v).run m).run = some (.ok (x, m')))
    {e : FootprintEntry} (he : e ∈ m'.footprint) :
    e ∈ m.footprint ∨ (e.block = W.b ∧ e.off = W.o ∧ e.len = nb) := by
  obtain ⟨b, blk, o, li, m₁, slot, hacc, _, hp, _, rfl⟩ := atomicStoreAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  exact prepare_fpAt hp (by rwa [← insertM_footprint m₁ li slot (storeMsg m₁ ord v)])

/-- **An RMW's new access is the recorded one**: by the current thread, before its new clock
(`recordAt`'s entry; `rmwM` keeps the footprint and does not lower the clock). Sharper than the
step's `FStepIn.fpc`, which also admits a narrowing of an old access. -/
theorem atomicRmw_fpNew {m m' : Mem} {c : Nat} {op : RmwOp} {signed : Bool}
    {ord : AtomicOrder} {v old : BitVec n} (hw : W.Ok m A) (hA : Acts A m) (hc : m.current < m.clocks.size)
    (h : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run = some (.ok (old, m')))
    {e : FootprintEntry} (he : e ∈ m'.footprint) :
    e ∈ m.footprint ∨ (e.tid = m.current ∧ VClock.le e.clock (m'.clocks[m.current]!) = true) := by
  obtain ⟨li, m₁, pos, l, hp, hl, hlen, hpos, hrec, hcs, hblocks, rfl⟩ := atomicRmw_prep hw hA hc h
  obtain ⟨blk₀, hb, _, _, _, _⟩ := hw.access
  have hmine := (rmwM_fstep (hF := Heap.empty) hl hlen hpos hcs hrec
    ⟨_, by rw [hblocks]; exact hb⟩ (fun _ _ _ => rfl) ord (op.apply signed old v)).mine
  rw [rmwM_footprint] at he
  obtain ⟨a, sn, next, hm₁⟩ := locIdx_updates hp
  have hfp : m₁.footprint = (m.recordAt W.b W.o nb .atomicWrite).footprint := by subst hm₁; rfl
  have hcur : m₁.current = m.current := by subst hm₁; rfl
  have hclk : m₁.clocks[m.current]! = VClock.bump (m.clocks[m.current]!) m.current := by
    subst hm₁; exact recordAt_clock (b := W.b) (off := W.o) (len := nb) (kind := .atomicWrite) hc
  rw [hfp] at he
  simp only [Mem.recordAt, Array.mem_push] at he
  rcases he with he | rfl
  · exact .inl he
  · refine .inr ⟨rfl, ?_⟩
    rw [hcur, hclk] at hmine
    exact hmine

theorem cmpxchg_fpAt {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} (hw : W.Ok m A D DV)
    (h : ((cmpxchgAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m')))
    {e : FootprintEntry} (he : e ∈ m'.footprint) :
    e ∈ m.footprint ∨ (e.block = W.b ∧ e.off = W.o ∧ e.len = nb) := by
  obtain ⟨b, blk, o, li, m₁, pos, old, hacc, _, hp, _, _, hcase⟩ := cmpxchgAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  rcases hcase with ⟨_, _, _, hm⟩ | ⟨_, _, hm⟩
  · rw [hm, rmwM_footprint, W.sz_eq] at he
    rcases record_fpAt (W := W) he with he | he
    · exact prepare_fpAt hp he
    · exact .inr he
  · rw [hm, loadM_footprint] at he
    exact prepare_fpAt hp he

/-- A matching-value spurious weak failure is still the actual failure-order read. -/
theorem cmpxchgWeak_fpAt {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} (hw : W.Ok m A D DV)
    (h : ((cmpxchgWeakAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m')))
    {e : FootprintEntry} (he : e ∈ m'.footprint) :
    e ∈ m.footprint ∨ (e.block = W.b ∧ e.off = W.o ∧ e.len = nb) := by
  obtain ⟨b, blk, o, li, m₁, pos, spurious, old, hacc, _, hp, _, _, hcase⟩ :=
    cmpxchgWeakAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  rcases hcase with ⟨_, _, _, _, hm⟩ | ⟨_, _, hm⟩
  · rw [hm, rmwM_footprint, W.sz_eq] at he
    rcases record_fpAt (W := W) he with he | he
    · exact prepare_fpAt hp he
    · exact .inr he
  · rw [hm, loadM_footprint] at he
    exact prepare_fpAt hp he

/-- **A weak CAS's new accesses are the recorded ones** (`atomicRmw_fpNew`'s counterpart): its
read and, on success, its write, both by the current thread before its new clock. -/
theorem cmpxchgWeak_fpNew {m m' : Mem} {c : Nat} {succ fail : AtomicOrder}
    {expected new : BitVec n} {r : Option (BitVec n)} (hw : W.Ok m A)
    (hA : Acts A m) (hc : m.current < m.clocks.size)
    (h : ((cmpxchgWeakAt c succ fail nb W.ptr expected new).run m).run = some (.ok (r, m')))
    {e : FootprintEntry} (he : e ∈ m'.footprint) :
    e ∈ m.footprint ∨ (e.tid = m.current ∧ VClock.le e.clock (m'.clocks[m.current]!) = true) := by
  obtain ⟨b, blk, o, li, m₁, pos, spurious, old, hacc, _, hp, hr, hv, hcase⟩ :=
    cmpxchgWeakAt_ok h
  obtain ⟨blk₀, hb, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, hlen, _, hch, -⟩ := prepare hw rfl hp
  obtain ⟨-, hcs, hblocks⟩ := prepare_rec hc hp
  obtain ⟨a, sn, next, hm₁⟩ := locIdx_updates hp
  have hfp₁ : m₁.footprint = (m.recordAt W.b W.o nb .atomicRead).footprint := by subst hm₁; rfl
  have hcur : m₁.current = m.current := by subst hm₁; rfl
  have hclk : m₁.clocks[m.current]! = VClock.bump (m.clocks[m.current]!) m.current := by
    subst hm₁; exact recordAt_clock (b := W.b) (off := W.o) (len := nb) (kind := .atomicRead) hc
  -- The entries after the read: the old ones and the read, before the read's clock.
  have h₁ : ∀ e ∈ m₁.footprint, e ∈ m.footprint ∨
      (e.tid = m.current ∧ VClock.le e.clock (m₁.clocks[m.current]!) = true) := by
    intro e he
    rw [hfp₁] at he
    simp only [Mem.recordAt, Array.mem_push] at he
    rcases he with he | rfl
    · exact .inl he
    · exact .inr ⟨rfl, by rw [hclk]; exact VClock.le_refl _⟩
  -- From the read's entries to `m'`, given the thread's clock grows.
  have hlift : VClock.le (m₁.clocks[m.current]!) (m'.clocks[m.current]!) = true →
      ∀ e ∈ m₁.footprint, e ∈ m.footprint ∨
        (e.tid = m.current ∧ VClock.le e.clock (m'.clocks[m.current]!) = true) :=
    fun hle e he => (h₁ e he).imp_right fun ⟨ht, hc'⟩ => ⟨ht, VClock.le_trans hc' hle⟩
  rcases hcase with ⟨rfl, rfl, _, _, hm'⟩ | ⟨_, _, hm'⟩
  · obtain ⟨j, hj⟩ := weakCasOpts_strong hr
    have hpos := hw.casNew hA succ fail _ hp hj hv
    rw [(loc_get hl).2.2] at hpos
    rw [W.sz_eq] at hm'
    have hlr : W.Loc (m₁.recordAt W.b W.o nb .atomicWrite) li l := hl
    have hs : FStepIn Heap.empty (m₁.recordAt W.b W.o nb .atomicWrite) m' := by
      rw [hm']
      exact rmwM_fstep (pos := pos) hlr hlen hpos (by simpa [Mem.recordAt] using hcs)
        (rec_recordAt rfl hcs) ⟨_, by show m₁.blocks[W.b]? = _; rw [hblocks]; exact hb⟩ (fun _ _ _ => rfl) succ new
    have hm2 := hs.mine
    rw [show (m₁.recordAt W.b W.o nb .atomicWrite).current = m.current from hcur] at hm2
    have hw2 : VClock.le (VClock.bump (m₁.clocks[m₁.current]!) m₁.current)
        (m'.clocks[m.current]!) = true := by
      rw [← recordAt_clock (b := W.b) (off := W.o) (len := nb) (kind := .atomicWrite) hcs, hcur]
      exact hm2
    rw [hm', rmwM_footprint] at he
    simp only [Mem.recordAt, Array.mem_push] at he
    rcases he with he | rfl
    · exact hlift (VClock.le_trans (recordAt_clock_le m.current) hm2) e he
    · exact .inr ⟨hcur, hw2⟩
  · have hs : FStepIn Heap.empty m₁ m' := by
      rw [hm']
      exact FStepIn.loadM hcs fail ((m₁.atomics[li]!).msgs[pos]!)
        (loc_notIn (hF := Heap.empty) hl hlen fun _ _ _ => rfl)
    have hm2 := hs.mine
    rw [hcur] at hm2
    rw [hm', loadM_footprint] at he
    exact hlift hm2 e he

/-- Every actual primitive run at a valid word preserves the resource rest.
The alternatives include all widths, orders, signedness and strong/weak CAS results. -/
theorem actualRun_rest {m m' : Mem} {S : Prop} (hw : W.Ok m A)
    (hA : Acts A m) (hc : m.current < m.clocks.size)
    (hop : W.Run m m' S) :
    Zig.RestStep W.In m m' := by
  rcases hop with ⟨hr⟩ | ⟨hr⟩ | ⟨hr⟩ | ⟨hr⟩ | hr | ⟨hr, rfl⟩ | ⟨-, hl, hr⟩
  · exact atomicLoad_rest hw hc hr
  · exact atomicRmw_rest hw hA hc hr
  · exact cmpxchg_rest hw hA hc hr
  · exact cmpxchgWeak_rest hw hA hc hr
  · rw [hr]
    exact (record_rest (k := .atomicRead) hw hc).kernelCompare
  · exact (atomicLoad_rest hw hc hr).kernelCompare
  · exact atomicStoreD_rest hw hc (hw.storeEnd hl) hr

/-- A new footprint entry of any actual primitive run is at the exact word address. -/
theorem actualRun_fpAt {m m' : Mem} {S : Prop} (hw : W.Ok m A D DV)
    (hop : W.Run m m' S)
    {e : FootprintEntry} (he : e ∈ m'.footprint) :
    e ∈ m.footprint ∨ (e.block = W.b ∧ e.off = W.o ∧ e.len = nb) := by
  rcases hop with ⟨hr⟩ | ⟨hr⟩ | ⟨hr⟩ | ⟨hr⟩ | hr | ⟨hr, rfl⟩ | ⟨-, -, hr⟩
  · exact atomicLoad_fpAt hw hr he
  · exact atomicRmw_fpAt hw hr he
  · exact cmpxchg_fpAt hw hr he
  · exact cmpxchgWeak_fpAt hw hr he
  · rw [hr] at he
    exact record_fpAt (W := W) (k := .atomicRead) he
  · exact atomicLoad_fpAt hw hr he
  · exact atomicStore_fpAt hw hr he

/-- The footprint after a location preparation of a recorded atomic read has only reads as new
entries. -/
theorem prepRead_fp {m m₁ : Mem} {li : Nat} {e : FootprintEntry}
    (hp : ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb .atomicRead)).run = some (.ok (li, m₁)))
    (he : e ∈ m₁.footprint) : e ∈ m.footprint ∨ e.kind = .atomicRead := by
  obtain ⟨a, s, next, rfl⟩ := locIdx_updates hp
  simp only [Mem.recordAt, Array.mem_push] at he
  rcases he with he | rfl
  · exact .inl he
  · exact .inr rfl

/-- **A new write access of an actual primitive run at a valid word is a write of the word**: the
word's history gets a new write (an RMW, a successful compare-exchange, a store). A load, a failed
compare-exchange and the futex compare's record add only reads. -/
theorem actualRun_fpWrite {m m' : Mem} {S : Prop} (hw : W.Ok m A) (ht : m.current < m.threads.size)
    (hA : A m.current) (hcs : m.clocks.size = m.threads.size)
    (hop : W.Run m m' S)
    {e : FootprintEntry} (he : e ∈ m'.footprint) (hk : e.kind.isWrite = true) :
    e ∈ m.footprint ∨ ∃ x, W.hist m' = (W.hist m).push x := by
  have hread : e ∈ m.footprint ∨ e.kind = .atomicRead → e ∈ m.footprint := fun h =>
    h.resolve_right fun h' => by rw [h'] at hk; cases hk
  have hload : ∀ {c : Nat} {ord : AtomicOrder} {v : BitVec n} {M : Mem},
      ((atomicLoadAt c ord nb W.ptr).run m).run = some (.ok (v, M)) →
      e ∈ M.footprint → e ∈ m.footprint := by
    intro c ord v M hr he
    obtain ⟨b, blk, o, li, m₁, pos, hacc, _, hp, _, _, rfl⟩ := atomicLoadAt_ok hr
    obtain ⟨blk₀, _, _, _, ha, _⟩ := hw.access
    rw [W.sz_eq, ha] at hacc
    rw [W.sz_eq] at hp
    cases hacc
    rw [loadM_footprint] at he
    exact hread (prepRead_fp hp he)
  rcases hop with ⟨hr⟩ | ⟨hr⟩ | ⟨hr⟩ | ⟨hr⟩ | hr | ⟨hr, rfl⟩ | ⟨-, hl, hr⟩
  · exact .inl (hload hr he)
  · obtain ⟨-, -, -, hh, -⟩ := hw.rmw_native rfl ht hA hcs hr
    exact .inr ⟨_, hh⟩
  · obtain ⟨b, blk, o, li, m₁, pos, old, hacc, _, hp, _, _, hcase⟩ := cmpxchgAt_ok hr
    obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
    rw [W.sz_eq, ha] at hacc
    rw [W.sz_eq] at hp
    cases hacc
    rcases hcase with ⟨_, rfl, _, _⟩ | ⟨_, _, hm⟩
    · rcases (hw.cas_native rfl ht hA hcs hr).2 with ⟨-, -, -, hh, -⟩ | ⟨_, _, h, -⟩
      · exact .inr ⟨_, hh⟩
      · cases h
    · rw [hm, loadM_footprint] at he
      exact .inl (hread (prepRead_fp hp he))
  · obtain ⟨b, blk, o, li, m₁, pos, spurious, old, hacc, _, hp, _, _, hcase⟩ :=
      cmpxchgWeakAt_ok hr
    obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
    rw [W.sz_eq, ha] at hacc
    rw [W.sz_eq] at hp
    cases hacc
    rcases hcase with ⟨_, _, rfl, _, _⟩ | ⟨_, _, hm⟩
    · rcases (hw.weakCas_native rfl ht hA hcs hr).2 with ⟨-, -, -, hh, -⟩ | ⟨_, _, h, -⟩
      · exact .inr ⟨_, hh⟩
      · cases h
    · rw [hm, loadM_footprint] at he
      exact .inl (hread (prepRead_fp hp he))
  · rw [hr] at he
    rcases Array.mem_push.mp (show e ∈ (m.recordAt W.b W.o nb .atomicRead).footprint from he)
      with he | rfl
    · exact .inl he
    · cases hk
  · exact .inl (hload hr he)
  · exact .inr ⟨_, ((hw.single hA).store_native rfl ht rfl hcs (fun _ h => h) hl hr).2.2⟩

/-- Every actual primitive run preserves each old block's live flag, byte-array
size and kind. The queried block need not be live. -/
theorem actualRun_block {m m' : Mem} {S : Prop} (hw : W.Ok m A) (hA : Acts A m)
    (hop : W.Run m m' S)
    {b : BlockId} {blk : Block} (hb : m.blocks[b]? = some blk) :
    ∃ blk', m'.blocks[b]? = some blk' ∧ blk'.live = blk.live ∧
      blk'.bytes.size = blk.bytes.size ∧ blk'.kind = blk.kind := by
  rcases hop with ⟨hr⟩ | ⟨hr⟩ | ⟨hr⟩ | ⟨hr⟩ | hr | ⟨hr, rfl⟩ | ⟨-, hl, hr⟩
  · exact atomicLoad_block hw hr hb
  · exact atomicRmw_block hw hA hr hb
  · exact cmpxchg_block hw hA hr hb
  · exact cmpxchgWeak_block hw hA hr hb
  · rw [hr]
    exact ⟨blk, hb, rfl, rfl, rfl⟩
  · exact atomicLoad_block hw hr hb
  · exact (atomicStoreD_block_lockLoc hw (hw.storeEnd hl) hr).1 hb

/-- Every actual primitive run retains an apart lock's complete first-address
record at the same index, including all history and metadata. -/
theorem actualRun_lockLoc {m m' : Mem} {S : Prop} (hw : W.Ok m A) (hA : Acts A m)
    (hop : W.Run m m' S)
    {L : Zig.LockWord} (hap : W.ApartL L) {i : Nat} {l : ALoc} (hl : L.Loc m i l) :
    L.Loc m' i l := by
  rcases hop with ⟨hr⟩ | ⟨hr⟩ | ⟨hr⟩ | ⟨hr⟩ | hr | ⟨hr, rfl⟩ | ⟨-, hn, hr⟩
  · exact atomicLoad_lockLoc hw hr hl
  · exact atomicRmw_lockLoc hw hA hr hap hl
  · exact cmpxchg_lockLoc hw hA hr hap hl
  · exact cmpxchgWeak_lockLoc hw hA hr hap hl
  · rw [hr]
    exact hl
  · exact atomicLoad_lockLoc (L := L) hw hr hl
  · exact (atomicStoreD_block_lockLoc hw (hw.storeEnd hn) hr).2 hap hl

end Zig.Conc.Word


namespace Zig.Conc.Word

open Zig Proto

variable {n nb : Nat} {W : Word n nb} {A : ThreadId → Prop}


/-- Native framing preserves every valid apart word and its exact history.
The caller supplies native steps for all frames disjoint from the active word,
and the actual resource step supplies unchanged cells outside that word. -/
theorem preserve_apart {n' nb' : Nat} {V : Word n' nb'} {m m' : Mem}
    (hv : V.Ok m A)
    (hs : ∀ hF : Heap,
      (∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none) → FStepIn hF m m')
    (hcells : ∀ l, ¬ W.In l → m'.heap l = m.heap l)
    (hap : W.b ≠ V.b ∨ W.o + nb ≤ V.o ∨ V.o + nb' ≤ W.o) :
    V.Ok m' A ∧ V.hist m' = V.hist m := by
  have hd : ∀ l, V.In l → ¬ W.In l := fun _ => notIn_apart hap
  let hF : Heap := fun l => if V.In l then m.heap l else none
  have hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none := by
    intro x h₁ h₂
    have hn : ¬ V.In (W.b, x) := fun h => hd (W.b, x) h ⟨rfl, h₁, h₂⟩
    change (if V.In (W.b, x) then m.heap (W.b, x) else none) = none
    exact if_neg hn
  have hcover : ∀ l, V.In l → hF l ≠ none := by
    intro l hl
    change (if V.In l then m.heap l else none) ≠ none
    rw [if_pos hl]
    exact hv.cellIn hl
  have hnorm : ∀ l, V.In l →
      (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm := by
    intro l hl
    rw [hcells l (hd l hl)]
  have hs₀ := hs hF hoff
  exact ⟨hv.fstep hs₀ hcover hnorm, hist_fstep hv hs₀ hcover hnorm⟩

/-- A change of a thread's `errno` (`Mem.changeErrnoOf`) preserves every word and its history. -/
theorem Ok.changeErrnoOf {D : (VClock → Prop) → ALoc → Prop} [LocDisc D] {DV : Array Byte → Prop}
    {m : Mem} (hw : W.Ok m A D DV) (t : ThreadId) :
    W.Ok (m.changeErrnoOf t) A D DV ∧ W.hist (m.changeErrnoOf t) = W.hist m := by
  have hs : FStepIn m.heap m (m.changeErrnoOf t) := (m.changeErrnoOf_step t).1
  have hc : ∀ l, W.In l → m.heap l ≠ none := fun _ hl => hw.cellIn hl
  have hn : ∀ l, W.In l →
      ((m.changeErrnoOf t).heap l).map Cell.norm = (m.heap l).map Cell.norm := fun _ _ => by
    rw [Mem.heap_changeErrnoOf]
  exact ⟨hw.fstep hs hc hn, hist_fstep hw hs hc hn⟩

end Zig.Conc.Word


namespace Zig
namespace Conc
namespace Word
open Proto

section futex_native

variable {W : Word 32 4}

/-- A completed scheduler futex wait either consumes a pending wake or performs the actual
recorded atomic read. Only a matching value sleeps; the read preserves validity and history. -/
theorem Ok.futexWait_native [LocDisc D] {m m' : Mem} {t : ThreadId} {e : BitVec 32} {sh b : Bool}
    (hw : W.Ok m A D DV) (hc : m.current = t) (ht : t < m.threads.size)
    (hcs : m.clocks.size = m.threads.size)
    (h : ((Thread.futexWait W.ptr e sh).run m).run = some (.ok (b, m'))) :
    (m.woken.contains m.current = true ∧ b = false ∧
      m' = { m with woken := m.woken.erase m.current }) ∨
    (m.woken.contains m.current = false ∧ ∃ M, W.Ok M A D DV ∧
      M = m.futexCompare W.b W.o ∧ W.hist M = W.hist m ∧
      M.blocks = m.blocks ∧
      ((W.Holds m e ∧ b = true ∧
          m' = { M with waiters := M.waiters.push (t, m.wordKey W.b W.o sh) }) ∨
       (b = false ∧ m' = M))) := by
  rcases futexWait_eq h with hwk | ⟨hwk, bid, blk, o, v, ha, _, hv, hcase⟩
  · exact .inl hwk
  obtain ⟨blk₀, hb₀, _, _, ha₀, _⟩ := hw.access
  rw [ha₀] at ha
  cases ha
  obtain ⟨hok, hh⟩ := hw.record_native (k := .atomicRead) hc ht hcs rfl
  refine .inr ⟨hwk, m.futexCompare W.b W.o, hok.kernelCompare.1, rfl, hok.kernelCompare.2.trans hh,
    rfl, ?_⟩
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · subst hc
    exact .inl ⟨(holds_bytes hb₀).mpr hv, rfl, by rw [Mem.wordKey_of hb₀]; rfl⟩
  · exact .inr ⟨rfl, rfl⟩

/-- A futex wait at the word extends its writes (`Word.Extends`). -/
theorem Extends.futexWait [LocDisc D] {m m' : Mem} {t : ThreadId} {e : BitVec 32} {sh b : Bool}
    (hw : W.Ok m A D DV) (hc : m.current = t) (ht : t < m.threads.size)
    (hcs : m.clocks.size = m.threads.size)
    (h : ((Thread.futexWait W.ptr e sh).run m).run = some (.ok (b, m'))) : W.Extends m m' := by
  rcases hw.futexWait_native hc ht hcs h with
    ⟨-, -, rfl⟩ | ⟨-, M, -, -, hM, -, ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩
  · exact .congr rfl rfl
  · exact (Extends.of_eq hM).trans (.congr rfl rfl)
  · exact .of_eq hM

/-- A futex wake at any word extends this word's writes. -/
theorem Extends.futexWake {p : FutexKey} {k : Nat} {cs : List Nat} {t : ThreadId} {m m' : Mem}
    (h : ((Thread.futexWake p k cs).run { m with current := t }).run = some (.ok ((), m'))) :
    W.Extends m m' := by
  have hm' := Proto.modify_ok h
  subst hm'
  exact .congr rfl rfl

end futex_native

end Word
end Conc

section

open Conc Proto

namespace FLock

/-! ## A word's writes and the lock's holder

A client whose word is written only holding the lock (a condition's epoch under a semaphore,
`FCond.ld_newest`) carries in its rest that every write of the word happened before the lock's
holder (`WordHB`, `HB`). It stays over the lock's steps (`WordHB.lstep`) and over a step that keeps the
word's writes or pushes one that happened before the holder (`WordHB.step`, `HB.of_holder`); with
the lock's word invariant, a load by the holder then reads the newest write (`WordHB.last`, the
load's floor `Word.Floor`). -/

variable {γ : Type} {L : FLock γ} {n nb : Nat} {W : Word n nb} {A : ThreadId → Prop}

variable (L W) in
/-- Every write of the word `W` happened before the lock's holder, its newest release or every
thread that has not ended (`HB`). -/
def WordHB (G : ThreadId → γ) (m : Mem) : Prop :=
  ∀ k < (W.hist m).size, L.HB G m (W.hist m)[k]!.clock

theorem WordHB.claim {G : ThreadId → γ} {m : Mem} {u : ThreadId} {rec : ThreadRec}
    (h : L.WordHB W G m) : L.WordHB W G (m.claimed u rec) := fun k hk => (h k hk).claim

/-- **A load by the lock's holder reads the newest write** of the word when every write happened
before the holder: its floor (`Word.Floor`) is at the newest write. -/
theorem WordHB.last {G : ThreadId → γ} {m : Mem} (h : L.WordHB W G m)
    (hw : L.WInv (L.pl G) m) {t : ThreadId} (ht : L.ph (G t) = .holds) {i : Nat}
    (hi : i < (W.hist m).size) (hfl : Word.Floor (W.hist m) (m.clocks[t]!) i) :
    i = (W.hist m).size - 1 := by
  have hlast : (W.hist m).size - 1 < (W.hist m).size := by omega
  have := hfl _ hlast (HB.le hw (h _ hlast) (LPh.held_of_holds ht))
  omega

/-- `WordHB` stays over a step that carries `HB` (`HB.mono`) and keeps the word's writes or pushes
one that happened before the lock's holder after it. -/
theorem WordHB.step {G G' : ThreadId → γ} {m m' : Mem} (h : L.WordHB W G m)
    (hmono : ∀ c, L.HB G m c → L.HB G' m' c)
    (hh : W.hist m' = W.hist m ∨
      ∃ x : Word.Entry, W.hist m' = (W.hist m).push x ∧ L.HB G' m' x.clock) :
    L.WordHB W G' m' := by
  intro k hk
  rcases hh with hh | ⟨x, hh, hx⟩
  · rw [hh] at hk ⊢; exact hmono _ (h k hk)
  · rw [hh] at hk ⊢
    rw [Array.size_push] at hk
    by_cases hlt : k < (W.hist m).size
    · rw [Word.get_push_lt hlt]; exact hmono _ (h k hlt)
    · rw [show k = (W.hist m).size by omega, Word.get_push_eq]; exact hx

/-- `WordHB` stays over a step of the lock's code (`Fits.stable`, `HB.lstep`) at a word apart from
the lock's: it keeps the word's writes (`Word.Ok.lockStep`). -/
theorem WordHB.lstep [Word.LocDisc D] {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {q : LPh} {h : Res}
    (hE : L.WordHB W G m) (hwE : W.Ok m A D DV) (hapE : W.ApartL L.toLockWord)
    (hg : L.ph (G t) ≠ .gone) (hz : L.ph (G t) ≠ .holdsAway) (hs : L.Step t m m')
    (hrel : L.ph (G t) = .holds → q ≠ .holds → L.Before m' (m.clocks[t]!)) :
    L.WordHB W (upd G t (L.set (G t) q h)) m' :=
  hE.step (fun _ hc => hc.lstep hg hz hs hrel) (.inl (hwE.lockStep hs hapE).2)

end FLock
end
end Zig
