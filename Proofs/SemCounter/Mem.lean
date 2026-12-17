import Proofs.SemCounter.Protocol

/-!
# The memory's part of `semaphoreCounter`'s rest

The memory facts of the protocol's rest (`UM`, `Proofs/SemCounter/Protocol.lean`) over the steps of
the program: `UM` over a step of the lock's code (`UM.lstep`), a stop (`UM.atStop`), a step of a
thread on its own part or on the mutex's resource (`UM_stepIn`), and a step at one of the
condition's words (`UM_own_native`). The facts of the rest itself (the condition's words' cells,
the `SemCounter` block pinned by its extent) are the library's, for the layout `st`
(`ZigLean/Sep/Full/StructRest.lean`): `io` at 0, the mutex at 24, the condition's words at 28 and
32.
-/

namespace Zig
namespace SemCounter

open Conc Conc.Proto Full Full.FAssn

theorem ws_box {l : Zig.Loc} (h : WS.In l) : BoxW l := by
  obtain ⟨h1, h2, h3⟩ := h; exact ⟨h1, h2, by simp [WS] at h3; omega⟩

theorem we_box {l : Zig.Loc} (h : WE.In l) : BoxW l := by
  obtain ⟨h1, h2, h3⟩ := h; exact ⟨h1, by simp [WE] at h2; omega, by simp [WE] at h3; omega⟩

/-- A byte of the two words is in one of them. -/
theorem box_cases {l : Zig.Loc} (h : BoxW l) : WS.In l ∨ WE.In l := by
  obtain ⟨h1, h2, h3⟩ := h
  by_cases a : l.2 < 32
  · exact .inl ⟨h1, h2, a⟩
  · exact .inr ⟨h1, by simp [WE]; omega, by simp [WE]; omega⟩

/-! ## The lock's word and the rest -/

theorem apS : WS.ApartL L.toLockWord := .inr (.inl (by simp [WS, L, FLock.prod]))
theorem apE : WE.ApartL L.toLockWord := .inr (.inl (by simp [WE, L, FLock.prod]))

/-- A byte of the two words is not the mutex's. -/
theorem box_notL {l : Zig.Loc} (h : BoxW l) : ¬ L.In l := fun ⟨_, h2, h3⟩ => by
  obtain ⟨-, h5, -⟩ := h; simp [L, FLock.prod] at h2 h3; omega

/-- The access `e` of the mutex's word is not to `io`. -/
theorem io_notL {e : FootprintEntry} (h : e.off = L.o) : ¬ st.IoR e := fun ⟨_, _, h2⟩ => by
  simp [L, FLock.prod, st] at h h2; omega

/-- The words' cells are live. -/
theorem box_live {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : UM G rX m) {l : Zig.Loc}
    (hl : BoxW l) : m.heap l ≠ none := by
  rcases box_cases hl with h | h
  · exact hu.ws.cellIn h
  · exact hu.we.cellIn h

/-! ## `UM` over the steps -/

/-- **`UM` over a step of the lock's code** (it reads the client's places only). -/
theorem UM.lstep {G G' : ThreadId → Gh} {rX : Res} {m m' : Mem} {t : ThreadId} (hu : UM G rX m)
    (hs : L.Step t m m') (hX : xs G' = xs G) : UM G' rX m' := by
  refine ⟨by rw [hX]; unfold Shape at *; rw [hs.threads]; exact hu.shape, fun e he hr => ?_,
    hu.rest.congr fun l hl => hs.heap (box_notL hl), hu.blk.lstep rfl hs,
    (hu.ws.lockStep hs apS).1, (hu.we.lockStep hs apE).1, fun w hw => ?_⟩
  · rcases hs.fp e he with h' | ⟨-, ho', -⟩
    · rcases hu.io e h' hr with ⟨hk, h''⟩ | h''
      · exact .inl ⟨hk, hs.someLe h''⟩
      · exact .inr (hs.allLe h'')
    · exact absurd hr (io_notL ho')
  · rw [hs.key, hu.we.key_of_addrs hs.addrs]
    by_cases hl : w.2 = L.key m
    · exact .inl hl
    · exact hu.q w ((hs.waiters_mem w hl).mp hw)

/-- A stop keeps `UM`: it reads no current thread. -/
theorem UM.atStop {G : ThreadId → Gh} {rX : Res} {m : Mem} (t : ThreadId) (hu : UM G rX m) :
    UM G rX { m with current := t } :=
  have wordOk : ∀ W : Word 32 4, W.Ok m → W.Ok { m with current := t } :=
    fun _ hw => (hw.fields_native (m' := { m with current := t })
      rfl rfl rfl rfl (fun _ => VClock.le_refl _)).1
  ⟨hu.shape, hu.io, hu.rest, hu.blk, wordOk _ hu.ws, wordOk _ hu.we, hu.q⟩

/-- **`UM` over a native framed step** (`FStepIn` with `io`, the mutex's word and the condition's
words in its frame), with the words' validity after it given. -/
theorem UM_frame_native {G G' : ThreadId → Gh} {rX rX' : Res} {m m' : Mem} {hF : Heap}
    (hu : UM G rX m) (hs : FStepIn hF m m')
    (hio : ∀ x, x < 16 → hF (0, x) ≠ none)
    (hrest : st.Rest rX' m') (hbk : st.BlkOk m') (hwS : WS.Ok m') (hwE : WE.Ok m')
    (hX : xs G' = xs G) : UM G' rX' m' := by
  refine ⟨by rw [hX]; unfold Shape at *; rw [hs.threads]; exact hu.shape, fun e he hr => ?_,
    hrest, hbk, hwS, hwE, fun w hw => by
      obtain ⟨_, hb₀, -⟩ := hu.blk
      rw [hs.waiters] at hw
      rw [L.key_of_addrs hs.addrs hb₀, hu.we.key_of_addrs hs.addrs]
      exact hu.q w hw⟩
  have hro : e.off < 16 := hr.2.2
  rcases hs.fp e he with ⟨e₀, he₀, hn⟩ | ⟨-, hnt, -⟩
  · obtain ⟨-, hb, hk, ho, hl, hc⟩ := hn
    rcases hu.io e₀ he₀ ⟨hb.symm.trans hr.1, by have := hr.2.1; omega,
      show e₀.off < 16 by omega⟩ with ⟨hk', h''⟩ | h''
    · exact .inl ⟨hk.trans hk', Conc.someLe_mono hs.threads (fun u _ => hs.clock u)
        (LockWord.someLe_le hc h'')⟩
    · exact .inr (Conc.allLe_mono hs.threads (fun u _ => hs.clock u)
        fun u hu => VClock.le_trans hc (h'' u hu))
  · refine absurd ⟨e.off, Nat.le_refl _, by have := hr.2.1; omega, ?_⟩ hnt.empty
    rw [hr.1]; exact hio _ hro

/-- **A step of `t` on its own part or on the mutex's resource keeps `UM`** (an `FStepIn` that keeps
the mutex's word and the rest: `FLock.Inv.wp_liftM`, `FSem.Move.hold`), with the condition's
words' writes; the lock's invariant after it (with any ghost values `G'`) pins the
`SemCounter`. -/
theorem UM_stepIn {G G' G'' : ThreadId → Gh} {rX : Res} {m m' : Mem}
    (hu : UM G rX m)
    (hs : FStepIn (rsum (L.wordR m) rX).heap.erase m m') (hi' : L.Inv G' rX m')
    (hX : xs G'' = xs G) :
    UM G'' rX m' ∧ WS.hist m' = WS.hist m ∧ WE.hist m' = WE.hist m := by
  have hcs := StructLo.cells_same hu.blk hi' hu.rest
  have facts : ∀ (W : Word 32 4), (∀ l, W.In l → BoxW l) → W.Ok m →
      W.Ok m' ∧ W.hist m' = W.hist m := by
    intro W hW hw
    have hcover : ∀ l, W.In l → (rsum (L.wordR m) rX).heap.erase l ≠ none :=
      fun l hl => StructLo.frame_rest (StructLo.rest_W hu.rest (fun _ => box_live hu) (hW l hl))
    have hnorm : ∀ l, W.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm := by
      intro l hl
      rw [hcs l (hW l hl)]
    exact ⟨hw.fstep hs hcover hnorm, Word.hist_fstep hw hs hcover hnorm⟩
  obtain ⟨hwS, hhS⟩ := facts _ (fun _ => ws_box) hu.ws
  obtain ⟨hwE, hhE⟩ := facts _ (fun _ => we_box) hu.we
  exact ⟨UM_frame_native hu hs
    (fun x hx => StructLo.frame_rest (by simpa [FHeap.erase] using StructLo.rest_io hu.rest hx))
    (hu.rest.congr hcs) (StructLo.blk_of hi' hu.rest) hwS hwE hX, hhS, hhE⟩

/-- One of the two condition's words. -/
def Two (W : Word 32 4) : Prop := W = WS ∨ W = WE

theorem two_box {W : Word 32 4} (h : Two W) : ∀ l, W.In l → BoxW l := by
  rcases h with rfl | rfl
  · exact fun _ => ws_box
  · exact fun _ => we_box

theorem two_apart {W W' : Word 32 4} (h : Two W) (h' : Two W') :
    W' = W ∨ ∀ l, W'.In l → ¬ W.In l := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;>
    first
      | exact .inl rfl
      | exact .inr fun l ⟨_, a, b⟩ ⟨_, c, d⟩ => by simp only [WS, WE] at a b c d; omega

theorem two_b {W : Word 32 4} (h : Two W) : W.b = 0 := by
  rcases h with rfl | rfl <;> rfl

theorem two_o {W : Word 32 4} (h : Two W) : 28 ≤ W.o := by
  rcases h with rfl | rfl <;> simp [WS, WE]

theorem two_ap {W : Word 32 4} (h : Two W) : W.ApartL L.toLockWord := by
  rcases h with rfl | rfl
  · exact apS
  · exact apE

/-- The two words: the same, or apart (`FCond.MStep.word`). -/
theorem two_word {W W' : Word 32 4} (h : Two W) (h' : Two W') :
    W' = W ∨ W.b ≠ W'.b ∨ W.o + 4 ≤ W'.o ∨ W'.o + 4 ≤ W.o :=
  (two_apart h h').imp_right StructLo.apart_of

/-- An access at one of the two words is in the `SemCounter` past the mutex. -/
theorem two_fp {e : FootprintEntry} {W : Word 32 4} (hW : Two W)
    (h : e.block = W.b ∧ e.off = W.o ∧ e.len = 4) : e.block = 0 ∧ 28 ≤ e.off :=
  ⟨h.1.trans (two_b hW), h.2.1 ▸ two_o hW⟩

/-- **A step of `t` at one of the condition's words on its own part** (an `FStepIn` with the
mutex's word and the rest without `W`'s cells in its frame): `UM` with `W`'s new cells, the other
word kept. -/
theorem UM_own_native {G G' : ThreadId → Gh} {rY : Res} {m m' : Mem}
    {W : Word 32 4} (hW2 : Two W)
    (hu : UM G (rsum (W.cellsR m) rY) m)
    (hY : ∀ l, W.In l → rY.heap l = none)
    (hs : FStepIn (rsum (L.wordR m) (rsum (W.cellsR m) rY)).heap.erase m m')
    (hw' : W.Ok m') (hh : W.hist m' = W.hist m)
    (hi' : L.Inv G' (rsum (W.cellsR m') rY) m') (hX : xs G' = xs G) :
    UM G' (rsum (W.cellsR m') rY) m' ∧ WS.hist m' = WS.hist m ∧ WE.hist m' = WE.hist m := by
  have hWb := two_box hW2
  obtain ⟨rIO, hIO, hIOoff, hrX⟩ := hu.rest
  have hg : rY.gh = rIO.gh := by
    have := congrArg Res.gh hrX; simpa [cellsAt, Word.cellsR] using this
  have hbk' := StructLo.blk_ofG hi' hIO (by simp [cellsAt, Word.cellsR, hg])
  have hcs : ∀ l, BoxW l → ¬ W.In l → m'.heap l = m.heap l := by
    rintro ⟨b, x⟩ hl hw
    obtain ⟨h0, h1, h2⟩ := hl
    simp only at h0 h1 h2; subst h0
    refine StructLo.cell_eq hu.blk hbk' hi' (show x < st.size by show x < 48; omega) ?_
    have := congrFun (congrArg Res.heap hrX) (0, x)
    simp only [FHeap.union_apply] at this ⊢
    rw [cellsAt_none hw, Option.none_or] at this ⊢
    rw [this, cellsAt_of (W := st.W) (l := (0, x)) ⟨rfl, h1, h2⟩, hIOoff (0, x) ⟨rfl, h1, h2⟩,
      Option.or_none]
  have hrest := StructLo.Rest.step (S := st) hWb ⟨rIO, hIO, hIOoff, hrX⟩ rfl hY hcs
  have facts : ∀ W', Two W' → W'.Ok m' ∧ W'.hist m' = W'.hist m := by
    intro W' hW'
    rcases two_apart hW2 hW' with rfl | hap
    · exact ⟨hw', hh⟩
    · have hw : W'.Ok m := by
        rcases hW' with rfl | rfl
        · exact hu.ws
        · exact hu.we
      have hcover : ∀ l, W'.In l →
          (rsum (L.wordR m) (rsum (W.cellsR m) rY)).heap.erase l ≠ none :=
        fun l hl => StructLo.frame_rest
          (StructLo.rest_W hu.rest (fun _ => box_live hu) (two_box hW' l hl))
      have hnorm : ∀ l, W'.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm := by
        intro l hl
        rw [hcs l (two_box hW' l hl) (hap l hl)]
      exact ⟨hw.fstep hs hcover hnorm, Word.hist_fstep hw hs hcover hnorm⟩
  obtain ⟨hwS, hhS⟩ := facts _ (.inl rfl)
  obtain ⟨hwE, hhE⟩ := facts _ (.inr rfl)
  exact ⟨UM_frame_native hu hs
    (fun x hx => StructLo.frame_rest (by simpa [FHeap.erase] using StructLo.rest_io hu.rest hx))
    hrest hbk' hwS hwE hX, hhS, hhE⟩

/-! ## The threads -/

/-- The threads' shape after a step that keeps every program place. -/
theorem Shape.congr {Y Y' : ThreadId → Ph} {m m' : Mem} (h : Shape Y m)
    (hth : m'.threads = m.threads) (hY : Y' = Y) : Shape Y' m' := by
  subst hY; unfold Shape at *; rw [hth]; exact h

end SemCounter
end Zig
