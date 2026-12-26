import Proofs.Threadsync.WaitGroup.Wait
import ZigLean.ResultRun
import ZigLean.Sep.Sync.LockSteps
import ZigLean.Witness

/-!
# `main`'s read of the whole `Tally` in `waitGroup`'s protocol

After its wait (`rd`), `main` reads the whole `Tally` (`wp_read`): every other thread is `gone` for
the lock (`gone6`), so the read may span the group's state, the event, the mutex and the counter
(`FLock.Inv.loadMem`). It races with no write: each write access to the `Tally` is below `main`'s
clock, a finished task's finish clock or an `is_set` write, which are all below `main`'s clock
(`U.attr`, `U.done`). The counter holds the stores of both tasks: the read's counter is 2. The
read is of every translation's `Tally` type whose decoding reads the counter from its word at 20
(`Decodes`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace Threadsync.WG

variable {Lo : Layout} {Tgt : Type} {taskOf : Tgt → Option Ptr} [StructSite]

/-- `main` after its wait (`6 ≤ rank`): every other thread is `gone` for the lock. -/
theorem gone6 {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m)
    (h6 : 6 ≤ (G 0).2.ph.rank) (u : ThreadId) (h0 : u ≠ 0) : (G u).1.ph = .gone := by
  obtain ⟨h1, h2, -⟩ := hu.done h6
  by_cases h3 : 3 ≤ u
  · exact hu.out3 u h3
  · rcases (by unfold ThreadId at *; omega : u = 1 ∨ u = 2) with rfl | rfl
    · exact hu.lg 1 h1
    · exact hu.lg 2 h2

omit [StructSite] in
/-- At `main`'s places from `run` on (rank `≥ 3`), the threads are the shape's third case. -/
theorem shape3 {G : ThreadId → Gh} {m : Mem} (h : Shape (fun u => (G u).2) m)
    (h3 : 3 ≤ (G 0).2.ph.rank) :
    m.threads[0]? = some { spawner := 0, joined := true } ∧ m.threads.size = 3 ∧
    m.threads[1]? = some { spawner := 0, joined := decide ((G 0).2.ph = .j1) } ∧
    m.threads[2]? = some { spawner := 0, joined := false } ∧
    (G 1).2.ph.isTask = true ∧ (G 2).2.ph.isTask = true := by
  obtain ⟨h00, -, -, ⟨-, h1, -⟩ | ⟨-, h2, -⟩ | ⟨a, -, c, d, f, k, -⟩⟩ := h
  · exfalso; dsimp only at h1; omega
  · exfalso; dsimp only at h2; rw [h2] at h3; exact absurd h3 (by decide)
  · exact ⟨h00, a, f, k, c, d⟩

/-- `main` after its wait: three threads. -/
theorem size6 {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m)
    (h6 : 6 ≤ (G 0).2.ph.rank) : m.threads.size = 3 :=
  (shape3 hu.shape (by omega)).2.1

/-- `main` after its wait is the only thread of the words' live sets. -/
theorem live6 {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m)
    (h6 : 6 ≤ (G 0).2.ph.rank) (u : ThreadId) (hu3 : u < m.threads.size) (hl : ELive (G u)) :
    u = 0 := by
  rw [size6 hu h6] at hu3
  obtain ⟨h1, h2, -, -, -, hsx⟩ := hu.done h6
  have hfd : ∀ v, (v = 1 ∨ v = 2) → ¬ ELive (G v) := by
    rintro v hv (hw | ⟨hx, hS⟩)
    · have : (G v).2.ph.fd = true := by rcases hv with rfl | rfl; exact h1; exact h2
      unfold WLive at hw; rw [this] at hw; cases hw
    · rcases hx with hx | ⟨hx, hst⟩ | ⟨⟨⟩⟩
      · have := (hu.wk0 v hx).1; rcases hv with rfl | rfl <;> cases this
      · rcases hsx v hx with h | h
        · exact hS h
        · rw [h] at hst; cases hst
  rcases (by unfold ThreadId at *; omega : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl
  · rfl
  · exact absurd hl (hfd 1 (.inl rfl))
  · exact absurd hl (hfd 2 (.inr rfl))

/-- `main` after its wait, out of the lock's code: no thread holds the mutex. -/
theorem free6 {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m)
    (h6 : 6 ≤ (G 0).2.ph.rank) (hm : (G 0).1.ph = .out) : (L Lo).Free G :=
  LockWord.Free.of_held fun u => by
    by_cases h0 : u = 0
    · subst h0; show (G 0).1.ph.held = false; rw [hm]; rfl
    · show (G u).1.ph.held = false; rw [gone6 hu h6 u h0]; rfl

omit [StructSite] in
/-- **A `Tally` type** `μT` of 24 bytes (a translation's): it decodes from the values of its four
words (the group's state, the event, the mutex, the counter), and its counter `nOf` is the last
word's. -/
abbrev Decodes (μT : Type) [Enc μT] (nOf : μT → BitVec 32) : Prop :=
  ∀ {bs : Array Byte} {a : BitVec 64} {b c d : BitVec 32},
    (intOfBytes 64 (bs.extract 0 8)).run = some (.ok a) →
    (intOfBytes 32 (bs.extract 8 12)).run = some (.ok b) →
    (intOfBytes 32 (bs.extract 16 20)).run = some (.ok c) →
    (intOfBytes 32 (bs.extract 20 24)).run = some (.ok d) →
    ∃ v : μT, Enc.decode bs = pure v ∧ nOf v = d

/-- **The `Tally` decodes as a value of `μT` with the counter `n`**, for every protocol on it: no thread
holds the mutex, and the mutex's resource is the counter with the value `n`. -/
theorem tally_dec {Y : Type} {Rc : (ThreadId → Y) → FAssn} {μT : Type} [Enc μT] {nOf : μT → BitVec 32}
    (hT : Enc.size μT = 24) (dec : Decodes μT nOf) {n : Nat} {G : ThreadId → FLG × Y} {rX : Res} {m : Mem}
    (hL : (FLock.prod StructSite.b 16 Rc Lo.c Lo.c_ok).Inv G rX m)
    (hfr : (FLock.prod StructSite.b 16 Rc Lo.c Lo.c_ok).Free G)
    (hR : ∀ r, Rc (fun u => (G u).2) r → up (pts (sPtr.add 20) 4 (BitVec.ofNat 32 n)) r)
    (hwg : ∃ v, WG.Holds m v) (hev : ∃ v, EV.Holds m v) {blk : Block}
    (hb : m.blocks[StructSite.b]? = some blk) :
    ∃ v : μT, Enc.decode (blk.bytes.extract 0 (0 + Enc.size μT)) = pure v ∧ nOf v = BitVec.ofNat 32 n := by
  obtain ⟨a, ha⟩ := hwg
  rw [Word.holds_bytes (W := WG) hb] at ha
  obtain ⟨b, hb'⟩ := hev
  rw [Word.holds_bytes (W := EV) hb] at hb'
  obtain ⟨w, -, hw, hz⟩ := hL.w.word
  -- the lock is free, so its word is the integer `0`
  have hU := (FLock.prod StructSite.b 16 Rc Lo.c Lo.c_ok).word_zero.mp (by rwa [hz.mpr hfr] at hw)
  unfold LockWord.U32 curBytes at hU
  rw [show (FLock.prod StructSite.b 16 Rc Lo.c Lo.c_ok).b = StructSite.b from rfl,
    show (FLock.prod StructSite.b 16 Rc Lo.c Lo.c_ok).o = 16 from rfl, hb] at hU
  simp only [Option.map_some, Option.getD_some] at hU
  -- the counter: the free lock's resource
  obtain ⟨rL, ho, hF, hin⟩ := hL.lockResIn
  obtain ⟨A, S, K, bs, ⟨-, hbs, hdv, -⟩, hbytes⟩ :=
    FTotalTriple.up_pts_iff_bytesAt.mp (hR rL (hF hfr))
  obtain ⟨blk', hb'', hx⟩ :=
    ho.rest_bytes hbytes rfl (fun l fc h => ⟨fc, hin l fc h, rfl⟩) (by rw [hbs]; decide)
  rw [hb] at hb''; cases hb''
  have hd : (intOfBytes 32 (blk.bytes.extract 20 24)).run = some (.ok (BitVec.ofNat 32 n)) := by
    have e : blk.bytes.extract 20 24 = bs := by
      rw [← hx, hbs]; rfl
    rw [e]; exact Result.run_of_eq_pure hdv
  have e : ∀ i j, (blk.bytes.extract 0 (0 + Enc.size μT)).extract i j =
      blk.bytes.extract i (min j 24) := fun i j => by
    rw [Array.extract_extract, hT]; simp
  exact dec (a := a) (b := b) (c := BitVec.ofNat 32 0)
    (by rw [e]; exact ha) (by rw [e]; exact hb') (by rw [e]; exact hU) (by rw [e]; exact hd)

/-- `main` after its wait: the `Tally` decodes as a value of `μT`, and its counter is 2
(both tasks stored it). -/
theorem tally_val {μT : Type} [Enc μT] {nOf : μT → BitVec 32} (hT : Enc.size μT = 24)
    (dec : Decodes μT nOf) {G : ThreadId → Gh} {rX : Res} {m : Mem} (hL : (L Lo).Inv G rX m)
    (hu : U Lo G rX m) (h6 : 6 ≤ (G 0).2.ph.rank) (hm : (G 0).1.ph = .out) {blk : Block}
    (hb : m.blocks[StructSite.b]? = some blk) :
    ∃ v : μT, Enc.decode (blk.bytes.extract 0 (0 + Enc.size μT)) = pure v ∧ nOf v = 2 := by
  obtain ⟨h1, h2, -⟩ := hu.done h6
  refine tally_dec (Rc := R) (n := 2) hT dec hL (free6 hu h6 hm) (fun r hr => ?_) hu.wg.val hu.ev.val hb
  unfold R X.cnt at hr
  rwa [ite_eq_left (Ph.stored_of_fd h1), ite_eq_left (Ph.stored_of_fd h2)] at hr

/-- **`U` after `main`'s read** at the same places: the record is a read by `main`, the only
thread of the words' live sets (`live6`), and adds no write access. -/
theorem U_read {G : ThreadId → Gh} {rX : Res} {m : Mem} {o n : Nat} (hu : U Lo G rX m)
    (h6 : 6 ≤ (G 0).2.ph.rank) (hc : m.current = 0) (hcs : m.clocks.size = m.threads.size) :
    U Lo G rX (m.recordAt StructSite.b o n .read) := by
  have h0 : 0 < m.clocks.size := by rw [hcs, size6 hu h6]; decide
  have hclk := Conc.recordAt_le m StructSite.b o n .read
  obtain ⟨hwG, hhG⟩ := hu.wg.record_sole_native (b := StructSite.b) (o := o) (len := n) (k := .read)
    hc h0 (fun u hu3 h => live6 hu h6 u hu3 (.inl h)) rfl
  obtain ⟨hwE, hhE⟩ := hu.ev.record_sole_native (b := StructSite.b) (o := o) (len := n) (k := .read)
    hc h0 (fun u hu3 h => live6 hu h6 u hu3 h) rfl
  refine hu.congrX (fun _ => rfl) hhG hhE hclk rfl (hu.rest.congr fun _ _ => rfl) hu.blk hwG hwE
    (hu.einv.frame (t := 0) (fun _ _ => rfl) rfl rfl hhE rfl hclk (Nat.le_refl _) id id
      (hu.einv.fresh.of_eq rfl (Nat.le_refl _)) rfl rfl)
    (fun u h => hu.lg u h) hu.out3 (fun e he _ hk _ _ => ?_) hu.q
  simp only [Mem.recordAt, Array.mem_push] at he
  rcases he with he | rfl
  · exact .inl ⟨e, he, .refl e⟩
  · simp [AccessKind.isWrite] at hk

/-- The `Tally`'s bytes are live (`st.BlkOk`). -/
theorem heap0 {m : Mem} (hb : st.BlkOk m) {x : Nat} (hx : x < 24) :
    m.heap (StructSite.b, x) ≠ none := by
  obtain ⟨blk, h1, hl, hsz, hk⟩ := hb
  change blk.bytes.size = 24 at hsz
  rw [Mem.heap_of (b := StructSite.b) h1, dif_pos ⟨hl, by omega, by rw [hk]; exact Nat.zero_le _⟩]
  simp

/-- **`main`'s read of the whole `Tally`** at `rd` (`FLock.Fits.wp_loadWith`, `FLock.Inv.loadMem`):
it reads the `Tally` with the counter 2 and goes to `rdd`. Every other thread is `gone` for the
lock; the read races with no write (`U.attr`: each write access is below `main`'s clock, a
finished task's finish clock or an `is_set` write, all below `main`'s clock by `U.done`). -/
theorem wp_read {μT : Type} [Enc μT] {nOf : μT → BitVec 32} (hT : Enc.size μT = 24)
    (dec : Decodes μT nOf) {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res} {w : Bool}
    (hi : (proto Lo taskOf).inv (upd G 0 (gO rM { ph := .rd, wk := w })) m) (hc : m.current = 0)
    {Q : μT → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ v m', nOf v = 2 → m'.current = 0 →
      (proto Lo taskOf).inv (upd G 0 (gO rM { ph := .rdd, wk := w })) m' → Q v G m' d) :
    (proto Lo taskOf).WP 0 (ConcM.liftMem (load μT 8 sPtr) : ConcM Tgt μT) Q G m d := by
  obtain ⟨rX, hL, hu⟩ := id hi
  have hg0 : upd G 0 (gO rM { ph := .rd, wk := w }) 0 = gO rM { ph := .rd, wk := w } :=
    upd_self _ _ _
  have h6 : 6 ≤ (upd G 0 (gO rM { ph := .rd, wk := w }) 0).2.ph.rank := by
    rw [hg0]; show 6 ≤ Ph.rd.rank; decide
  have hm : (upd G 0 (gO rM { ph := .rd, wk := w }) 0).1.ph = .out := by rw [hg0]; rfl
  obtain ⟨blk, hb, hl, hsz, hk⟩ := hu.blk
  obtain ⟨v, hdec, hv2⟩ := tally_val hT dec hL hu h6 hm hb
  have e24 : sPtr.off.toNat + Enc.size μT = 24 := by rw [hT]; rfl
  refine fitsL.wp_loadWith (b := StructSite.b) (o := 0) (n := Enc.size μT) (v := v)
    (fun rX' hL' hU' _ => ?_) (fun rX' hU' _ _ hcs => U_read hU' h6 hc hcs) hi hc
    (by rw [hg0]; show LPh.out ≠ LPh.gone; decide) fun m' hc' _ hi' => h v m' hv2 hc' ?_
  · -- the load: the bytes of the complete rest, no race
    obtain ⟨blk', hb', -, -, ha, hK, -⟩ := hU'.wg.blk
    cases hb.symm.trans hb'
    refine hL'.loadMem (p := sPtr) (blk := blk) rfl (Int.le_refl _) (by rw [hT]; decide) hb hl
      (by rw [hsz]; exact Nat.le_of_eq e24) (by rw [hk]; exact Nat.zero_le _) hdec ha hK
      (fun rL hF _ _ _ x _ hx => ?_) hc (by rw [hg0]; show LPh.out ≠ LPh.gone; decide)
      (fun u _ h0 => gone6 hU' h6 u h0) ?_
    · rw [e24] at hx
      by_cases h16 : x < 16
      · obtain ⟨rB, -, -, rfl⟩ := hU'.rest
        refine rsum_heap_ne_r (rsum_heap_ne_r (rsum_heap_ne_l ?_))
        rw [cellsAt_of (W := st.W) ⟨rfl, h16⟩]
        simpa using heap0 hU'.blk hx
      by_cases h20' : x < 20
      · exact rsum_heap_ne_l ((L Lo).wordR_some hL'.w.blk
          ((L Lo).in_iff.mpr ⟨rfl, by show 16 ≤ x; omega, by show x < 20; omega⟩))
      · have hR := hF (free6 hU' h6 hm)
        change up (pts (sPtr.add 20) 4 _) rL at hR
        obtain ⟨_, _, _, bs, ⟨-, hbs, -, -⟩, hbytes⟩ := FTotalTriple.up_pts_iff_bytesAt.mp hR
        refine rsum_heap_ne_r (rsum_heap_ne_l
          ((up_bytesAt_some hbytes rfl (StructSite.b, x)).mpr ⟨rfl, ?_, ?_⟩))
        · show 20 ≤ x; omega
        · rw [hbs]; show x < 20 + 4; omega
    · -- no race: each write access is below `main`'s clock
      refine noRace_of_pos fun e he hb0 hl0 _ h2 => ?_
      cases hw : e.kind.isWrite
      · exact .inr (by unfold racePair; rw [hw]; rfl)
      · left; rw [hc]
        obtain ⟨d1, d2, c1, c2, cj, -⟩ := hU'.done h6
        rcases hU'.attr e he hb0 hw hl0 (by rw [e24] at h2; exact h2) with
          h' | ⟨u, hu12, h'⟩ | ⟨j, hj, hs, h'⟩
        · exact h'
        · rcases hu12 with rfl | rfl
          · unfold bnd at h'; rw [if_pos d1] at h'; exact VClock.le_trans h' c1
          · unfold bnd at h'; rw [if_pos d2] at h'; exact VClock.le_trans h' c2
        · exact VClock.le_trans h' (cj j hj hs)
  · -- `main` to `rdd`
    refine inv_main0 hi' rfl rfl rfl rfl rfl (by simp [wgv, Ph.wa]) rfl
      (fun h => absurd h (by show ¬ Ph.rd.rank ≤ 1; decide)) (fun h => by cases h)
      (fun _ => ⟨by show 3 ≤ Ph.rdd.rank; decide, by show Ph.rd = Ph.j1 ↔ Ph.rdd = Ph.j1; decide⟩)
      fun _ => ?_
    obtain ⟨rX'', -, hu''⟩ := id hi'
    obtain ⟨a, b, c, d', f, k⟩ := hu''.done h6
    rw [upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0)] at a c
    rw [upd_ne _ _ (by decide : (2 : ThreadId) ≠ 0)] at b d'
    refine ⟨a, b, c, d', f, fun u hu0 hx => ?_⟩
    have := k u (by rw [upd_ne _ _ hu0]; exact hx)
    rwa [upd_ne _ _ hu0] at this

end Threadsync.WG
