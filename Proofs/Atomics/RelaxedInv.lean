import Proofs.Atomics.MessagePassingInv
import ZigLean.Sep.Full.AutoWP

/-!
# Relaxed message passing over all schedules, for every translation: a relaxed flag passes no message

`mpRelaxed` is `mpRelAcq` (`Proofs/Atomics/MessagePassingInv.lean`) with `.monotonic` (relaxed)
atomics. A relaxed load does not join the writer's clock into `main`'s clock. So when `main`
reads 1 and then reads `data`, the writer's write of `data` is concurrent with the read: a data
race (`.illegal`). Every run that gives a result gives 0 (`run_spec`). The proof is in
partial correctness (`Proto.strict` is `false`): a run with the race gives an error. The walks
and the result are stated once, over the code structure `MPCode Tgt .relaxed .relaxed`
(`Proofs/Atomics/MPCode.lean`); this module names no translation. Each translation's instance
and its listed theorem are in `Proofs/Atomics/Relaxed.lean` (the public one) and
`Proofs/Atomics/RelaxedCases.lean` (the golden cases). `fsym` walks the writer and `main`
(`dispatch_spec`, `main_spec`) with the protocol's stop rules and its step facts below.

**Why** (`Inv`): until the join, `main`'s clock has 0 at the writer's component (no acquire),
and the writer's clock at `main`'s component is not above `main`'s own (`view`). Each entry of
the writer has at least 1 at its own component (`wr`). A read of 1 means that the writer has
written `data` (`WrEntry`).
-/

open Zig Zig.Conc Zig.Conc.Proto Atomics Atomics.MP

namespace Atomics.MPR

variable {Tgt : Type}

/-- The writer's write of `data` is in the footprint. -/
def WrEntry (m : Mem) : Prop :=
  ∃ e ∈ m.footprint, e.tid = 1 ∧ e.block = 0 ∧ e.off = 0 ∧ e.len = 4 ∧ e.kind = .write

/-- The flag's atomic location: its newest message has the block's bytes, and each plain write
to the flag happened before it; the first message (0), then the writer's message (1). -/
def FlagLoc (G : ThreadId → Gh) (m : Mem) (l : ALoc) : Prop :=
  l.block = 1 ∧ l.off = 0 ∧ l.len = 4 ∧ ALoc.lastBytes l = curBytes m 1 0 4 ∧
  PlainLe m 1 0 4 l.lastClock ∧
  ((∃ m0, l.msgs = #[m0] ∧ Val m0 0) ∨ (∃ m0 m1, l.msgs = #[m0, m1] ∧ Val m0 0 ∧ Val m1 1 ∧ G 1 = .fin))

/-- No atomic location yet (the flag holds 0), or the flag's. -/
def FlagOk (G : ThreadId → Gh) (m : Mem) : Prop :=
  (m.atomics = #[] ∧ U32At m 1 0) ∨ ∃ l, m.atomics = #[l] ∧ FlagLoc G m l

/-- The invariant (see the module doc). -/
structure Inv (G : ThreadId → Gh) (m : Mem) : Prop where
  thr : ThrOk G m
  /-- `data` (block 0) and the context (block 2) are stack blocks: a read of them is recorded. -/
  blks : BlkAt m 0 4 4 ∧ BlkAt m 2 16 8
  ctx : curBytes m 2 0 8 = Enc.encode dPtr ∧ curBytes m 2 8 8 = Enc.encode fPtr
  flag : FlagOk G m
  wrote : (G 1 = .wrote ∨ G 1 = .fin) → WrEntry m
  view : (m.clocks[0]!).get 1 = 0 ∧ (m.threads.size = 2 → (m.clocks[1]!).get 0 ≤ (m.clocks[0]!).get 0)
  wr : ∀ e ∈ m.footprint, e.tid = 1 → 1 ≤ e.clock.get 1 ∧ e.clock.get 0 ≤ (m.clocks[1]!).get 0
  /-- Each plain write to the flag happened before every thread. -/
  pw : ∀ e ∈ m.footprint, plainHit 1 0 4 e = true → ∀ u < m.threads.size,
    VClock.le e.clock (m.clocks[u]!) = true

/-- The protocol, in partial correctness, over the reader `wOf` of the writer's spawn target: the
writer starts on the `MpCtx`. -/
def proto (wOf : Tgt → Option Ptr) : Proto Tgt Gh where
  inv := Inv
  init tgt g := wOf tgt = some cPtr ∧ g = .start
  fin g := g = .fin
  joins g := g = .joins

/-- `main`'s post: the result is 0. -/
def QM : Except ErrName (BitVec 32) → (ThreadId → Gh) → Mem → Nat → Prop := fun v _ _ _ => v = .ok 0

/-! ## Frame -/

/-- The invariant depends only on the threads, the clocks, the blocks, the atomic locations and
the footprint (it grows). -/
theorem Inv.congr {G : ThreadId → Gh} {m m' : Mem} (hi : Inv G m) (ht : m'.threads = m.threads)
    (hc : m'.clocks = m.clocks) (hb : m'.blocks = m.blocks) (ha : m'.atomics = m.atomics)
    (hf : ∀ e ∈ m.footprint, e ∈ m'.footprint)
    (hf' : ∀ e ∈ m'.footprint, e.tid = 1 → e ∈ m.footprint)
    (hf1 : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ plainHit 1 0 4 e = false) : Inv G m' where
  thr := by unfold ThrOk; rw [ht, hc]; exact hi.thr
  blks := by unfold BlkAt; rw [hb]; exact hi.blks
  ctx := by rw [curBytes_congr hb, curBytes_congr hb]; exact hi.ctx
  flag := by
    rcases hi.flag with ⟨ha', hu⟩ | ⟨l, ha', hlb, hlo, hll, hlast, hpl, hms⟩
    · exact .inl ⟨by rw [ha]; exact ha', by unfold U32At; rw [curBytes_congr hb]; exact hu⟩
    · exact .inr ⟨l, by rw [ha]; exact ha', hlb, hlo, hll, by rw [curBytes_congr hb]; exact hlast,
        hpl.of_fp hf1, hms⟩
  wrote := fun h => by
    obtain ⟨e, he, h1⟩ := hi.wrote h
    exact ⟨e, hf e he, h1⟩
  view := by rw [ht, hc]; exact hi.view
  wr := fun e he ht1 => by rw [hc]; exact hi.wr e (hf' e he ht1) ht1
  pw := fun e he hh u hu => by
    rcases hf1 e he with he | hn
    · rw [hc]; exact hi.pw e he hh u (by rw [← ht]; exact hu)
    · rw [hn] at hh; cases hh

/-- The clock of thread `u` after a record by the current thread. -/
theorem record_clock (m : Mem) (b o len : Nat) (k : AccessKind) (u : Nat)
    (hcs : m.current < m.clocks.size) :
    (m.recordAt b o len k).clocks[u]! =
      if u = m.current then VClock.bump (m.clocks[m.current]!) m.current else m.clocks[u]! := by
  simp only [Mem.recordAt]
  rw [getElem!_set!_ite]
  by_cases h : u = m.current <;> simp [h, hcs]

/-- An access by `main` (thread 0) or the writer (thread 1). -/
theorem Inv.record {G : ThreadId → Gh} {m : Mem} {b o len : Nat} {k : AccessKind} (hi : Inv G m)
    (ht : m.current = 0 ∨ m.current = 1) (hcs : m.current < m.clocks.size)
    (hn1 : b = 1 → k ≠ .write) :
    Inv G (m.recordAt b o len k) := by
  have hle : ∀ (c : VClock) (t i : ThreadId), c.get i ≤ (VClock.bump c t).get i :=
    fun c t i => VClock.le_iff.mp (VClock.le_bump c t) i
  have hfp : ∀ e ∈ (m.recordAt b o len k).footprint, e ∈ m.footprint ∨ e.tid = m.current := by
    intro e he
    simp only [Mem.recordAt, Array.mem_push] at he
    rcases he with he | rfl
    · exact .inl he
    · exact .inr rfl
  have hthr : ThrOk G (m.recordAt b o len k) := by
    unfold ThrOk; simp only [Mem.recordAt, Array.size_set!]; exact hi.thr
  have hwr : (G 1 = .wrote ∨ G 1 = .fin) → WrEntry (m.recordAt b o len k) := fun h => by
    obtain ⟨e, he, h1⟩ := hi.wrote h
    exact ⟨e, by simp [Mem.recordAt, he], h1⟩
  have hpf : ∀ e ∈ (m.recordAt b o len k).footprint, e ∈ m.footprint ∨ plainHit 1 0 4 e = false := by
    intro e he
    simp only [Mem.recordAt, Array.mem_push] at he
    rcases he with he | rfl
    · exact .inl he
    · exact .inr (plainHit_false_of hn1)
  have hflag : FlagOk G (m.recordAt b o len k) := by
    rcases hi.flag with h | ⟨l, ha, hlb, hlo, hll, hlast, hpl, hms⟩
    · exact .inl h
    · exact .inr ⟨l, ha, hlb, hlo, hll, hlast, hpl.of_fp hpf, hms⟩
  have hpw : ∀ e ∈ (m.recordAt b o len k).footprint, plainHit 1 0 4 e = true →
      ∀ u < (m.recordAt b o len k).threads.size,
        VClock.le e.clock ((m.recordAt b o len k).clocks[u]!) = true := by
    intro e he hh u hu
    rcases hpf e he with he | hn
    · refine VClock.le_trans (hi.pw e he hh u hu) ?_
      rw [record_clock _ _ _ _ _ _ hcs]
      split
      · rename_i h; rw [h]; exact VClock.le_bump _ _
      · exact VClock.le_refl _
    · rw [hn] at hh; cases hh
  rcases ht with ht | ht
  · have h0 : (m.recordAt b o len k).clocks[0]! = VClock.bump (m.clocks[0]!) 0 := by
      rw [record_clock _ _ _ _ _ _ hcs, ht]; simp
    have h1 : (m.recordAt b o len k).clocks[1]! = m.clocks[1]! := by
      rw [record_clock _ _ _ _ _ _ hcs, ht]; simp
    refine {
      thr := hthr, blks := hi.blks, ctx := hi.ctx, flag := hflag, wrote := hwr, view := ⟨?_, fun hs => ?_⟩
      wr := fun e he ht1 => ?_, pw := hpw }
    · rw [h0, VClock.get_bump_ne _ _ _ (by decide)]; exact hi.view.1
    · rw [h0, h1]; exact Nat.le_trans (hi.view.2 hs) (hle _ _ _)
    · rw [h1]
      rcases hfp e he with he | he
      · exact hi.wr e he ht1
      · rw [ht] at he; rw [he] at ht1; cases ht1
  · have h0 : (m.recordAt b o len k).clocks[0]! = m.clocks[0]! := by
      rw [record_clock _ _ _ _ _ _ hcs, ht]; simp
    have h1 : (m.recordAt b o len k).clocks[1]! = VClock.bump (m.clocks[1]!) 1 := by
      rw [record_clock _ _ _ _ _ _ hcs, ht]; simp
    refine {
      thr := hthr, blks := hi.blks, ctx := hi.ctx, flag := hflag, wrote := hwr, view := ⟨?_, fun hs => ?_⟩
      wr := fun e he ht1 => ?_, pw := hpw }
    · rw [h0]; exact hi.view.1
    · rw [h0, h1, VClock.get_bump_ne _ _ _ (by decide)]; exact hi.view.2 hs
    · rw [h1, VClock.get_bump_ne _ _ _ (by decide)]
      simp only [Mem.recordAt, Array.mem_push] at he
      rcases he with he | rfl
      · exact hi.wr e he ht1
      · refine ⟨?_, ?_⟩
        · show 1 ≤ (VClock.bump (m.clocks[m.current]!) m.current).get 1
          rw [ht, VClock.get_bump_self]; exact Nat.le_add_left _ _
        · show (VClock.bump (m.clocks[m.current]!) m.current).get 0 ≤ _
          rw [ht, VClock.get_bump_ne _ _ _ (by decide)]
          exact Nat.le_refl _

/-- A write of `bs` to block 0 keeps the invariant (while the writer is not at `fin`). -/
theorem Inv.write0 {G : ThreadId → Gh} {m : Mem} {blk : Block} {o : Nat} {bs : Array Byte}
    (hi : Inv G m) (hb : m.blocks[0]? = some blk) (hfit : o + bs.size ≤ blk.bytes.size) :
    Inv G (m.write 0 blk o bs) where
  thr := hi.thr
  blks := ⟨BlkAt.write hb hfit hi.blks.1, BlkAt.write hb hfit hi.blks.2⟩
  ctx := by
    rw [curBytes_write_other hb hfit (.inl (by decide)), curBytes_write_other hb hfit (.inl (by decide))]
    exact hi.ctx
  flag := by
    rcases hi.flag with ⟨ha, hu⟩ | ⟨l, ha, hlb, hlo, hll, hlast, hpl, hms⟩
    · exact .inl ⟨ha, by unfold U32At; rw [curBytes_write_other hb hfit (.inl (by decide))]; exact hu⟩
    · exact .inr ⟨l, ha, hlb, hlo, hll, by
        rw [curBytes_write_other hb hfit (.inl (by decide))]; exact hlast, hpl, hms⟩
  wrote := hi.wrote
  view := hi.view
  wr := hi.wr
  pw := hi.pw

/-! ## The writer -/

/-- A read of a pointer of the `MpCtx` (block 2, bytes `o..o+8`). -/
theorem step_ctx {G : ThreadId → Gh} {m m' : Mem} {o : Nat} {q q₀ : Ptr} (hi : Inv G m)
    (ht : m.current = 0 ∨ m.current = 1) (hcs : m.current < m.clocks.size)
    (hq : curBytes m 2 o 8 = Enc.encode q₀)
    (h : ((load Ptr 8 ⟨some 2, (o : Int)⟩).run m).run = some (.ok (q, m'))) :
    q = q₀ ∧ m' = m.recordAt 2 o 8 .read ∧ Inv G m' := by
  obtain ⟨b, blk, o', hacc, -, hdec, rfl⟩ := load_ok h
  obtain ⟨hpb, hblk, -, -, -, -, ho⟩ := access_eq hacc
  cases hpb
  rw [Mem.readAt_of_ne (hi.blks.2.kind_ne hblk)]
  simp only [Int.toNat_natCast] at ho
  rw [ho] at hdec
  have hx : blk.bytes.extract o (o + Enc.size Ptr) = Enc.encode q₀ := by
    have := hq; unfold curBytes at this; rw [hblk] at this; exact this
  rw [hx, decodeLoad_of_decode (LawfulEnc.decode_encode _)] at hdec
  simp only [pure, ExceptT.pure, ExceptT.mk, ExceptT.run, Option.some.injEq, Except.ok.injEq] at hdec
  rw [ho]
  exact ⟨hdec.symm, rfl, hi.record ht hcs (by decide)⟩

/-! The writer's steps as facts of their runs (`fsym [step_ctxD, …]`, `wpRunFacts`): each takes
the invariant and the writer's place (`m.current = 1`, its clock) as hypotheses of the walk and
gives them for the next step. -/

/-- The writer's read of `data`'s pointer from its `MpCtx` (`step_ctx` at offset 0). -/
theorem step_ctxD {G : ThreadId → Gh} {m m' : Mem} {q : Ptr} (hi : Inv G m) (hc : m.current = 1)
    (hcs : 1 < m.clocks.size) (h : ((load Ptr 8 cPtr).run m).run = some (.ok (q, m'))) :
    q = dPtr ∧ m'.current = 1 ∧ 1 < m'.clocks.size ∧ Inv G m' := by
  obtain ⟨rfl, rfl, hi'⟩ := step_ctx (o := 0) hi (.inr hc) (by rw [hc]; exact hcs) hi.ctx.1 h
  exact ⟨rfl, hc, by simpa [Mem.recordAt] using hcs, hi'⟩

/-- The writer's read of `flag`'s pointer from its `MpCtx` (`step_ctx` at offset 8). -/
theorem step_ctxF {G : ThreadId → Gh} {m m' : Mem} {q : Ptr} (hi : Inv G m) (hc : m.current = 1)
    (hcs : 1 < m.clocks.size) (h : ((load Ptr 8 (cPtr.add 8)).run m).run = some (.ok (q, m'))) :
    q = fPtr ∧ m'.current = 1 ∧ 1 < m'.clocks.size ∧ Inv G m' := by
  obtain ⟨rfl, rfl, hi'⟩ := step_ctx (o := 8) hi (.inr hc) (by rw [hc]; exact hcs) hi.ctx.2 h
  exact ⟨rfl, hc, by simpa [Mem.recordAt] using hcs, hi'⟩

/-- `&ctx.flag` points into the `MpCtx` (block 2) at offset 8. -/
theorem cPtr8_block : (cPtr.add 8).block = some 2 := rfl

/-- `&ctx.flag` is at offset 8 of the `MpCtx`. -/
theorem cPtr8_off : (cPtr.add 8).off = 8 := rfl

/-- A field pointer that formed is the projection (the value of a `ptrProject` step's run).
Workaround (engine ledger wp-raw-walk-facts): the library's `ptrProject_runFacts` gives only
the memory. -/
theorem ptrProject_val {m m' : Mem} {p q : Ptr} {f : Ptr → Ptr}
    (h : ((ptrProject p f).run m).run = some (.ok (q, m'))) : q = f p := by
  simp only [ptrProject, StateT.run] at h
  split at h
  · simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at h; exact h.1.symm
  · simp [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, ExceptT.run] at h

/-- The writer's write of a `u32` to `data`: the writer goes from `start` to `wrote`. -/
theorem step_data {G : ThreadId → Gh} {m m' : Mem} {v : BitVec 32} {x : Unit} (hi : Inv G m)
    (hg : G 1 = .start) (hc : m.current = 1) (hcs : 1 < m.clocks.size)
    (h : ((store (α := BitVec 32) 4 dPtr v).run m).run = some (.ok (x, m'))) :
    m'.current = 1 ∧ 1 < m'.clocks.size ∧ Inv (upd G 1 .wrote) m' := by
  cases x
  obtain ⟨b, blk, o, hacc, -, rfl⟩ := store_ok h
  obtain ⟨hpb, hblk, -, -, hfit, -, ho⟩ := access_eq hacc
  cases hpb
  simp only [dPtr, Int.toNat_zero] at ho hfit
  subst ho
  have hir := hi.record (b := 0) (o := 0) (len := (Enc.encode v).size) (k := .write)
    (.inr hc) (by rw [hc]; exact hcs) (by decide)
  have hb : (m.recordAt 0 0 (Enc.encode v).size .write).blocks[0]? = some blk := hblk
  have hiw := hir.write0 hb (o := 0) (bs := Enc.encode v) (by omega)
  refine ⟨hc, by simpa [Mem.write, Mem.recordAt] using hcs, ?_⟩
  exact {
    thr := thr_upd hiw.thr rfl rfl (.inr ⟨rfl, .inl hg, .inr (.inl rfl)⟩)
    blks := hiw.blks
    ctx := hiw.ctx
    flag := by
      rcases hiw.flag with h | ⟨l, ha, hlb, hlo, hll, hlast, hpl, h1 | ⟨-, -, -, -, -, hfin⟩⟩
      · exact .inl h
      · exact .inr ⟨l, ha, hlb, hlo, hll, hlast, hpl, .inl h1⟩
      · rw [hg] at hfin; cases hfin
    wrote := fun _ => ⟨{
        tid := m.current, clock := VClock.bump (m.clocks[m.current]!) m.current
        block := 0, off := 0, len := (Enc.encode v).size, kind := .write },
      by simp [Mem.write, Mem.recordAt], hc, rfl, rfl, size_encode_u32 _, rfl⟩
    view := hiw.view
    wr := hiw.wr
    pw := hiw.pw }

/-- The writer's message at the flag (1, after the first message): the writer ends. -/
theorem Inv.pushFlag {G : ThreadId → Gh} {M : Mem} {l : ALoc} {m0 msg : Msg} {blk : Block}
    (hi : Inv G M) (hg : G 1 = .wrote) (ha : M.atomics = #[l]) (hms : l.msgs = #[m0])
    (hb : M.blocks[1]? = some blk) (hfit : 0 + msg.bytes.size ≤ blk.bytes.size)
    (hbs : msg.bytes.size = 4) (hv : Val msg 1) (hpl : PlainLe M 1 0 4 msg.clock) :
    Inv (upd G 1 .fin) { M.write 1 blk 0 msg.bytes with atomics := #[{ l with msgs := #[m0, msg] }] } := by
  obtain ⟨l', ha', hlb, hlo, hll, -, -, h1⟩ : ∃ l', M.atomics = #[l'] ∧ FlagLoc G M l' := by
    rcases hi.flag with ⟨ha', -⟩ | h
    · rw [ha] at ha'; simp at ha'
    · exact h
  rw [ha] at ha'
  have hl : l = l' := by simpa using ha'
  subst hl
  have h0 : Val m0 0 := by
    rcases h1 with ⟨m0', hm, hv0⟩ | ⟨-, -, -, -, -, hfin⟩
    · rw [hms] at hm
      have : m0 = m0' := by simpa using hm
      subst this; exact hv0
    · rw [hg] at hfin; cases hfin
  have hcN : ∀ b o len, curBytes { M.write 1 blk 0 msg.bytes with
      atomics := #[{ l with msgs := #[m0, msg] }] } b o len = curBytes (M.write 1 blk 0 msg.bytes) b o len :=
    fun _ _ _ => rfl
  have hlast : ALoc.lastBytes { l with msgs := #[m0, msg] } = curBytes (M.write 1 blk 0 msg.bytes) 1 0 4 := by
    have := curBytes_write_same hb hfit
    rw [hbs] at this
    rw [this]; rfl
  exact {
    thr := thr_upd hi.thr rfl rfl (.inr ⟨rfl, .inr (.inl hg), .inr (.inr rfl)⟩)
    blks := ⟨BlkAt.write hb hfit hi.blks.1, BlkAt.write hb hfit hi.blks.2⟩
    ctx := by
      rw [hcN, hcN, curBytes_write_other hb hfit (.inl (by decide)),
        curBytes_write_other hb hfit (.inl (by decide))]
      exact hi.ctx
    flag := .inr ⟨_, rfl, hlb, hlo, hll, by rw [hcN]; exact hlast,
      fun e he hh => by simpa [ALoc.lastClock] using hpl e he hh,
      .inr ⟨m0, msg, rfl, h0, hv, upd_self _ _ _⟩⟩
    wrote := fun _ => hi.wrote (.inl hg)
    view := hi.view
    wr := hi.wr
    pw := hi.pw }

/-- The flag is a word with one atomic location. -/
theorem flag_single {G : ThreadId → Gh} {m : Mem} (hf : FlagOk G m) : SingleLoc m 1 0 4 := by
  rcases hf with ⟨ha, -⟩ | ⟨l, ha, hlb, hlo, hll, hlast, hpl, -⟩
  · exact .inl ha
  · exact .inr ⟨l, ha, hlb, hlo, hll, hlast, hpl⟩

/-- The flag's location at an atomic op (`locIdx 1 0 4`): location 0, with the flag's messages;
the op changes only `atomics` and `nextMsg`. -/
theorem loc_flag {G : ThreadId → Gh} {m m₁ : Mem} {li : Nat} (hf : FlagOk G m)
    (h : ((locIdx 1 0 4).run m).run = some (.ok (li, m₁))) :
    li = 0 ∧ ∃ l k, FlagLoc G m l ∧ m₁ = { m with atomics := #[l], nextMsg := k } := by
  obtain ⟨rfl, l, k, rfl, ⟨ha, rfl⟩ | ha⟩ := locIdx_single (flag_single hf) h
  · rcases hf with ⟨-, hu⟩ | ⟨l, ha', -⟩
    · refine ⟨rfl, firstLoc m 1 0 4, k, ⟨rfl, rfl, rfl, rfl, fun e he hh => ?_,
        .inl ⟨firstMsg m 1 0 4, rfl, hu⟩⟩, rfl⟩
      simpa [ALoc.lastClock, firstLoc, firstMsg] using plainLe_plainClock m 1 0 4 e he hh
    · rw [ha] at ha'; simp at ha'
  · rcases hf with ⟨ha', -⟩ | ⟨l', ha', hfl⟩
    · rw [ha] at ha'; simp at ha'
    · rw [ha] at ha'
      have : l = l' := by simpa using ha'
      subst this
      exact ⟨rfl, l, k, hfl, rfl⟩

/-- The writer's relaxed store of 1 to the flag: the writer ends. -/
theorem step_flag {G : ThreadId → Gh} {m m' : Mem} {c : Nat} (hi : Inv G m) (hg : G 1 = .wrote)
    (hc : m.current = 1) (hcs : m.current < m.clocks.size)
    (h : ((atomicStoreAt c .relaxed 4 fPtr (1 : BitVec 32)).run m).run = some (.ok ((), m'))) :
    m'.threads = m.threads ∧ Inv (upd G 1 .fin) m' := by
  obtain ⟨b, blk, o, li, m₁, slot, hacc, -, hl, hs, rfl⟩ := atomicStoreAt_ok h
  obtain ⟨hpb, hblk, -, -, hfit, -, ho⟩ := access_eq (accessW_pure hacc).1
  cases hpb
  simp only [fPtr, Int.toNat_zero] at ho hfit
  subst ho
  have h4 : intSize 32 = 4 := by decide
  rw [h4] at hfit
  have hfit' : 0 + (padTo (intSize 32) (intBytes (1 : BitVec 32))).size ≤ blk.bytes.size := by
    have hbs : (padTo (intSize 32) (intBytes (1 : BitVec 32))).size = 4 :=
      LawfulEnc.size_encode (α := BitVec 32) 1
    rw [hbs]; omega
  have hir := hi.record (b := 1) (o := 0) (len := intSize 32) (k := .atomicWrite) (.inr hc) hcs
    (by decide)
  have hbr : (m.recordAt 1 0 (intSize 32) .atomicWrite).blocks[1]? = some blk := hblk
  have hthr : (m.recordAt 1 0 (intSize 32) .atomicWrite).threads = m.threads := rfl
  have hcur : (m.recordAt 1 0 (intSize 32) .atomicWrite).current = 1 := hc
  generalize m.recordAt 1 0 (intSize 32) .atomicWrite = mr at hir hl hbr hthr hcur
  obtain ⟨rfl, l, k, hfl, rfl⟩ := loc_flag hir.flag hl
  obtain ⟨hlb, hlo, hll, hlast, hpl, ⟨m0, hms, h0⟩ | ⟨-, -, -, -, -, hfin⟩⟩ := hfl
  · have hl0 : ({ mr with atomics := #[l], nextMsg := k } : Mem).atomics[0]! = l := rfl
    obtain ⟨hf1, hs1⟩ := writeSlots_bounds hs
    rw [hl0, hms] at hs1
    have hslot : slot = (({ mr with atomics := #[l], nextMsg := k } : Mem).atomics[0]!).msgs.size := by
      rw [hl0, hms]; simp at hs1 ⊢; omega
    have hbM : ({ mr with atomics := #[l], nextMsg := k } : Mem).blocks[
        (({ mr with atomics := #[l], nextMsg := k } : Mem).atomics[0]!).block]? = some blk := by
      rw [hl0, hlb]; exact hbr
    have hiM : Inv G { mr with atomics := #[l], nextMsg := k } :=
      { hir with flag := .inr ⟨l, rfl, hlb, hlo, hll, hlast, hpl, .inl ⟨m0, hms, h0⟩⟩ }
    have hplM : PlainLe { mr with atomics := #[l], nextMsg := k } 1 0 4
        (storeMsg { mr with atomics := #[l], nextMsg := k } .relaxed (1 : BitVec 32)).clock := by
      intro e he hh
      show VClock.le e.clock (mr.clocks[mr.current]!) = true
      rw [hcur]
      exact hir.pw e he hh 1 (by rw [(thr_of hir.thr (.inr (.inr (.inr (.inl hg))))).1]; decide)
    have hiN := hiM.pushFlag hg rfl hms hbr (msg := storeMsg { mr with atomics := #[l], nextMsg := k }
      .relaxed (1 : BitVec 32)) hfit' (LawfulEnc.size_encode (α := BitVec 32) 1) (intOfBytes_rmw 1) hplM
    unfold storeM
    rw [hslot, insertM_last hbM]
    refine ⟨hthr, hiN.congr rfl rfl ?_ ?_ (fun e he => he) (fun e he _ => he) (fun e he => .inl he)⟩
    · show mr.blocks.set! _ _ = mr.blocks.set! _ _
      rw [hl0, hlb, hlo]
    · show (#[l] : Array ALoc).set! 0 _ = _
      rw [hl0, hms]; rfl
  · rw [hg] at hfin; cases hfin

/-- `step_flag` as a fact of the store's run (the literal as the walk's normal form writes it,
the writer's clock from the invariant). -/
theorem step_flagW {G : ThreadId → Gh} {m m' : Mem} {c : Nat} {x : Unit} (hi : Inv G m)
    (hg : G 1 = .wrote) (hc : m.current = 1)
    (h : ((atomicStoreAt c .relaxed 4 fPtr 1#32).run m).run = some (.ok (x, m'))) :
    m'.threads = m.threads ∧ Inv (upd G 1 .fin) m' := by
  cases x
  have hcs : m.current < m.clocks.size := by
    rw [hc, hi.thr.2.1, (thr_of hi.thr (.inr (.inr (.inr (.inl hg))))).1]; decide
  exact step_flag hi hg hc hcs h

/-- The flag at `fPtr` is a word with one atomic location (`flag_single`, in the form of
`atomicStoreAt_native_single`'s premise). -/
theorem flag_singleF {G : ThreadId → Gh} {m : Mem} (hi : Inv G m) :
    SingleLoc m 1 fPtr.off.toNat (intSize 32) := flag_single hi.flag

/-- **The writer's relaxed store of 1 to the flag** (a stop), at `wrote`: the oracle's pick,
then the store (`atomicStoreAt`, walked from the invariant `Inv G₁ M` after the stop).
Workaround (engine ledger wp-raw-walk-facts): the library has no `WP.atomicStoreC`. -/
theorem wp_store_flag {wOf : Tgt → Option Ptr} {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem}
    {n : Nat} (hi : Inv (upd G 1 .wrote) m) {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ M c, G₁ 1 = .wrote → Inv G₁ M → M.current = 1 →
      (proto wOf).WP 1 ((callMC (atomicStoreAt c .relaxed 4 fPtr 1#32) : CM Tgt σ Unit).run s)
        Q G₁ M k) :
    (proto wOf).WP 1 ((atomicStoreC .relaxed 4 fPtr 1#32 : CM Tgt σ Unit).run s) Q G m n := by
  simp only [atomicStoreC, StateT.run_bind]
  exact WP.bind (WP.pickC fun k hk => ⟨.wrote, hi, fun G₁ m₁ hg₁ hi₁ c _ => h k hk G₁ _ c hg₁
    ((hi₁ : Inv G₁ m₁).congr rfl rfl rfl rfl (fun e he => he) (fun e he _ => he)
      (fun e he => .inl he)) rfl⟩)

/-! ## Steps that only stop (audit soundness-2026-10-14 S4)

The proof is in partial correctness, so a step may throw, but only where the native program
stops too: never `.unspecified`. `fsym` walks each raw step by `WP.liftMem_native`; the
invariant gives the library's premises of the step's error outcome: the context's pointers are
encoded (`Decodes.of_curBytes`), the flag is a word with one atomic location whose messages hold
0 or 1 (`atomicStoreAt_native_single` by `flag_singleF`, `atomicLoadAt_native_single` by
`ld_flag_native`), and `main`'s read of `data` after the writer ended races (`race_native`). -/

/-- The flag's messages, and its bytes before it has a location, hold `u32`s. -/
theorem flag_vals {G : ThreadId → Gh} {m : Mem} (hf : FlagOk G m) :
    (∀ l, m.atomics = #[l] → ∀ k ∈ l.msgs, ∃ w, Val k w) ∧
      (m.atomics = #[] → ∃ w, U32At m 1 w) := by
  refine ⟨fun l ha k hk => ?_, fun ha => ?_⟩
  · rcases hf with ⟨ha', -⟩ | ⟨l', ha', -, -, -, -, -, hm⟩
    · rw [ha] at ha'; simp at ha'
    · rw [ha] at ha'
      obtain rfl : l = l' := by simpa using ha'
      rcases hm with ⟨m0, hms, h0⟩ | ⟨m0, m1, hms, h0, h1, -⟩ <;> rw [hms] at hk <;> simp at hk
      · exact hk ▸ ⟨0, h0⟩
      · rcases hk with rfl | rfl
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
  · rcases hf with ⟨-, hu⟩ | ⟨l, ha', -⟩
    · exact ⟨0, hu⟩
    · rw [ha] at ha'; simp at ha'

/-- Every thread was spawned by `main`: the writer joined its own threads (none). -/
theorem joinedAll_kid {G : ThreadId → Gh} {m : Mem} {u : ThreadId} (h : ThrOk G m) (hu : 0 < u) :
    joinedAll u m := by
  intro r hr hs
  obtain ⟨h0, -, h⟩ := h
  obtain ⟨i, hi', rfl⟩ := Array.mem_iff_getElem.mp hr
  have h0' : ∀ h : 0 < m.threads.size, (m.threads[0]'h).spawner = 0 := by
    intro h
    rw [Array.getElem?_eq_getElem h] at h0
    rw [Option.some.inj h0]
  rcases h with ⟨h1, -, -⟩ | ⟨h2, ⟨r₁, hr₁, hsp, -⟩, -⟩
  · have : i = 0 := by omega
    subst this
    rw [h0' hi'] at hs; exact absurd hs (Nat.ne_of_lt hu)
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [h0' hi'] at hs; exact absurd hs (Nat.ne_of_lt hu)
    · rw [Array.getElem?_eq_getElem hi'] at hr₁
      rw [Option.some.inj hr₁, hsp] at hs; exact absurd hs (Nat.ne_of_lt hu)

set_option maxHeartbeats 1000000 in
/-- The writer (thread 1): the read of `data`'s pointer, the write of 42, the read of `flag`'s
pointer, the relaxed store of 1 (a stop, `wp_store_flag`), its end. The walk starts from the
writer's memory as one local `M` (its invariant, its place). -/
theorem dispatch_spec (K : MPCode Tgt .relaxed .relaxed) (tgt : Tgt) (g : Gh)
    (hg : (proto K.wOf).init tgt g) (u : ThreadId) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hu : 0 < u) (hgu : G u = g) (hi : (proto K.wOf).inv G m) :
    (proto K.wOf).WP u (K.dispatch tgt) ((proto K.wOf).QKid u) G { m with current := u } d := by
  obtain ⟨hp, rfl⟩ := hg
  have hi₀ : Inv G { m with current := u } := (hi : Inv G m).congr rfl rfl rfl rfl
    (fun e he => he) (fun e he _ => he) (fun e he => .inl he)
  obtain ⟨hs2, hu2⟩ := thr_of hi₀.thr (.inr (.inr (.inl hgu)))
  have hu1 : u = 1 := by unfold ThreadId at *; omega
  subst hu1
  have hcs₀ : 1 < ({ m with current := 1 } : Mem).clocks.size := by
    rw [hi₀.thr.2.1, hs2]; decide
  have hc₀ : ({ m with current := 1 } : Mem).current = 1 := rfl
  rw [K.dispatch_eq tgt cPtr hp, K.writer_eq, MPCode.writerOf]
  clear hi
  generalize ({ m with current := 1 } : Mem) = M at hi₀ hcs₀ hc₀ ⊢
  have hs : (proto K.wOf).strict = false := rfl
  fsym [@Decodes.of_curBytes, Full.Auto.enc_size_ptr, step_ctxD, step_ctxF, step_data,
    ptrProject_val, cPtr8_block, cPtr8_off, wp_store_flag, flag_singleF, step_flagW, K.wfin_ret,
    joinedAll_kid, Proto.QKid]

/-! ## `main` -/

/-- `main`'s relaxed load of the flag: 0, or 1 when the writer has ended. -/
theorem step_load {G : ThreadId → Gh} {m m' : Mem} {c : Nat} {v : BitVec 32} (hi : Inv G m)
    (hc : m.current = 0) (hcs : m.current < m.clocks.size)
    (h : ((atomicLoadAt (n := 32) c .relaxed 4 fPtr).run m).run = some (.ok (v, m'))) :
    m'.current = 0 ∧ m'.threads = m.threads ∧ m'.clocks.size = m.clocks.size ∧ Inv G m' ∧
      (v = 0 ∨ (v = 1 ∧ G 1 = .fin)) := by
  obtain ⟨b, blk, o, li, m₁, pos, hacc, -, hl, hpos, hv, rfl⟩ := atomicLoadAt_ok h
  obtain ⟨hpb, -, -, -, -, -, ho⟩ := access_eq hacc
  cases hpb
  simp only [fPtr, Int.toNat_zero] at ho
  subst ho
  have hir := hi.record (b := 1) (o := 0) (len := intSize 32) (k := .atomicRead) (.inl hc) hcs
    (by decide)
  have hcur : (m.recordAt 1 0 (intSize 32) .atomicRead).current = 0 := hc
  have hthr : (m.recordAt 1 0 (intSize 32) .atomicRead).threads = m.threads := rfl
  have hcsz : (m.recordAt 1 0 (intSize 32) .atomicRead).clocks.size = m.clocks.size := by
    simp [Mem.recordAt]
  generalize m.recordAt 1 0 (intSize 32) .atomicRead = mr at hir hl hcur hthr hcsz
  obtain ⟨rfl, l, k, hfl, rfl⟩ := loc_flag hir.flag hl
  have hl0 : ({ mr with atomics := #[l], nextMsg := k } : Mem).atomics[0]! = l := rfl
  have hiM : Inv G { mr with atomics := #[l], nextMsg := k } :=
    { hir with flag := .inr ⟨l, rfl, hfl⟩ }
  have hload : loadM { mr with atomics := #[l], nextMsg := k } 0 .relaxed
      ((({ mr with atomics := #[l], nextMsg := k } : Mem).atomics[0]!).msgs[pos]!) =
      observeM { mr with atomics := #[l], nextMsg := k } 0
        ((({ mr with atomics := #[l], nextMsg := k } : Mem).atomics[0]!).msgs[pos]!).id := by
    unfold loadM; simp [AtomicOrder.isAcq]
  rw [hload]
  refine ⟨hcur, hthr, hcsz, hiM.congr rfl rfl rfl rfl (fun e he => he) (fun e he _ => he) (fun e he => .inl he), ?_⟩
  have hlt := readOpts_lt hpos
  rw [hl0] at hlt hv
  obtain ⟨-, -, -, -, -, ⟨m0, hms, h0⟩ | ⟨m0, m1, hms, h0, h1, hfin⟩⟩ := hfl
  · rw [hms] at hlt hv
    have : pos = 0 := by simp at hlt; omega
    subst this
    left
    have := hv.symm.trans h0
    simpa using this
  · rw [hms] at hlt hv
    have : pos = 0 ∨ pos = 1 := by simp at hlt; omega
    rcases this with rfl | rfl
    · left
      have := hv.symm.trans h0
      simpa using this
    · right
      exact ⟨by have := hv.symm.trans h1; simpa using this, hfin⟩

/-- `step_load` as a fact of the load's run (`main`'s clock from the invariant at `run`). -/
theorem step_loadW {G : ThreadId → Gh} {m m' : Mem} {c : Nat} {v : BitVec 32} (hi : Inv G m)
    (hg : G 0 = .run) (hc : m.current = 0)
    (h : ((atomicLoadAt (n := 32) c .relaxed 4 fPtr).run m).run = some (.ok (v, m'))) :
    m'.current = 0 ∧ m'.threads = m.threads ∧ Inv G m' ∧ (v = 0 ∨ (v = 1 ∧ G 1 = .fin)) := by
  have hcs : m.current < m.clocks.size := by
    rw [hc, hi.thr.2.1, (thr_of hi.thr (.inl hg)).1]; decide
  obtain ⟨hc', hth, -, hi', hv⟩ := step_load hi hc hcs h
  exact ⟨hc', hth, hi', hv⟩

/-- The relaxed load of the flag stops the native program at each of its errors
(`atomicLoadAt_native_single`: the flag is a word with one location whose values are `u32`s).
Workaround (engine ledger wp-raw-walk-facts): the walk does not prove the fact's `∃` premise
`hmsg` from the caller's lemmas. -/
theorem ld_flag_native {G : ThreadId → Gh} {m : Mem} {c : Nat} (hi : Inv G m) {e : Error}
    (he : ((atomicLoadAt (n := 32) c .relaxed 4 fPtr).run m).run = some (.error e)) :
    e.nativeStops :=
  atomicLoadAt_native_single (fun _ hb => by cases hb; exact flag_single hi.flag)
    (flag_vals hi.flag).1 (fun h0 _ hb => by cases hb; exact (flag_vals hi.flag).2 h0) e he

/-- **`main`'s relaxed load of the flag** (a stop), at `run`: the oracle's pick, then the load
(`atomicLoadAt`, walked from the invariant `Inv G₁ M` after the stop). -/
theorem wp_load_flag {wOf : Tgt → Option Ptr} {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem}
    {n : Nat} (hi : Inv (upd G 0 .run) m)
    {Q : BitVec 32 × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ M c, G₁ 0 = .run → Inv G₁ M → M.current = 0 →
      (proto wOf).WP 0 ((callMC (atomicLoadAt (n := 32) c .relaxed 4 fPtr) :
        CM Tgt σ (BitVec 32)).run s) Q G₁ M k) :
    (proto wOf).WP 0 ((atomicLoadC (n := 32) .relaxed 4 fPtr : CM Tgt σ (BitVec 32)).run s)
      Q G m n :=
  WP.atomicLoadC fun k hk => ⟨.run, hi, fun G₁ m₁ hg₁ hi₁ _ c _ => h k hk G₁ _ c hg₁
    ((hi₁ : Inv G₁ m₁).congr rfl rfl rfl rfl (fun e he => he) (fun e he _ => he)
      (fun e he => .inl he)) rfl⟩

/-- **The race.** After the writer ended (a read of 1), `main`'s read of `data` races with the
writer's write: the write is not below `main`'s clock (no acquire), and `main`'s clock is not
below the write. -/
theorem read_race {G : ThreadId → Gh} {m : Mem} (hi : Inv G m) (hc : m.current = 0)
    (hs : m.threads.size = 2) (hfin : G 1 = .fin) :
    ¬ NoRace m 0 0 (Enc.size (BitVec 32)) .read := by
  obtain ⟨e, he, ht, hb, ho, hl, hk⟩ := hi.wrote (.inr hfin)
  obtain ⟨hw1, hw0⟩ := hi.wr e he ht
  have hsolo : m.solo = false := by
    rcases hi.thr with ⟨-, -, ⟨h1, -⟩ | ⟨-, ⟨r, hr, -, hj⟩, -⟩⟩
    · omega
    · exact solo_false_of hr hj.1
  refine race_of he hb (by rw [ho, hl]; decide) (by rw [ho]; decide) (by decide) (by rw [hl]; decide)
    ?_ (err := .illegal)
    (by rw [hk]; rfl) hsolo
  rw [hc]
  simp only [VClock.concurrent, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨VClock.le_eq_false (i := 1) ?_, VClock.le_eq_false (i := 0) ?_⟩
  · rw [VClock.get_bump_ne _ _ _ (by decide), hi.view.1]; omega
  · rw [VClock.get_bump_self]; have := hi.view.2 hs; omega

/-- `main`'s read of `data` (block 0, at the pointer its allocation returned) after the writer
ended: its bytes are never read (`read_race`), so it throws `.illegal` and has no result. -/
theorem race_read {G : ThreadId → Gh} {m : Mem} (hi : Inv G m) (hg : G 0 = .run)
    (hc : m.current = 0) (hfin : G 1 = .fin) {bs : Array Byte} {mb : Mem}
    (hb : ((loadBytes ⟨some 0, 0⟩ (Enc.size (BitVec 32)) 4).run m).run = some (.ok (bs, mb))) :
    False := by
  obtain ⟨b, blk, o, hacc, hnr, -, -⟩ := loadBytes_ok hb
  obtain ⟨hpb, hblk, -, -, -, -, ho⟩ := access_eq hacc
  cases hpb
  simp only [Int.toNat_zero] at ho
  subst ho
  exact read_race hi hc (thr_of hi.thr (.inl hg)).1 hfin (hnr (hi.blks.1.kind_ne hblk))

/-- `race_read` as the error fact of `main`'s read of `data`: it stops the native program. -/
theorem race_native {G : ThreadId → Gh} {m : Mem} (hi : Inv G m) (hg : G 0 = .run)
    (hc : m.current = 0) (hfin : G 1 = .fin) {e : Error}
    (he : ((load (BitVec 32) 4 ⟨some 0, 0⟩).run m).run = some (.error e)) : e.nativeStops :=
  load_native_of_read (fun _ _ hb => (race_read hi hg hc hfin hb).elim) e he

/-- `race_read` as the run fact of `main`'s read of `data`: it has no result. -/
theorem race_ok {G : ThreadId → Gh} {m m' : Mem} {v : BitVec 32} (hi : Inv G m)
    (hg : G 0 = .run) (hc : m.current = 0) (hfin : G 1 = .fin)
    (h : ((load (BitVec 32) 4 ⟨some 0, 0⟩).run m).run = some (.ok (v, m'))) : False := by
  obtain ⟨b, blk, o, hacc, hnr, -, -⟩ := load_ok h
  obtain ⟨hpb, hblk, -, -, -, -, ho⟩ := access_eq hacc
  cases hpb
  simp only [Int.toNat_zero] at ho
  subst ho
  exact read_race hi hc (thr_of hi.thr (.inl hg)).1 hfin (hnr (hi.blks.1.kind_ne hblk))

/-- A change of `main`'s ghost value between `run` and `joins`. -/
theorem Inv.retag0 {G : ThreadId → Gh} {m : Mem} {g : Gh} (hi : Inv G m)
    (hg : G 0 = .run ∨ G 0 = .joins) (hg' : g = .run ∨ g = .joins) : Inv (upd G 0 g) m := by
  have h1 : upd G 0 g 1 = G 1 := upd_ne _ _ (by decide)
  exact {
    thr := thr_upd hi.thr rfl rfl (.inl ⟨rfl, hg, hg'⟩)
    blks := hi.blks
    ctx := hi.ctx
    flag := by unfold FlagOk FlagLoc; rw [h1]; exact hi.flag
    wrote := by rw [h1]; exact hi.wrote
    view := hi.view
    wr := hi.wr
    pw := hi.pw }

/-- The start: before its spawn, `main` holds the invariant with the ghost value `pre`. -/
theorem pre_inv {m : Mem} (h : Pre m) (h1 : U32At m 1 0)
    (hctx : curBytes m 2 0 8 = Enc.encode dPtr ∧ curBytes m 2 8 8 = Enc.encode fPtr)
    (hv : (m.clocks[0]!).get 1 = 0) : Inv G0 m where
  thr := (MP.pre_inv h h1 hctx).thr
  blks := ⟨h.b0, h.b2⟩
  ctx := hctx
  flag := .inl ⟨h.at0, h1⟩
  wrote := fun hg => by simp [G0] at hg
  view := ⟨hv, fun hs => by rw [h.thr] at hs; simp at hs⟩
  wr := fun e he ht => by rw [(h.fp e he).2.1] at ht; cases ht
  pw := fun e he _ u hu => by
    have : u = 0 := by rw [h.thr] at hu; simp at hu; omega
    rw [this]; exact (h.fp e he).2.2

/-- `main`'s store before its spawn keeps `main`'s clock at the writer's component. -/
theorem pre_view {α : Type} [Enc α] {m m' : Mem} {a : Nat} {p : Ptr} {v : α} (h : Pre m)
    (hs : ((store a p v).run m).run = some (.ok ((), m'))) :
    (m'.clocks[0]!).get 1 = (m.clocks[0]!).get 1 := by
  obtain ⟨b, blk, o, -, -, rfl⟩ := store_ok hs
  show ((m.recordAt b o (Enc.encode v).size .write).clocks[0]!).get 1 = _
  rw [record_clock _ _ _ _ _ _ (by rw [h.cur, h.clk]; decide), h.cur]
  simp only [↓reduceIte]
  exact VClock.get_bump_ne _ _ _ (by decide)

/-- `main`'s spawn: the writer is thread 1, with a copy of `main`'s bumped clock. -/
theorem inv_fork {G : ThreadId → Gh} {m m' : Mem} {c : ThreadId} (hi : Inv G m) (hg : G 0 = .pre)
    (hc : m.current = 0) (h : (Thread.fork.run m).run = some (.ok (c, m'))) :
    c = 1 ∧ m'.current = 0 ∧ Inv (upd (upd G 1 .start) 0 .run) m' := by
  rw [fork_run] at h
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hs1, hnone, hcs, hthr⟩ := thr_fork hi.thr hg hc
  refine ⟨hs1, hc, ?_⟩
  have hG1 : (upd (upd G 1 .start) 0 .run) 1 = .start := by rw [upd_ne _ _ (by decide), upd_self]
  have hcl : ∀ u < 2, ((m.clocks.set! m.current (VClock.bump (m.clocks[m.current]!) m.current)).push
      (VClock.bump (m.clocks[m.current]!) m.current))[u]! = VClock.bump (m.clocks[0]!) 0 := by
    intro u hu
    rw [hc, fork_clocks_one hcs u hu]
  have hc1 : m.clocks[1]! = (default : VClock) := getElem!_neg _ _ (by omega)
  refine {
    thr := hthr
    blks := hi.blks
    ctx := hi.ctx
    flag := ?_
    wrote := fun h => by rw [hG1] at h; simp at h
    view := ⟨?_, fun _ => ?_⟩
    wr := fun e he ht => ?_
    pw := fun e he hh u hu => ?_ }
  · rcases hi.flag with h | ⟨l, ha, hlb, hlo, hll, hlast, hpl, h1 | ⟨-, -, -, -, -, hfin⟩⟩
    · exact .inl h
    · exact .inr ⟨l, ha, hlb, hlo, hll, hlast, hpl, .inl h1⟩
    · rw [hnone 1 (by decide)] at hfin; cases hfin
  · show (_ : VClock).get 1 = 0
    rw [hcl 0 (by decide), VClock.get_bump_ne _ _ _ (by decide)]; exact hi.view.1
  · show (_ : VClock).get 0 ≤ (_ : VClock).get 0
    rw [hcl 0 (by decide), hcl 1 (by decide)]
    exact Nat.le_refl _
  · obtain ⟨hw1, hw0⟩ := hi.wr e he ht
    refine ⟨hw1, ?_⟩
    rw [hc1] at hw0
    have : (default : VClock).get 0 = 0 := rfl
    omega
  · rw [hcl u (by simp at hu; omega)]
    exact VClock.le_trans (hi.pw e he hh 0 (by rw [hs1]; decide)) (VClock.le_bump _ _)

/-- **`main`'s spawn of the writer** (a stop), at `pre`, on the `MpCtx` (`inv_fork`): the writer
is thread 1 at `start`, `main` goes on at `run`. -/
theorem wp_spawn {wOf : Tgt → Option Ptr} {tgt : Tgt} {σ : Type} {s : σ} {G : ThreadId → Gh}
    {m : Mem} {n : Nat} (ht : wOf tgt = some cPtr) (hi : Inv (upd G 0 .pre) m)
    {Q : Except ErrName ThreadId × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = 0 → Inv (upd G₁ 0 .run) m' →
      Q (.ok 1, s) G₁ m' k) :
    (proto wOf).WP 0 ((spawnC tgt : CM Tgt σ (Except ErrName ThreadId)).run s) Q G m n := by
  refine WP.spawnC fun k hk => ⟨.pre, hi, fun G₁ m₁ hg₁ hi₁ =>
    ⟨.start, ⟨ht, rfl⟩, fun child m₂ hf => ?_⟩⟩
  obtain ⟨rfl, hc₂, hi₂⟩ := inv_fork ((hi₁ : Inv G₁ m₁).congr rfl rfl rfl rfl (fun e he => he)
    (fun e he _ => he) (fun e he => .inl he) (m' := { m₁ with current := 0 })) hg₁ rfl hf
  exact h k hk _ m₂ hc₂ hi₂

/-- **`main`'s join of the writer** (a stop), at `run` (partial correctness: no join order). -/
theorem wp_join {wOf : Tgt → Option Ptr} {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem}
    {n : Nat} (hi : Inv G m) (hg : G 0 = .run)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', Q ((), s) G₁ m' k) :
    (proto wOf).WP 0 ((joinC 1 : CM Tgt σ Unit).run s) Q G m n :=
  WP.joinC fun k hk => ⟨.joins, hi.retag0 (.inl hg) (.inr rfl), fun G₁ _ _ _ =>
    ⟨nofun, fun _ => ⟨nofun, fun m' _ => h k hk G₁ m'⟩⟩⟩

/-! `main` before its spawn, as facts of its steps' runs: the three blocks from the start memory
(`alloc_ok`; `Pre` after the third), the four stores (`pre_store`, `main`'s clock at the
writer's component by `pre_view`), the invariant at `pre` after the last. The pointers are the
blocks' as the allocations return them (`⟨some b, 0⟩`). -/

/-- Workaround (engine ledger wp-raw-walk-facts): the library has no `afterAlloc` facts for the
walk's thread-count side goals. -/
theorem afterAlloc_size (m : Mem) (k : BlockKind) (s a : Nat) :
    (m.afterAlloc k s a).blocks.size = m.blocks.size + 1 := by simp [Mem.afterAlloc]

theorem afterAlloc_threads (m : Mem) (k : BlockKind) (s a : Nat) :
    (m.afterAlloc k s a).threads = m.threads := rfl

/-- `K.avInit_zero` with the literal as the walk's normal form writes it. -/
theorem avInit0 (K : MPCode Tgt .relaxed .relaxed) : K.avInit 0#32 = pure K.av0 := K.avInit_zero

theorem pre_alloc0 {σ : Placement} {q : Ptr} {m' : Mem}
    (h : ((allocStack 4 4).run { Mem.ofGlobals σ [] with current := 0 }).run = some (.ok (q, m'))) :
    m' = ({ Mem.ofGlobals σ [] with current := 0 } : Mem).afterAlloc .stack 4 4 :=
  (alloc_ok h).2

theorem pre_alloc1 {σ : Placement} {q : Ptr} {m' : Mem}
    (h : ((allocStack 4 4).run
      (({ Mem.ofGlobals σ [] with current := 0 } : Mem).afterAlloc .stack 4 4)).run =
        some (.ok (q, m'))) :
    m' = (({ Mem.ofGlobals σ [] with current := 0 } : Mem).afterAlloc .stack 4 4).afterAlloc
      .stack 4 4 :=
  (alloc_ok h).2

theorem pre_alloc2 {σ : Placement} {q : Ptr} {m' : Mem}
    (h : ((allocStack 16 8).run ((({ Mem.ofGlobals σ [] with current := 0 } : Mem).afterAlloc
      .stack 4 4).afterAlloc .stack 4 4)).run = some (.ok (q, m'))) :
    Pre m' ∧ (m'.clocks[0]!).get 1 = 0 := by
  obtain ⟨-, rfl⟩ := alloc_ok h
  refine ⟨?_, rfl⟩
  exact { toSolo := ⟨rfl, rfl, rfl, rfl, fun e he => by simp [Mem.ofGlobals, Mem.afterAlloc] at he⟩
          b0 := ((BlkAt.alloc _ _ _ (by decide)).afterAlloc _ _ _).afterAlloc _ _ _
          b1 := (BlkAt.alloc _ _ _ (by decide)).afterAlloc _ _ _
          b2 := BlkAt.alloc _ _ _ (by decide) }

/-- `data = 0`. -/
theorem pre_storeD {m m' : Mem} {v : BitVec 32} {x : Unit} (hp : Pre m)
    (hv : (m.clocks[0]!).get 1 = 0)
    (h : ((store (α := BitVec 32) 4 ⟨some 0, 0⟩ v).run m).run = some (.ok (x, m'))) :
    Pre m' ∧ (m'.clocks[0]!).get 1 = 0 := by
  cases x
  obtain ⟨hp', -, -⟩ := pre_store (b := 0) (o := 0) hp hp.b0 (by rw [size_encode_u32]; omega)
    (fun A hA => by omega) h
  exact ⟨hp', (pre_view hp h).trans hv⟩

/-- `flag = .init(0)`. -/
theorem pre_storeF (K : MPCode Tgt .relaxed .relaxed) {m m' : Mem} {x : Unit} (hp : Pre m)
    (hv : (m.clocks[0]!).get 1 = 0)
    (h : ((store (α := K.AV) 4 ⟨some 1, 0⟩ K.av0).run m).run = some (.ok (x, m'))) :
    Pre m' ∧ (m'.clocks[0]!).get 1 = 0 ∧ U32At m' 1 0#32 := by
  cases x
  obtain ⟨hp', h1, -⟩ := pre_store (b := 1) (o := 0) hp hp.b1 (by rw [K.av0_size]; omega)
    (fun A hA => by omega) h
  refine ⟨hp', (pre_view hp h).trans hv, ?_⟩
  unfold U32At
  rw [K.av0_size] at h1
  rw [h1, K.av0_bytes]
  exact intOfBytes_rmw 0

/-- The `MpCtx`'s pointer to `data`. (The run is the first premise: a premise about decoded
bytes, `ExceptT.run`, would be taken for it.) -/
theorem pre_storeC0 {m m' : Mem} {x : Unit}
    (h : ((store (α := Ptr) 8 ⟨some 2, 0⟩ ⟨some 0, 0⟩).run m).run = some (.ok (x, m')))
    (hp : Pre m) (hv : (m.clocks[0]!).get 1 = 0)
    (hu : (intOfBytes 32 (curBytes m 1 0 4)).run = some (.ok 0#32)) :
    Pre m' ∧ (m'.clocks[0]!).get 1 = 0 ∧ U32At m' 1 0#32 ∧
      curBytes m' 2 0 8 = Enc.encode (⟨some 0, 0⟩ : Ptr) := by
  cases x
  obtain ⟨hp', h2, hk⟩ := pre_store (b := 2) (o := 0) hp hp.b2 (by rw [size_encode_ptr]; omega)
    (fun A hA => by omega) h
  refine ⟨hp', (pre_view hp h).trans hv, ?_, ?_⟩
  · unfold U32At; rw [hk 1 0 4 (.inl (by decide))]; exact hu
  · rw [size_encode_ptr] at h2; exact h2

/-- The `MpCtx`'s pointer to `flag`: `main` at `pre` holds the invariant (`pre_inv`). -/
theorem pre_storeC8 {m m' : Mem} {x : Unit}
    (h : ((store (α := Ptr) 8 ((⟨some 2, 0⟩ : Ptr).add 8) ⟨some 1, 0⟩).run m).run =
      some (.ok (x, m')))
    (hp : Pre m) (hv : (m.clocks[0]!).get 1 = 0)
    (hu : (intOfBytes 32 (curBytes m 1 0 4)).run = some (.ok 0#32))
    (hd : curBytes m 2 0 8 = Enc.encode (⟨some 0, 0⟩ : Ptr)) :
    m'.current = 0 ∧ Inv (upd G0 0 .pre) m' := by
  cases x
  obtain ⟨hp', h3, hk⟩ := pre_store (b := 2) (o := 8) hp hp.b2 (by rw [size_encode_ptr]; omega)
    (fun A hA => by omega) h
  have hG0 : upd G0 0 .pre = G0 := by
    funext u; unfold upd G0; split <;> simp_all
  refine ⟨hp'.cur, ?_⟩
  rw [hG0]
  refine pre_inv hp' ?_ ⟨?_, ?_⟩ ((pre_view hp h).trans hv)
  · unfold U32At; rw [hk 1 0 4 (.inl (by decide))]; exact hu
  · rw [hk 2 0 8 (.inr ⟨rfl, by decide, .inr (by decide)⟩)]; exact hd
  · rw [size_encode_ptr] at h3; exact h3

set_option maxHeartbeats 1000000 in
/-- `main`: three blocks, four stores, the spawn (`wp_spawn`), the relaxed load of the flag (a
stop, `wp_load_flag`), the read of `data` if the flag is 1 (a race), the join (a stop,
`wp_join`), three frees; from the start memory of a translation with no globals. -/
theorem main_spec (K : MPCode Tgt .relaxed .relaxed) (σ : Placement) (d : Nat) :
    (proto K.wOf).WP 0 K.main QM G0 { Mem.ofGlobals σ [] with current := 0 } d := by
  rw [K.main_eq, MPCode.mainOf]
  have hs : (proto K.wOf).strict = false := rfl
  have hsw : K.wOf (K.sw ⟨some 2, 0⟩) = some cPtr := K.hsw _
  fsym [pre_alloc0, pre_alloc1, pre_alloc2, pre_storeD, pre_storeF K, pre_storeC0, pre_storeC8,
    ptrProject_val, Mem.ofGlobals_size, afterAlloc_size, afterAlloc_threads, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, avInit0 K, wp_spawn hsw, wp_load_flag, ld_flag_native,
    step_loadW, race_native, race_ok, wp_join, K.d_init, K.f_init, K.c_init, K.fin_ret, QM]

/-! ## The result, for every instance -/

/-- **Every result of relaxed message passing is 0** (every oracle `o`, every `fuel`): a run
where `main` reads 1 at the relaxed flag races at `data` and gives no result. -/
theorem run_spec (K : MPCode Tgt .relaxed .relaxed) (env : Env) (henv : env.spawn = .available)
    {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o K.main (Mem.ofGlobals σ [])).run = some (.ok (v, m))) :
    v = .ok 0 := by
  obtain ⟨_, _, hv⟩ := (proto K.wOf).run_sound env (Proto.of_available henv) K.dispatch G0
    (dispatch_spec K) nofun rfl (main_spec K σ) h
  exact hv

end Atomics.MPR
