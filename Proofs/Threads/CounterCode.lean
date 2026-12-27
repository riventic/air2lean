import ZigLean
import ZigLean.Conc.RunResult
import ZigLean.Conc.Base.Lock
import ZigLean.Conc.Lemmas
import ZigLean.Mem.Witness
import ZigLean.Sep.Base.Norm

/-!
# `parallelCounter` over all schedules, once for every translation

`parallelCounter n` spawns 4 threads; each one does `n` atomic `fetchAdd(1, .seq_cst)` on a
shared counter; `main` joins the 4 threads and loads the counter. The result is `4 * n` under
every schedule (`CounterCode.run_spec`), and no schedule gives an error (`CounterCode.run_safe`):
a proof with the program logic of
`ZigLean/Conc/Logic.lean`.

**Code structure.** The program's generated functions are a code structure (`CounterCode`), as
`StackCode` (`Proofs/Atomics/StackCode.lean`) is for the lock-free stack: their unfolding
equations over a normal form (`bumpBodyOf`, `bumpFn`, `loop9Of`, `loop32Of`, `loop88Of`,
`mainOf`; a match on a loop's exit is a field, `bk`, `k9`, `k32`, `k34`, `k88`, with its equation
at the exit the walk takes). The walks (`bump_body`, `loop9_body`, `loop32_body`,
`loop88_body`, `bump_wp`, `main_wp`, `dispatch_wp`) and the results are stated once, for every
instance. An instance supplies a translation's names (its spawn target, locals with their
accessors, exits, the counter's `atomic.Value(u32)` and the contexts' type) and the code
equations; it proves nothing about the protocol. Its instances: `Proofs/Threads/Counter.lean`
(the public translation) and `Proofs/Threads/CounterCases.lean` (each golden case with its own
translation).

**Protocol.** A thread's ghost value (`Gh`): for a `bump` thread, how many increments it did
(and whether it ended); for `main`, how many threads it spawned and which it joined. The
invariant (`Inv`):

- The counter is one atomic location whose messages are an RMW chain (each one an RMW of the one
  before, `ALoc.Chain`); message `j` holds `j`, and the number of increments of all threads is
  the number of messages after the first. So an RMW reads the newest message only
  (`loadOpts_chain`): no increment is lost.
- Each message's clock is `≤` the clock of some thread; `main` joined the threads in `J`, and a
  joined thread's clock is `≤` `main`'s clock. After the 4 joins, `main`'s clock is `≥` every
  message's clock, so its load reads the newest message only (`loadOpts_floor`): `4 * n`.
- Thread `k + 1`'s context (block 0, slot `k`) holds the counter's address and `n`.

**No error** (`CounterCode.run_safe`). The protocol is in strict mode (`Proto.strict`), so the
same proof also shows that no run gives an error. `Ex` adds: the three stack blocks are live with
their sizes and aligned addresses; each footprint entry is a read of a context, an atomic access
to the counter, a plain write that happened before every thread, or `main`'s access to the handles
(so no access races: `noRace_b0`, `noRace_b1`, `noRace_b2`); every thread was spawned by `main`;
handle slot `k` holds thread id `k + 1` (so every join is of a thread that `main` spawned and did
not join yet).
-/

open Zig Zig.Conc Zig.Conc.Proto

namespace Threads.Counter

/-- A thread's ghost value. -/
inductive Gh where
  | none
  /-- `main`: it spawned `s` threads, joined the threads in `J` and consumed the handles `1 … w`
  (at its join of thread `w`, `w` is not in `J` yet). -/
  | main (s : Nat) (J : List Nat) (w : Nat)
  /-- A `bump` thread with the context `p`: it did `c` increments; `done`: it ended. -/
  | bump (p : Ptr) (c : Nat) (done : Bool)

/-- The increments of a thread. -/
def Gh.count : Gh → Nat
  | .bump _ c _ => c
  | _ => 0

/-- The context of thread `k + 1`: slot `k` of block 0 (`ctxs`). -/
def ctxPtr (k : Nat) : Ptr := ⟨some 0, ((16 * k : Nat) : Int)⟩

/-- The counter: block 1. -/
def counterPtr : Ptr := ⟨some 1, 0⟩

/-- The increments of threads `1 … s`. -/
def total (G : ThreadId → Gh) (s : Nat) : Nat := ((List.range s).map fun k => (G (k + 1)).count).sum

variable (n : BitVec 32)

/-- Each context slot holds the counter's address and `n`. -/
def CtxOk (m : Mem) : Prop :=
  ∀ blk, m.blocks[0]? = some blk → ∀ k < 4,
    (Enc.decode (blk.bytes.extract (16 * k) (16 * k + 8)) : Result Ptr).run = some (.ok counterPtr) ∧
    (Enc.decode (blk.bytes.extract (16 * k + 8) (16 * k + 12)) : Result (BitVec 32)).run =
      some (.ok n)

/-- The counter holds `tot` increments: no atomic location yet and the value 0, or an RMW chain
of `tot + 1` messages whose newest one comes after each plain write to the counter. Each plain
write to the counter happened before every thread. -/
def CntOk (tot : Nat) (m : Mem) : Prop :=
  (∀ l ∈ m.atomics, l.block = 1 → l.off = 0 ∧ l.len = 4) ∧
  (m.atomics.findIdx? (fun l => l.block == 1 && l.off == 0) = none →
    tot = 0 ∧ (intOfBytes 32 (Proto.curBytes m 1 0 4)).run = some (.ok 0) ∧
    ∀ l ∈ m.atomics, l.block ≠ 1) ∧
  (∀ i, m.atomics.findIdx? (fun l => l.block == 1 && l.off == 0) = some i →
    (m.atomics[i]!).msgs.size = tot + 1 ∧ (m.atomics[i]!).Chain ∧
    (∀ j (h : j < (m.atomics[i]!).msgs.size),
      (intOfBytes 32 ((m.atomics[i]!).msgs[j]).bytes).run = some (.ok (BitVec.ofNat 32 j))) ∧
    Proto.ALoc.lastBytes (m.atomics[i]!) = Proto.curBytes m 1 0 4 ∧
    (∀ j (h : j < (m.atomics[i]!).msgs.size), ∃ u < m.threads.size,
      VClock.le ((m.atomics[i]!).msgs[j]).clock (m.clocks[u]!) = true) ∧
    Proto.PlainLe m 1 0 4 (m.atomics[i]!).lastClock) ∧
  (∀ e ∈ m.footprint, plainHit 1 0 4 e = true → ∀ u < m.threads.size,
    VClock.le e.clock (m.clocks[u]!) = true)

/-- The invariant (see the module doc). -/
def Inv (G : ThreadId → Gh) (m : Mem) : Prop :=
  ∃ s J w, G 0 = .main s J w ∧ s ≤ 4 ∧ m.threads.size = s + 1 ∧ m.clocks.size = s + 1 ∧
    (∀ u, 1 ≤ u → u ≤ s → ∃ c d, G u = .bump (ctxPtr (u - 1)) c d) ∧
    (∀ u, s < u → G u = .none) ∧
    J.Nodup ∧
    (∀ u ∈ J, 1 ≤ u ∧ u ≤ s ∧ (∃ p, G u = .bump p n.toNat true) ∧
      VClock.le (m.clocks[u]!) (m.clocks[0]!) = true ∧
      ∃ h : u < m.threads.size, (m.threads[u]).joined = true) ∧
    (∀ u (h : u < m.threads.size), (m.threads[u]).joined = true → u = 0 ∨ u ∈ J) ∧
    (∃ h : 0 < m.threads.size, (m.threads[0]).joined = true) ∧
    CtxOk n m ∧
    CntOk (total G s) m ∧
    (∀ e ∈ m.footprint, ∃ u < m.threads.size, VClock.le e.clock (m.clocks[u]!) = true)

/-! ## Facts for "no error" (strict mode) -/

/-- Each footprint entry is a read of a context (block 0), an atomic access to the counter
(block 1), a plain write to blocks 0 or 1 that happened before every thread, or `main`'s access to
the handles (block 2). -/
def FpOk (m : Mem) : Prop := ∀ e ∈ m.footprint,
  (e.block = 0 ∧ e.kind = .read) ∨ (e.block = 1 ∧ e.kind.isAtomic = true) ∨
  ((e.block = 0 ∨ e.block = 1) ∧ e.kind = .write ∧
    ∀ u < m.threads.size, VClock.le e.clock (m.clocks[u]!) = true) ∨
  (e.block = 2 ∧ VClock.le e.clock (m.clocks[0]!) = true)

/-- The handle slots `0 … s - 1` (block 2) hold the thread ids `1 … s`. -/
def HdOk (s : Nat) (m : Mem) : Prop := ∀ blk, m.blocks[2]? = some blk → ∀ k < s,
  (Enc.decode (blk.bytes.extract (8 * k) (8 * k + 8)) : Result ThreadId).run = some (.ok (k + 1))

/-- `main`'s join calls consumed the handles of the threads `1 … w`, and no other. -/
def OpenOk (w : Nat) (m : Mem) : Prop := ∀ (u : ThreadId) r, 0 < u → m.threads[u]? = some r →
  r.joiner = if u ≤ w then some 0 else none

/-- The facts of strict mode that `Inv` does not have. -/
def Ex (G : ThreadId → Gh) (m : Mem) : Prop :=
  BlkAt m 0 64 8 ∧ BlkAt m 1 4 4 ∧ BlkAt m 2 32 8 ∧ FpOk m ∧
    (∀ r ∈ m.threads, r.spawner = 0 ∧ r.gated = false ∧ r.released = false) ∧
    ∃ s J w, G 0 = .main s J w ∧ HdOk s m ∧ OpenOk w m

/-- The protocol, in strict mode: `Ex` (below) has the facts for "no error". A spawn target
starts a `bump` thread on its context when `bumpOf` reads one from it (the translation's spawn
target of `bump`, `CounterCode.bumpOf`). -/
def proto {Tgt : Type} (bumpOf : Tgt → Option Ptr) : Proto Tgt Gh where
  inv G m := Inv n G m ∧ Ex G m
  init tgt g := (bumpOf tgt).map (fun p => Gh.bump p 0 false) = some g
  fin g := ∃ p, g = .bump p n.toNat true
  strict := true

/-- The three blocks are stack blocks, so none is an `errno` cell. -/
instance {Tgt : Type} {bumpOf : Tgt → Option Ptr} : (proto n bumpOf).ErrnoStable where
  keeps t G m _ hi := by
    obtain ⟨⟨s, J, w, hG, hs, hT, hC, hK, hN, hJ, hJ1, hj, h0, hctx, ⟨hc1, hc2, hc3, hc4⟩, hfp⟩,
      b0, b1, b2, hf, hr, s', J', w', hg, hhd, ho⟩ := hi
    have e0 := b0.changeErrno t
    have e1 := b1.changeErrno t
    have e2 := b2.changeErrno t
    obtain ⟨_, _, e⟩ := ({ m with current := t } : Mem).changeErrno_eq
    rw [e] at e0 e1 e2 ⊢
    refine ⟨⟨s, J, w, hG, hs, hT, hC, hK, hN, hJ, hJ1, hj, h0, fun blk hb => hctx blk (e0 ▸ hb),
        ⟨hc1, fun hn => ?_, fun i hi => ?_, hc4⟩, hfp⟩,
      b0.congr_at e0, b1.congr_at e1, b2.congr_at e2, hf, hr, s', J', w', hg,
      fun blk hb => hhd blk (e2 ▸ hb), ho⟩
    · rw [Proto.curBytes_congr_at e1]; exact hc2 hn
    · rw [Proto.curBytes_congr_at e1]; exact hc3 i hi

/-- `main`'s post: the result. -/
def QM : Except ErrName (BitVec 32) → (ThreadId → Gh) → Mem → Nat → Prop :=
  fun v _ m _ => v = .ok (4 * n) ∧ allConsumed m

theorem inv_current {G : ThreadId → Gh} {m : Mem} {u : ThreadId} (h : Inv n G m) :
    Inv n G { m with current := u } := h

/-! ## Helpers -/

theorem getElem!_set! {α : Type} [Inhabited α] (xs : Array α) {t u : Nat} (v : α)
    (ht : t < xs.size) : (xs.set! t v)[u]! = if u = t then v else xs[u]! := by
  simp only [Array.set!_eq_setIfInBounds]
  by_cases hu : u < xs.size
  · rw [getElem!_pos _ u (by simpa using hu), getElem!_pos xs u hu, Array.getElem_setIfInBounds hu]
    by_cases h : u = t
    · subst h; simp
    · simp [Ne.symm h, h]
  · rw [getElem!_neg _ u (by simpa using hu), getElem!_neg xs u hu]
    have : u ≠ t := by omega
    simp [this]

theorem findIdx?_set! {α : Type} [Inhabited α] {xs : Array α} {q : α → Bool} {i : Nat} {v : α}
    (hi : i < xs.size) (hq : q v = q xs[i]) : (xs.set! i v).findIdx? q = xs.findIdx? q := by
  simp only [Array.set!_eq_setIfInBounds]
  cases h : xs.findIdx? q with
  | none =>
    rw [Array.findIdx?_eq_none_iff] at h ⊢
    intro x hx
    rw [Array.mem_iff_getElem] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [Array.size_setIfInBounds] at hj
    rw [Array.getElem_setIfInBounds hj]
    split
    · subst_vars; rw [hq]; exact h _ (Array.getElem_mem _)
    · exact h _ (Array.getElem_mem _)
  | some k =>
    rw [Array.findIdx?_eq_some_iff_getElem] at h ⊢
    obtain ⟨hk, hqk, hlt⟩ := h
    refine ⟨by simpa using hk, ?_, fun j hj => ?_⟩
    · rw [Array.getElem_setIfInBounds hk]; split
      · subst_vars; rw [hq]; exact hqk
      · exact hqk
    · rw [Array.getElem_setIfInBounds (Nat.lt_trans hj hk)]; split
      · subst_vars; rw [hq]; exact hlt j hj
      · exact hlt j hj

/-- The increments after thread `t` (`1 ≤ t ≤ s`) did one more. -/
theorem total_upd {G : ThreadId → Gh} {s t : Nat} {g : Gh} (h1 : 1 ≤ t) (h2 : t ≤ s) :
    total (Conc.upd G t g) s + (G t).count = total G s + g.count := by
  induction s with
  | zero => omega
  | succ s ih =>
    unfold total at ih ⊢
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases hs : t = s + 1
    · subst hs
      have hmap : List.map (fun k => (Conc.upd G (s + 1) g (k + 1)).count) (List.range s) =
          List.map (fun k => (G (k + 1)).count) (List.range s) :=
        List.map_congr_left fun k hk =>
          congrArg Gh.count (Conc.upd_ne _ _ (Nat.ne_of_lt (Nat.succ_lt_succ (List.mem_range.mp hk))))
      rw [hmap, Conc.upd_self]
      exact Nat.add_right_comm _ _ _
    · have ih := ih (by omega)
      rw [Conc.upd_ne _ _ (fun h => hs h.symm)]
      omega

theorem total_congr {G G' : ThreadId → Gh} {s : Nat}
    (h : ∀ u, 1 ≤ u → u ≤ s → (G' u).count = (G u).count) : total G' s = total G s := by
  unfold total
  congr 1
  apply List.map_congr_left
  intro k hk; rw [List.mem_range] at hk; exact h _ (by omega) (by omega)

theorem getElem_of_eq {α : Type} {a b : Array α} (e : a = b) {u : Nat} (h : u < a.size) :
    a[u] = b[u]'(e ▸ h) := by subst e; rfl

/-! ## The counter's location -/

/-- The lookup of `locIdx` for the counter. -/
abbrev isCnt (l : ALoc) : Bool := l.block == 1 && l.off == 0

/-- Location `li` is the counter: an RMW chain of `tot + 1` messages, message `j` holds `j`. -/
structure CntAt (tot li : Nat) (m : Mem) : Prop where
  find : m.atomics.findIdx? isCnt = some li
  only : ∀ l ∈ m.atomics, l.block = 1 → l.off = 0 ∧ l.len = 4
  size : (m.atomics[li]!).msgs.size = tot + 1
  chain : (m.atomics[li]!).Chain
  val : ∀ j (h : j < (m.atomics[li]!).msgs.size),
    (intOfBytes 32 ((m.atomics[li]!).msgs[j]).bytes).run = some (.ok (BitVec.ofNat 32 j))
  last : Proto.ALoc.lastBytes (m.atomics[li]!) = Proto.curBytes m 1 0 4
  clk : ∀ j (h : j < (m.atomics[li]!).msgs.size), ∃ u < m.threads.size,
    VClock.le ((m.atomics[li]!).msgs[j]).clock (m.clocks[u]!) = true
  plain : Proto.PlainLe m 1 0 4 (m.atomics[li]!).lastClock
  pw : ∀ e ∈ m.footprint, plainHit 1 0 4 e = true → ∀ u < m.threads.size,
    VClock.le e.clock (m.clocks[u]!) = true

theorem cntOk_of_cntAt {tot li : Nat} {m : Mem} (h : CntAt tot li m) : CntOk tot m := by
  refine ⟨h.only, fun hn => ?_, fun i hi => ?_, h.pw⟩
  · rw [h.find] at hn; cases hn
  · rw [h.find] at hi; cases hi
    exact ⟨h.size, h.chain, h.val, h.last, h.clk, h.plain⟩

theorem cntAt_len {tot li : Nat} {m : Mem} (h : CntAt tot li m) :
    li < m.atomics.size ∧ (m.atomics[li]!).block = 1 ∧ (m.atomics[li]!).off = 0 ∧
      (m.atomics[li]!).len = 4 := by
  obtain ⟨hlt, hq, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp h.find
  simp only [isCnt, Bool.and_eq_true, beq_iff_eq] at hq
  have := h.only _ (Array.getElem_mem hlt) hq.1
  rw [getElem!_pos m.atomics li hlt]
  exact ⟨hlt, hq.1, this⟩

/-- The counter's location when an atomic op makes it: the block's bytes as its first message. -/
def loc0 (m : Mem) : ALoc :=
  { block := 1, off := 0, len := 4,
    msgs := #[{ id := m.nextMsg, bytes := Proto.curBytes m 1 0 4, clock := plainClock m 1 0 4,
                relClock := #[] }] }

/-- The lookup of an atomic op on the counter (`locIdx 1 0 4`) gives the counter's location. -/
theorem cntAt_locIdx {tot li : Nat} {m m₁ : Mem} (hc : CntOk tot m)
    (h0 : 0 < m.threads.size)
    (h : ((locIdx 1 0 4).run m).run = some (.ok (li, m₁))) :
    CntAt tot li m₁ ∧ m₁.threads = m.threads ∧ m₁.clocks = m.clocks ∧ m₁.blocks = m.blocks ∧
      m₁.footprint = m.footprint ∧ m₁.current = m.current := by
  obtain ⟨honly, hnone, hsome, hpw⟩ := hc
  cases hf : m.atomics.findIdx? isCnt with
  | none =>
    obtain ⟨htot, hdec, hno⟩ := hnone hf
    obtain ⟨rfl, rfl⟩ := Proto.locIdx_new hf (fun l hl hb _ _ => by
      have := Array.findIdx?_eq_none_iff.mp hf l hl
      simp [isCnt, hb, (honly l hl hb).1] at this) h
    change CntAt tot m.atomics.size
      { m with atomics := m.atomics.push (loc0 m), nextMsg := m.nextMsg + 1 } ∧ _
    have hget : (m.atomics.push (loc0 m))[m.atomics.size]! = loc0 m := by
      rw [getElem!_pos _ _ (by simp)]; simp
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpw⟩, rfl, rfl, rfl, rfl, rfl⟩
    · simp [Array.findIdx?_push, hf, isCnt, loc0]
    · intro l hl hb
      rcases Array.mem_push.mp hl with hl | rfl
      · exact absurd hb (hno l hl)
      · exact ⟨rfl, rfl⟩
    · simp only [hget]; simp [loc0, htot]
    · intro j hj; simp only [hget] at hj; simp [loc0] at hj
    · intro j hj
      simp only [hget] at hj ⊢
      simp [loc0] at hj; subst hj; simpa [loc0] using hdec
    · simp only [hget]; rfl
    · intro j hj
      simp only [hget] at hj ⊢
      simp [loc0] at hj; subst hj
      exact ⟨0, h0, Proto.plainClock_le_of fun e he hh => hpw e he hh 0 h0⟩
    · simp only [hget]
      intro e he hh
      simpa [ALoc.lastClock, loc0] using Proto.plainLe_plainClock m 1 0 4 e he hh
  | some i =>
    obtain ⟨hsz, hch, hval, hlast, hclk, hpl⟩ := hsome i hf
    have hlt := (Array.findIdx?_eq_some_iff_getElem.mp hf).1
    have hq := (Array.findIdx?_eq_some_iff_getElem.mp hf).2.1
    simp only [isCnt, Bool.and_eq_true, beq_iff_eq] at hq
    have hlen : (m.atomics[i]!).len = 4 := by
      rw [getElem!_pos m.atomics i hlt]; exact (honly _ (Array.getElem_mem hlt) hq.1).2
    obtain ⟨rfl, rfl⟩ := Proto.locIdx_found hf hlen hlast hpl h
    exact ⟨⟨hf, honly, hsz, hch, hval, hlast, hclk, hpl, hpw⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- The counter with one more RMW message `msg`, stated field by field. -/
theorem cntAt_push {tot li : Nat} {m₁ M : Mem} {msg : Msg} {blk : Block}
    (hc : CntAt tot li m₁) (hbs : 4 ≤ blk.bytes.size)
    (hat : M.atomics = m₁.atomics.set! li
      { m₁.atomics[li]! with msgs := (m₁.atomics[li]!).msgs.push msg })
    (hbl : M.blocks[1]? = some { blk with bytes := writeBytes blk.bytes 0 msg.bytes })
    (hth : M.threads = m₁.threads)
    (hcl : ∀ u : Nat, VClock.le (m₁.clocks[u]!) (M.clocks[u]!) = true)
    (hrmw : msg.rmwOf = some ((m₁.atomics[li]!).msgs[tot]!).id)
    (hval : (intOfBytes 32 msg.bytes).run = some (.ok (BitVec.ofNat 32 (tot + 1))))
    (hms : msg.bytes.size = 4)
    (hmc : ∃ u < m₁.threads.size, VClock.le msg.clock (M.clocks[u]!) = true)
    (hmp : Proto.PlainLe M 1 0 4 msg.clock)
    (hpw : ∀ e ∈ M.footprint, plainHit 1 0 4 e = true → ∀ u < M.threads.size,
      VClock.le e.clock (M.clocks[u]!) = true) :
    CntAt (tot + 1) li M := by
  obtain ⟨hlt, hblk, hoff, hlen⟩ := cntAt_len hc
  have hsz := hc.size
  have hget : M.atomics[li]! = { m₁.atomics[li]! with msgs := (m₁.atomics[li]!).msgs.push msg } := by
    rw [hat, getElem!_set! _ _ hlt, ite_eq_left rfl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpw⟩
  · rw [hat, findIdx?_set! hlt]
    · exact hc.find
    · simp [isCnt, getElem!_pos m₁.atomics li hlt]
  · intro l hl hb
    rw [hat, Array.set!_eq_setIfInBounds] at hl
    rcases Array.mem_or_eq_of_mem_setIfInBounds hl with hl | rfl
    · exact hc.only l hl hb
    · exact ⟨hoff, hlen⟩
  · rw [hget]; simp [hsz]
  · intro j hj
    simp only [hget, Array.size_push] at hj ⊢
    rw [Array.getElem_push, Array.getElem_push]
    split
    · rename_i h1; rw [dite_eq_left (by omega)]; exact hc.chain j h1
    · rename_i h1
      have hj' : j = tot := by omega
      subst hj'
      rw [dite_eq_left (by omega), hrmw, getElem!_pos _ _ (by omega)]
  · intro j hj
    simp only [hget, Array.size_push] at hj ⊢
    rw [Array.getElem_push]
    split
    · rename_i h1; exact hc.val j h1
    · have hj' : j = tot + 1 := by omega
      subst hj'; exact hval
  · rw [hget]
    unfold Proto.ALoc.lastBytes Proto.curBytes
    simp only [Array.back?_push, Option.map_some, Option.getD_some, hbl]
    have := extract_writeBytes blk.bytes 0 msg.bytes (by omega)
    rw [hms] at this; simpa using this.symm
  · intro j hj
    simp only [hget, Array.size_push] at hj ⊢
    rw [Array.getElem_push]
    split
    · rename_i h1
      obtain ⟨u, hu, hle⟩ := hc.clk j h1
      exact ⟨u, hth ▸ hu, VClock.le_trans hle (hcl u)⟩
    · obtain ⟨u, hu, hle⟩ := hmc
      exact ⟨u, hth ▸ hu, hle⟩
  · rw [hget]
    intro e he hh
    simpa [ALoc.lastClock] using hmp e he hh

/-- An RMW increment at the counter: it reads the newest message (the value `tot`) and adds
message `tot + 1`. -/
theorem cntAt_rmw {tot li c pos : Nat} {m₁ : Mem} {old : BitVec 32} (hc : CntAt tot li m₁)
    (hcur : m₁.current < m₁.threads.size) (hcs : m₁.clocks.size = m₁.threads.size)
    (hb1 : ∃ blk, m₁.blocks[1]? = some blk ∧ 4 ≤ blk.bytes.size)
    (hpos : (loadOpts m₁ li .seqCst true)[c]? = some pos)
    (hd : (intOfBytes 32 ((m₁.atomics[li]!).msgs[pos]!).bytes).run = some (.ok old)) :
    old = BitVec.ofNat 32 tot ∧
    CntAt (tot + 1) li (Proto.rmwM m₁ li pos .seqCst ((m₁.atomics[li]!).msgs[pos]!)
      (RmwOp.add.apply false old 1)) ∧
    (Proto.rmwM m₁ li pos .seqCst ((m₁.atomics[li]!).msgs[pos]!)
      (RmwOp.add.apply false old 1)).threads = m₁.threads ∧
    (Proto.rmwM m₁ li pos .seqCst ((m₁.atomics[li]!).msgs[pos]!)
      (RmwOp.add.apply false old 1)).clocks = m₁.clocks.set! m₁.current
        (VClock.merge (m₁.clocks[m₁.current]!) ((m₁.atomics[li]!).msgs[pos]!).relClock) ∧
    (Proto.rmwM m₁ li pos .seqCst ((m₁.atomics[li]!).msgs[pos]!)
      (RmwOp.add.apply false old 1)).footprint = m₁.footprint ∧
    (∀ b : Nat, b ≠ 1 → (Proto.rmwM m₁ li pos .seqCst ((m₁.atomics[li]!).msgs[pos]!)
      (RmwOp.add.apply false old 1)).blocks[b]? = m₁.blocks[b]?) ∧
    (∀ blk', m₁.blocks[1]? = some blk' → ∃ blk'', (Proto.rmwM m₁ li pos .seqCst
      ((m₁.atomics[li]!).msgs[pos]!) (RmwOp.add.apply false old 1)).blocks[1]? = some blk'' ∧
      blk''.live = blk'.live ∧ blk''.bytes.size = blk'.bytes.size ∧ blk''.kind = blk'.kind ∧
      blk''.addr = blk'.addr) ∧
    (Proto.rmwM m₁ li pos .seqCst ((m₁.atomics[li]!).msgs[pos]!)
      (RmwOp.add.apply false old 1)).current = m₁.current := by
  obtain ⟨hlt, hblk, hoff, hlen⟩ := cntAt_len hc
  have hsz := hc.size
  rw [Proto.loadOpts_chain (by omega) hc.chain] at hpos
  have hcp : c = 0 ∧ pos = tot := by
    rcases c with _ | c
    · simp at hpos; omega
    · simp at hpos
  obtain ⟨rfl, rfl⟩ := hcp
  have hpos' : pos < (m₁.atomics[li]!).msgs.size := by omega
  rw [getElem!_pos (m₁.atomics[li]!).msgs pos hpos', hc.val pos hpos'] at hd
  simp only [Option.some.injEq, Except.ok.injEq] at hd
  subst hd
  refine ⟨rfl, ?_⟩
  obtain ⟨blk, hb, hbs⟩ := hb1
  generalize hrd : (m₁.atomics[li]!).msgs[pos]! = rd
  have hrd' : rd = (m₁.atomics[li]!).msgs[pos] := by rw [← hrd, getElem!_pos (m₁.atomics[li]!).msgs pos hpos']
  -- The memory after the RMW, field by field.
  have hins := insertM_last (m := Proto.acqM (m₁.leaveSc (m₁.weakRead .seqCst rd)) rd.relClock) (li := li)
    (msg := Proto.rmwMsg (Proto.acqM (m₁.leaveSc (m₁.weakRead .seqCst rd)) rd.relClock) .seqCst rd (RmwOp.add.apply false (BitVec.ofNat 32 pos) 1))
    (blk := blk) (by simpa [Proto.acqM, hblk] using hb)
  simp only [Proto.acqM, Mem.leaveSc] at hins
  have hM : Proto.rmwM m₁ li pos .seqCst rd (RmwOp.add.apply false (BitVec.ofNat 32 pos) 1) =
      Proto.observeM (Proto.insertM (Proto.acqM (m₁.leaveSc (m₁.weakRead .seqCst rd)) rd.relClock) li (pos + 1)
        (Proto.rmwMsg (Proto.acqM (m₁.leaveSc (m₁.weakRead .seqCst rd)) rd.relClock) .seqCst rd
          (RmwOp.add.apply false (BitVec.ofNat 32 pos) 1))) li m₁.nextMsg := rfl
  rw [hM, ← hsz]
  simp only [Proto.acqM, Mem.leaveSc] at hins ⊢
  rw [hins]
  have hcl : m₁.current < m₁.clocks.size := hcs ▸ hcur
  refine ⟨?_, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · rw [hsz]
    refine cntAt_push (blk := blk) hc hbs rfl ?_ rfl (fun u => ?_) ?_ ?_ ?_ ⟨m₁.current, hcur, ?_⟩
      (fun e he hh => ?_) (fun e he hh u hu => ?_)
    · simp only [Proto.observeM, hblk, hoff, Array.set!_eq_setIfInBounds]
      rw [Array.getElem?_setIfInBounds_self_of_lt (Array.getElem?_eq_some_iff.mp hb).1]
    · simp only [Proto.observeM]
      rw [getElem!_set! _ _ hcl]
      split
      · subst_vars; exact VClock.le_merge_left _ _
      · exact VClock.le_refl _
    · rw [hrd]; rfl
    · simp only [Proto.rmwMsg, RmwOp.apply]
      rw [intOfBytes_rmw, BitVec.ofNat_add]; rfl
    · exact LawfulEnc.size_encode (α := BitVec 32) _
    · simp only [Proto.observeM, Proto.rmwMsg]
      exact VClock.le_refl _
    · simp only [Proto.observeM, Proto.rmwMsg]
      rw [getElem!_set! _ _ hcl, ite_eq_left rfl]
      exact VClock.le_trans (hc.pw e he hh _ hcur) (VClock.le_merge_left _ _)
    · simp only [Proto.observeM]
      rw [getElem!_set! _ _ hcl]
      split
      · subst_vars; exact VClock.le_trans (hc.pw e he hh _ hcur) (VClock.le_merge_left _ _)
      · exact hc.pw e he hh u hu
  · intro b hb'
    simp only [Proto.observeM, hblk, Array.set!_eq_setIfInBounds]
    rw [Array.getElem?_setIfInBounds_ne (Ne.symm hb')]
  · intro blk' hb'
    rw [hb, Option.some.injEq] at hb'
    subst hb'
    have hb1 : 1 < m₁.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Proto.observeM, hblk, hoff, Array.set!_eq_setIfInBounds]
    rw [Array.getElem?_setIfInBounds_self_of_lt hb1]
    refine ⟨_, rfl, rfl, ?_, rfl, rfl⟩
    have h4 : ∀ v : BitVec 32, (padTo (intSize 32) (intBytes v)).size = 4 :=
      fun v => LawfulEnc.size_encode (α := BitVec 32) v
    exact writeBytes_size _ _ _ (by simp only [Proto.rmwMsg, h4]; omega)

/-- A read of a context by a thread does not race. -/
theorem noRace_b0 {m : Mem} {o l : Nat} (hf : FpOk m) (hcur : m.current < m.threads.size) :
    NoRace m 0 o l .read := by
  refine Proto.noRace_of fun e he hb _ _ => ?_
  rcases hf e he with ⟨_, hk⟩ | ⟨h1, _⟩ | ⟨_, _, hc⟩ | ⟨h2, _⟩
  · exact .inr (by rw [hk]; rfl)
  · rw [hb] at h1; cases h1
  · exact .inl (hc _ hcur)
  · rw [hb] at h2; cases h2

/-- An atomic access to the counter does not race. -/
theorem noRace_b1 {m : Mem} {o l : Nat} {k : AccessKind} (hf : FpOk m)
    (hcur : m.current < m.threads.size) (hk : k.isAtomic = true) : NoRace m 1 o l k := by
  refine Proto.noRace_of fun e he hb _ _ => ?_
  rcases hf e he with ⟨h0, _⟩ | ⟨_, ha⟩ | ⟨_, _, hc⟩ | ⟨h2, _⟩
  · rw [hb] at h0; cases h0
  · exact .inr (racePair_atomic ha hk)
  · exact .inl (hc _ hcur)
  · rw [hb] at h2; cases h2

/-- `main`'s access to the handles does not race. -/
theorem noRace_b2 {m : Mem} {o l : Nat} {k : AccessKind} (hf : FpOk m) (h0 : m.current = 0) :
    NoRace m 2 o l k := by
  refine Proto.noRace_of fun e he hb _ _ => ?_
  rcases hf e he with ⟨h0', _⟩ | ⟨h1, _⟩ | ⟨h01, _, _⟩ | ⟨_, hc⟩
  · rw [hb] at h0'; cases h0'
  · rw [hb] at h1; cases h1
  · rcases h01 with h | h <;> rw [hb] at h <;> cases h
  · exact .inl (h0 ▸ hc)

/-- The clocks after a `recordAccess`: the current thread's clock is bumped. -/
theorem recordAt_clock {m : Mem} {b o l : Nat} {k : AccessKind}
    (hcl : m.current < m.clocks.size) (u : Nat) :
    (m.recordAt b o l k).clocks[u]! =
      if u = m.current then VClock.bump (m.clocks[m.current]!) m.current else m.clocks[u]! := by
  simp only [Mem.recordAt]; rw [getElem!_set! _ _ hcl]

/-- `FpOk` after a step that keeps or adds entries, grows each clock, and gives a new thread a
clock above `main`'s. -/
theorem fpOk_step {m m' : Mem} (hf : FpOk m)
    (hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ (e.block = 0 ∧ e.kind = .read) ∨
      (e.block = 1 ∧ e.kind.isAtomic = true) ∨ (e.block = 2 ∧ VClock.le e.clock (m'.clocks[0]!) = true))
    (hle : ∀ u : Nat, u < m.threads.size → VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hnew : ∀ u : Nat, m.threads.size ≤ u → u < m'.threads.size →
      VClock.le (m.clocks[0]!) (m'.clocks[u]!) = true)
    (h0 : 0 < m.threads.size) : FpOk m' := by
  intro e he
  rcases hfp e he with he | h | h | h
  · rcases hf e he with h | h | ⟨hb, hk, hc⟩ | ⟨hb, hc⟩
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr (.inl ⟨hb, hk, fun u hu => ?_⟩))
      by_cases hu' : u < m.threads.size
      · exact VClock.le_trans (hc u hu') (hle u hu')
      · exact VClock.le_trans (hc 0 h0) (hnew u (by omega) hu)
    · exact .inr (.inr (.inr ⟨hb, VClock.le_trans hc (hle 0 h0)⟩))
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr h))

/-- A `recordAccess` of a context read, an atomic access to the counter, or `main`'s access to
the handles keeps `Ex`. -/
theorem ex_recordAt {G : ThreadId → Gh} {m : Mem} {b o l : Nat} {k : AccessKind} (he : Ex G m)
    (hk : (b = 0 ∧ k = .read) ∨ (b = 1 ∧ k.isAtomic = true) ∨ (b = 2 ∧ m.current = 0))
    (hcur : m.current < m.threads.size) (hcs : m.clocks.size = m.threads.size) :
    Ex G (m.recordAt b o l k) := by
  obtain ⟨h0, h1, h2, hf, hsp, s, J, w, hG, hd⟩ := he
  refine ⟨h0, h1, h2, ?_, hsp, s, J, w, hG, hd⟩
  have hcl : m.current < m.clocks.size := hcs ▸ hcur
  refine fpOk_step hf (fun e he' => ?_) (fun u _ => ?_)
    (fun u h1 h2 => absurd h2 (Nat.not_lt.mpr h1)) (Nat.lt_of_le_of_lt (Nat.zero_le _) hcur)
  · simp only [Mem.recordAt, Array.mem_push] at he'
    rcases he' with he' | rfl
    · exact .inl he'
    · right
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, hk⟩ | ⟨rfl, hc0⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨rfl, hk⟩)
      · refine .inr (.inr ⟨rfl, ?_⟩)
        rw [recordAt_clock hcl 0, ite_eq_left hc0.symm]; exact VClock.le_refl _
  · rw [recordAt_clock hcl]; split
    · subst_vars; exact VClock.le_bump _ _
    · exact VClock.le_refl _

/-! ## The invariant under a step -/

/-- A step that keeps the threads, the contexts and the counter, and only makes the current
thread's clock larger (a load, a store to another block, `recordAccess`), keeps the invariant. The
current thread has not ended. -/
theorem inv_frame {G : ThreadId → Gh} {m m' : Mem} (hi : Inv n G m)
    (hcur : ∀ p, G m.current ≠ .bump p n.toNat true)
    (hth : m'.threads = m.threads) (hcs : m'.clocks.size = m.clocks.size)
    (hle : ∀ u : Nat, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hne : ∀ u : Nat, u ≠ m.current → m'.clocks[u]! = m.clocks[u]!)
    (hb0 : m'.blocks[0]? = m.blocks[0]?) (hat : m'.atomics = m.atomics)
    (hb1 : Proto.curBytes m' 1 0 4 = Proto.curBytes m 1 0 4)
    (hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨
      ∃ u < m.threads.size, VClock.le e.clock (m'.clocks[u]!) = true)
    (hpf : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ plainHit 1 0 4 e = false) :
    Inv n G m' := by
  obtain ⟨s, J, w, hG0, hs4, hsz, hcl, hkid, hnone, hnd, hJ, hjoined, hj0, hctx, hcnt, hfp0⟩ := hi
  refine ⟨s, J, w, hG0, hs4, hth ▸ hsz, hcs ▸ hcl, hkid, hnone, hnd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨h1, h2, ⟨p, hp⟩, hc, hlt, hj⟩ := hJ u hu
    refine ⟨h1, h2, ⟨p, hp⟩, ?_, hth ▸ hlt, by rw [← getElem_of_eq hth.symm hlt]; exact hj⟩
    have hu' : u ≠ m.current := fun e => hcur p (e ▸ hp)
    rw [hne u hu']
    exact VClock.le_trans hc (hle 0)
  · intro u h hj; exact hjoined u (hth ▸ h) (by simpa [hth] using hj)
  · obtain ⟨h, hj⟩ := hj0; exact ⟨hth ▸ h, by simp only [hth]; exact hj⟩
  · intro blk hb; rw [hb0] at hb; exact hctx blk hb
  · obtain ⟨hc1, hc2, hc3, hc4⟩ := hcnt
    refine ⟨hat ▸ hc1, fun h => ?_, fun i h => ?_, fun e he hh u hu => ?_⟩
    · rw [hat] at h; obtain ⟨a, b, c⟩ := hc2 h; exact ⟨a, hb1 ▸ b, hat ▸ c⟩
    · rw [hat] at h ⊢
      obtain ⟨a, b, c, d, e, f⟩ := hc3 i h
      refine ⟨a, b, c, hb1 ▸ d, fun j hj => ?_, f.of_fp hpf⟩
      obtain ⟨u, hu, hl⟩ := e j hj
      exact ⟨u, hth ▸ hu, VClock.le_trans hl (hle u)⟩
    · rcases hpf e he with he | hn
      · exact VClock.le_trans (hc4 e he hh u (hth ▸ hu)) (hle u)
      · rw [hn] at hh; cases hh
  · intro e he
    rcases hfp e he with he | ⟨u, hu, hl⟩
    · obtain ⟨u, hu, hl⟩ := hfp0 e he
      exact ⟨u, hth ▸ hu, VClock.le_trans hl (hle u)⟩
    · exact ⟨u, hth ▸ hu, hl⟩

/-- `recordAccess` by a thread that has not ended keeps the invariant. -/
theorem inv_recordAt {G : ThreadId → Gh} {m : Mem} {b o len : Nat} {k : AccessKind}
    (hi : Inv n G m) (hcur : ∀ p, G m.current ≠ .bump p n.toNat true)
    (hlt : m.current < m.threads.size) (hn1 : b = 1 → k ≠ .write) :
    Inv n G (m.recordAt b o len k) := by
  have hcl : m.clocks.size = m.threads.size := by
    obtain ⟨s, J, w, -, -, hsz, hcl, -⟩ := hi; rw [hsz, hcl]
  have hget : ∀ u : Nat, (m.recordAt b o len k).clocks[u]! =
      if u = m.current then VClock.bump (m.clocks[m.current]!) m.current else m.clocks[u]! := by
    intro u
    simp only [Mem.recordAt, Array.set!_eq_setIfInBounds]
    by_cases hu : u < m.clocks.size
    · have hu' : u < (m.clocks.setIfInBounds m.current
          (VClock.bump (m.clocks[m.current]!) m.current)).size := by simpa using hu
      rw [getElem!_pos _ u hu', getElem!_pos m.clocks u hu, Array.getElem_setIfInBounds hu]
      by_cases h : u = m.current
      · subst h; simp
      · simp [Ne.symm h, h]
    · have hu' : ¬ u < (m.clocks.setIfInBounds m.current
          (VClock.bump (m.clocks[m.current]!) m.current)).size := by simpa using hu
      rw [getElem!_neg _ u hu', getElem!_neg m.clocks u hu]
      have : u ≠ m.current := fun h => hu (h ▸ hcl ▸ hlt)
      simp [this]
  refine inv_frame n hi hcur rfl (by simp [Mem.recordAt]) (fun u => ?_) (fun u hu => ?_) rfl rfl
    (by simp [Proto.curBytes, Mem.recordAt]) (fun e he => ?_) (fun e he => ?_)
  · rw [hget u]; split
    · subst_vars; exact VClock.le_bump _ _
    · exact VClock.le_refl _
  · rw [hget u, ite_eq_right_iff.mpr (fun h => absurd h hu)]
  · simp only [Mem.recordAt, Array.mem_push] at he
    rcases he with he | rfl
    · exact .inl he
    · refine .inr ⟨m.current, hlt, ?_⟩
      show VClock.le _ ((m.recordAt b o len k).clocks[m.current]!) = true
      rw [hget, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; exact VClock.le_refl _
  · simp only [Mem.recordAt, Array.mem_push] at he
    rcases he with he | rfl
    · exact .inl he
    · exact .inr (Proto.plainHit_false_of hn1)

/-- A `bump` thread's increment keeps the invariant, with one more increment in its ghost
value. -/
theorem inv_rmw {G : ThreadId → Gh} {m m' : Mem} {t : ThreadId} {p : Ptr} {i c : Nat}
    {old : BitVec 32} (hi : Inv n G m) (he : Ex G m) (hg : G t = .bump p i false)
    (hcur : m.current = t)
    (h : ((atomicRmwAt c .add false .seqCst 4 counterPtr (1 : BitVec 32)).run m).run =
      some (.ok (old, m'))) :
    Inv n (Conc.upd G t (.bump p (i + 1) false)) m' ∧ Ex (Conc.upd G t (.bump p (i + 1) false)) m' ∧
      m'.current = m.current := by
  have hnd : ∀ q, G m.current ≠ .bump q n.toNat true := by
    intro q hq; rw [hcur, hg] at hq; cases hq
  have hiR := inv_recordAt (b := 1) (o := 0) (len := 4) (k := .atomicWrite) (hn1 := by decide) n hi hnd (by
    obtain ⟨s, J, w, hG0, -, hsz, -, -, hnone, -⟩ := hi
    have : t ≤ s := Nat.le_of_not_lt fun h => by rw [hnone t h] at hg; cases hg
    rw [hcur, hsz]; exact Nat.lt_succ_of_le this)
  obtain ⟨s, J, w, hG0, hs4, hsz, hcs, hkid, hnone, hnd', hJ, hjoined, hj0, hctx, hcnt, hfp⟩ := hi
  have ht0 : t ≠ 0 := fun e => by subst e; rw [hG0] at hg; cases hg
  have hts : t ≤ s := Nat.le_of_not_lt fun h => by rw [hnone t h] at hg; cases hg
  obtain ⟨c0, d0, hkt⟩ := hkid t (Nat.pos_of_ne_zero ht0) hts
  rw [hg] at hkt; cases hkt
  obtain ⟨b, blk, o, li, m₁, pos, ha, -, hl, hpos, hd, rfl⟩ := Proto.atomicRmwAt_ok h
  have ha' := (Proto.accessW_pure (show (m.accessW _ _ _).run = _ from congrArg ExceptT.run ha)).1
  obtain ⟨hb, hblk, -, -, hbs, -, ho⟩ := access_eq ha'
  simp only [counterPtr, Option.some.injEq] at hb ho
  subst hb; subst ho
  obtain ⟨sR, JR, wR, hG0R, _, hszR, hcsR, _, _, _, _, _, _, _, hcntR, hfpR⟩ := hiR
  rw [hG0] at hG0R; cases hG0R
  have hl' : ((locIdx 1 0 4).run (m.recordAt 1 0 4 .atomicWrite)).run = some (.ok (li, m₁)) := hl
  obtain ⟨hcat, hth1, hcl1, hbl1, hfp1, hcu1⟩ := cntAt_locIdx hcntR (by rw [hszR]; omega) hl'
  have hcu1' : m₁.current = t := hcu1.trans hcur
  have hth1' : m₁.threads = m.threads := hth1
  have hcur1 : m₁.current < m₁.threads.size := by
    rw [hcu1', hth1', hsz]; exact Nat.lt_succ_of_le hts
  have hcs1 : m₁.clocks.size = m₁.threads.size := by rw [hcl1, hth1]; exact hcsR.trans hszR.symm
  have h4 : intSize 32 = 4 := rfl
  have hb1 : ∃ blk', m₁.blocks[1]? = some blk' ∧ 4 ≤ blk'.bytes.size :=
    ⟨blk, by rw [hbl1]; exact hblk, by rw [h4] at hbs; simp [counterPtr] at hbs; omega⟩
  obtain ⟨-, hcat', hth', hcl', hfp', hb0', hblk1', hcu'⟩ := cntAt_rmw hcat hcur1 hcs1 hb1 hpos hd
  have hclR : ∀ u : Nat, (m.recordAt 1 0 4 .atomicWrite).clocks[u]! =
      if u = t then VClock.bump (m.clocks[t]!) t else m.clocks[u]! := by
    intro u
    simp only [Mem.recordAt, hcur]
    rw [getElem!_set! _ _ (by rw [hcs]; exact Nat.lt_succ_of_le hts)]
  have hclt : m₁.current < m₁.clocks.size := hcs1 ▸ hcur1
  have hcl'' : ∀ u : Nat, u ≠ t →
      (Proto.rmwM m₁ li pos .seqCst ((m₁.atomics[li]!).msgs[pos]!)
        (RmwOp.add.apply false old 1)).clocks[u]! = m.clocks[u]! := by
    intro u hu
    rw [hcl', getElem!_set! _ _ hclt, hcu1', ite_eq_right hu, hcl1, hclR u, ite_eq_right hu]
  have hgrow : ∀ u : Nat, VClock.le ((m.recordAt 1 0 4 .atomicWrite).clocks[u]!)
      ((Proto.rmwM m₁ li pos .seqCst ((m₁.atomics[li]!).msgs[pos]!)
        (RmwOp.add.apply false old 1)).clocks[u]!) = true := by
    intro u
    rw [hcl', getElem!_set! _ _ hclt, ← hcl1]
    split
    · rename_i hu; rw [hu]; exact VClock.le_merge_left _ _
    · exact VClock.le_refl _
  refine ⟨?_, ?_, hcu'.trans hcu1⟩
  rotate_left
  · -- `Ex` after the RMW.
    have hcurm : m.current < m.threads.size := by rw [hcur, hsz]; exact Nat.lt_succ_of_le hts
    obtain ⟨B0, B1, B2, hf, hsp, s', J', w', hG', hd'⟩ :=
      ex_recordAt (b := 1) (o := 0) (l := 4) (k := .atomicWrite) he (.inr (.inl ⟨rfl, rfl⟩))
        hcurm (by rw [hcs, hsz])
    have hbR : ∀ b : Nat, b ≠ 1 → (Proto.rmwM m₁ li pos .seqCst ((m₁.atomics[li]!).msgs[pos]!)
        (RmwOp.add.apply false old 1)).blocks[b]? = (m.recordAt 1 0 4 .atomicWrite).blocks[b]? :=
      fun b hb => by rw [hb0' b hb, hbl1]
    have hthM : (Proto.rmwM m₁ li pos .seqCst ((m₁.atomics[li]!).msgs[pos]!)
        (RmwOp.add.apply false old 1)).threads = (m.recordAt 1 0 4 .atomicWrite).threads := by
      rw [hth', hth1]
    refine ⟨?_, ?_, ?_, ?_, ?_, s', J', w', by rw [Conc.upd_ne _ _ (Ne.symm ht0)]; exact hG', ?_⟩
    · obtain ⟨blk0, hb, r⟩ := B0; exact ⟨blk0, by rw [hbR 0 (by omega)]; exact hb, r⟩
    · obtain ⟨blk1, hb, hl, hs, hk, ha⟩ := B1
      obtain ⟨blk'', hb'', hl', hs', hk', ha'⟩ := hblk1' blk1 (by rw [hbl1]; exact hb)
      exact ⟨blk'', hb'', hl' ▸ hl, hs' ▸ hs, hk' ▸ hk, ha' ▸ ha⟩
    · obtain ⟨blk2, hb, r⟩ := B2; exact ⟨blk2, by rw [hbR 2 (by omega)]; exact hb, r⟩
    · refine fpOk_step hf (fun e he' => .inl (by rw [hfp', hfp1] at he'; exact he'))
        (fun u _ => hgrow u) (fun u h1 h2 => absurd h2 (by rw [hthM]; exact Nat.not_lt.mpr h1))
        (by rw [hszR]; exact Nat.succ_pos _)
    · intro r hr; rw [hthM] at hr; exact hsp r hr
    · refine ⟨fun blk hb => ?_, fun u r hu hr => ?_⟩
      · rw [hbR 2 (by omega)] at hb; exact hd'.1 blk hb
      · rw [hthM] at hr; exact hd'.2 u r hu hr
  have htot : total (Conc.upd G t (.bump (ctxPtr (t - 1)) (i + 1) false)) s = total G s + 1 := by
    have := total_upd (G := G) (g := .bump (ctxPtr (t - 1)) (i + 1) false)
      (Nat.pos_of_ne_zero ht0) hts
    rw [hg] at this; simp only [Gh.count] at this; omega
  refine ⟨s, J, w, by rw [Conc.upd_ne _ _ (Ne.symm ht0)]; exact hG0, hs4, ?_, ?_, ?_, ?_, hnd', ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [hth', hth1']; exact hsz
  · rw [hcl']; simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    rw [hcl1]; exact hcsR
  · intro u h1 h2
    by_cases hu : u = t
    · subst hu; exact ⟨i + 1, false, Conc.upd_self _ _ _⟩
    · rw [Conc.upd_ne _ _ hu]; exact hkid u h1 h2
  · intro u hu
    rw [Conc.upd_ne _ _ (Nat.ne_of_gt (Nat.lt_of_le_of_lt hts hu))]; exact hnone u hu
  · intro u hu
    obtain ⟨h1, h2, ⟨q, hq⟩, hc, hlt, hj⟩ := hJ u hu
    have hut : u ≠ t := fun e => by subst e; rw [hg] at hq; cases hq
    have e := (hth'.trans hth1').symm
    refine ⟨h1, h2, ⟨q, by rw [Conc.upd_ne _ _ hut]; exact hq⟩, ?_, e ▸ hlt,
      by rw [← getElem_of_eq e hlt]; exact hj⟩
    rw [hcl'' u hut, hcl'' 0 (Ne.symm ht0)]; exact hc
  · intro u h hj
    have e := hth'.trans hth1'
    exact hjoined u (e ▸ h) (by rw [← getElem_of_eq e h]; exact hj)
  · obtain ⟨h, hj⟩ := hj0
    have e := (hth'.trans hth1').symm
    exact ⟨e ▸ h, by rw [← getElem_of_eq e h]; exact hj⟩
  · intro blk' hb'
    rw [hb0' 0 (by omega), hbl1] at hb'
    exact hctx blk' hb'
  · rw [htot]; exact cntOk_of_cntAt hcat'
  · intro e he
    rw [hfp', hfp1] at he
    obtain ⟨u, hu, hle⟩ := hfpR e he
    exact ⟨u, by rw [hth', hth1']; exact hu, VClock.le_trans hle (hgrow u)⟩

/-- Two states of the invariant with the same `main` ghost value have the same threads. -/
theorem inv_size {G G' : ThreadId → Gh} {m m' : Mem} (hi : Inv n G m) (hi' : Inv n G' m')
    (h0 : G' 0 = G 0) : m'.threads.size = m.threads.size := by
  obtain ⟨s, J, w, hG0, -, hsz, -⟩ := hi
  obtain ⟨s', J', w', hG0', -, hsz', -⟩ := hi'
  rw [h0, hG0] at hG0'; cases hG0'
  rw [hsz, hsz']

/-- A thread with a `bump` ghost value is thread `k + 1` with context `ctxPtr k`, `k < 4`. -/
theorem inv_kid {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {p : Ptr} {c : Nat} {d : Bool}
    (hi : Inv n G m) (hg : G u = .bump p c d) :
    1 ≤ u ∧ u < m.threads.size ∧ u - 1 < 4 ∧ p = ctxPtr (u - 1) := by
  obtain ⟨s, J, w, hG0, hs4, hsz, -, hkid, hnone, -⟩ := hi
  have hu0 : u ≠ 0 := fun e => by subst e; rw [hG0] at hg; cases hg
  have hus : u ≤ s := Nat.le_of_not_lt fun h => by rw [hnone u h] at hg; cases hg
  obtain ⟨c', d', hk⟩ := hkid u (Nat.pos_of_ne_zero hu0) hus
  rw [hg] at hk; cases hk
  exact ⟨Nat.pos_of_ne_zero hu0, by rw [hsz]; exact Nat.lt_succ_of_le hus,
    Nat.sub_one_lt_of_le (Nat.pos_of_ne_zero hu0) (Nat.le_trans hus hs4), rfl⟩

theorem ctx_off (k j : Nat) : ((ctxPtr k).add (j : Int)).off.toNat = 16 * k + j := by
  simp only [ctxPtr, Ptr.add]; omega

/-- `bump` loads `n` from its context. -/
theorem load_n {G : ThreadId → Gh} {m m₁ : Mem} {u : ThreadId} {p : Ptr} {c : Nat} {d : Bool}
    {a : BitVec 32} (hi : Inv n G m) (he : Ex G m) (hg : G u = .bump p c d)
    (h : ((load (BitVec 32) 4 (p.add 8)).run m).run = some (.ok (a, m₁))) :
    a = n ∧ ∃ o, m₁ = m.recordAt 0 o 4 .read := by
  obtain ⟨-, -, hk4, rfl⟩ := inv_kid n hi hg
  obtain ⟨b, blk, o, ha, -, hd, rfl⟩ := Proto.load_ok h
  obtain ⟨hb, hblk, -, -, -, -, ho⟩ := access_eq ha
  simp only [ctxPtr, Ptr.add, Option.some.injEq] at hb
  subst hb
  rw [Mem.readAt_of_ne (he.1.kind_ne hblk)]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hctx, _⟩ := hi
  have hv := (hctx blk hblk (u - 1) hk4).2
  have ho' : o = 16 * (u - 1) + 8 := by rw [ho]; exact ctx_off (u - 1) 8
  subst ho'
  rw [show 16 * (u - 1) + 8 + Enc.size (BitVec 32) = 16 * (u - 1) + 12 from rfl,
    decodeLoad_run_of_decode hv] at hd
  simp only [Option.some.injEq, Except.ok.injEq] at hd
  exact ⟨hd.symm, _, rfl⟩

/-- `bump` loads the counter's address from its context. -/
theorem load_cnt {G : ThreadId → Gh} {m m₁ : Mem} {u : ThreadId} {p : Ptr} {c : Nat} {d : Bool}
    {a : Ptr} (hi : Inv n G m) (he : Ex G m) (hg : G u = .bump p c d)
    (h : ((load Ptr 8 p).run m).run = some (.ok (a, m₁))) :
    a = counterPtr ∧ ∃ o, m₁ = m.recordAt 0 o 8 .read := by
  obtain ⟨-, -, hk4, rfl⟩ := inv_kid n hi hg
  obtain ⟨b, blk, o, ha, -, hd, rfl⟩ := Proto.load_ok h
  obtain ⟨hb, hblk, -, -, -, -, ho⟩ := access_eq ha
  simp only [ctxPtr, Ptr.add, Option.some.injEq] at hb
  subst hb
  rw [Mem.readAt_of_ne (he.1.kind_ne hblk)]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hctx, _⟩ := hi
  have hv := (hctx blk hblk (u - 1) hk4).1
  have ho' : o = 16 * (u - 1) + 0 := by rw [ho]; simpa using ctx_off (u - 1) 0
  subst ho'
  rw [show 16 * (u - 1) + 0 + Enc.size Ptr = 16 * (u - 1) + 8 from rfl, Nat.add_zero,
    decodeLoad_run_of_decode hv] at hd
  simp only [Option.some.injEq, Except.ok.injEq] at hd
  exact ⟨hd.symm, _, rfl⟩

/-- A kid's load from its context gives no error. -/
theorem ctx_load_noErr {T : Type} [Enc T] {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {p : Ptr}
    {c : Nat} {d : Bool} {a j : Nat} {v : T} (hi : Inv n G m) (he : Ex G m)
    (hg : G u = .bump p c d) (hcur : m.current = u) (hj : j + Enc.size T ≤ 16)
    (hal : ∀ A k : Nat, A % 8 = 0 → (A + (16 * k + j)) % a = 0)
    (hv : ∀ blk, m.blocks[0]? = some blk →
      Enc.decode (blk.bytes.extract (16 * (u - 1) + j) (16 * (u - 1) + j + Enc.size T)) = pure v)
    (e : Error) : ((load T a (p.add j)).run m).run ≠ some (.error e) := by
  obtain ⟨-, hlt, hk4, rfl⟩ := inv_kid n hi hg
  obtain ⟨⟨blk, hb, hl, hs, hk, hadd⟩, -, -, hf, -⟩ := he
  have hoff : ((ctxPtr (u - 1)).add j).off = ((16 * (u - 1) + j : Nat) : Int) := by
    simp [ctxPtr, Ptr.add]
  have hacc : m.access ((ctxPtr (u - 1)).add j) (Enc.size T) a =
      pure (0, blk, 16 * (u - 1) + j) := by
    have := access_of (m := m) (p := (ctxPtr (u - 1)).add j) (n := Enc.size T) (a := a)
      (by simp [ctxPtr, Ptr.add]) hb hl (by rw [hoff]; omega)
      (by rw [hoff, hs]; unfold ThreadId at *; omega)
      (by rw [ctx_off]; exact hal _ _ hadd)
    rwa [ctx_off] at this
  exact MemM.noErr_of_run (load_read hacc (hv blk hb) (noRace_b0 hf (by rw [hcur]; exact hlt))) e

/-- `&ctx.n` of a kid's context (block 0, 64 bytes) is formed (`ptrProject`, MM-3). -/
theorem proj_ctx {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {p : Ptr} {c : Nat} {d : Bool}
    (hi : Inv n G m) (he : Ex G m) (hg : G u = .bump p c d) {k : Nat} (hk : k ≤ 16) :
    (ptrProject p (·.add k)).run m = pure (p.add k, m) := by
  obtain ⟨-, -, hk4, rfl⟩ := inv_kid n hi hg
  obtain ⟨⟨blk, hblk, -, hsz, -⟩, -⟩ := he
  exact ptrProject_block_run hblk rfl (by simp [ctxPtr]; omega) (by simp [ctxPtr, hsz]; unfold ThreadId at *; omega)

/-- A kid's load of `n` gives no error. -/
theorem load_n_noErr {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {p : Ptr} {c : Nat} {d : Bool}
    (hi : Inv n G m) (he : Ex G m) (hg : G u = .bump p c d) (hcur : m.current = u) (e : Error) :
    ((load (BitVec 32) 4 (p.add 8)).run m).run ≠ some (.error e) := by
  have hk4 := (inv_kid n hi hg).2.2.1
  have hctx : CtxOk n m := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hi; exact h
  exact ctx_load_noErr (v := n) (j := 8) n hi he hg hcur (by decide) (fun A k h => by omega)
    (fun blk hb => (hctx blk hb (u - 1) hk4).2) e

/-- A kid's load of the counter's address gives no error. -/
theorem load_cnt_noErr {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {p : Ptr} {c : Nat}
    {d : Bool} (hi : Inv n G m) (he : Ex G m) (hg : G u = .bump p c d) (hcur : m.current = u)
    (e : Error) : ((load Ptr 8 p).run m).run ≠ some (.error e) := by
  have hk4 := (inv_kid n hi hg).2.2.1
  have hctx : CtxOk n m := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hi; exact h
  have := ctx_load_noErr (v := counterPtr) (j := 0) (a := 8) n hi he hg hcur (by decide)
    (fun A k h => by omega) (fun blk hb => (hctx blk hb (u - 1) hk4).1) e
  simpa using this

/-- The location of an atomic op at the counter is the counter (`cntAt_locIdx`), after the
`recordAccess` of the op. -/
theorem cnt_loc {G : ThreadId → Gh} {m m₁ : Mem} {li : Nat} {k : AccessKind}
    (hi : Inv n G m) (hnd : ∀ q, G m.current ≠ .bump q n.toNat true)
    (hcur : m.current < m.threads.size) (hk : k.isAtomic = true)
    (hl : ((locIdx 1 0 4).run (m.recordAt 1 0 4 k)).run = some (.ok (li, m₁))) :
    ∃ tot, CntAt tot li m₁ := by
  obtain ⟨_, _, _, _, _, hszR, _, _, _, _, _, _, _, _, hcntR, hfpR⟩ := inv_recordAt n hi hnd hcur
    (b := 1) (o := 0) (len := 4) (k := k) (hn1 := fun _ h => by subst h; cases hk)
  exact ⟨_, (cntAt_locIdx hcntR (by rw [hszR]; exact Nat.succ_pos _) hl).1⟩

/-- The preparation of an RMW at the counter reads the newest message only. -/
theorem cnt_prep {G : ThreadId → Gh} {m m₁ : Mem} {li : Nat} {opts : Array Nat}
    (hi : Inv n G m) (hnd : ∀ q, G m.current ≠ .bump q n.toNat true)
    (hcur : m.current < m.threads.size)
    (h : ((loadPrep 32 .seqCst 4 counterPtr true).run m).run = some (.ok ((li, opts), m₁))) :
    ∃ tot, CntAt tot li m₁ ∧ opts = #[(m₁.atomics[li]!).msgs.size - 1] := by
  obtain ⟨b, blk, o, ha, -, hl, rfl⟩ := Proto.loadPrep_ok h
  simp only [↓reduceIte] at ha hl
  have ha' := (Proto.accessW_pure (show (m.accessW _ _ _).run = _ from congrArg ExceptT.run ha)).1
  obtain ⟨hb, -, -, -, -, -, ho⟩ := access_eq ha'
  simp only [counterPtr, Option.some.injEq] at hb ho
  subst hb; subst ho
  obtain ⟨tot, hc⟩ := cnt_loc n hi hnd hcur rfl hl
  exact ⟨tot, hc, Proto.loadOpts_chain (by rw [hc.size]; exact Nat.succ_pos _) hc.chain⟩

/-- A kid's RMW at the counter gives no error: the access, the race check and the location are
fine, and the oracle's choice is the only option. -/
theorem rmw_noErr {G : ThreadId → Gh} {m : Mem} {c : Nat} (hi : Inv n G m) (he : Ex G m)
    (hnd : ∀ q, G m.current ≠ .bump q n.toNat true) (hcur : m.current < m.threads.size)
    (hc : c < rmwCount 32 .seqCst 4 counterPtr m ∨ rmwCount 32 .seqCst 4 counterPtr m = 0 ∧ c = 0)
    (e : Error) :
    ((atomicRmwAt c .add false .seqCst 4 counterPtr (1 : BitVec 32)).run m).run ≠
      some (.error e) := by
  obtain ⟨-, ⟨blk, hb, hl, hs, hk, hadd⟩, -, hf, -⟩ := he
  have hacc : m.access counterPtr (intSize 32) 4 = pure (1, blk, 0) :=
    access_of (by rfl) hb hl (by simp [counterPtr]) (by simp [counterPtr, hs]; decide)
      (by simp [counterPtr]; omega)
  have haccW : m.accessW counterPtr (intSize 32) 4 = pure (1, blk, 0) := by
    simp [Mem.accessW, hacc, hk, pure, ExceptT.pure, ExceptT.mk, bind, ExceptT.bind,
      ExceptT.bindCont]
  have hcnt1 : rmwCount 32 .seqCst 4 counterPtr m ≤ 1 := by
    refine Proto.optCount_le_one fun a m' h => ?_
    obtain ⟨⟨li, opts⟩, hr, rfl⟩ := MemM.map_ok h
    obtain ⟨_, -, rfl⟩ := cnt_prep n hi hnd hcur hr
    simp
  have hc0 : c = 0 := by omega
  subst hc0
  refine Proto.atomicRmwAt_noErr ?_ (fun li opts m₁ h => ?_) e
  · refine Proto.loadPrep_noErr (b := 1) (o := 0) (blk := blk) (by simpa using haccW)
      (noRace_b1 hf hcur rfl) ?_
    intro e' h'
    obtain ⟨_, _, _, _, _, hszR, _, _, _, _, _, _, _, _, hcntR, hfpR⟩ :=
      inv_recordAt n hi hnd hcur (b := 1) (o := 0) (len := 4) (k := .atomicWrite) (hn1 := by decide)
    refine Proto.locIdx_noErr (fun i hi' => ?_) (fun hn => (hcntR.2.1 hn).2.2) e' h'
    have hlt := (Array.findIdx?_eq_some_iff_getElem.mp hi').1
    have hq := (Array.findIdx?_eq_some_iff_getElem.mp hi').2.1
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    rw [getElem!_pos (m.recordAt 1 0 4 .atomicWrite).atomics i hlt]
    exact (hcntR.1 _ (Array.getElem_mem hlt) hq.1).2
  · obtain ⟨tot, hct, rfl⟩ := cnt_prep n hi hnd hcur h
    have hsz := hct.size
    have hp : (m₁.atomics[li]!).msgs.size - 1 < (m₁.atomics[li]!).msgs.size := by omega
    refine ⟨_, rfl, BitVec.ofNat 32 ((m₁.atomics[li]!).msgs.size - 1), ?_⟩
    rw [getElem!_pos (m₁.atomics[li]!).msgs _ hp]
    exact hct.val _ hp

/-- A `bump` thread that ends: its ghost value gets `done`. -/
theorem inv_finish {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {p : Ptr} {c : Nat}
    (hi : Inv n (Conc.upd G u (.bump p c false)) m) :
    Inv n (Conc.upd G u (.bump p c true)) m := by
  obtain ⟨hu1, -, -, hp⟩ := inv_kid n hi (Conc.upd_self _ _ _)
  have hu0 : (0 : Nat) ≠ u := Nat.ne_of_lt hu1
  obtain ⟨s, J, w, hG0, hs4, hsz, hcs, hkid, hnone, hnd, hJ, hjoined, hj0, hctx, hcnt, hfp⟩ := hi
  rw [Conc.upd_ne _ _ hu0] at hG0
  have hus : u ≤ s := Nat.le_of_not_lt fun h => by
    have := hnone u h; rw [Conc.upd_self] at this; cases this
  have htot : total (Conc.upd G u (.bump p c true)) s = total (Conc.upd G u (.bump p c false)) s :=
    total_congr fun v _ _ => by
      by_cases hv : v = u
      · subst hv; simp [Conc.upd_self, Gh.count]
      · rw [Conc.upd_ne _ _ hv, Conc.upd_ne _ _ hv]
  refine ⟨s, J, w, by rw [Conc.upd_ne _ _ hu0]; exact hG0, hs4, hsz, hcs, ?_, ?_, hnd, ?_, hjoined,
    hj0, hctx, htot ▸ hcnt, hfp⟩
  · intro v h1 h2
    by_cases hv : v = u
    · subst hv; rw [Conc.upd_self]; exact ⟨c, true, hp ▸ rfl⟩
    · rw [Conc.upd_ne _ _ hv]; have := hkid v h1 h2; rwa [Conc.upd_ne _ _ hv] at this
  · intro v hv
    have hvu : v ≠ u := fun e => absurd (e ▸ hv) (Nat.not_lt.mpr hus)
    rw [Conc.upd_ne _ _ hvu]; have := hnone v hv; rwa [Conc.upd_ne _ _ hvu] at this
  · intro v hv
    obtain ⟨h1, h2, ⟨q, hq⟩, hc, hj⟩ := hJ v hv
    have hvu : v ≠ u := fun e => by
      subst e; rw [Conc.upd_self] at hq; injection hq with _ _ h3; cases h3
    rw [Conc.upd_ne _ _ hvu] at hq
    exact ⟨h1, h2, ⟨q, by rw [Conc.upd_ne _ _ hvu]; exact hq⟩, hc, hj⟩

/-! ## The code -/

namespace CounterCode

variable {Tgt σ E : Type}

/-- `bump`'s loop body in normal form: the loop-entry tick; the count `i` (`iOf`, a local) and
`n` (`&ctx.n`, the context's second field); below `n` the context's counter pointer, the
`fetchAdd(1, .seq_cst)` on the counter and the count's increment (`setI`), then a repeat (`rep`);
else the loop's end (`stop`). -/
def bumpBodyOf (iOf : σ → BitVec 32) (setI : BitVec 32 → σ → σ) (rep stop : E) (p : Ptr) :
    CM Tgt σ E := do
  callMC tick
  let s ← get
  let pn ← callMC (ptrProject p (·.add 8))
  let k ← Zig.load (BitVec 32) 4 pn
  if Zig.lt false (iOf s) k then do
    let q ← Zig.load Ptr 8 p
    let _ ← Zig.atomicRmwC RmwOp.add false AtomicOrder.seqCst 4 q (1 : BitVec 32)
    let s' ← get
    let i ← Zig.add false (iOf s') (1 : BitVec 32)
    modify (setI i)
    pure rep
  else pure stop

/-- `bump` in normal form: the count starts at 0, the loop, then `k`, the generated match after
the loop, and `fin`, the match on the function's exit. -/
def bumpFn [Inhabited σ] (setI : BitVec 32 → σ → σ) (body : Ptr → CM Tgt σ E)
    (again : E → Bool) (k : E → CM Tgt σ E) (fin : E → ConcM Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      modify (setI 0)
      let y ← Zig.loop (body p) again
      k y) : CM Tgt σ E) default
  fin e

/-- `main`'s first loop body in normal form: below 4 (the index `l6`, a local), the stores of
the counter's pointer `cnt` and of `n` into context `l6` of the array at `ctx` (each through its
item pointer), the index's increment (`set6`), a repeat (`rep`); else the loop's end (`stop`). -/
def loop9Of (l6 : σ → BitVec 64) (set6 : BitVec 64 → σ → σ) (rep stop : E) (n : BitVec 32)
    (cnt ctx : Ptr) : CM Tgt σ E := do
  callMC tick
  let s ← get
  if Zig.lt false (l6 s) (4 : BitVec 64) then do
    let q ← callMC (checkIndex (4 : BitVec 64) (l6 s)) >>= fun _ =>
      callMC (ptrProject ctx (·.elem 16 (l6 s)))
    Zig.store (α := Ptr) 8 q cnt
    let qn ← callMC (ptrProject q (·.add 8))
    Zig.store (α := BitVec 32) 4 qn n
    let k ← Zig.add false (l6 s) (1 : BitVec 64) (safe := false)
    modify (set6 k)
    pure rep
  else pure stop

/-- `main`'s spawn loop body in normal form: below 4 (the index `l29`), the item pointers of
handle and context `l29` (arrays at `hnd` and `ctx`), the spawn of `bump` on the context (`sw`).
A failed spawn sets the cleanup index (`set44`) and joins the `started` (`stOf`) threads spawned
so far (the loop `l59`, then `k58`, the generated match after it, gives the error `ret`); a
spawned thread's handle is stored and `started` incremented (`setSt`), then the loop's index
(`set29`, in `k34`, the generated match after the spawn's) and a repeat (`rep`); else the loop's
end (`stop`). -/
def loop32Of (sw : Ptr → Tgt) (l29 stOf : σ → BitVec 64) (setSt set29 set44 : BitVec 64 → σ → σ)
    (l59 : Slice → BitVec 64 → CM Tgt σ E) (again59 : E → Bool)
    (k58 k34 : CM Tgt σ E → E → CM Tgt σ E) (ret : Except ErrName (BitVec 32) → E)
    (rep stop stop34 : E) (ctx hnd : Ptr) : CM Tgt σ E := do
  callMC tick
  let s ← get
  if Zig.lt false (l29 s) (4 : BitVec 64) then do
    let qh ← callMC (checkIndex (4 : BitVec 64) (l29 s)) >>= fun _ =>
      callMC (ptrProject hnd (·.elem 8 (l29 s)))
    let qc ← callMC (checkIndex (4 : BitVec 64) (l29 s)) >>= fun _ =>
      callMC (ptrProject ctx (·.elem 16 (l29 s)))
    let t ← spawnC (sw qc)
    let y ← (match t with
      | .error _ => do
        let en ← callRC (unwrapErr t)
        modify (set44 0)
        let s' ← get
        let len ← Zig.sub false (stOf s') (0 : BitVec 64) (safe := false)
        if Zig.le false (stOf s') (4 : BitVec 64) then do
          let sl ← callMC (checkSliceEnd (4 : BitVec 64) (0 : BitVec 64) len 0 >>= fun _ =>
            pure (⟨hnd, len⟩ : Slice))
          let z ← Zig.loop (l59 sl sl.len) again59
          k58 (pure (ret (.error en))) z
        else throw .outOfBounds
      | .ok tid => do
        Zig.store (α := ThreadId) 8 qh tid
        let s' ← get
        let st ← Zig.add false (stOf s') (1 : BitVec 64)
        modify (setSt st)
        pure stop34 : CM Tgt σ E)
    k34 (do
      let k ← Zig.add false (l29 s) (1 : BitVec 64) (safe := false)
      modify (set29 k)
      pure rep) y
  else pure stop

/-- `main`'s join loop body in normal form: below 4 (the index `l85`), the load of handle `l85`
of the array at `hnd` (with its bounds check), the join of its thread, the index's increment
(`set85`), a repeat (`rep`); else the loop's end (`stop`). -/
def loop88Of (l85 : σ → BitVec 64) (set85 : BitVec 64 → σ → σ) (rep stop : E) (hnd : Ptr) :
    CM Tgt σ E := do
  callMC tick
  let s ← get
  if Zig.lt false (l85 s) (4 : BitVec 64) then do
    let tid ← callMC (checkIndex (4 : BitVec 64) (l85 s) >>= fun _ =>
      Zig.load ThreadId 8 (hnd.elem 8 (l85 s)))
    let _ ← joinC tid
    let k ← Zig.add false (l85 s) (1 : BitVec 64) (safe := false)
    modify (set85 k)
    pure rep
  else pure stop

/-- `parallelCounter` in normal form: the three stack blocks (the contexts, the counter, the
handles; the locals `init` hold their pointers, `xOf`, `cOf`, `hOf`), the counter's store of
`avInit 0` (its `atomic.Value(u32)`), the contexts' `undefined`, the first loop (`l9`), the
handles' `undefined`, the spawn loop (`l32`), the join loop (`l88`), the counter's `seq_cst` load;
after each loop the generated match on its exit (`k9`, `k32`, `k88`); the frees, and `fin`, the
match on the function's exit. -/
def mainOf {AV : Type} (CC : Type) [Enc AV] [Enc CC] (avInit : BitVec 32 → Result AV)
    (init : Ptr → Ptr → Ptr → σ) (cOf xOf hOf : σ → Ptr)
    (set6 setSt set29 set85 : BitVec 64 → σ → σ)
    (l9 : BitVec 32 → Ptr → Ptr → CM Tgt σ E) (again9 : E → Bool)
    (k9 : CM Tgt σ E → E → CM Tgt σ E) (l32 : Ptr → Ptr → CM Tgt σ E) (again32 : E → Bool)
    (k32 : CM Tgt σ E → E → CM Tgt σ E) (l88 : Ptr → CM Tgt σ E) (again88 : E → Bool)
    (k88 : CM Tgt σ E → E → CM Tgt σ E) (ret : Except ErrName (BitVec 32) → E)
    (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (n : BitVec 32) :
    ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s4 ← Zig.allocStack 64 8
  let s1 ← Zig.allocStack 4 4
  let s25 ← Zig.allocStack 32 8
  let e ← StateT.run' ((do
      let l ← get
      let a ← callRC (avInit (0 : BitVec 32))
      Zig.store (α := AV) 4 (cOf l) a
      let l' ← get
      Zig.storeUndef (Vector CC 4) 8 (xOf l')
      modify (set6 0)
      let y9 ← Zig.loop (l9 n (cOf l) (xOf l')) again9
      k9 (do
        let l'' ← get
        Zig.storeUndef (Vector ThreadId 4) 8 (hOf l'')
        modify (setSt 0)
        modify (set29 0)
        let y32 ← Zig.loop (l32 (xOf l') (hOf l'')) again32
        k32 (do
          modify (set85 0)
          let y88 ← Zig.loop (l88 (hOf l'')) again88
          k88 (do
            let v ← Zig.atomicLoadC (n := 32) AtomicOrder.seqCst 4 (cOf l)
            pure (ret (.ok v))) y88) y32) y9) : CM Tgt σ E) (init s4 s1 s25)
  Zig.free s25
  Zig.free s1
  Zig.free s4
  fin e

end CounterCode

/-- `parallelCounter`'s code in a program's generated code (module doc). -/
structure CounterCode (Tgt : Type) where
  /-- A `bump` thread's spawn target and its reader. -/
  sw : Ptr → Tgt
  bumpOf : Tgt → Option Ptr
  hsw : ∀ p, bumpOf (sw p) = some p := by intros; rfl
  /-- `bump`: its locals (the count) and exits (the return, the loop's end, its repeat). -/
  σb : Type
  [inhb : Inhabited σb]
  iOf : σb → BitVec 32
  setI : BitVec 32 → σb → σb
  iOf_setI : ∀ v s, iOf (setI v s) = v := by intros; rfl
  Eb : Type
  bret : Eb
  bstop : Eb
  brep : Eb
  bagain : Eb → Bool
  bagain_rep : bagain brep = true := by rfl
  bagain_stop : bagain bstop = false := by rfl
  /-- `bump`'s loop body. -/
  bbody : Ptr → CM Tgt σb Eb
  bbody_eq : ∀ p, bbody p = CounterCode.bumpBodyOf iOf setI brep bstop p
  /-- The generated match after `bump`'s loop: at the loop's end, the return. -/
  bk : Eb → CM Tgt σb Eb
  bk_stop : bk bstop = pure bret := by rfl
  /-- The generated match on `bump`'s exit. -/
  bfin : Eb → ConcM Tgt Unit
  bfin_ret : bfin bret = pure () := by rfl
  bump : Ptr → ConcM Tgt Unit
  bump_eq : ∀ p, bump p = CounterCode.bumpFn setI bbody bagain bk bfin p
  /-- The spawn targets: a `bump` target runs `bump`. -/
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, bumpOf tgt = some p → dispatch tgt = (fun _ => ()) <$> bump p
  /-- The counter's type (`atomic.Value(u32)`) and its start value, whose bytes are those of 0. -/
  AV : Type
  [encAV : Enc AV]
  avInit : BitVec 32 → Result AV
  av0 : AV
  avInit_zero : avInit 0#32 = pure av0
  av0_bytes : Enc.encode av0 = Enc.encode (0 : BitVec 32)
  /-- The contexts' type: an array of 4 has 64 bytes. -/
  CC : Type
  [encCC : Enc CC]
  ctxs_size : Enc.size (Vector CC 4) = 64
  /-- `main`'s locals: the blocks' pointers (`init`; the counter, the contexts, the handles) and
  the loops' indices (`l6`, `l29`, `l85`, the spawn count `st`, the cleanup index), with the
  laws of their accessors that the walks use. -/
  σ : Type
  init : Ptr → Ptr → Ptr → σ
  cOf : σ → Ptr
  xOf : σ → Ptr
  hOf : σ → Ptr
  l6 : σ → BitVec 64
  st : σ → BitVec 64
  l29 : σ → BitVec 64
  l85 : σ → BitVec 64
  set6 : BitVec 64 → σ → σ
  setSt : BitVec 64 → σ → σ
  set29 : BitVec 64 → σ → σ
  set44 : BitVec 64 → σ → σ
  set85 : BitVec 64 → σ → σ
  c_init : ∀ a b c, cOf (init a b c) = b := by intros; rfl
  x_init : ∀ a b c, xOf (init a b c) = a := by intros; rfl
  h_init : ∀ a b c, hOf (init a b c) = c := by intros; rfl
  l6_set6 : ∀ v s, l6 (set6 v s) = v := by intros; rfl
  h_set6 : ∀ v s, hOf (set6 v s) = hOf s := by intros; rfl
  st_setSt : ∀ v s, st (setSt v s) = v := by intros; rfl
  st_set29 : ∀ v s, st (set29 v s) = st s := by intros; rfl
  l29_set29 : ∀ v s, l29 (set29 v s) = v := by intros; rfl
  l85_set85 : ∀ v s, l85 (set85 v s) = v := by intros; rfl
  /-- `main`'s exits: its return, each loop's repeat and end, the spawn's success. -/
  E : Type
  ret : Except ErrName (BitVec 32) → E
  rep9 : E
  stop9 : E
  rep32 : E
  stop32 : E
  stop34 : E
  rep88 : E
  stop88 : E
  again9 : E → Bool
  again32 : E → Bool
  again88 : E → Bool
  again9_rep : again9 rep9 = true := by rfl
  again9_stop : again9 stop9 = false := by rfl
  again32_rep : again32 rep32 = true := by rfl
  again32_stop : again32 stop32 = false := by rfl
  again88_rep : again88 rep88 = true := by rfl
  again88_stop : again88 stop88 = false := by rfl
  /-- The loops' bodies; the cleanup loop after a failed spawn (`l59`, `again59`, `k58`) needs no
  law: a spawn does not fail (`Proto.spawnFails`). -/
  l9 : BitVec 32 → Ptr → Ptr → CM Tgt σ E
  l9_eq : ∀ n c x, l9 n c x = CounterCode.loop9Of l6 set6 rep9 stop9 n c x
  l59 : Slice → BitVec 64 → CM Tgt σ E
  again59 : E → Bool
  k58 : CM Tgt σ E → E → CM Tgt σ E
  k34 : CM Tgt σ E → E → CM Tgt σ E
  k34_stop : ∀ x, k34 x stop34 = x := by intros; rfl
  l32 : Ptr → Ptr → CM Tgt σ E
  l32_eq : ∀ x h, l32 x h = CounterCode.loop32Of sw l29 st setSt set29 set44 l59 again59 k58 k34
    ret rep32 stop32 stop34 x h
  l88 : Ptr → CM Tgt σ E
  l88_eq : ∀ h, l88 h = CounterCode.loop88Of l85 set85 rep88 stop88 h
  /-- The generated matches after the loops: at the loop's end, the rest of `main`. -/
  k9 : CM Tgt σ E → E → CM Tgt σ E
  k9_stop : ∀ x, k9 x stop9 = x := by intros; rfl
  k32 : CM Tgt σ E → E → CM Tgt σ E
  k32_stop : ∀ x, k32 x stop32 = x := by intros; rfl
  k88 : CM Tgt σ E → E → CM Tgt σ E
  k88_stop : ∀ x, k88 x stop88 = x := by intros; rfl
  /-- The generated match on `main`'s exit. -/
  fin : E → ConcM Tgt (Except ErrName (BitVec 32))
  fin_ret : ∀ v, fin (ret v) = pure v := by intros; rfl
  main : BitVec 32 → ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : ∀ n, main n = CounterCode.mainOf CC avInit init cOf xOf hOf set6 setSt set29 set85 l9
    again9 k9 l32 again32 k32 l88 again88 k88 ret fin n

attribute [instance] CounterCode.inhb CounterCode.encAV CounterCode.encCC

variable {Tgt : Type} (K : CounterCode Tgt)

/-- The instance's protocol. -/
abbrev CounterCode.P : Proto Tgt Gh := proto n K.bumpOf

/-- A spawn of `bump` on `p` starts a `bump` thread on `p`. -/
theorem CounterCode.init_sw (p : Ptr) : (K.P n).init (K.sw p) (.bump p 0 false) := by
  simp [P, proto, K.hsw]

/-- `bump`'s loop invariant: at the loop head the thread did `i` increments. -/
def CounterCode.bumpInv (u : ThreadId) (p : Ptr) (s : K.σb) (G : ThreadId → Gh) (m : Mem)
    (_ : Nat) : Prop :=
  m.current = u ∧ (K.iOf s).toNat ≤ n.toNat ∧
    Inv n (Conc.upd G u (.bump p (K.iOf s).toNat false)) m ∧
    Ex (Conc.upd G u (.bump p (K.iOf s).toNat false)) m

/-- `bump`'s loop ends after `n` increments. -/
def CounterCode.bumpPost (u : ThreadId) (p : Ptr) (r : K.Eb × K.σb) (G : ThreadId → Gh) (m : Mem)
    (_ : Nat) : Prop :=
  r.1 = K.bstop ∧ m.current = u ∧ Inv n (Conc.upd G u (.bump p n.toNat false)) m ∧
    Ex (Conc.upd G u (.bump p n.toNat false)) m

/-- One repeat of `bump`'s loop: one increment and a stop, or the end. -/
theorem CounterCode.bump_body (p : Ptr) (u : ThreadId) (s : K.σb) (G : ThreadId → Gh) (m : Mem)
    (d : Nat) (h : K.bumpInv n u p s G m d) :
    (K.P n).WP u ((K.bbody p).run s) (fun r G' m' d' =>
      if K.bagain r.1 then K.bumpInv n u p r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.σb) => 0) s)
      else K.bumpPost n u p r G' m' d') G m d := by
  rw [K.bbody_eq, bumpBodyOf]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
  -- the body's step tick: the invariant does not read the step count
  refine WP.bind (WP.callMC_tick ?_)
  dsimp only
  replace h : K.bumpInv n u p s G { m with ticks := m.ticks + 1 } d := h
  generalize { m with ticks := m.ticks + 1 } = m at h ⊢
  obtain ⟨hcur, hle, hi, he⟩ := h
  have hg : (Conc.upd G u (.bump p (K.iOf s).toNat false)) u = .bump p (K.iOf s).toNat false :=
    Conc.upd_self _ _ _
  have hnd : ∀ q, (Conc.upd G u (.bump p (K.iOf s).toNat false)) m.current ≠
      .bump q n.toNat true := by
    rw [hcur, hg]; intro q h; injection h with _ _ h3; cases h3
  have hlt₀ : m.current < m.threads.size := by rw [hcur]; exact (inv_kid n hi hg).2.1
  have hcs₀ : m.clocks.size = m.threads.size := by
    obtain ⟨_, _, _, _, _, h1, h2, _⟩ := hi; rw [h1, h2]
  refine WP.bind (WP.callMC_ptrProject (proj_ctx n hi he hg (k := 8) (by decide)) ?_)
  dsimp only
  refine WP.bind (WP.liftM (fun e h => (load_n_noErr n hi he hg hcur e h).elim)
    fun a m₁ hl => ?_)
  obtain ⟨ha, o, rfl⟩ := load_n n hi he hg hl
  subst a
  have hi₁ := inv_recordAt (b := 0) (o := o) (len := 4) (k := .read) n hi hnd hlt₀ (by decide)
  have he₁ := ex_recordAt (b := 0) (o := o) (l := 4) (k := .read) he (.inl ⟨rfl, rfl⟩) hlt₀ hcs₀
  refine ⟨rfl, ?_⟩
  simp only
  split
  · rename_i hlt
    simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
    refine WP.bind (WP.liftM (fun e h => (load_cnt_noErr n hi₁ he₁ hg hcur e h).elim)
      fun a m₂ hl₂ => ?_)
    obtain ⟨ha, o₂, rfl⟩ := load_cnt n hi₁ he₁ hg hl₂
    subst a
    have hi₂ := inv_recordAt (b := 0) (o := o₂) (len := 8) (k := .read) n hi₁ hnd hlt₀ (by decide)
    have he₂ := ex_recordAt (b := 0) (o := o₂) (l := 8) (k := .read) he₁ (.inl ⟨rfl, rfl⟩) hlt₀
      (by simp [Mem.recordAt, hcs₀])
    refine ⟨rfl, ?_⟩
    simp only [atomicRmwC, StateT.run_bind, bind_assoc]
    refine WP.bind (WP.pickC fun k hk => ⟨.bump p (K.iOf s).toNat false, ⟨hi₂, he₂⟩,
      fun G₁ m₃ hg₁ hie₃ c hcr => ?_⟩)
    obtain ⟨hi₃, he₃⟩ := hie₃
    have hi₃' := inv_current (u := u) n hi₃
    have he₃' : Ex G₁ { m₃ with current := u } := he₃
    have hnd₃ : ∀ q, G₁ ({ m₃ with current := u } : Mem).current ≠ .bump q n.toNat true := by
      show ∀ q, G₁ u ≠ _; rw [hg₁]; intro q h; injection h with _ _ h3; cases h3
    have hlt₃ : ({ m₃ with current := u } : Mem).current < ({ m₃ with current := u } : Mem).threads.size :=
      (inv_kid n hi₃ hg₁).2.1
    refine WP.bind (WP.callMC (fun e h => by
      exact (rmw_noErr n hi₃' he₃' hnd₃ hlt₃ hcr e h).elim)
      fun old m₄ hr => ?_)

    obtain ⟨hi₄, he₄, hc₄⟩ := inv_rmw n hi₃' he₃' hg₁ rfl hr
    refine ⟨inv_size n hi₃' hi₄ (Conc.upd_ne _ _ (Nat.ne_of_lt (inv_kid n hi₃ hg₁).1)), ?_⟩
    have hlt' : (K.iOf s).toNat < n.toNat := by simpa [lt, BitVec.ult] using hlt
    refine WP.bind (WP.callRC (fun e h => (add_one_noErr (a := K.iOf s)
      (by have := n.isLt; omega) e h).elim) fun i' hadd => ?_)
    have hin : i'.toNat = (K.iOf s).toNat + 1 := add_one_ok hadd (by have := n.isLt; omega)
    simp only [StateT.run_modify, StateT.run_pure, pure_bind]
    refine WP.pure' ?_
    simp only [K.bagain_rep, ↓reduceIte]
    refine ⟨⟨by rw [hc₄], by simp only [K.iOf_setI]; omega,
      by simp only [K.iOf_setI]; rw [hin]; exact hi₄,
      by simp only [K.iOf_setI]; rw [hin]; exact he₄⟩, .inl ?_⟩
    omega
  · rename_i hge
    simp only [StateT.run_pure, pure_bind]
    refine WP.pure' ?_
    have hge' : ¬ (K.iOf s).toNat < n.toNat := by simpa [lt, BitVec.ult] using hge
    have heq : (K.iOf s).toNat = n.toNat := by omega
    simp only [K.bagain_stop, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, hcur, heq ▸ hi₁, heq ▸ he₁⟩

/-! ## `main`'s steps -/

theorem total_succ (G : ThreadId → Gh) (s : Nat) :
    total G (s + 1) = total G s + (G (s + 1)).count := by
  unfold total; rw [List.range_succ]; simp

/-- The counter's facts survive a step that keeps its location and bytes, adds threads, and makes
clocks larger. -/
theorem cntOk_mono {tot : Nat} {m m' : Mem} (h : CntOk tot m) (hat : m'.atomics = m.atomics)
    (hb : Proto.curBytes m' 1 0 4 = Proto.curBytes m 1 0 4)
    (hth : m.threads.size ≤ m'.threads.size)
    (hle : ∀ u, u < m.threads.size → VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hpf : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ plainHit 1 0 4 e = false)
    (hnew : ∀ u, m.threads.size ≤ u → u < m'.threads.size →
      VClock.le (m.clocks[0]!) (m'.clocks[u]!) = true)
    (h0 : 0 < m.threads.size) :
    CntOk tot m' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨hat ▸ h1, fun hn => ?_, fun i hi => ?_, fun e he hh u hu => ?_⟩
  · rw [hat] at hn; obtain ⟨a, b, c⟩ := h2 hn; exact ⟨a, hb ▸ b, hat ▸ c⟩
  · rw [hat] at hi ⊢
    obtain ⟨a, b, c, d, e, f⟩ := h3 i hi
    refine ⟨a, b, c, hb ▸ d, fun j hj => ?_, f.of_fp hpf⟩
    obtain ⟨u, hu, hl⟩ := e j hj
    exact ⟨u, Nat.lt_of_lt_of_le hu hth, VClock.le_trans hl (hle u hu)⟩
  · rcases hpf e he with he | hn
    · by_cases hu' : u < m.threads.size
      · exact VClock.le_trans (h4 e he hh u hu') (hle u hu')
      · exact VClock.le_trans (h4 e he hh 0 h0) (hnew u (by omega) hu)
    · rw [hn] at hh; cases hh

/-- A spawn of thread `k + 1` and the store of its handle keep the invariant; `main`'s ghost
value counts one more spawn. -/
theorem inv_spawn {G : ThreadId → Gh} {m m₂ m₃ : Mem} {k : Nat} {child : ThreadId} {q : Ptr}
    (hi : Inv n G m) (hG0 : G 0 = .main k [] 0) (hk : k < 4)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (child, m₂)))
    (hs : ((store 8 q child).run m₂).run = some (.ok ((), m₃))) (hq : q.block = some 2) :
    child = k + 1 ∧ m₃.current = 0 ∧
      Inv n (Conc.upd (Conc.upd G child (.bump (ctxPtr k) 0 false)) 0 (.main (k + 1) [] 0)) m₃ := by
  obtain ⟨s, J, w, hG0', hs4, hsz, hcs, hkid, hnone, hnd, hJ, hjoined, hj0, hctx, hcnt, hfp⟩ := hi
  rw [hG0] at hG0'; cases hG0'
  obtain ⟨hc, hm₂⟩ := fork_eq hf
  obtain ⟨b, blk, o, ha, -, hm₃⟩ := Proto.store_ok hs
  obtain ⟨hb, -, -, -, -, -, -⟩ := access_eq ha
  rw [hq, Option.some.injEq] at hb
  subst hb
  have hcl0 : 0 < m.clocks.size := by rw [hcs]; omega
  -- The memory after the fork (`m₂`) and after the store of the handle (`m₃`), field by field.
  have h2c : m₂.clocks = (m.clocks.set! 0 (VClock.bump (m.clocks[0]!) 0)).push
      (VClock.bump (m.clocks[0]!) 0) := by rw [hm₂]
  have h2t : m₂.threads = m.threads.push { spawner := 0, joined := false } := by rw [hm₂]
  have h2cur : m₂.current = 0 := by rw [hm₂]
  have h3c : m₃.clocks = m₂.clocks.set! 0 (VClock.bump (m₂.clocks[0]!) 0) := by
    rw [hm₃, ← h2cur]; rfl
  have h3t : m₃.threads = m₂.threads := by rw [hm₃]; rfl
  have h3cur : m₃.current = 0 := by rw [hm₃, ← h2cur]; rfl
  have h3a : m₃.atomics = m.atomics := by rw [hm₃, hm₂]; rfl
  have h3b0 : m₃.blocks[0]? = m.blocks[0]? := by
    rw [hm₃, hm₂]; simp [Mem.write, Mem.recordAt, Array.set!_eq_setIfInBounds]
  have h3b1 : Proto.curBytes m₃ 1 0 4 = Proto.curBytes m 1 0 4 := by
    rw [hm₃, hm₂]; simp [Mem.write, Mem.recordAt, Proto.curBytes, Array.set!_eq_setIfInBounds]
  have h3f : ∀ e ∈ m₃.footprint, e ∈ m.footprint ∨ e.clock = m₃.clocks[0]! := by
    intro e he
    rw [hm₃] at he
    simp only [Mem.write, Mem.recordAt, Array.mem_push] at he
    rcases he with he | rfl
    · left; rw [hm₂] at he; exact he
    · right
      rw [h3c, getElem!_set! _ _ (by rw [h2c]; simp <;> omega), ite_eq_left rfl, h2cur]
  have h2c0 : m₂.clocks[0]! = VClock.bump (m.clocks[0]!) 0 := by
    rw [h2c, getElem!_push, ite_eq_left (by simp; omega), getElem!_set! _ _ hcl0, ite_eq_left rfl]
  have hc3 : ∀ u : Nat, m₃.clocks[u]! =
      if u = 0 then VClock.bump (VClock.bump (m.clocks[0]!) 0) 0
      else if u < k + 1 then m.clocks[u]! else if u = k + 1 then VClock.bump (m.clocks[0]!) 0
      else default := by
    intro u
    rw [h3c, getElem!_set! _ _ (by rw [h2c]; simp <;> omega), h2c0]
    by_cases h0 : u = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [h2c, getElem!_push, getElem!_set! _ _ hcl0]
      simp [h0, hcs]
  have hgrow : ∀ u : Nat, u < k + 1 → VClock.le (m.clocks[u]!) (m₃.clocks[u]!) = true := by
    intro u hu
    rw [hc3 u]
    by_cases h0 : u = 0
    · subst h0; simp only [↓reduceIte]
      exact VClock.le_trans (VClock.le_bump _ _) (VClock.le_bump _ _)
    · simp only [h0, hu, ↓reduceIte]; exact VClock.le_refl _
  have hchild : child = k + 1 := by rw [hc, hsz]
  subst hchild
  have hk0 : (0 : Nat) ≠ k + 1 := by omega
  have hG'0 : ∀ u : Nat, u ≠ 0 → u ≠ k + 1 →
      Conc.upd (Conc.upd G (k + 1) (.bump (ctxPtr k) 0 false)) 0 (.main (k + 1) [] 0) u = G u :=
    fun u h0 h1 => by rw [Conc.upd_ne _ _ h0, Conc.upd_ne _ _ h1]
  have hG'k : Conc.upd (Conc.upd G (k + 1) (.bump (ctxPtr k) 0 false)) 0 (.main (k + 1) [] 0)
      (k + 1) = .bump (ctxPtr k) 0 false := by
    rw [Conc.upd_ne _ _ hk0.symm, Conc.upd_self]
  have hth3 : m₃.threads = m.threads.push { spawner := 0, joined := false } := h3t.trans h2t
  refine ⟨rfl, h3cur, k + 1, [], 0, Conc.upd_self _ _ _, by omega, by rw [hth3]; simp [hsz], ?_, ?_,
    ?_, List.nodup_nil, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h3c, h2c]; simp [hcs]
  · intro u h1 h2
    by_cases hu : u = k + 1
    · subst hu; exact ⟨0, false, by rw [hG'k, Nat.add_sub_cancel]⟩
    · rw [hG'0 u (by omega) hu]; exact hkid u h1 (by omega)
  · intro u hu
    rw [hG'0 u (by omega) (by omega)]; exact hnone u (by omega)
  · intro u h hj
    left
    by_cases hu : u < k + 1
    · have e : m₃.threads[u] = m.threads[u]'(hsz ▸ hu) := by
        simp only [hth3]; exact Array.getElem_push_lt _
      rw [e] at hj
      rcases hjoined u (hsz ▸ hu) hj with h0 | h0
      · exact h0
      · simp at h0
    · have hu' : u = k + 1 := by rw [hth3] at h; simp [hsz] at h; omega
      subst hu'
      have e : m₃.threads[k + 1] = { spawner := 0, joined := false } := by
        simp only [hth3]; rw [Array.getElem_push]; simp [hsz]
      rw [e] at hj; cases hj
  · obtain ⟨h, hj⟩ := hj0
    have h' : 0 < m₃.threads.size := by rw [hth3]; simp
    refine ⟨h', ?_⟩
    have e : m₃.threads[0] = m.threads[0] := by simp only [hth3]; exact Array.getElem_push_lt _
    rw [e]; exact hj
  · intro blk' hb'; rw [h3b0] at hb'; exact hctx blk' hb'
  · have htot : total (Conc.upd (Conc.upd G (k + 1) (.bump (ctxPtr k) 0 false)) 0
        (.main (k + 1) [] 0)) (k + 1) = total G k := by
      rw [total_succ, hG'k, total_congr (G := G) fun u h1 h2 => by rw [hG'0 u (by omega) (by omega)]]
      simp [Gh.count]
    rw [htot]
    refine cntOk_mono hcnt h3a h3b1 (by rw [hth3]; simp) (fun u hu => hgrow u (hsz ▸ hu))
      (fun e he => ?_) (fun u h1 h2 => ?_) (by rw [hsz]; omega)
    · rw [hm₃] at he
      simp only [Mem.write, Mem.recordAt, Array.mem_push] at he
      rcases he with he | rfl
      · left; rw [hm₂] at he; exact he
      · right; simp [plainHit]
    · have hu : u = k + 1 := by rw [hth3] at h2; simp at h2; rw [hsz] at h1; omega
      subst hu
      rw [hc3]; simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.lt_irrefl]
      exact VClock.le_bump _ _
  · intro e he
    rcases h3f e he with he | he
    · obtain ⟨u, hu, hl⟩ := hfp e he
      exact ⟨u, by rw [hth3]; simp; omega, VClock.le_trans hl (hgrow u (hsz ▸ hu))⟩
    · exact ⟨0, by rw [hth3]; simp, by rw [he]; exact VClock.le_refl _⟩

/-- `main`'s join of a thread that ended keeps the invariant; the thread goes into `J`. -/
theorem inv_join {G : ThreadId → Gh} {m m' : Mem} {J : List Nat} {w : Nat} {tid : ThreadId}
    (hi : Inv n G m) (hG0 : G 0 = .main 4 J w) (hfin : ∃ p, G tid = .bump p n.toNat true)
    (hj : ((Thread.join tid).run { m with current := 0 }).run = some (.ok ((), m'))) :
    tid ∉ J ∧ m'.current = 0 ∧ Inv n (Conc.upd G 0 (.main 4 (tid :: J) w)) m' := by
  obtain ⟨s, J', w', hG0', hs4, hsz, hcs, hkid, hnone, hnd, hJ, hjoined, hj0, hctx, hcnt, hfp⟩ := hi
  rw [hG0] at hG0'; cases hG0'
  obtain ⟨rec, hrec, hrj, hm'⟩ := join_eq hj
  obtain ⟨htl, hre⟩ := Array.getElem?_eq_some_iff.mp hrec
  simp only at htl hre
  have ht0 : tid ≠ 0 := by
    intro e; subst e
    obtain ⟨h, hj0'⟩ := hj0
    rw [hre] at hj0'; rw [hj0'] at hrj; cases hrj
  have htJ : tid ∉ J := by
    intro hin
    obtain ⟨-, -, -, -, h, hjt⟩ := hJ tid hin
    rw [hre] at hjt; rw [hjt] at hrj; cases hrj
  have hcl0 : 0 < m.clocks.size := by rw [hcs]; omega
  have h't : m'.threads = m.threads.set! tid { rec with joined := true } := by rw [hm']
  have h'c : m'.clocks = m.clocks.set! 0
      (VClock.merge (VClock.bump (m.clocks[0]!) 0) (m.clocks[tid]!)) := by rw [hm']
  have hc' : ∀ u : Nat, m'.clocks[u]! = if u = 0 then
      VClock.merge (VClock.bump (m.clocks[0]!) 0) (m.clocks[tid]!) else m.clocks[u]! := by
    intro u; rw [h'c, getElem!_set! _ _ hcl0]
  have hgrow : ∀ u : Nat, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true := by
    intro u; rw [hc' u]; split
    · subst_vars; exact VClock.le_trans (VClock.le_bump _ _) (VClock.le_merge_left _ _)
    · exact VClock.le_refl _
  have hsz' : m'.threads.size = m.threads.size := by rw [h't]; simp
  have hth' : ∀ u (h : u < m'.threads.size), m'.threads[u] =
      if u = tid then { rec with joined := true } else m.threads[u]'(hsz' ▸ h) := by
    intro u h
    simp only [h't, Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds (by simpa [hsz'] using h)]
    by_cases hu : u = tid
    · subst hu; simp
    · simp [Ne.symm hu, hu]
  have hG' : ∀ u : Nat, u ≠ 0 → Conc.upd G 0 (.main 4 (tid :: J) w) u = G u :=
    fun u h => Conc.upd_ne _ _ h
  refine ⟨htJ, by rw [hm'], 4, tid :: J, w, Conc.upd_self _ _ _, hs4, hsz' ▸ hsz,
    by rw [h'c]; simp [hcs], fun u h1 h2 => ?_, fun u hu => ?_, List.nodup_cons.mpr ⟨htJ, hnd⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hG' u (by omega)]; exact hkid u h1 h2
  · rw [hG' u (by omega)]; exact hnone u hu
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · obtain ⟨p, hp⟩ := hfin
      refine ⟨Nat.pos_of_ne_zero ht0, by rw [hsz] at htl; omega, ⟨p, by rw [hG' v ht0]; exact hp⟩,
        ?_, hsz' ▸ htl, ?_⟩
      · rw [hc' v, hc' 0, ite_eq_right ht0, ite_eq_left rfl]; exact VClock.le_merge_right _ _
      · rw [hth' v (hsz' ▸ htl), ite_eq_left rfl]
    · obtain ⟨h1, h2, ⟨p, hp⟩, hc, hlt, hjv⟩ := hJ v hv
      have hv0 : v ≠ 0 := by omega
      have hvt : v ≠ tid := fun e => htJ (e ▸ hv)
      refine ⟨h1, h2, ⟨p, by rw [hG' v hv0]; exact hp⟩, ?_, hsz' ▸ hlt, ?_⟩
      · rw [hc' v, hc' 0, ite_eq_right hv0, ite_eq_left rfl]
        exact VClock.le_trans hc (VClock.le_trans (VClock.le_bump _ _) (VClock.le_merge_left _ _))
      · rw [hth' v (hsz' ▸ hlt), ite_eq_right hvt]; exact hjv
  · intro u h hju
    rw [hth' u h] at hju
    by_cases hu : u = tid
    · exact .inr (hu ▸ List.mem_cons_self)
    · rw [ite_eq_right hu] at hju
      rcases hjoined u (hsz' ▸ h) hju with h0 | h0
      · exact .inl h0
      · exact .inr (List.mem_cons_of_mem _ h0)
  · obtain ⟨h, hj0'⟩ := hj0
    refine ⟨hsz' ▸ h, ?_⟩
    rw [hth' 0 (hsz' ▸ h), ite_eq_right (Ne.symm ht0)]; exact hj0'
  · intro blk hb; rw [hm'] at hb; exact hctx blk hb
  · rw [total_congr (G := G) fun u h1 _ => by rw [hG' u (by omega)]]
    exact cntOk_mono hcnt (by rw [hm']) (by rw [hm']; rfl) (by rw [hsz']; exact Nat.le_refl _)
      (fun u _ => hgrow u) (fun e he => .inl (by rw [hm'] at he; exact he))
      (fun u h1 h2 => absurd h2 (by rw [hsz']; omega)) (by rw [hsz]; omega)
  · intro e he
    rw [hm'] at he
    obtain ⟨u, hu, hl⟩ := hfp e he
    exact ⟨u, hsz' ▸ hu, VClock.le_trans hl (hgrow u)⟩

/-- 4 distinct thread ids in `1 … 4` are all of them. -/
theorem all_joined {J : List Nat} (hnd : J.Nodup) (hl : J.length = 4)
    (hr : ∀ u ∈ J, 1 ≤ u ∧ u ≤ 4) : ∀ u, 1 ≤ u → u ≤ 4 → u ∈ J := by
  intro u h1 h2
  apply Classical.byContradiction
  intro hu
  have hsub : J ⊆ (List.range' 1 4).erase u := by
    intro v hv
    obtain ⟨a, b⟩ := hr v hv
    have hvu : v ≠ u := fun e => hu (e ▸ hv)
    exact (List.mem_erase_of_ne hvu).mpr (List.mem_range'_1.mpr ⟨a, by omega⟩)
  have := hnd.length_le_of_subset hsub
  rw [List.length_erase_of_mem (List.mem_range'_1.mpr ⟨h1, by omega⟩)] at this
  simp at this; omega

/-- `main`'s load after the 4 joins reads `4 * n`: every thread did `n` increments, and `main`'s
clock is `≥` every message's clock, so only the newest message is a read option. -/
theorem final_load {G : ThreadId → Gh} {m m' : Mem} {J : List Nat} {w c : Nat}
    {v : BitVec 32}
    (hi : Inv n G m) (hG0 : G 0 = .main 4 J w) (hJ4 : J.length = 4) (hcur : m.current = 0)
    (h : ((atomicLoadAt c .seqCst 4 counterPtr).run m).run = some (.ok (v, m'))) :
    v = BitVec.ofNat 32 (4 * n.toNat) ∧ m'.threads = m.threads ∧ m'.blocks = m.blocks ∧
      m'.ClocksLe := by
  have hnd' : ∀ q, G m.current ≠ .bump q n.toNat true := by
    intro q hq; rw [hcur, hG0] at hq; cases hq
  have hiR := inv_recordAt (b := 1) (o := 0) (len := 4) (k := .atomicRead) (hn1 := by decide) n hi hnd' (by
    obtain ⟨s, J, w, -, -, hsz, -⟩ := hi; rw [hcur, hsz]; exact Nat.succ_pos _)
  obtain ⟨s, J', w', hG0', hs4, hsz, hcs, hkid, hnone, hnd, hJ, hjoined, hj0, hctx, hcnt, hfp⟩ := hi
  rw [hG0] at hG0'; cases hG0'
  have hall := all_joined hnd hJ4 fun u hu => ⟨(hJ u hu).1, (hJ u hu).2.1⟩
  have htot : total G 4 = 4 * n.toNat := by
    have : ∀ k : Nat, k < 4 → (G (k + 1)).count = n.toNat := by
      intro k hk
      obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hJ (k + 1) (hall (k + 1) (by omega) (by omega))
      rw [hp]; rfl
    simp only [total, List.range_succ, List.range_zero, List.map, List.sum_cons, List.sum_nil,
      List.nil_append, List.cons_append, List.map_cons]
    rw [this 0 (by omega), this 1 (by omega), this 2 (by omega), this 3 (by omega)]; omega
  have hclk : ∀ u, u < m.threads.size → VClock.le (m.clocks[u]!) (m.clocks[0]!) = true := by
    intro u hu
    by_cases h0 : u = 0
    · subst h0; exact VClock.le_refl _
    · exact (hJ u (hall u (Nat.pos_of_ne_zero h0) (by rw [hsz] at hu; omega))).2.2.2.1
  obtain ⟨b, blk, o, li, m₁, pos, ha, -, hl, hpos, hd, hm'⟩ := Proto.atomicLoadAt_ok h
  obtain ⟨hb, hblk, -, -, hbs, -, ho⟩ := access_eq ha
  simp only [counterPtr, Option.some.injEq] at hb ho
  subst hb; subst ho
  obtain ⟨_, _, _, hG0R, _, hszR, hcsR, _, _, _, _, _, _, _, hcntR, hfpR⟩ := hiR
  rw [hG0] at hG0R; cases hG0R
  have hl' : ((locIdx 1 0 4).run (m.recordAt 1 0 4 .atomicRead)).run = some (.ok (li, m₁)) := hl
  obtain ⟨hcat, hth1, hcl1, hbl1, -, hcu1⟩ := cntAt_locIdx hcntR (by rw [hszR]; omega) hl'
  rw [htot] at hcat
  have hsz1 := hcat.size
  -- The newest message happened before `main`'s load.
  have hle : VClock.le ((m₁.atomics[li]!).msgs[4 * n.toNat]'(by omega)).clock
      (m₁.clocks[m₁.current]!) = true := by
    obtain ⟨u, hu, hlu⟩ := hcat.clk (4 * n.toNat) (by omega)
    rw [hth1] at hu
    have hR : ∀ w : Nat, (m.recordAt 1 0 4 .atomicRead).clocks[w]! =
        if w = 0 then VClock.bump (m.clocks[0]!) 0 else m.clocks[w]! := by
      intro w; simp only [Mem.recordAt, hcur]; rw [getElem!_set! _ _ (by rw [hcs]; omega)]
    have hcR : (m.recordAt 1 0 4 .atomicRead).current = 0 := hcur
    rw [hcl1] at hlu ⊢
    rw [hcu1, hR, hcR, ite_eq_left rfl]
    rw [hR] at hlu
    split at hlu
    · subst_vars; exact hlu
    · exact VClock.le_trans hlu (VClock.le_trans (hclk u hu) (VClock.le_bump _ _))
  have hf : floorPos m₁ li = (m₁.atomics[li]!).msgs.size - 1 := by
    have h1 := Proto.le_floorPos (by omega) hle
    have h2 := Proto.floorPos_lt (m := m₁) (li := li) (by omega)
    omega
  rw [Proto.loadOpts_floor (by omega) hf] at hpos
  have hcp : c = 0 ∧ pos = 4 * n.toNat := by
    rcases c with _ | c
    · simp at hpos; omega
    · simp at hpos
  obtain ⟨rfl, rfl⟩ := hcp
  rw [getElem!_pos (m₁.atomics[li]!).msgs _ (by omega), hcat.val _ (by omega)] at hd
  simp only [Option.some.injEq, Except.ok.injEq] at hd
  refine ⟨hd.symm, ?_, ?_, ?_⟩
  · rw [hm']; show m₁.threads = m.threads; rw [hth1]; rfl
  · rw [hm']
    simp only [Proto.loadM, Proto.acqM, Proto.observeM, AtomicOrder.isAcq, ↓reduceIte]
    rw [hbl1]; rfl
  · -- every thread joined into `main`: each clock is below its
    have hR : (m.recordAt 1 0 4 .atomicRead).ClocksLe :=
      (Mem.ClocksLe.of_threads (hcs.trans hsz.symm) (by rw [hcur]; exact hclk)).recordAt _ _ _ _
    have hcl₁ : m₁.ClocksLe := by unfold Mem.ClocksLe; rw [hcl1, hcu1]; exact hR
    rw [hm']; exact hcl₁.loadM _ _ _

/-- The preparation of `main`'s load after the 4 joins: the counter holds `4 * n`, and the load
reads the newest message only. -/
theorem final_prep {G : ThreadId → Gh} {m m₁ : Mem} {J : List Nat} {w li : Nat} {opts : Array Nat}
    (hi : Inv n G m) (hG0 : G 0 = .main 4 J w) (hJ4 : J.length = 4) (hcur : m.current = 0)
    (h : ((loadPrep 32 .seqCst 4 counterPtr false).run m).run = some (.ok ((li, opts), m₁))) :
    CntAt (4 * n.toNat) li m₁ ∧ opts = #[(m₁.atomics[li]!).msgs.size - 1] := by
  have hnd' : ∀ q, G m.current ≠ .bump q n.toNat true := by
    intro q hq; rw [hcur, hG0] at hq; cases hq
  have hiR := inv_recordAt (b := 1) (o := 0) (len := 4) (k := .atomicRead) (hn1 := by decide) n hi hnd' (by
    obtain ⟨s, J, w, -, -, hsz, -⟩ := hi; rw [hcur, hsz]; exact Nat.succ_pos _)
  obtain ⟨s, J', w', hG0', hs4, hsz, hcs, hkid, hnone, hnd, hJ, hjoined, hj0, hctx, hcnt, hfp⟩ := hi
  rw [hG0] at hG0'; cases hG0'
  have hall := all_joined hnd hJ4 fun u hu => ⟨(hJ u hu).1, (hJ u hu).2.1⟩
  have htot : total G 4 = 4 * n.toNat := by
    have : ∀ k : Nat, k < 4 → (G (k + 1)).count = n.toNat := by
      intro k hk
      obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hJ (k + 1) (hall (k + 1) (by omega) (by omega))
      rw [hp]; rfl
    simp only [total, List.range_succ, List.range_zero, List.map, List.sum_cons, List.sum_nil,
      List.nil_append, List.cons_append, List.map_cons]
    rw [this 0 (by omega), this 1 (by omega), this 2 (by omega), this 3 (by omega)]; omega
  have hclk : ∀ u, u < m.threads.size → VClock.le (m.clocks[u]!) (m.clocks[0]!) = true := by
    intro u hu
    by_cases h0 : u = 0
    · subst h0; exact VClock.le_refl _
    · exact (hJ u (hall u (Nat.pos_of_ne_zero h0) (by rw [hsz] at hu; omega))).2.2.2.1
  obtain ⟨b, blk, o, ha, -, hl, rfl⟩ := Proto.loadPrep_ok h
  simp only [Bool.false_eq_true, ↓reduceIte] at ha hl
  obtain ⟨hb, hblk, -, -, hbs, -, ho⟩ := access_eq ha
  simp only [counterPtr, Option.some.injEq] at hb ho
  subst hb; subst ho
  obtain ⟨_, _, _, hG0R, _, hszR, hcsR, _, _, _, _, _, _, _, hcntR, hfpR⟩ := hiR
  rw [hG0] at hG0R; cases hG0R
  have hl' : ((locIdx 1 0 4).run (m.recordAt 1 0 4 .atomicRead)).run = some (.ok (li, m₁)) := hl
  obtain ⟨hcat, hth1, hcl1, -, -, hcu1⟩ := cntAt_locIdx hcntR (by rw [hszR]; omega) hl'
  rw [htot] at hcat
  have hsz1 := hcat.size
  -- The newest message happened before `main`'s load.
  have hle : VClock.le ((m₁.atomics[li]!).msgs[4 * n.toNat]'(by omega)).clock
      (m₁.clocks[m₁.current]!) = true := by
    obtain ⟨u, hu, hlu⟩ := hcat.clk (4 * n.toNat) (by omega)
    rw [hth1] at hu
    have hR : ∀ w : Nat, (m.recordAt 1 0 4 .atomicRead).clocks[w]! =
        if w = 0 then VClock.bump (m.clocks[0]!) 0 else m.clocks[w]! := by
      intro w; simp only [Mem.recordAt, hcur]; rw [getElem!_set! _ _ (by rw [hcs]; omega)]
    have hcR : (m.recordAt 1 0 4 .atomicRead).current = 0 := hcur
    rw [hcl1] at hlu ⊢
    rw [hcu1, hR, hcR, ite_eq_left rfl]
    rw [hR] at hlu
    split at hlu
    · subst_vars; exact hlu
    · exact VClock.le_trans hlu (VClock.le_trans (hclk u hu) (VClock.le_bump _ _))
  have hf : floorPos m₁ li = (m₁.atomics[li]!).msgs.size - 1 := by
    have h1 := Proto.le_floorPos (by omega) hle
    have h2 := Proto.floorPos_lt (m := m₁) (li := li) (by omega)
    omega
  exact ⟨hcat, Proto.loadOpts_floor (by omega) hf⟩

/-- `main`'s load after the 4 joins gives no error. -/
theorem final_noErr {G : ThreadId → Gh} {m : Mem} {J : List Nat} {w c : Nat}
    (hi : Inv n G m) (he : Ex G m) (hG0 : G 0 = .main 4 J w) (hJ4 : J.length = 4)
    (hcur : m.current = 0)
    (hc : c < loadCount 32 .seqCst 4 counterPtr m ∨ loadCount 32 .seqCst 4 counterPtr m = 0 ∧ c = 0)
    (e : Error) :
    ((atomicLoadAt (n := 32) c .seqCst 4 counterPtr).run m).run ≠ some (.error e) := by
  have hnd : ∀ q, G m.current ≠ .bump q n.toNat true := by
    intro q hq; rw [hcur, hG0] at hq; cases hq
  have hlt : m.current < m.threads.size := by
    obtain ⟨s, J', w', -, -, hsz, -⟩ := hi; rw [hcur, hsz]; exact Nat.succ_pos _
  obtain ⟨-, ⟨blk, hb, hl, hs, hk, hadd⟩, -, hf, -⟩ := he
  have hacc : m.access counterPtr (intSize 32) 4 = pure (1, blk, 0) :=
    access_of (by rfl) hb hl (by simp [counterPtr]) (by simp [counterPtr, hs]; decide)
      (by simp [counterPtr]; omega)
  have hcnt1 : loadCount 32 .seqCst 4 counterPtr m ≤ 1 := by
    refine Proto.optCount_le_one fun a m' h => ?_
    obtain ⟨⟨li, opts⟩, hr, rfl⟩ := MemM.map_ok h
    obtain ⟨-, rfl⟩ := final_prep n hi hG0 hJ4 hcur hr
    simp
  have hc0 : c = 0 := by omega
  subst hc0
  refine Proto.atomicLoadAt_noErr ?_ (fun li opts m₁ h => ?_) e
  · refine Proto.loadPrep_noErr (b := 1) (o := 0) (blk := blk) (by simpa using hacc)
      (noRace_b1 hf hlt rfl) ?_
    intro e' h'
    obtain ⟨_, _, _, _, _, hszR, _, _, _, _, _, _, _, _, hcntR, hfpR⟩ :=
      inv_recordAt n hi hnd hlt (b := 1) (o := 0) (len := 4) (k := .atomicRead) (hn1 := by decide)
    refine Proto.locIdx_noErr (fun i hi' => ?_) (fun hn => (hcntR.2.1 hn).2.2) e' h'
    have hlt' := (Array.findIdx?_eq_some_iff_getElem.mp hi').1
    have hq := (Array.findIdx?_eq_some_iff_getElem.mp hi').2.1
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    rw [getElem!_pos (m.recordAt 1 0 4 .atomicRead).atomics i hlt']
    exact (hcntR.1 _ (Array.getElem_mem hlt') hq.1).2
  · obtain ⟨hct, rfl⟩ := final_prep n hi hG0 hJ4 hcur h
    have hsz := hct.size
    have hp : (m₁.atomics[li]!).msgs.size - 1 < (m₁.atomics[li]!).msgs.size := by omega
    refine ⟨_, rfl, BitVec.ofNat 32 ((m₁.atomics[li]!).msgs.size - 1), ?_⟩
    rw [getElem!_pos (m₁.atomics[li]!).msgs _ hp]
    exact hct.val _ hp

/-- After the 4 joins, `main` joined every thread. -/
theorem joined_final {G : ThreadId → Gh} {m : Mem} {J : List Nat} {w : Nat} (hi : Inv n G m)
    (he : Ex G m) (hG0 : G 0 = .main 4 J w) (hJ4 : J.length = 4) : allConsumed m := by
  obtain ⟨s, J', w', hG0', hs4, hsz, hcs, hkid, hnone, hnd, hJ, hjoined, ⟨h0, hj0⟩, -⟩ := hi
  rw [hG0] at hG0'; cases hG0'
  have hall := all_joined hnd hJ4 fun u hu => ⟨(hJ u hu).1, (hJ u hu).2.1⟩
  intro r hr
  rw [(he.2.2.2.2.1 r hr).2.2, Bool.not_false, Bool.and_true]
  obtain ⟨u, hu, rfl⟩ := Array.mem_iff_getElem.mp hr
  by_cases h : u = 0
  · subst h; exact hj0
  · obtain ⟨-, -, -, -, hu', hj⟩ := hJ u (hall u (Nat.pos_of_ne_zero h) (by omega))
    exact hj

/-! ## `main` before its first spawn -/

/-- `main` before its first spawn: one thread, no atomic location yet, and each access happened
before `main`'s clock. -/
structure PreA (m : Mem) : Prop where
  cur : m.current = 0
  th : m.threads = #[{ spawner := 0, joined := true }]
  cs : m.clocks.size = 1
  atm : m.atomics = #[]
  fp : ∀ e ∈ m.footprint, VClock.le e.clock (m.clocks[0]!) = true

/-- A step tick keeps `PreA`: it reads no step count. -/
theorem PreA.ticked {m : Mem} (h : PreA m) : PreA { m with ticks := m.ticks + 1 } :=
  ⟨h.cur, h.th, h.cs, h.atm, h.fp⟩

theorem preA_recordAt {m : Mem} {b o l : Nat} {k : AccessKind} (h : PreA m) :
    PreA (m.recordAt b o l k) := by
  obtain ⟨hc, ht, hs, ha, hf⟩ := h
  have hget : (m.recordAt b o l k).clocks[0]! = VClock.bump (m.clocks[0]!) 0 := by
    simp only [Mem.recordAt, hc]; rw [getElem!_set! _ _ (by omega), ite_eq_left rfl]
  refine ⟨hc, ht, by simp [Mem.recordAt, hs], ha, fun e he => ?_⟩
  rw [hget]
  simp only [Mem.recordAt, Array.mem_push] at he
  rcases he with he | rfl
  · exact VClock.le_trans (hf e he) (VClock.le_bump _ _)
  · simp only [hc]; exact VClock.le_refl _

theorem preA_write {m : Mem} {b o : Nat} {blk : Block} {bs : Array Byte} (h : PreA m) :
    PreA (m.write b blk o bs) := ⟨h.cur, h.th, h.cs, h.atm, h.fp⟩

theorem preA_alloc {m m' : Mem} {kind : BlockKind} {size align : Nat} {q : Ptr} (h : PreA m)
    (ha : ((alloc kind size align).run m).run = some (.ok (q, m'))) : PreA m' := by
  obtain ⟨-, rfl⟩ := Proto.alloc_ok ha; exact ⟨h.cur, h.th, h.cs, h.atm, h.fp⟩

/-- The counter's bytes do not change by a write to another block, or by `recordAccess`. -/
theorem curBytes_write {m : Mem} {b o : Nat} {blk : Block} {bs : Array Byte} (hb : b ≠ 1) :
    Proto.curBytes (m.write b blk o bs) 1 0 4 = Proto.curBytes m 1 0 4 := by
  simp [Proto.curBytes, Mem.write, Array.set!_eq_setIfInBounds, hb]

theorem curBytes_recordAt {m : Mem} {b o l : Nat} {k : AccessKind} :
    Proto.curBytes (m.recordAt b o l k) 1 0 4 = Proto.curBytes m 1 0 4 := rfl

/-- The facts of context slot `k`: the counter's address and `n`. -/
def SlotOk (bs : Array Byte) (k : Nat) : Prop :=
  (Enc.decode (bs.extract (16 * k) (16 * k + 8)) : Result Ptr).run = some (.ok counterPtr) ∧
  (Enc.decode (bs.extract (16 * k + 8) (16 * k + 12)) : Result (BitVec 32)).run = some (.ok n)

/-- The two stores of slot `k` keep slots `0 … k - 1` and fill slot `k`. -/
theorem slots_step {bs : Array Byte} {k : Nat} (hs : ∀ j < k, SlotOk n bs j)
    (hsz : 16 * k + 12 ≤ bs.size) :
    ∀ j < k + 1, SlotOk n (writeBytes (writeBytes bs (16 * k) (Enc.encode counterPtr))
      (16 * k + 8) (Enc.encode n)) j := by
  have h8 : (Enc.encode counterPtr).size = 8 := LawfulEnc.size_encode _
  have h4 : (Enc.encode n).size = 4 := LawfulEnc.size_encode _
  have hsz1 : (writeBytes bs (16 * k) (Enc.encode counterPtr)).size = bs.size :=
    writeBytes_size _ _ _ (by omega)
  intro j hj
  -- A read of `len` bytes at `o` that misses both writes, or hits one of them.
  have miss : ∀ o len, o + len ≤ 16 * k ∨ 16 * k + 12 ≤ o → o + len ≤ bs.size →
      (writeBytes (writeBytes bs (16 * k) (Enc.encode counterPtr)) (16 * k + 8)
        (Enc.encode n)).extract o (o + len) = bs.extract o (o + len) := by
    intro o len hd hl
    rw [extract_writeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega),
      extract_writeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega)]
  by_cases hjk : j < k
  · obtain ⟨hp, hv⟩ := hs j hjk
    refine ⟨?_, ?_⟩
    · rw [miss (16 * j) 8 (by omega) (by omega)]; exact hp
    · have := miss (16 * j + 8) 4 (by omega) (by omega)
      rw [show 16 * j + 8 + 4 = 16 * j + 12 by omega] at this
      rw [this]; exact hv
  · have hj' : j = k := by omega
    subst hj'
    refine ⟨?_, ?_⟩
    · have e1 := extract_writeBytes_disjoint (writeBytes bs (16 * j) (Enc.encode counterPtr))
        (16 * j + 8) (Enc.encode n) (16 * j) 8 (by omega) (by omega) (by omega)
      have e2 := extract_writeBytes bs (16 * j) (Enc.encode counterPtr) (by omega)
      rw [h8] at e2
      rw [e1, e2]
      exact congrArg ExceptT.run (LawfulEnc.decode_encode counterPtr)
    · have e := extract_writeBytes (writeBytes bs (16 * j) (Enc.encode counterPtr)) (16 * j + 8)
        (Enc.encode n) (by omega)
      rw [h4, show 16 * j + 8 + 4 = 16 * j + 12 by omega] at e
      rw [e]
      exact congrArg ExceptT.run (LawfulEnc.decode_encode n)

/-- `main` before its first spawn, the facts of strict mode: the three blocks, and each access is
a write to a context or the counter, or an access to the handles. -/
def PreB (m : Mem) : Prop :=
  BlkAt m 0 64 8 ∧ BlkAt m 1 4 4 ∧ BlkAt m 2 32 8 ∧
    ∀ e ∈ m.footprint, ((e.block = 0 ∨ e.block = 1) ∧ e.kind = .write) ∨ e.block = 2

/-- Before the first spawn, no access races: every access happened before. -/
theorem noRace_pre {m : Mem} {b o l : Nat} {k : AccessKind} (h : PreA m) : NoRace m b o l k :=
  Proto.noRace_of fun e he _ _ _ => .inl (by rw [h.cur]; exact h.fp e he)

/-- A write before the first spawn, to a block that it fits in, keeps `PreB`. -/
theorem preB_store {m : Mem} {b o : Nat} {blk : Block} {bs : Array Byte} (h : PreB m)
    (hb : m.blocks[b]? = some blk) (hfit : o + bs.size ≤ blk.bytes.size)
    (hk : b = 0 ∨ b = 1 ∨ b = 2) :
    PreB ((m.recordAt b o bs.size .write).write b blk o bs) := by
  obtain ⟨h0, h1, h2, hf⟩ := h
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have keep : ∀ b' sz a, BlkAt m b' sz a →
      BlkAt ((m.recordAt b o bs.size .write).write b blk o bs) b' sz a := by
    rintro b' sz a ⟨blk', hb', hl, hs, hkd, ha⟩
    simp only [BlkAt, Mem.write, Mem.recordAt, Array.set!_eq_setIfInBounds]
    by_cases hbb : b = b'
    · subst hbb
      rw [hb] at hb'; cases hb'
      rw [Array.getElem?_setIfInBounds_self_of_lt hlt]
      exact ⟨_, rfl, hl, by rw [writeBytes_size _ _ _ hfit]; exact hs, hkd, ha⟩
    · rw [Array.getElem?_setIfInBounds_ne hbb]
      exact ⟨blk', hb', hl, hs, hkd, ha⟩
  refine ⟨keep _ _ _ h0, keep _ _ _ h1, keep _ _ _ h2, fun e he => ?_⟩
  simp only [Mem.write, Mem.recordAt, Array.mem_push] at he
  rcases he with he | rfl
  · exact hf e he
  · rcases hk with rfl | rfl | rfl
    · exact .inl ⟨.inl rfl, rfl⟩
    · exact .inl ⟨.inr rfl, rfl⟩
    · exact .inr rfl

/-- A store before the first spawn gives no error. -/
theorem store_noErr_pre {m : Mem} {p : Ptr} {a : Nat} {bs : Array Byte} {b o : Nat} {blk : Block}
    (hpa : PreA m) (hacc : m.access p bs.size a = pure (b, blk, o))
    (hk : blk.kind ≠ .constGlobal) (e : Error) :
    ((storeBytes p a bs).run m).run ≠ some (.error e) :=
  MemM.noErr_of_run (storeBytes_run hacc hk (noRace_pre hpa)) e

/-- `main` starts the spawns: the invariant holds with no thread spawned. -/
theorem inv_start {m : Mem} (h : PreA m)
    (hcnt : (intOfBytes 32 (Proto.curBytes m 1 0 4)).run = some (.ok 0))
    (hctx : ∀ blk, m.blocks[0]? = some blk → ∀ k < 4, SlotOk n blk.bytes k) :
    Inv n (fun u => if u = 0 then .main 0 [] 0 else .none) m := by
  obtain ⟨hc, ht, hs, ha, hf⟩ := h
  have hts : m.threads.size = 1 := by rw [ht]; rfl
  refine ⟨0, [], 0, by simp, by omega, hts, hs, fun u h1 h2 => by omega, fun u hu => ?_,
    List.nodup_nil, by simp, fun u h _ => .inl (by omega), ⟨by omega, ?_⟩, hctx, ?_,
    fun e he => ⟨0, by omega, hf e he⟩⟩
  · exact ite_eq_right (Nat.ne_of_gt hu)
  · simp only [ht]; rfl
  · refine ⟨by simp [ha], fun _ => ⟨rfl, hcnt, by simp [ha]⟩, fun i hi => ?_,
      fun e he _ u hu => ?_⟩
    · simp [ha] at hi
    · rw [hts] at hu; rw [show u = 0 by omega]; exact hf e he

/-- The ghost values at the start: `main` spawned nothing. -/
def G0 : ThreadId → Gh := fun u => if u = 0 then .main 0 [] 0 else .none

/-- `main` starts the spawns: `Ex` holds. -/
theorem ex_start {m : Mem} (hpa : PreA m) (hpb : PreB m) : Ex G0 m := by
  obtain ⟨hc, ht, hs, ha, hf⟩ := hpa
  obtain ⟨h0, h1, h2, hk⟩ := hpb
  have hts : m.threads.size = 1 := by rw [ht]; rfl
  refine ⟨h0, h1, h2, fun e he => ?_, fun r hr => ?_, 0, [], 0, by simp [G0],
    fun _ _ k hk => by omega, fun u r hu hr => ?_⟩
  · rcases hk e he with ⟨hb, hw⟩ | hb
    · exact .inr (.inr (.inl ⟨hb, hw, fun u hu => by
        rw [hts] at hu; rw [show u = 0 by omega]; exact hf e he⟩))
    · exact .inr (.inr (.inr ⟨hb, hf e he⟩))
  · rw [ht] at hr
    simp at hr
    rw [hr]; exact ⟨rfl, rfl, rfl⟩
  · rw [ht, Array.getElem?_eq_none (show 1 ≤ u from hu)] at hr; cases hr


/-- The invariant of `main`'s first loop: slots `0 … local6 - 1` are filled. -/
def CounterCode.inv9 (s : K.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  G = G0 ∧ (K.l6 s).toNat ≤ 4 ∧ K.hOf s = ⟨some 2, 0⟩ ∧ PreA m ∧ PreB m ∧
  (intOfBytes 32 (Proto.curBytes m 1 0 4)).run = some (.ok 0) ∧
  ∀ blk, m.blocks[0]? = some blk → ∀ k < (K.l6 s).toNat, SlotOk n blk.bytes k

/-- The end of `main`'s first loop: all 4 slots are filled. -/
def CounterCode.post9 (r : K.E × K.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  r.1 = K.stop9 ∧ G = G0 ∧ K.hOf r.2 = ⟨some 2, 0⟩ ∧ PreA m ∧ PreB m ∧
  (intOfBytes 32 (Proto.curBytes m 1 0 4)).run = some (.ok 0) ∧
  ∀ blk, m.blocks[0]? = some blk → ∀ k < 4, SlotOk n blk.bytes k

theorem CounterCode.loop9_body (s : K.σ) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (h : K.inv9 n s G m d) :
    (K.P n).WP 0 ((K.l9 n counterPtr ⟨some 0, 0⟩).run s) (fun r G' m' d' =>
      if K.again9 r.1 then K.inv9 n r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun (x : K.σ) => 4 - (K.l6 x).toNat) r.2 <
          (fun (x : K.σ) => 4 - (K.l6 x).toNat) s)
      else K.post9 n r G' m' d') G m d := by
  rw [K.l9_eq, loop9Of]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine WP.bind (WP.callMC_tick ?_)
  dsimp only
  replace h : K.inv9 n s G { m with ticks := m.ticks + 1 } d := by
    obtain ⟨h1, h2, h3, hpa, h5⟩ := h; exact ⟨h1, h2, h3, hpa.ticked, h5⟩
  generalize { m with ticks := m.ticks + 1 } = m at h ⊢
  obtain ⟨rfl, hle, hhd, hpa, hpb, hcnt, hsl⟩ := h
  split
  · rename_i hlt
    have hlt' : (K.l6 s).toNat < 4 := by simpa [lt, BitVec.ult] using hlt
    simp only [StateT.run_bind, bind_assoc]
    have e8 : (Enc.encode counterPtr).size = 8 := LawfulEnc.size_encode _
    have e4 : (Enc.encode n).size = 4 := LawfulEnc.size_encode _
    obtain ⟨bk1, hbk1, hk1, hsz64, hacc1⟩ := access_blk (o := 16 * (K.l6 s).toNat)
      (len := (Enc.encode counterPtr).size) (a := 8) hpb.1 (by rw [e8]; omega)
      (fun A h => by omega) (p := (⟨some 0, 0⟩ : Ptr).elem 16 (K.l6 s))
      (by simp [Ptr.elem, Ptr.add])
    -- `&ctxs[i]` (`ptrProject`, MM-3): in bounds of the 64-byte block
    have pr₁ : (ptrProject (⟨some 0, 0⟩ : Ptr) (·.elem 16 (K.l6 s))).run m =
        pure ((⟨some 0, 0⟩ : Ptr).elem 16 (K.l6 s), m) := by
      obtain ⟨-, hblk1, -, -, hn1, -⟩ := access_eq hacc1
      exact ptrProject_run _ rfl (inBounds_of rfl hblk1 (by decide) (by simp))
        (by simpa using inBounds_of_access hacc1 0 (Nat.zero_le _))
    refine WP.bind (WP.callMC_checkIndex (by simpa using hlt') ?_)
    refine WP.bind (WP.callMC_ptrProject pr₁ ?_)
    dsimp only
    refine WP.bind (WP.liftM (fun e h => (store_noErr_pre hpa hacc1 hk1 e h).elim)
      fun _ m₁ hs₁ => ?_)
    obtain ⟨b, blk, o, ha, -, rfl⟩ := Proto.store_ok hs₁
    obtain ⟨hb, hblk, -, -, hsz1, -, ho⟩ := access_eq ha
    simp only [Ptr.elem, Ptr.add, Option.some.injEq] at hb
    subst hb
    have ho' : o = 16 * (K.l6 s).toNat := by rw [ho]; simp only [Ptr.elem, Ptr.add]; omega
    subst ho'
    refine ⟨rfl, ?_⟩
    have hbe : blk = bk1 := by
      rw [ha] at hacc1
      have := congrArg ExceptT.run hacc1
      simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at this
      first | exact this | exact this.symm
    subst hbe
    have hpa1 := preA_write (b := 0) (blk := blk) (o := 16 * (K.l6 s).toNat)
      (bs := Enc.encode counterPtr) (preA_recordAt (b := 0) (o := 16 * (K.l6 s).toNat)
        (l := (Enc.encode counterPtr).size) (k := .write) hpa)
    have hpb1 := preB_store (o := 16 * (K.l6 s).toNat) (bs := Enc.encode counterPtr) hpb hblk
      (by rw [e8, hsz64]; omega) (.inl rfl)
    obtain ⟨bk2, hbk2, hk2, -, hacc2⟩ := access_blk (o := 16 * (K.l6 s).toNat + 8)
      (len := (Enc.encode n).size) (a := 4) hpb1.1 (by rw [e4]; omega)
      (fun A h => by omega) (p := ((⟨some 0, 0⟩ : Ptr).elem 16 (K.l6 s)).add 8)
      (by simp [Ptr.elem, Ptr.add] <;> omega)
    -- `&ctxs[i].n`
    have pr₂ : (ptrProject ((⟨some 0, 0⟩ : Ptr).elem 16 (K.l6 s)) (·.add 8)).run
        (Mem.write (m.recordAt 0 (16 * (K.l6 s).toNat) (Enc.encode counterPtr).size .write) 0 blk
          (16 * (K.l6 s).toNat) (Enc.encode counterPtr)) =
        pure (((⟨some 0, 0⟩ : Ptr).elem 16 (K.l6 s)).add 8, Mem.write (m.recordAt 0
          (16 * (K.l6 s).toNat) (Enc.encode counterPtr).size .write) 0 blk (16 * (K.l6 s).toNat)
          (Enc.encode counterPtr)) := by
      obtain ⟨-, hblk2, -, h02, hn2, -⟩ := access_eq hacc2
      exact ptrProject_add_run
        (inBounds_of (by simp [Ptr.elem]) hblk2 (by simp [Ptr.elem, Ptr.add]; omega) (by simp [Ptr.elem, Ptr.add] at hn2 ⊢; omega))
        (by simpa using inBounds_of_access hacc2 0 (Nat.zero_le _))
    refine WP.bind (WP.callMC_ptrProject pr₂ ?_)
    dsimp only
    refine WP.bind (WP.liftM (fun e h => (store_noErr_pre hpa1 hacc2 hk2 e h).elim)
      fun _ m₂ hs₂ => ?_)
    obtain ⟨b2, blk2, o2, ha2, -, rfl⟩ := Proto.store_ok hs₂
    obtain ⟨hb2, hblk2, -, -, hsz2, -, ho2⟩ := access_eq ha2
    simp only [Ptr.elem, Ptr.add, Option.some.injEq] at hb2
    subst hb2
    have ho2' : o2 = 16 * (K.l6 s).toNat + 8 := by rw [ho2]; simp only [Ptr.elem, Ptr.add]; omega
    subst ho2'
    have hb0 : 0 < m.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
    have hblk2' : blk2 = Block.mk (writeBytes blk.bytes (16 * (K.l6 s).toNat)
        (Enc.encode counterPtr)) blk.align blk.kind blk.live blk.addr := by
      simp only [Mem.write, Mem.recordAt, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_self_of_lt hb0, Option.some.injEq] at hblk2
      exact hblk2.symm
    subst hblk2'
    refine ⟨rfl, ?_⟩
    simp only [StateT.run_pure, pure_bind, StateT.run_bind]
    refine WP.bind (WP.callRC (fun e h => (add_one_noErr (a := (K.l6 s)) (by omega) e h).elim)
      fun k' hadd => ?_)
    have hkn : k'.toNat = (K.l6 s).toNat + 1 := add_one_ok hadd (by omega)
    simp only [StateT.run_modify, pure_bind]
    refine WP.pure' ?_
    simp only [K.again9_rep, ↓reduceIte]
    refine ⟨⟨rfl, by rw [K.l6_set6]; omega, by rw [K.h_set6]; exact hhd,
      preA_write (preA_recordAt (preA_write (preA_recordAt hpa))),
      preB_store (o := 16 * (K.l6 s).toNat + 8) (bs := Enc.encode n) hpb1 hblk2
        (by simp only [e4]; rw [writeBytes_size _ _ _ (by rw [e8, hsz64]; omega), hsz64]; omega)
        (.inl rfl), ?_, ?_⟩,
      .inr ⟨trivial, by show 4 - (K.l6 (K.set6 k' s)).toNat < 4 - (K.l6 s).toNat
                        rw [K.l6_set6]; omega⟩⟩
    · rw [curBytes_write (by omega), curBytes_recordAt, curBytes_write (by omega),
        curBytes_recordAt]
      exact hcnt
    · intro blk' hb' j hj
      simp only [Mem.write, Mem.recordAt, Array.set!_eq_setIfInBounds] at hb'
      rw [Array.getElem?_setIfInBounds_self_of_lt (by simpa using hb0), Option.some.injEq] at hb'
      subst hb'
      simp only [Ptr.elem, Ptr.add, e8, e4] at hsz1 hsz2
      have hsz8 : 16 * (K.l6 s).toNat + 8 ≤ blk.bytes.size := by omega
      have hsz12 : 16 * (K.l6 s).toNat + 12 ≤ blk.bytes.size := by
        rw [writeBytes_size _ _ _ (by rw [e8]; exact hsz8)] at hsz2; omega
      exact slots_step n (hsl blk hblk) hsz12 j (by rw [K.l6_set6, hkn] at hj; exact hj)
  · rename_i hge
    have hge' : ¬ (K.l6 s).toNat < 4 := by simpa [lt, BitVec.ult] using hge
    simp only [StateT.run_pure, pure_bind]
    refine WP.pure' ?_
    simp only [K.again9_stop, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, hhd, hpa, hpb, hcnt, fun blk hb k hk => hsl blk hb k (by omega)⟩

theorem ctxPtr_elem (i : BitVec 64) : (⟨some 0, 0⟩ : Ptr).elem 16 i = ctxPtr i.toNat := by
  simp [Ptr.elem, Ptr.add, ctxPtr]

/-- A thread id reads back. -/
theorem decode_tid (t : ThreadId) :
    (Enc.decode (Enc.encode t) : Result ThreadId).run = some (.ok t) := by
  rw [LawfulEnc.decode_encode]; rfl

/-- A spawn by `main` keeps `Ex`: the new thread's clock is `main`'s. -/
theorem ex_fork {G G' : ThreadId → Gh} {m m₂ : Mem} {k : Nat} {child : ThreadId} (he : Ex G m)
    (hG0 : G 0 = .main k [] 0) (hG : G' 0 = G 0) (hcs : m.clocks.size = m.threads.size) (h0 : 0 < m.threads.size)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (child, m₂))) :
    Ex G' m₂ ∧ m₂.current = 0 ∧ m₂.clocks.size = m₂.threads.size := by
  obtain ⟨_, hm₂⟩ := fork_eq hf
  subst hm₂
  obtain ⟨B0, B1, B2, hfp, hsp, s, J, w, hG0', hd, hop⟩ := he
  rw [hG0] at hG0'; cases hG0'
  have hcl0 : 0 < m.clocks.size := by omega
  refine ⟨⟨B0, B1, B2, ?_, fun r hr => ?_, k, [], 0, hG.trans hG0, hd, fun u r hu hr => ?_⟩, rfl,
    by simp [hcs]⟩
  · refine fpOk_step hfp (fun e he => .inl he) (fun u hu => ?_) (fun u h1 h2 => ?_) h0
    · show VClock.le _ ((((m.clocks.set! 0 (VClock.bump (m.clocks[0]!) 0)).push
        (VClock.bump (m.clocks[0]!) 0)))[u]!) = true
      rw [getElem!_push, ite_eq_left (by simp; omega), getElem!_set! _ _ hcl0]
      split
      · subst_vars; exact VClock.le_bump _ _
      · exact VClock.le_refl _
    · simp only [Array.size_push] at h2
      have hu : u = m.threads.size := by omega
      show VClock.le _ ((((m.clocks.set! 0 (VClock.bump (m.clocks[0]!) 0)).push
        (VClock.bump (m.clocks[0]!) 0)))[u]!) = true
      rw [getElem!_push, ite_eq_right (by simp; omega), ite_eq_left (by simp; omega)]
      exact VClock.le_bump _ _
  · simp only [Array.mem_push] at hr
    rcases hr with hr | rfl
    · exact hsp r hr
    · exact ⟨rfl, rfl, rfl⟩
  · simp only [Array.getElem?_push] at hr
    split at hr
    · cases hr; rw [ite_eq_right (by unfold ThreadId at *; omega)]
    · exact hop u r hu hr

/-- `main`'s store of handle `k` (thread `k + 1`) keeps `Ex`, with one more handle. -/
theorem ex_handle {G G' : ThreadId → Gh} {m m₃ : Mem} {k : Nat} {q : Ptr} (he : Ex G m)
    (hG : G 0 = .main k [] 0) (hG' : G' 0 = .main (k + 1) [] 0) (hk : k < 4) (hcur : m.current = 0)
    (hcs : m.clocks.size = m.threads.size) (h0 : 0 < m.threads.size)
    (hq : q = ⟨some 2, ((8 * k : Nat) : Int)⟩)
    (hs : ((store 8 q (k + 1 : ThreadId)).run m).run = some (.ok ((), m₃))) : Ex G' m₃ := by
  obtain ⟨b, blk, o, ha, -, rfl⟩ := Proto.store_ok hs
  obtain ⟨hb, hblk, -, -, -, -, ho⟩ := access_eq ha
  subst hq
  simp only [Option.some.injEq] at hb; subst hb
  simp only [Int.toNat_natCast] at ho; subst ho
  have heR := ex_recordAt (b := 2) (o := 8 * k) (l := (Enc.encode (k + 1 : ThreadId)).size)
    (k := .write) he (.inr (.inr ⟨rfl, hcur⟩)) (by rw [hcur]; exact h0) hcs
  obtain ⟨B0, B1, ⟨blk2, hb2, hl2, hs2, hk2, ha2⟩, hfp, hsp, s, J, w, hG0, hd, hop⟩ := heR
  rw [hG0] at hG; cases hG
  have hbe : blk2 = blk := by
    simp only [Mem.recordAt] at hb2; rw [hblk] at hb2; cases hb2; rfl
  subst hbe
  have e8 : (Enc.encode (k + 1 : ThreadId)).size = 8 :=
    LawfulEnc.size_encode _
  have hlt2 : 2 < m.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
  have hnb : ((m.recordAt 2 (8 * k) (Enc.encode (k + 1 : ThreadId)).size .write).write 2 blk2
      (8 * k) (Enc.encode (k + 1 : ThreadId))).blocks[2]? =
      some { blk2 with bytes := writeBytes blk2.bytes (8 * k) (Enc.encode (k + 1 : ThreadId)) } := by
    simp only [Mem.write, Mem.recordAt, Array.set!_eq_setIfInBounds]
    rw [Array.getElem?_setIfInBounds_self_of_lt hlt2]
  have hfit : 8 * k + (Enc.encode (k + 1 : ThreadId)).size ≤ blk2.bytes.size := by
    rw [e8, hs2]; omega
  have keep : ∀ b', b' ≠ 2 → ((m.recordAt 2 (8 * k) (Enc.encode (k + 1 : ThreadId)).size
      .write).write 2 blk2 (8 * k) (Enc.encode (k + 1 : ThreadId))).blocks[b']? =
      (m.recordAt 2 (8 * k) (Enc.encode (k + 1 : ThreadId)).size .write).blocks[b']? := by
    intro b' hb'
    simp only [Mem.write, Array.set!_eq_setIfInBounds]
    rw [Array.getElem?_setIfInBounds_ne (Ne.symm hb')]
  refine ⟨?_, ?_, ⟨_, hnb, hl2, by rw [writeBytes_size _ _ _ hfit, hs2], hk2, ha2⟩, hfp, hsp,
    k + 1, [], 0, hG', ?_, hop⟩
  · obtain ⟨b0, hb0, r⟩ := B0; exact ⟨b0, by rw [keep 0 (by omega)]; exact hb0, r⟩
  · obtain ⟨b1, hb1, r⟩ := B1; exact ⟨b1, by rw [keep 1 (by omega)]; exact hb1, r⟩
  · intro blk' hb' j hj
    rw [hnb, Option.some.injEq] at hb'
    subst hb'
    by_cases hjk : j < k
    · have := hd blk2 hb2 j hjk
      rw [extract_writeBytes_disjoint _ _ _ _ _ hfit (by rw [hs2]; omega) (by rw [e8]; omega)]
      exact this
    · have hj' : j = k := by omega
      subst hj'
      have := extract_writeBytes blk2.bytes (8 * j) (Enc.encode (j + 1 : ThreadId)) hfit
      rw [e8] at this
      simp only
      rw [this]
      exact decode_tid _

/-- The invariant of `main`'s spawn loop: it spawned `local29` threads, and the cleanup
counter `started` agrees with the loop index. -/
def CounterCode.inv32 (s : K.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  (K.st s) = (K.l29 s) ∧ (K.l29 s).toNat ≤ 4 ∧ m.current = 0 ∧
    Inv n (Conc.upd G 0 (.main (K.l29 s).toNat [] 0)) m ∧
    Ex (Conc.upd G 0 (.main (K.l29 s).toNat [] 0)) m

def CounterCode.post32 (r : K.E × K.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  r.1 = K.stop32 ∧ m.current = 0 ∧ Inv n (Conc.upd G 0 (.main 4 [] 0)) m ∧
    Ex (Conc.upd G 0 (.main 4 [] 0)) m

theorem CounterCode.loop32_body (s : K.σ) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (h : K.inv32 n s G m d) :
    (K.P n).WP 0 ((K.l32 ⟨some 0, 0⟩ ⟨some 2, 0⟩).run s) (fun r G' m' d' =>
      if K.again32 r.1 then K.inv32 n r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun (_ : K.σ) => 0) r.2 < (fun (_ : K.σ) => 0) s)
      else K.post32 n r G' m' d') G m d := by
  rw [K.l32_eq, loop32Of]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine WP.bind (WP.callMC_tick ?_)
  dsimp only
  replace h : K.inv32 n s G { m with ticks := m.ticks + 1 } d := h
  generalize { m with ticks := m.ticks + 1 } = m at h ⊢
  obtain ⟨hstarted, hle, hcur, hi, he⟩ := h
  split
  · rename_i hlt
    have hlt' : (K.l29 s).toNat < 4 := by simpa [lt, BitVec.ult] using hlt
    simp only [StateT.run_bind, bind_assoc]
    -- `&handles[i]`, `&ctxs[i]` (`ptrProject`, MM-3)
    have prH : (ptrProject (⟨some 2, 0⟩ : Ptr) (·.elem 8 (K.l29 s))).run m =
        pure ((⟨some 2, 0⟩ : Ptr).elem 8 (K.l29 s), m) := by
      obtain ⟨blk, hb, -, hsz, -⟩ := he.2.2.1
      exact ptrProject_run _ rfl (inBounds_of rfl hb (by decide) (by simp))
        (inBounds_of rfl hb (by simp [Ptr.elem, Ptr.add]; omega) (by simp [Ptr.elem, Ptr.add, hsz]; omega))
    have prC : (ptrProject (⟨some 0, 0⟩ : Ptr) (·.elem 16 (K.l29 s))).run m =
        pure ((⟨some 0, 0⟩ : Ptr).elem 16 (K.l29 s), m) := by
      obtain ⟨blk, hb, -, hsz, -⟩ := he.1
      exact ptrProject_run _ rfl (inBounds_of rfl hb (by decide) (by simp))
        (inBounds_of rfl hb (by simp [Ptr.elem, Ptr.add]; omega) (by simp [Ptr.elem, Ptr.add, hsz]; omega))
    refine WP.bind (WP.callMC_checkIndex (by simpa using hlt') ?_)
    refine WP.bind (WP.callMC_ptrProject prH ?_)
    refine WP.bind (WP.callMC_checkIndex (by simpa using hlt') ?_)
    refine WP.bind (WP.callMC_ptrProject prC ?_)
    dsimp only
    refine WP.bind (WP.spawnC fun k hk => ⟨.main (K.l29 s).toNat [] 0, ⟨hi, he⟩,
      fun G₁ m₁ hg₁ hie₁ => ⟨_, K.init_sw n _, fun child m₂ hf => ?_⟩⟩)
    obtain ⟨hi₁, he₁⟩ := hie₁
    have hsz₁ : m₁.threads.size = (K.l29 s).toNat + 1 := by
      obtain ⟨s', J', w', hG', -, h, -⟩ := hi₁; rw [hg₁] at hG'; cases hG'; exact h
    have hcs₁ : m₁.clocks.size = m₁.threads.size := by
      obtain ⟨s', J', w', hG', -, h1, h2, -⟩ := hi₁; rw [h1, h2]
    obtain ⟨he₂, hcur₂, -⟩ := ex_fork (G' := G₁) he₁ hg₁ rfl hcs₁ (by omega) hf
    have hch : child = (K.l29 s).toNat + 1 := by rw [(fork_ok hf).1]; exact hsz₁
    obtain ⟨bk, hbk, hkk, -, hacc⟩ := access_blk (o := 8 * (K.l29 s).toNat)
      (len := (Enc.encode child).size) (a := 8) he₂.2.2.1
      (by rw [show (Enc.encode child).size = 8 from LawfulEnc.size_encode _]; omega)
      (fun A h => by omega) (p := (⟨some 2, 0⟩ : Ptr).elem 8 (K.l29 s))
      (by simp [Ptr.elem, Ptr.add])
    simp only [StateT.run_bind, bind_assoc]
    refine WP.bind (WP.liftM (fun e h => (MemM.noErr_of_run
      (storeBytes_run hacc hkk (noRace_b2 he₂.2.2.2.1 hcur₂)) e h).elim) fun _ m₃ hs₃ => ?_)
    obtain ⟨hc, hcur₃, hi₃⟩ := inv_spawn n hi₁ hg₁ hlt' hf hs₃ (by simp [Ptr.elem, Ptr.add])
    subst hc
    have he₃ := ex_handle (G := G₁)
      (G' := Conc.upd (Conc.upd G₁ ((K.l29 s).toNat + 1) (.bump (ctxPtr (K.l29 s).toNat) 0 false))
        0 (.main ((K.l29 s).toNat + 1) [] 0)) he₂ hg₁ (Conc.upd_self _ _ _) hlt' hcur₂
      (by obtain ⟨_, h⟩ := (fork_ok hf); rw [(fork_eq hf).2]; simp [hcs₁])
      (by rw [(fork_ok hf).2]; omega) (by simp [Ptr.elem, Ptr.add]) hs₃
    refine ⟨by obtain ⟨b, blk, o, -, -, rfl⟩ := Proto.store_ok hs₃; rfl, ?_⟩
    simp only [StateT.run_pure, pure_bind, StateT.run_bind, StateT.run_get]
    refine WP.bind (WP.callRC (fun e h => (add_one_noErr (a := (K.st s))
      (by rw [hstarted]; omega) e h).elim) fun started' hstartedAdd => ?_)
    have hstartedNat : started'.toNat = (K.l29 s).toNat + 1 := by
      rw [add_one_ok hstartedAdd (by rw [hstarted]; omega), hstarted]
    simp only [StateT.run_modify, StateT.run_pure, pure_bind, StateT.run_bind, K.k34_stop]
    refine WP.bind (WP.callRC (fun e h => (add_one_noErr (a := (K.l29 s)) (by omega) e h).elim)
      fun k' hadd => ?_)
    have hkn : k'.toNat = (K.l29 s).toNat + 1 := add_one_ok hadd (by omega)
    simp only [StateT.run_modify, pure_bind]
    refine WP.pure' ?_
    simp only [K.again32_rep, ↓reduceIte]
    refine ⟨⟨?_, by rw [K.l29_set29]; omega, hcur₃, ?_, ?_⟩, .inl (by omega)⟩
    · rw [K.st_set29, K.st_setSt, K.l29_set29]
      exact BitVec.eq_of_toNat_eq (hstartedNat.trans hkn.symm)
    · rw [K.l29_set29, hkn, ctxPtr_elem]
      exact hi₃
    · rw [K.l29_set29, hkn, ctxPtr_elem]
      exact he₃
  · rename_i hge
    have hge' : ¬ (K.l29 s).toNat < 4 := by simpa [lt, BitVec.ult] using hge
    simp only [StateT.run_pure, pure_bind]
    refine WP.pure' ?_
    simp only [K.again32_stop, Bool.false_eq_true, ↓reduceIte]
    have h4 : (K.l29 s).toNat = 4 := by omega
    exact ⟨rfl, hcur, h4 ▸ hi, h4 ▸ he⟩

/-- `main`'s join keeps `Ex`. -/
theorem ex_join {G G' : ThreadId → Gh} {m m' : Mem} {tid : ThreadId} (he : Ex G m)
    (hG : G' 0 = G 0 ∨ ∃ s J J' w, G 0 = .main s J w ∧ G' 0 = .main s J' w)
    (hcs : m.clocks.size = m.threads.size) (h0 : 0 < m.threads.size)
    (hj : ((Thread.join tid).run { m with current := 0 }).run = some (.ok ((), m'))) :
    Ex G' m' ∧ m'.current = 0 := by
  obtain ⟨rec, hrec, -, hm'⟩ := join_eq hj
  subst hm'
  obtain ⟨B0, B1, B2, hfp, hsp, s, J, w, hG0, hd, hop⟩ := he
  have hcl0 : 0 < m.clocks.size := by omega
  have hs' : ∃ J', G' 0 = .main s J' w := by
    rcases hG with h | ⟨s', J₁, J', w', h1, h2⟩
    · exact ⟨J, h.trans hG0⟩
    · rw [hG0] at h1; cases h1; exact ⟨J', h2⟩
  obtain ⟨J', hG'⟩ := hs'
  refine ⟨⟨B0, B1, B2, ?_, fun r hr => ?_, s, J', w, hG', hd, fun u r hu hr => ?_⟩, rfl⟩
  · refine fpOk_step hfp (fun e he => .inl he) (fun u hu => ?_)
      (fun u h1 h2 => absurd h2 (by simp; omega)) h0
    show VClock.le _ ((m.clocks.set! 0 (VClock.merge (VClock.bump (m.clocks[0]!) 0)
      (m.clocks[tid]!)))[u]!) = true
    rw [getElem!_set! _ _ hcl0]
    split
    · subst_vars
      exact VClock.le_trans (VClock.le_bump _ _) (VClock.le_merge_left _ _)
    · exact VClock.le_refl _
  · simp only [Array.set!_eq_setIfInBounds] at hr
    rcases Array.mem_or_eq_of_mem_setIfInBounds hr with hr | rfl
    · exact hsp r hr
    · exact hsp rec (Array.mem_of_getElem? hrec)
  · by_cases hut : u = tid
    · subst hut
      simp only [Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_self_of_lt (Array.getElem?_eq_some_iff.mp hrec).1] at hr
      cases hr; exact hop u rec hu hrec
    · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm hut)] at hr
      exact hop u r hu hr

/-- **`main`'s join call** of thread `w + 1`: it consumes the handle and waits. -/
theorem inv_call {G : ThreadId → Gh} {m : Mem} {s w : Nat} {J : List Nat} {rec : ThreadRec}
    (hi : Inv n G m) (he : Ex G m) (hG0 : G 0 = .main s J w) (hcur : m.current = 0)
    (hr : m.threads[w + 1]? = some rec) :
    Inv n (Conc.upd G 0 (.main s J (w + 1))) (m.claimed (w + 1) rec) ∧
      Ex (Conc.upd G 0 (.main s J (w + 1))) (m.claimed (w + 1) rec) := by
  have hG' : ∀ u : Nat, u ≠ 0 → Conc.upd G 0 (.main s J (w + 1)) u = G u :=
    fun u h => Conc.upd_ne _ _ h
  have hrow : ∀ u r, (m.claimed (w + 1) rec).threads[u]? = some r → ∃ r₀, m.threads[u]? = some r₀ ∧
      r.joined = r₀.joined ∧ r.spawner = r₀.spawner ∧ r.gated = r₀.gated ∧
      r.released = r₀.released ∧
      r.joiner = if u = w + 1 then some 0 else r₀.joiner := by
    intro u r h
    by_cases hu : u = w + 1
    · subst hu; rw [claimed_rec hr] at h; cases h; exact ⟨rec, hr, rfl, rfl, rfl, rfl, by simp [hcur]⟩
    · rw [claimed_ne hu] at h; exact ⟨r, h, rfl, rfl, rfl, rfl, by rw [ite_eq_right hu]⟩
  have hjn : ∀ (u : Nat) (h : u < (m.claimed (w + 1) rec).threads.size),
      ((m.claimed (w + 1) rec).threads[u]).joined = (m.threads[u]'(claimed_size ▸ h)).joined := by
    intro u h
    obtain ⟨r₀, h₀, hj, -⟩ := hrow u _ (Array.getElem?_eq_getElem h)
    rw [hj]; rw [Array.getElem?_eq_getElem (claimed_size ▸ h)] at h₀; rw [Option.some.inj h₀]
  have hszE : (m.claimed (w + 1) rec).threads.size = m.threads.size := claimed_size
  constructor
  · obtain ⟨s', J', w', hG0', hs4, hsz, hcs, hkid, hnone, hnd, hJ, hjoined, ⟨h0, hj0⟩, hctx, hcnt,
      hfp⟩ := hi
    rw [hG0] at hG0'; cases hG0'
    refine ⟨s, J, w + 1, Conc.upd_self _ _ _, hs4, hszE.trans hsz, hcs, fun u h1 h2 => ?_,
      fun u hu => ?_, hnd, fun u hu => ?_, fun u h hj => hjoined u (hszE ▸ h) (hjn u h ▸ hj),
      ⟨hszE.symm ▸ h0, (hjn 0 _).trans hj0⟩, hctx, ?_, fun e he' => ?_⟩
    · rw [hG' u (by omega)]; exact hkid u h1 h2
    · rw [hG' u (by omega)]; exact hnone u hu
    · obtain ⟨h1, h2, hb, hc, hlt, hj⟩ := hJ u hu
      exact ⟨h1, h2, by rw [hG' u (by omega)]; exact hb, hc, hszE.symm ▸ hlt, (hjn u _).trans hj⟩
    · rw [total_congr (G := G) fun u h1 _ => by rw [hG' u (by omega)]]
      exact cntOk_mono hcnt rfl rfl (Nat.le_of_eq hszE.symm) (fun u _ => VClock.le_refl _)
        (fun e he => .inl he) (fun u h1 h2 => absurd h2 (Nat.not_lt.mpr (hszE ▸ h1)))
        (by rw [hsz]; omega)
    · obtain ⟨u, hu, hl⟩ := hfp e he'; exact ⟨u, hszE.symm ▸ hu, hl⟩
  · obtain ⟨B0, B1, B2, hfp, hsp, s', J', w', hG0', hd, hop⟩ := he
    rw [hG0] at hG0'; cases hG0'
    refine ⟨B0, B1, B2, fun e he' => ?_, fun r hr' => ?_, s, J, w + 1, Conc.upd_self _ _ _, hd,
      fun u r hu hr' => ?_⟩
    · have := hfp e he'; rwa [← hszE] at this
    · obtain ⟨u, hu, rfl⟩ := Array.mem_iff_getElem.mp hr'
      obtain ⟨r₀, h₀, -, h1, h2, h3, -⟩ := hrow u _ (Array.getElem?_eq_getElem hu)
      rw [h1, h2, h3]; exact hsp r₀ (Array.mem_of_getElem? h₀)
    · obtain ⟨r₀, h₀, -, -, -, -, hjo⟩ := hrow u r hr'
      rw [hjo, hop u r₀ hu h₀]
      by_cases h1 : u = w + 1
      · rw [ite_eq_left h1, ite_eq_left (Nat.le_of_eq h1)]
      · by_cases h2 : u ≤ w
        · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Nat.le_succ_of_le h2)]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by unfold ThreadId at *; omega)]

/-- The invariant of `main`'s join loop: it joined `local85` threads (the list `J`). -/
def CounterCode.inv88 (s : K.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  (K.l85 s).toNat ≤ 4 ∧ m.current = 0 ∧
    ∃ J : List Nat, J.length = (K.l85 s).toNat ∧ (∀ u ∈ J, u ≤ (K.l85 s).toNat) ∧
      Inv n (Conc.upd G 0 (.main 4 J (K.l85 s).toNat)) m ∧
      Ex (Conc.upd G 0 (.main 4 J (K.l85 s).toNat)) m

def CounterCode.post88 (r : K.E × K.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  r.1 = K.stop88 ∧ m.current = 0 ∧ ∃ J : List Nat, J.length = 4 ∧
    Inv n (Conc.upd G 0 (.main 4 J 4)) m ∧ Ex (Conc.upd G 0 (.main 4 J 4)) m

theorem CounterCode.loop88_body (s : K.σ) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (h : K.inv88 n s G m d) :
    (K.P n).WP 0 ((K.l88 ⟨some 2, 0⟩).run s) (fun r G' m' d' =>
      if K.again88 r.1 then K.inv88 n r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun (_ : K.σ) => 0) r.2 < (fun (_ : K.σ) => 0) s)
      else K.post88 n r G' m' d') G m d := by
  rw [K.l88_eq, loop88Of]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine WP.bind (WP.callMC_tick ?_)
  dsimp only
  replace h : K.inv88 n s G { m with ticks := m.ticks + 1 } d := h
  generalize { m with ticks := m.ticks + 1 } = m at h ⊢
  obtain ⟨hle, hcur, J, hJl, hJle, hi, he⟩ := h
  have hnd : ∀ q, (Conc.upd G 0 (.main 4 J (K.l85 s).toNat)) m.current ≠ .bump q n.toNat true := by
    rw [hcur, Conc.upd_self]; intro q h; cases h
  split
  · rename_i hlt
    have hlt' : (K.l85 s).toNat < 4 := by simpa [lt, BitVec.ult] using hlt
    simp only [StateT.run_bind, bind_assoc]
    have hsz : m.threads.size = 5 := by
      obtain ⟨s', J', w', hG', -, h, -⟩ := hi; rw [Conc.upd_self] at hG'; cases hG'; exact h
    have hcs : m.clocks.size = m.threads.size := by
      obtain ⟨s', J', w', hG', -, h1, h2, -⟩ := hi; rw [h1, h2]
    have hG4 : (Conc.upd G 0 (.main 4 J (K.l85 s).toNat)) 0 = .main 4 J (K.l85 s).toNat :=
      Conc.upd_self _ _ _
    obtain ⟨-, -, B2, hfp, hsp, s', J', w', hG', hd, hop⟩ := id he
    rw [hG4] at hG'; cases hG'
    obtain ⟨bk, hbk, hbK, hbs, hacc⟩ := access_blk (o := 8 * (K.l85 s).toNat)
      (len := Enc.size ThreadId) (a := 8) B2 (by show _ + 8 ≤ 32; omega) (fun A h => by omega)
      (p := (⟨some 2, 0⟩ : Ptr).elem 8 (K.l85 s)) (by simp [Ptr.elem, Ptr.add])
    have hdec := hd bk hbk (K.l85 s).toNat hlt'
    -- `handles[i]` with `i < 4` passes its bounds check.
    simp only [checkIndex_bind_of_lt (len := (4 : BitVec 64)) (i := (K.l85 s)) (by simpa using hlt')]
    refine WP.bind (WP.callMC (fun e h => (MemM.noErr_of_run
      (load_run (v := (K.l85 s).toNat + 1) hacc hdec hbK (noRace_b2 hfp hcur)) e h).elim)
      fun tid m₁ hl => ?_)
    have hl' := hl
    rw [load_run (v := (K.l85 s).toNat + 1) hacc hdec hbK (noRace_b2 hfp hcur)] at hl'
    simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at hl'
    obtain ⟨rfl, rfl⟩ := hl'
    have hi₁ := inv_recordAt (b := 2) (o := 8 * (K.l85 s).toNat) (len := Enc.size ThreadId)
      (k := .read) n hi hnd (by rw [hcur, hsz]; decide) (by decide)
    have he₁ := ex_recordAt (b := 2) (o := 8 * (K.l85 s).toNat) (l := Enc.size ThreadId)
      (k := .read) (G := Conc.upd G 0 (.main 4 J (K.l85 s).toNat)) he (.inr (.inr ⟨rfl, hcur⟩))
      (by rw [hcur, hsz]; decide) hcs
    refine ⟨rfl, ?_⟩
    -- The join call of thread `i + 1`: its handle is open.
    have hlt₁ : (K.l85 s).toNat + 1 < m.threads.size := by rw [hsz]; omega
    have hr : (m.recordAt 2 (8 * (K.l85 s).toNat) (Enc.size ThreadId) .read).threads[
        (K.l85 s).toNat + 1]? = some _ := Array.getElem?_eq_getElem hlt₁
    have hr₁ := hsp _ (Array.getElem_mem hlt₁)
    have hjf : ∀ {G' : ThreadId → Gh} {m' : Mem} {w'}, Inv n G' m' → G' 0 = .main 4 J w' →
        ∀ h : (K.l85 s).toNat + 1 < m'.threads.size,
          (m'.threads[(K.l85 s).toNat + 1]).joined = false := by
      intro G' m' w' hi' hG₀ h
      obtain ⟨s₂, J₂, w₂, hG₂, -, -, -, -, -, -, -, hjoined, -⟩ := hi'
      rw [hG₀] at hG₂; cases hG₂
      cases hjv : (m'.threads[(K.l85 s).toNat + 1]).joined
      · rfl
      · rcases hjoined _ h hjv with h | h
        · omega
        · have := hJle _ h; omega
    have hopen := hop _ _ (Nat.succ_pos _) hr
    rw [ite_eq_right (Nat.not_succ_le_self _)] at hopen
    have hcall := inv_call n hi₁ he₁ hG4 hcur hr
    rw [Proto.upd_upd] at hcall
    refine WP.bind (WP.joinC hr (handleOpen_own hr (hr₁.1.trans hcur.symm) (hjf hi hG4 hlt₁) hopen
      (.inl hr₁.2.1)) (fun h => Nat.succ_ne_zero _ (h.trans hcur))
      fun k hk => ⟨_, hcall, fun G₁ m₂ hg₁ hie₂ => ⟨fun _ => ?_, fun hfin m' hj => ?_⟩⟩)
    · obtain ⟨hi₂, he₂⟩ := hie₂
      have hjf₂ := hjf hi₂ hg₁
      obtain ⟨s₂, J₂, w₂, hG₂, -, hsz₂, -, -, -, -, -, -, ⟨h0, hj0⟩, -⟩ := hi₂
      rw [hg₁] at hG₂; cases hG₂
      obtain ⟨-, -, -, -, hsp₂, s₃, J₃, w₃, hG₃, -, hop₂⟩ := he₂
      rw [hg₁] at hG₃; cases hG₃
      have hlt₂ : (K.l85 s).toNat + 1 < m₂.threads.size := by rw [hsz₂]; omega
      have hr₂ := Array.getElem?_eq_getElem hlt₂
      exact ⟨Nat.succ_pos _, hlt₂, trivial, joinValid_of hr₂
        ((hop₂ _ _ (Nat.succ_pos _) hr₂).trans (ite_eq_left (Nat.le_refl _))) (hjf₂ hlt₂)
        (hsp₂ _ (Array.getElem_mem hlt₂)).2.1
        (joinCycle_of_free fun r h => .inl (by
          rw [Array.getElem?_eq_getElem h0] at h; cases h; exact hj0))
        (hsp₂ _ (Array.getElem_mem hlt₂)).2.2⟩
    obtain ⟨hi₂, he₂⟩ := hie₂
    obtain ⟨p, hp⟩ := hfin
    obtain ⟨htJ, hcur', hi'⟩ := inv_join n hi₂ hg₁ ⟨p, hp⟩ hj
    have hcs₂ : m₂.clocks.size = m₂.threads.size := by
      obtain ⟨s₂, J₂, w₂, -, -, h1, h2, -⟩ := hi₂; rw [h1, h2]
    have hsz₂ : 0 < m₂.threads.size := by
      obtain ⟨s₂, J₂, w₂, -, -, h1, -⟩ := hi₂; rw [h1]; omega
    obtain ⟨he', -⟩ := ex_join
      (G' := Conc.upd G₁ 0 (.main 4 (((K.l85 s).toNat + 1) :: J) ((K.l85 s).toNat + 1)))
      he₂ (.inr ⟨4, J, _, _, hg₁, Conc.upd_self _ _ _⟩) hcs₂ hsz₂ hj
    simp only [StateT.run_pure, pure_bind, StateT.run_bind]
    refine WP.bind (WP.callRC (fun e h => (add_one_noErr (a := (K.l85 s)) (by omega) e h).elim)
      fun k' hadd => ?_)
    have hkn : k'.toNat = (K.l85 s).toNat + 1 := add_one_ok hadd (by omega)
    simp only [StateT.run_modify, pure_bind]
    refine WP.pure' ?_
    simp only [K.again88_rep, ↓reduceIte]
    refine ⟨⟨by rw [K.l85_set85]; omega, hcur', ((K.l85 s).toNat + 1) :: J, ?_, ?_,
      by rw [K.l85_set85, hkn]; exact hi', by rw [K.l85_set85, hkn]; exact he'⟩,
      .inl (by omega)⟩
    · rw [K.l85_set85, hkn, List.length_cons, hJl]
    · intro u hu
      rw [K.l85_set85, hkn]
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Nat.le_refl _
      · exact Nat.le_succ_of_le (hJle u hu)
  · rename_i hge
    have hge' : ¬ (K.l85 s).toNat < 4 := by simpa [lt, BitVec.ult] using hge
    simp only [StateT.run_pure, pure_bind]
    refine WP.pure' ?_
    simp only [K.again88_stop, Bool.false_eq_true, ↓reduceIte]
    have h4 : (K.l85 s).toNat = 4 := by omega
    exact ⟨rfl, hcur, J, by omega, h4 ▸ hi, h4 ▸ he⟩

/-- `Ex` depends on the ghost values only through `main`'s. -/
theorem ex_congr {G G' : ThreadId → Gh} {m : Mem} (h0 : G' 0 = G 0) (he : Ex G m) : Ex G' m := by
  obtain ⟨h0', h1, h2, hf, hsp, s, J, w, hG, hd⟩ := he
  exact ⟨h0', h1, h2, hf, hsp, s, J, w, h0.trans hG, hd⟩

/-- A `bump` thread keeps the protocol. -/
theorem CounterCode.bump_wp (p : Ptr) (u : ThreadId) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hg : G u = .bump p 0 false) (hi : Inv n G m) (he : Ex G m) :
    (K.P n).WP u ((fun _ => ()) <$> K.bump p) ((K.P n).QKid u) G { m with current := u } d := by
  refine WP.map ?_
  rw [K.bump_eq, bumpFn]
  refine WP.bind ?_
  show (K.P n).WP u ((fun (r : K.Eb × K.σb) => r.1) <$> StateT.run _ default) _ G _ d
  refine WP.map ?_
  simp only [StateT.run_bind, StateT.run_modify, pure_bind]
  refine WP.bind (WP.mono ?_ (WP.loop (K.bbody p) K.bagain (K.bumpInv n u p) (fun _ => 0)
    (K.bumpPost n u p) (fun s G m d h => K.bump_body n p u s G m d h) _ G _ d
    ⟨rfl, by simp [K.iOf_setI], ?_⟩))
  · rintro ⟨e, s'⟩ G' m' d' ⟨hex, hc', hi', he'⟩
    simp only at hex
    subst hex
    have hu0 : u ≠ 0 := Nat.ne_of_gt (inv_kid n hi' (Conc.upd_self _ _ _)).1
    rw [K.bk_stop]
    refine WP.pure' ?_
    simp only [K.bfin_ret]
    refine WP.pure' ⟨_, ⟨inv_finish n hi',
      ex_congr (by rw [Conc.upd_ne _ _ (Ne.symm hu0), Conc.upd_ne _ _ (Ne.symm hu0)]) he'⟩,
      ⟨p, rfl⟩⟩
  · have : (Conc.upd G u (.bump p (K.iOf (K.setI 0 default)).toNat false)) = G := by
      rw [K.iOf_setI, show (0 : BitVec 32).toNat = 0 from rfl, ← hg, upd_same]
    rw [this]; exact ⟨inv_current n hi, he⟩

/-- `main` keeps the protocol, and its result is `4 * n`. -/
theorem CounterCode.main_wp (σ : Placement) (d : Nat) :
    (K.P n).WP 0 (K.main n) (QM n) (fun u => if u = 0 then .main 0 [] 0 else .none)
      { Mem.ofGlobals σ [] with current := 0 } d := by
  rw [K.main_eq, mainOf]
  have hpa0 : PreA { Mem.ofGlobals σ [] with current := 0 } :=
    ⟨rfl, rfl, rfl, rfl, by simp [Mem.ofGlobals]⟩
  refine WP.bind (WP.liftMem' (fun _ h => .inr (alloc_err h)) fun s4 m₁ ha₁ => ?_)
  have hpa1 := preA_alloc hpa0 ha₁
  obtain ⟨rfl, hm₁⟩ := Proto.alloc_ok ha₁
  refine ⟨by rw [hm₁] <;> rfl, ?_⟩
  refine WP.bind (WP.liftMem' (fun _ h => .inr (alloc_err h)) fun s1 m₂ ha₂ => ?_)
  have hpa2 := preA_alloc hpa1 ha₂
  obtain ⟨rfl, hm₂⟩ := Proto.alloc_ok ha₂
  refine ⟨by rw [hm₂] <;> rfl, ?_⟩
  refine WP.bind (WP.liftMem' (fun _ h => .inr (alloc_err h)) fun s25 m₃ ha₃ => ?_)
  have hpa3 := preA_alloc hpa2 ha₃
  obtain ⟨rfl, hm₃⟩ := Proto.alloc_ok ha₃
  refine ⟨by rw [hm₃] <;> rfl, ?_⟩
  have e0 : ({ Mem.ofGlobals σ [] with current := 0 } : Mem).blocks.size = 0 := rfl
  have e1 : m₁.blocks.size = 1 := by rw [hm₁]; rfl
  have e2 : m₂.blocks.size = 2 := by rw [hm₂]; simp [Mem.afterAlloc, e1]
  -- The three blocks.
  have hpb3 : PreB m₃ := by
    subst hm₁ hm₂ hm₃
    refine ⟨((BlkAt.alloc _ _ _ (by decide)).afterAlloc _ _ _).afterAlloc _ _ _,
      (BlkAt.alloc _ _ _ (by decide)).afterAlloc _ _ _, BlkAt.alloc _ _ _ (by decide),
      fun e he => ?_⟩
    simp [Mem.ofGlobals, Mem.afterAlloc] at he
  simp only [e0, e1, e2]
  refine WP.bind ?_
  show (K.P n).WP 0 ((fun (r : K.E × K.σ) => r.1) <$> StateT.run _ _) _ _ _ _
  refine WP.map ?_
  simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc, K.c_init, K.x_init]
  have hinit : (K.avInit 0).run = some (.ok K.av0) := congrArg ExceptT.run K.avInit_zero
  refine WP.bind (WP.callRC (fun e h => by rw [hinit] at h; cases h) fun a ha => ?_)
  rw [hinit] at ha; simp only [Option.some.injEq, Except.ok.injEq] at ha; subst ha
  -- The counter's store: its bytes read 0.
  have e4 : (Enc.encode K.av0).size = 4 := by
    rw [K.av0_bytes]; exact LawfulEnc.size_encode (α := BitVec 32) 0
  obtain ⟨bk4, hbk4, hk4, hs4, hacc4⟩ := access_blk (o := 0)
    (len := (Enc.encode K.av0).size) (a := 4) hpb3.2.1
    (by simp [e4]) (fun A h => by omega) (p := ⟨some 1, 0⟩) rfl
  refine WP.bind (WP.liftM (fun e h => (store_noErr_pre hpa3 hacc4 hk4 e h).elim)
    fun _ m₄ hs₄ => ?_)
  obtain ⟨b, blk, o, ha₄, -, hm₄⟩ := Proto.store_ok hs₄
  obtain ⟨hb, hblk, -, -, hsz, -, ho⟩ := access_eq ha₄
  simp only [Option.some.injEq] at hb; subst hb
  simp only at ho; subst ho
  have hpa4 : PreA m₄ := hm₄ ▸ preA_write (preA_recordAt hpa3)
  have hpb4 : PreB m₄ := hm₄ ▸ preB_store hpb3 hblk (by simp [e4] at hsz; rw [e4]; omega)
    (.inr (.inl rfl))
  have hc4 : (intOfBytes 32 (Proto.curBytes m₄ 1 0 4)).run = some (.ok 0) := by
    have hv : (intOfBytes 32 (Enc.encode K.av0)).run =
        some (.ok 0) := by
      rw [K.av0_bytes]
      exact congrArg ExceptT.run (LawfulEnc.decode_encode (α := BitVec 32) 0)
    have hb1 : 1 < m₃.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
    rw [hm₄]
    simp only [Proto.curBytes, Mem.write, Mem.recordAt, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds_self_of_lt hb1, Option.map_some, Option.getD_some]
    simp only [e4] at hsz
    have := extract_writeBytes blk.bytes 0 (Enc.encode K.av0)
      (by rw [e4]; simp at hsz; omega)
    rw [e4] at this; simp only [Nat.zero_add] at this
    rw [show (0 : Int).toNat = 0 from rfl, this]; exact hv
  refine ⟨by rw [hm₄]; rfl, ?_⟩
  -- The contexts' `storeUndef`.
  have e64 : (Array.replicate (Enc.size (Vector K.CC 4)) Byte.undef).size = 64 := by
    rw [Array.size_replicate, K.ctxs_size]
  obtain ⟨bk5, hbk5, hk5, -, hacc5⟩ := access_blk (o := 0)
    (len := (Array.replicate (Enc.size (Vector K.CC 4)) Byte.undef).size) (a := 8) hpb4.1
    (by simp [e64]) (fun A h => by omega) (p := ⟨some 0, 0⟩) rfl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, K.x_init]
  refine WP.bind (WP.liftM (fun e h => (store_noErr_pre hpa4 hacc5 hk5 e h).elim)
    fun _ m₅ hs₅ => ?_)
  obtain ⟨b5, blk5, o5, ha₅, -, hm₅⟩ := Proto.storeUndef_ok hs₅
  obtain ⟨hb5, hblk5, -, -, hsz5, -, ho5⟩ := access_eq ha₅
  simp only [Option.some.injEq] at hb5; subst hb5
  simp only at ho5; subst ho5
  have hpa5 : PreA m₅ := hm₅ ▸ preA_write (preA_recordAt hpa4)
  have hpb5 : PreB m₅ := by
    rw [hm₅]
    have := preB_store (o := 0) (bs := Array.replicate (Enc.size (Vector K.CC 4)) Byte.undef)
      hpb4 hblk5 (by rw [e64]; simp [K.ctxs_size] at hsz5 ⊢; omega) (.inl rfl)
    simpa using this
  have hc5 : (intOfBytes 32 (Proto.curBytes m₅ 1 0 4)).run = some (.ok 0) := by
    rw [hm₅, curBytes_write (by omega), curBytes_recordAt]; exact hc4
  refine ⟨by rw [hm₅]; rfl, ?_⟩
  simp only [StateT.run_modify, pure_bind]
  -- The first loop fills the 4 contexts.
  refine WP.bind (WP.mono (fun r G' m' d' hp => ?_) (WP.loop _ _ (K.inv9 n)
    (fun x => 4 - (K.l6 x).toNat) (K.post9 n) (fun s G m d h => K.loop9_body n s G m d h) _ _ _ _
    ⟨rfl, by simp [K.l6_set6], by rw [K.h_set6, K.h_init], hpa5, hpb5, hc5,
      fun blk _ k hk => by simp [K.l6_set6] at hk⟩))
  obtain ⟨hr, rfl, hhd, hpa6, hpb6, hc6, hsl6⟩ := hp
  obtain ⟨e, s₁⟩ := r
  simp only at hr hhd
  subst hr
  simp only [K.k9_stop, StateT.run_bind, StateT.run_get, pure_bind, hhd]
  -- The handles' `storeUndef`, then the invariant holds.
  have e32 : (Array.replicate (Enc.size (Vector ThreadId 4)) Byte.undef).size = 32 := by
    simp; rfl
  obtain ⟨bk7, hbk7, hk7, -, hacc7⟩ := access_blk (o := 0)
    (len := (Array.replicate (Enc.size (Vector ThreadId 4)) Byte.undef).size) (a := 8)
    hpb6.2.2.1 (by simp [e32]) (fun A h => by omega) (p := ⟨some 2, 0⟩) rfl
  refine WP.bind (WP.liftM (fun e h => (store_noErr_pre hpa6 hacc7 hk7 e h).elim)
    fun _ m₇ hs₇ => ?_)
  obtain ⟨b7, blk7, o7, ha₇, -, hm₇⟩ := Proto.storeUndef_ok hs₇
  obtain ⟨hb7, hblk7, -, -, hsz7, -, ho7⟩ := access_eq ha₇
  simp only [Option.some.injEq] at hb7; subst hb7
  simp only at ho7; subst ho7
  have hpa7 : PreA m₇ := hm₇ ▸ preA_write (preA_recordAt hpa6)
  have hpb7 : PreB m₇ := by
    rw [hm₇]
    have := preB_store (o := 0) (bs := Array.replicate (Enc.size (Vector ThreadId 4)) Byte.undef)
      hpb6 hblk7 (by rw [e32]; simp at hsz7 ⊢; omega) (.inr (.inr rfl))
    simpa using this
  have hi₇ : Inv n G0 m₇ := by
    refine inv_start n hpa7 ?_ ?_
    · rw [hm₇, curBytes_write (by omega), curBytes_recordAt]; exact hc6
    · intro blk hb k hk
      rw [hm₇] at hb
      simp only [Mem.write, Mem.recordAt, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_ne (show (2 : Nat) ≠ 0 by omega)] at hb
      exact hsl6 blk hb k hk
  have he₇ : Ex G0 m₇ := ex_start hpa7 hpb7
  refine ⟨by rw [hm₇]; rfl, ?_⟩
  simp only [StateT.run_modify, pure_bind]
  -- The spawn loop.
  have hG0 : Conc.upd G0 0 (.main 0 [] 0) = G0 := by
    funext u; by_cases hu : u = 0
    · subst hu; simp [Conc.upd, G0]
    · simp [Conc.upd, hu]
  refine WP.bind (WP.mono (fun r G' m' d' hp => ?_) (WP.loop _ _ (K.inv32 n)
    (fun _ => 0) (K.post32 n) (fun s G m d h => K.loop32_body n s G m d h) _ _ _ _
    ⟨by rw [K.st_set29, K.st_setSt, K.l29_set29], by simp [K.l29_set29], hpa7.cur,
      by simpa [hG0, K.l29_set29] using hi₇, by simpa [hG0, K.l29_set29] using he₇⟩))
  obtain ⟨hr, hcur8, hi₈, he₈⟩ := hp
  obtain ⟨e, s₂⟩ := r
  simp only at hr; subst hr
  simp only [K.k32_stop, StateT.run_bind, StateT.run_modify, pure_bind]
  -- The join loop.
  refine WP.bind (WP.mono (fun r G' m' d' hp => ?_) (WP.loop _ _ (K.inv88 n)
    (fun _ => 0) (K.post88 n) (fun s G m d h => K.loop88_body n s G m d h) _ _ _ _
    ⟨by simp [K.l85_set85], hcur8, [], by simp [K.l85_set85], by simp,
      by simpa [K.l85_set85] using hi₈, by simpa [K.l85_set85] using he₈⟩))
  obtain ⟨hr, hcur9, J, hJ4, hi₉, he₉⟩ := hp
  obtain ⟨e, s₃⟩ := r
  simp only at hr; subst hr
  simp only [K.k88_stop, atomicLoadC, StateT.run_bind, bind_assoc]
  -- The load after the joins.
  refine WP.bind (WP.pickC fun k hk => ⟨.main 4 J 4, ⟨hi₉, he₉⟩,
    fun G₁ m₁ hg₁ hie₁ c hcr => ?_⟩)
  obtain ⟨hi₁, he₁⟩ := hie₁
  have hi₁' := inv_current (u := 0) n hi₁
  have he₁' : Ex G₁ { m₁ with current := 0 } := he₁
  refine WP.bind (WP.callMC (fun e h => (final_noErr n hi₁' he₁' hg₁ hJ4 rfl hcr e h).elim)
    fun v m₂ hl => ?_)
  obtain ⟨hv, hth₂, hbl₂, hcl₂⟩ := final_load n hi₁' hg₁ hJ4 rfl hl
  refine ⟨by rw [hth₂], ?_⟩
  simp only [StateT.run_pure]
  refine WP.pure' ?_
  simp only
  -- The frees: the blocks are live; the threads do not change.
  have hjd : allConsumed m₂ := by
    intro r hr; rw [hth₂] at hr; exact joined_final n hi₁' he₁' hg₁ hJ4 r hr
  obtain ⟨⟨f0, hf0, hl0, -, hkf0, -⟩, ⟨f1, hf1, hl1, -, hkf1, -⟩, ⟨f2, hf2, hl2, -, hkf2, -⟩, -⟩ := he₁'
  rw [← hbl₂] at hf0 hf1 hf2
  refine WP.bind (WP.liftMem (fun e h => (free_noErr hf2 hl2 (hcl₂.freeRaces _ _) (by rw [hkf2]; nofun) e h).elim) fun x m₃ hf => ?_)
  obtain ⟨b, blk, hb, hblk, rfl⟩ := Proto.free_ok hf
  simp only [Option.some.injEq] at hb; subst hb
  refine ⟨rfl, ?_⟩
  refine WP.bind (WP.liftMem (fun e h => (free_noErr (blk := f1)
    (by simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne, hf1]) hl1
    (by exact hcl₂.freeRaces _ _) (by rw [hkf1]; nofun) e h).elim)
    fun x m₄ hf => ?_)
  obtain ⟨b, blk', hb, hblk', rfl⟩ := Proto.free_ok hf
  simp only [Option.some.injEq] at hb; subst hb
  refine ⟨rfl, ?_⟩
  refine WP.bind (WP.liftMem (fun e h => (free_noErr (blk := f0)
    (by simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne, hf0]) hl0
    (by exact hcl₂.freeRaces _ _) (by rw [hkf0]; nofun) e h).elim)
    fun x m₅ hf => ?_)
  obtain ⟨b, blk'', hb, hblk'', rfl⟩ := Proto.free_ok hf
  refine ⟨rfl, ?_⟩
  rw [K.fin_ret]
  refine WP.pure' ⟨?_, hjd⟩
  show Except.ok v = Except.ok (4 * n)
  rw [hv]
  congr 1

/-- **The spawn targets**: a target the protocol admits is a `bump` thread's on its context, so
`dispatch` runs `bump`, then its end. -/
theorem CounterCode.dispatch_wp (tgt : Tgt) (g : Gh) (hg : (K.P n).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (_ : 0 < u) (hgu : G u = g) (hi : (K.P n).inv G m) :
    (K.P n).WP u (K.dispatch tgt) ((K.P n).QKid u) G { m with current := u } d := by
  cases hb : K.bumpOf tgt with
  | none => simp [P, proto, hb] at hg
  | some p =>
    obtain rfl : Gh.bump p 0 false = g := by simpa [P, proto, hb] using hg
    rw [K.dispatch_eq tgt p hb]
    exact K.bump_wp n p u G m d hgu hi.1 hi.2

/-! ## The results, for every instance -/

section Results

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat}

include henv

/-- **`parallelCounter n` gives `4 * n` under every schedule** (every oracle `o`, every
`fuel`). -/
theorem CounterCode.run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.main n) (Mem.ofGlobals σ₀ [])).run =
      some (.ok (v, m))) : v = .ok (4 * n) := by
  obtain ⟨_, _, hv, -⟩ := (K.P n).run_sound env (Proto.of_available henv) K.dispatch
    (fun u => if u = 0 then .main 0 [] 0 else .none) (K.dispatch_wp n)
    (fun _ _ _ _ _ hq => hq.2) rfl (K.main_wp n σ₀) h
  exact hv

/-- **No run of `parallelCounter n` gives an error**, under any schedule: no data race, no
deadlock, no overflow, no other illegal behaviour. -/
theorem CounterCode.run_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o (K.main n) (Mem.ofGlobals σ₀ [])).run ≠ some (.error e) :=
  (K.P n).run_safe env (Proto.of_available henv) K.dispatch
    (fun u => if u = 0 then .main 0 [] 0 else .none) rfl (K.dispatch_wp n)
    (fun _ _ _ _ hq => hq.2) rfl (K.main_wp n σ₀)

end Results

/-! ## Non-vacuity witnesses -/

/-- The counter's location with its first message, `0`, as `main` leaves it before the
spawns. -/
def cntLoc : ALoc :=
  { block := 1, off := 0, len := 4,
    msgs := #[{ id := 0, bytes := Enc.encode (0 : BitVec 32), clock := #[], relClock := #[] }] }

/-- A memory whose block 1 is the counter, `0`, with its atomic location. -/
def cntMem : Mem :=
  { blocks := #[Witness.blk #[], { Witness.blk (Enc.encode (0 : BitVec 32)) with addr := 8192 }],
    atomics := #[cntLoc] }

theorem cntAt_cntMem : CntAt 0 0 cntMem where
  find := by decide +kernel
  only := fun l hl _ => by simp [cntMem] at hl; subst hl; exact ⟨rfl, rfl⟩
  size := rfl
  chain := fun j h => by simp [cntMem, cntLoc] at h
  val := fun j h => by
    simp [cntMem, cntLoc] at h; subst h; with_unfolding_all rfl
  last := by decide +kernel
  clk := fun j h => by
    simp [cntMem, cntLoc] at h; subst h; exact ⟨0, by decide, by with_unfolding_all rfl⟩
  plain := fun e he => by simp [cntMem] at he
  pw := fun e he => by simp [cntMem] at he

nonvacuity_witness CntAt.val := ⟨0, 0, cntMem, cntAt_cntMem, 0, by decide +kernel, trivial⟩

end Threads.Counter
