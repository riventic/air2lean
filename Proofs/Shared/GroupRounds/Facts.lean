import ZigLean.Sep.Sync.WaitGroup

/-!
# The rounds of a wait group that is used twice

`main` starts one finish of the group, spawns a task and waits; it **resets the group**, starts one
finish again, spawns a second task and waits on the same group; then it joins both tasks. A task adds
to a counter under a mutex and finishes the group.

This file is the pure part of the protocol: the threads' places (`Ph`, `X`), the threads' records
(`Shape`), and what the places say about the writes of the group's state and of its event and about
the clocks (`Facts`), with one lemma for each step of the program. `Protocol.lean` ties them to the
memory.

- **Rounds.** `main`'s place says which round it is (`Ph.two`), and so which task finishes in it
  (`Ph.cur`). In a round one finish is pending until that task did it (`pn`).
- **The waiter's role** (`X.wk`): `main` has it from an `add(1)` that read a pending finish until the
  group's reset, for the event's record of the thread that wrote `waiting` (`FEvent.Inv.wby`).
- **The setter** (`Facts.sto`): a task whose finish read the waiting bit is at `st`. Before its set
  `main` is in its wait (or, in the second round, at its joins), so `main` after the first wait knows
  that no set is to come: it may reset the event.
-/

open Zig Zig.Conc Zig.Conc.Proto

namespace Zig.GroupRounds

/-- Where a thread is in the program. -/
inductive Ph where
  | none
  /-- `main` before its first `startMany`. -/
  | pre
  /-- `main` after its first `startMany`. -/
  | sm1
  /-- `main` after its first spawn, before the `add(1)` of its wait. -/
  | w1
  /-- `main` in the event's wait of the first round. -/
  | e1
  /-- `main` after its first wait. -/
  | s1
  /-- `main` in the group's reset, after its store of 0: `gone` for the lock. -/
  | rs
  /-- `main` after the reset. -/
  | zr
  /-- `main` after its second `startMany`. -/
  | sm2
  /-- `main` after its second spawn, before the `add(1)` of its wait. -/
  | w2
  /-- `main` in the event's wait of the second round, and after it. -/
  | e2
  /-- `main` in its first join: it consumed the first task's handle. -/
  | jw1
  /-- `main` after its first join. -/
  | j1
  /-- `main` in its second join. -/
  | jw2
  /-- A task before (or in) `lock`. -/
  | lk
  /-- A task that holds the mutex, before its store. -/
  | hl
  /-- A task after its store, before its finish. -/
  | un
  /-- A task whose finish read the waiting bit, before the end of its `set`. -/
  | st
  /-- A task after its finish. -/
  | fin
  deriving DecidableEq

namespace Ph

def isMain : Ph → Bool
  | .pre | .sm1 | .w1 | .e1 | .s1 | .rs | .zr | .sm2 | .w2 | .e2 | .jw1 | .j1 | .jw2 => true
  | _ => false

def isTask : Ph → Bool
  | .lk | .hl | .un | .st | .fin => true
  | _ => false

/-- A task before its finish. -/
def early : Ph → Bool
  | .lk | .hl | .un => true
  | _ => false

/-- A task stored the counter. -/
def stored : Ph → Bool
  | .un | .st | .fin => true
  | _ => false

/-- A task did its finish. -/
def fd : Ph → Bool
  | .st | .fin => true
  | _ => false

/-- **A thread that may still access the group's state**: `main`, and a task before its finish. -/
def lv (p : Ph) : Bool := p.isMain || p.early

/-- `main` before its first spawn. -/
def start : Ph → Bool
  | .pre | .sm1 => true
  | _ => false

/-- `main` between its first and its second spawn. -/
def one : Ph → Bool
  | .w1 | .e1 | .s1 | .rs | .zr | .sm2 => true
  | _ => false

/-- `main` after its second spawn. -/
def late : Ph → Bool
  | .w2 | .e2 | .jw1 | .j1 | .jw2 => true
  | _ => false

/-- `main` in the second round. -/
def two : Ph → Bool
  | .zr | .sm2 | .w2 | .e2 | .jw1 | .j1 | .jw2 => true
  | _ => false

/-- The task that finishes the group in `main`'s round. -/
def cur (p : Ph) : ThreadId := if p.two then 2 else 1

/-- `main` started the round's finish. -/
def run : Ph → Bool
  | .sm1 | .w1 | .e1 | .s1 | .sm2 | .w2 | .e2 | .jw1 | .j1 | .jw2 => true
  | _ => false

/-- The waiting bit of the group's state. -/
def wa : Ph → Bool
  | .e1 | .s1 | .e2 | .jw1 | .j1 | .jw2 => true
  | _ => false

/-- `main` where the round's set may still come. -/
def wt : Ph → Bool
  | .e1 | .e2 | .jw1 | .j1 | .jw2 => true
  | _ => false

/-- `main` where it may have the waiter's role. -/
def wr : Ph → Bool
  | .e1 | .s1 | .rs | .e2 | .jw1 | .j1 | .jw2 => true
  | _ => false

/-- `main` after its first wait. -/
def d1 : Ph → Bool
  | .s1 | .rs | .zr | .sm2 | .w2 | .e2 | .jw1 | .j1 | .jw2 => true
  | _ => false

/-- `main` from the event's wait of the second round on. -/
def dn : Ph → Bool
  | .e2 | .jw1 | .j1 | .jw2 => true
  | _ => false

/-- The first task's record while `main` is there: `main`'s join call consumes the handle. -/
def rec1 : Ph → ThreadRec
  | .jw1 => { spawner := 0, joined := false, joiner := some 0 }
  | .j1 | .jw2 => { spawner := 0, joined := true, joiner := some 0 }
  | _ => { spawner := 0, joined := false }

/-- The second task's record while `main` is there. -/
def rec2 : Ph → ThreadRec
  | .jw2 => { spawner := 0, joined := false, joiner := some 0 }
  | _ => { spawner := 0, joined := false }

theorem late_main {p : Ph} (h : p.late = true) : p.isMain = true := by
  cases p <;> first | rfl | cases h

theorem cur_ne (p : Ph) : p.cur ≠ 0 := by unfold cur; split <;> decide

theorem main_task {p : Ph} (h1 : p.isMain = true) (h2 : p.isTask = true) : False := by
  cases p <;> simp [isMain, isTask] at h1 h2

theorem main_fd {p : Ph} (h : p.isMain = true) : p.fd = false := by
  cases p <;> first | rfl | cases h

theorem early_task {p : Ph} (h : p.early = true) : p.isTask = true := by
  cases p <;> first | rfl | cases h

theorem fd_task {p : Ph} (h : p.fd = true) : p.isTask = true := by
  cases p <;> first | rfl | cases h

theorem fd_lv {p : Ph} (h : p.fd = true) : p.lv = false := by
  cases p <;> first | rfl | cases h

theorem main_lv {p : Ph} (h : p.isMain = true) : p.lv = true := by unfold lv; rw [h]; rfl

theorem early_lv {p : Ph} (h : p.early = true) : p.lv = true := by unfold lv; rw [h, Bool.or_true]

end Ph

/-- A thread's ghost value outside the lock (module doc). -/
structure X where
  ph : Ph := .none
  e : EPh := .out
  /-- A task's clock after its finish. -/
  fc : VClock := #[]
  wk : Bool := false

/-- What a task added to the counter. -/
def X.cnt (x : X) : Nat := if x.ph.stored then 1 else 0

/-- A task's finish. -/
def X.fdn (x : X) : Nat := if x.ph.fd then 1 else 0

theorem X.fdn_fd {x : X} (h : x.ph.fd = true) : x.fdn = 1 := ite_eq_left h

theorem X.fdn_not {x : X} (h : x.ph.fd = false) : x.fdn = 0 := ite_eq_right (by rw [h]; decide)

/-- The pending finishes. -/
def pn (Y : ThreadId → X) : Nat := if (Y 0).ph.run then 1 - (Y (Y 0).ph.cur).fdn else 0

theorem pn_run {Y : ThreadId → X} (h : (Y 0).ph.run = true) : pn Y = 1 - (Y (Y 0).ph.cur).fdn :=
  ite_eq_left h

theorem pn_idle {Y : ThreadId → X} (h : (Y 0).ph.run = false) : pn Y = 0 :=
  ite_eq_right (by rw [h]; decide)

theorem pn_le (Y : ThreadId → X) : pn Y ≤ 1 := by unfold pn; split <;> omega

/-! ## The threads -/

/-- The threads: `main`, and the tasks that it has spawned; it joined the first one at `j1`, after
its end. -/
def Shape (Y : ThreadId → X) (m : Mem) : Prop :=
  m.threads[0]? = some { spawner := 0, joined := true } ∧ (Y 0).ph.isMain ∧
  (∀ u, 3 ≤ u → Y u = {}) ∧
  ((m.threads.size = 1 ∧ (Y 0).ph.start ∧ Y 1 = {} ∧ Y 2 = {}) ∨
   (m.threads.size = 2 ∧ (Y 0).ph.one ∧ m.threads[1]? = some { spawner := 0, joined := false } ∧
     (Y 1).ph.isTask ∧ Y 2 = {}) ∨
   (m.threads.size = 3 ∧ (Y 0).ph.late ∧ (Y 1).ph.isTask ∧ (Y 2).ph.isTask ∧
     m.threads[1]? = some (Y 0).ph.rec1 ∧ m.threads[2]? = some (Y 0).ph.rec2 ∧
     ((Y 0).ph.rec1.joined = true → (Y 1).ph = .fin)))

/-- `omega` does not see through `ThreadId`. -/
theorem lt3 {u : Nat} (h : u < 3) : u = 0 ∨ u = 1 ∨ u = 2 := by omega

theorem ne3 {u t : Nat} (h : 3 ≤ u) (ht : t < 3) : u ≠ t := by omega

namespace Shape

variable {Y : ThreadId → X} {m : Mem}

/-- A thread with a place is one of the three. -/
theorem lt (h : Shape Y m) {u : ThreadId} (hu : (Y u).ph ≠ .none) : u = 0 ∨ u = 1 ∨ u = 2 :=
  lt3 (Nat.lt_of_not_le fun h3 => hu (by rw [h.2.2.1 u h3]))

theorem task (h : Shape Y m) {u : ThreadId} (hu : (Y u).ph.isTask = true) : u = 1 ∨ u = 2 := by
  rcases h.lt (fun e => by rw [e] at hu; cases hu) with rfl | e
  · exact (Ph.main_task h.2.1 hu).elim
  · exact e

theorem ne0 (h : Shape Y m) {u : ThreadId} (hu : (Y u).ph.isTask = true) : u ≠ 0 := by
  rintro rfl; exact Ph.main_task h.2.1 hu

/-- Before `main`'s second spawn there is no second task. -/
theorem none2 (h : Shape Y m) (hl : (Y 0).ph.late = false) : Y 2 = {} := by
  rcases h.2.2.2 with ⟨-, -, -, a⟩ | ⟨-, -, -, -, a⟩ | ⟨-, a, -⟩
  · exact a
  · exact a
  · rw [a] at hl; cases hl

/-- Before `main`'s first spawn there is no task. -/
theorem none1 (h : Shape Y m) (hl : (Y 0).ph.start = true) : Y 1 = {} := by
  rcases h.2.2.2 with ⟨-, -, a, -⟩ | ⟨-, a, -⟩ | ⟨-, a, -⟩
  · exact a
  · exfalso; revert hl a; cases (Y 0).ph <;> decide
  · exfalso; revert hl a; cases (Y 0).ph <;> decide

/-- After `main`'s second spawn the threads are the shape's third case. -/
theorem size3 (h : Shape Y m) (hl : (Y 0).ph.late = true) :
    m.threads.size = 3 ∧ (Y 1).ph.isTask = true ∧ (Y 2).ph.isTask = true ∧
    m.threads[1]? = some (Y 0).ph.rec1 ∧ m.threads[2]? = some (Y 0).ph.rec2 := by
  rcases h.2.2.2 with ⟨-, a, -⟩ | ⟨-, a, -⟩ | ⟨a, -, b, c, d, e, -⟩
  · exfalso; revert hl a; cases (Y 0).ph <;> decide
  · exfalso; revert hl a; cases (Y 0).ph <;> decide
  · exact ⟨a, b, c, d, e⟩

/-- The round's task, once `main` spawned it, is a thread. -/
theorem cur_lt (h : Shape Y m) (hw : (Y 0).ph.wa = true) :
    (Y 0).ph.cur < m.threads.size ∧ (Y (Y 0).ph.cur).ph.isTask = true := by
  rcases h.2.2.2 with ⟨-, a, -⟩ | ⟨a, b, -, c, -⟩ | ⟨a, b, -, c, -⟩
  · exfalso; revert hw a; cases (Y 0).ph <;> decide
  · have : (Y 0).ph.cur = 1 := by revert hw b; cases (Y 0).ph <;> decide
    rw [this, a]; exact ⟨by decide, c⟩
  · have : (Y 0).ph.cur = 2 := by revert hw b; cases (Y 0).ph <;> decide
    rw [this, a]; exact ⟨by decide, c⟩

theorem congr {Y' : ThreadId → X} {m' : Mem} (h : Shape Y m) (hth : m'.threads = m.threads)
    (hp : ∀ u, (Y' u).ph = (Y u).ph) (he : ∀ u, Y u = {} → Y' u = {}) : Shape Y' m' := by
  obtain ⟨h0, hm, h3, hc⟩ := h
  refine ⟨by rw [hth]; exact h0, by rw [hp]; exact hm, fun u hu => he u (h3 u hu), ?_⟩
  rw [hth, hp 0, hp 1, hp 2]
  rcases hc with ⟨a, b, c, d⟩ | ⟨a, b, c, d, f⟩ | ⟨a, b, c, d, f, g⟩
  · exact .inl ⟨a, b, he 1 c, he 2 d⟩
  · exact .inr (.inl ⟨a, b, c, d, he 2 f⟩)
  · exact .inr (.inr ⟨a, b, c, d, f, g⟩)

/-- A task moves to another task's place (a task at its end stays there). -/
theorem updTask {t : ThreadId} {x : X} (h : Shape Y m) (ht : (Y t).ph.isTask = true)
    (hx : x.ph.isTask = true) (hf : (Y t).ph = .fin → x.ph = .fin) : Shape (upd Y t x) m := by
  have ht12 := h.task ht
  obtain ⟨h0, hm, h3, hc⟩ := h
  have h3' : ∀ u, 3 ≤ u → upd Y t x u = {} := fun u hu => by
    rw [upd_ne _ _ (by rcases ht12 with rfl | rfl <;> exact ne3 hu (by decide))]; exact h3 u hu
  rcases ht12 with rfl | rfl
  · have e0 : upd Y 1 x 0 = Y 0 := upd_ne _ _ (by decide)
    have e2 : upd Y 1 x 2 = Y 2 := upd_ne _ _ (by decide)
    refine ⟨h0, by rw [e0]; exact hm, h3', ?_⟩
    rw [e0, e2, upd_self]
    rcases hc with ⟨-, -, c, -⟩ | ⟨a, b, c, -, f⟩ | ⟨a, b, -, d, f, k, j⟩
    · rw [c] at ht; cases ht
    · exact .inr (.inl ⟨a, b, c, hx, f⟩)
    · exact .inr (.inr ⟨a, b, hx, d, f, k, fun e => hf (j e)⟩)
  · have e0 : upd Y 2 x 0 = Y 0 := upd_ne _ _ (by decide)
    have e1 : upd Y 2 x 1 = Y 1 := upd_ne _ _ (by decide)
    refine ⟨h0, by rw [e0]; exact hm, h3', ?_⟩
    rw [e0, e1, upd_self]
    rcases hc with ⟨-, -, -, d⟩ | ⟨-, -, -, -, f⟩ | ⟨a, b, c, -, f⟩
    · rw [d] at ht; cases ht
    · rw [f] at ht; cases ht
    · exact .inr (.inr ⟨a, b, c, hx, f⟩)

/-- `main` moves to another place between the same spawns and joins. -/
theorem updMain {x : X} (h : Shape Y m) (hx : x.ph.isMain = true)
    (h1 : (Y 0).ph.start = true → x.ph.start = true) (h2 : (Y 0).ph.one = true → x.ph.one = true)
    (h3 : (Y 0).ph.late = true → x.ph.late = true) (hj : (Y 0).ph.rec1 = x.ph.rec1 ∧ (Y 0).ph.rec2 = x.ph.rec2) :
    Shape (upd Y 0 x) m := by
  obtain ⟨h0, -, hn, hc⟩ := h
  have e1 : upd Y 0 x 1 = Y 1 := upd_ne _ _ (by decide)
  have e2 : upd Y 0 x 2 = Y 2 := upd_ne _ _ (by decide)
  refine ⟨h0, by rw [upd_self]; exact hx, fun u hu => ?_, ?_⟩
  · rw [upd_ne _ _ (ne3 hu (by decide))]; exact hn u hu
  rw [e1, e2, upd_self]
  rcases hc with ⟨a, b, c, d⟩ | ⟨a, b, c, d, f⟩ | ⟨a, b, c, d, f, k, j⟩
  · exact .inl ⟨a, h1 b, c, d⟩
  · exact .inr (.inl ⟨a, h2 b, c, d, f⟩)
  · exact .inr (.inr ⟨a, h3 b, c, d, by rw [f, hj.1], by rw [k, hj.2],
      fun e => j (by rw [hj.1]; exact e)⟩)

/-- `main`'s join call or the end of its join, after both spawns: its next place names the records. -/
theorem join {x : X} {m' : Mem} (h : Shape Y m) (hl : (Y 0).ph.late = true) (hx : x.ph.late = true)
    (h0 : m'.threads[0]? = m.threads[0]?) (hs : m'.threads.size = m.threads.size)
    (h1 : m'.threads[1]? = some x.ph.rec1) (h2 : m'.threads[2]? = some x.ph.rec2)
    (hj : x.ph.rec1.joined = true → (Y 1).ph = .fin) : Shape (upd Y 0 x) m' := by
  obtain ⟨hs3, ht1, ht2, -⟩ := h.size3 hl
  obtain ⟨h00, -, hn, -⟩ := h
  refine ⟨h0.trans h00, by rw [upd_self]; exact Ph.late_main hx, fun u hu => ?_, ?_⟩
  · rw [upd_ne _ _ (ne3 hu (by decide))]; exact hn u hu
  rw [upd_self, upd_ne _ _ (by decide : (1 : ThreadId) ≠ 0), upd_ne _ _ (by decide : (2 : ThreadId) ≠ 0)]
  exact .inr (.inr ⟨hs.trans hs3, hx, ht1, ht2, h1, h2, hj⟩)

end Shape

/-! ## The rounds -/

/-- The newest write of a history. -/
abbrev nw (h : Array Word.Entry) : Word.Entry := h[h.size - 1]!

theorem nw_push (h : Array Word.Entry) (x : Word.Entry) : nw (h.push x) = x := by
  unfold nw; rw [Array.size_push, Nat.add_sub_cancel, Word.get_push_eq]

theorem nw_of {h : Array Word.Entry} {j : Nat} {v : BitVec 32} (e : j = h.size - 1) (hv : h[j]!.Val v) :
    (nw h).Val v := by subst e; exact hv

/-- Without a write the event is not set. -/
theorem nw_empty : ¬ (nw #[]).Val (2 : BitVec 32) := by
  intro h
  have h' : (intOfBytes 32 (nw #[]).bytes).run = some (.ok 0) := rfl
  unfold Word.Entry.Val at h
  rw [h'] at h; injection h with h; injection h with h
  exact absurd h (by decide)

/-- **The rounds**, for the threads' places `Y`, the writes `hW` of the group's state and `hE` of its
event, and the clocks `c` (module doc). -/
structure Facts (Y : ThreadId → X) (hW hE : Array Word.Entry) (c : Array VClock) : Prop where
  /-- The group's state. -/
  gv : (nw hW).Val (BitVec.ofNat 64 (2 * pn Y + (Y 0).ph.wa.toNat))
  /-- A finish is below the state's release clock, or it happened before every thread that may access
  the state. -/
  gw : ∀ u, (Y u).ph.fd = true → VClock.le (Y u).fc (nw hW).relClock = true ∨
    ∀ v, (Y v).ph.lv = true → VClock.le (Y u).fc (c[v]!) = true
  /-- The state's newest write happened before `main`, or before a finish. -/
  nW : VClock.le (nw hW).clock (c[0]!) = true ∨
    ∃ u, (Y u).ph.fd = true ∧ VClock.le (nw hW).clock (Y u).fc = true
  /-- After `main`'s first wait the first task finished, before `main`. -/
  d1 : (Y 0).ph.d1 = true → (Y 1).ph.fd = true ∧ VClock.le (Y 1).fc (c[0]!) = true
  /-- Only `main` has the waiter's role. -/
  wk : ∀ u, (Y u).wk = true → u = 0 ∧ (Y 0).ph.wr = true
  /-- A task that has to set the event is the round's, after every finish; `main` is in its wait and
  the event is not set. -/
  sto : ∀ u, (Y u).ph = .st → (Y u).e = .out → (Y 0).ph.wt = true ∧ (Y 0).ph.cur = u ∧
    ¬ (nw hE).Val (2 : BitVec 32) ∧
    ∀ v, (Y v).ph.fd = true → VClock.le (Y v).fc (c[u]!) = true
  /-- With a waiter and nothing pending, the event is set or the round's task sets it. -/
  last : (Y 0).wk = true → (Y 0).ph.wa = true → (Y (Y 0).ph.cur).ph.fd = true →
    (nw hE).Val (2 : BitVec 32) ∨ (Y (Y 0).ph.cur).ph = .st ∧ (Y (Y 0).ph.cur).e = .out
  /-- An `is_set` write of the event's round is after every finish. -/
  isw : ∀ j < hE.size, FEvent.Cur hE j → hE[j]!.Val (2 : BitVec 32) → (Y 0).ph.wr = true ∧
    (Y (Y 0).ph.cur).ph.fd = true ∧
    ∀ u, (Y u).ph.fd = true → VClock.le (Y u).fc hE[j]!.clock = true
  /-- It is the newest write. -/
  one : ∀ j < hE.size, FEvent.Cur hE j → hE[j]!.Val (2 : BitVec 32) → j = hE.size - 1
  /-- Where no set may come, the event's newest write happened before `main`. -/
  nE : (Y 0).ph.wt = false → VClock.le (nw hE).clock (c[0]!) = true
  /-- After the reset the event is unset. -/
  zu : (Y 0).ph = .zr → (nw hE).Val (0 : BitVec 32)
  /-- Every reset happened before each thread that may still use the group. -/
  zl : ∀ u, (Y u).ph.lv = true → FEvent.ResetsLe hE (c[u]!)

namespace Facts

variable {Y : ThreadId → X} {hW hE : Array Word.Entry} {c c' : Array VClock}

theorem mono (f : Facts Y hW hE c) (hc : ∀ u : ThreadId, VClock.le (c[u]!) (c'[u]!) = true) :
    Facts Y hW hE c' where
  gv := f.gv
  gw u h := (f.gw u h).imp id fun h v hv => VClock.le_trans (h v hv) (hc v)
  nW := f.nW.imp (VClock.le_trans · (hc 0)) id
  d1 h := ⟨(f.d1 h).1, VClock.le_trans (f.d1 h).2 (hc 0)⟩
  wk := f.wk
  sto u h1 h2 := let ⟨a, b, n, d⟩ := f.sto u h1 h2
    ⟨a, b, n, fun v hv => VClock.le_trans (d v hv) (hc u)⟩
  last := f.last
  isw := f.isw
  one := f.one
  nE h := VClock.le_trans (f.nE h) (hc 0)
  zu := f.zu
  zl u h := (f.zl u h).trans (hc u)

/-- The event is not set while the round's finish is pending. -/
theorem unset (f : Facts Y hW hE c) (hpos : 0 < hE.size) (h : (Y (Y 0).ph.cur).ph.fd = false) :
    ¬ (nw hE).Val (2 : BitVec 32) := fun hv => by
  have := (f.isw _ (by omega) FEvent.Cur.last hv).2.1
  rw [h] at this; cases this

/-- **`main`'s move to `x`**, over a step that keeps the event's writes: the fields that read `main`'s
place or the group's state are given. -/
theorem main {x : X} {hW' : Array Word.Entry} (f : Facts Y hW hE c) (hx : x.ph.isMain = true)
    (h0 : (Y 0).ph.isMain = true) (hc : ∀ u : ThreadId, VClock.le (c[u]!) (c'[u]!) = true)
    (gv : (nw hW').Val (BitVec.ofNat 64 (2 * pn (upd Y 0 x) + x.ph.wa.toNat)))
    (gw : ∀ u, (Y u).ph.fd = true → VClock.le (Y u).fc (nw hW').relClock = true ∨
      ∀ v, (Y v).ph.lv = true → VClock.le (Y u).fc (c'[v]!) = true)
    (nW : VClock.le (nw hW').clock (c'[0]!) = true ∨
      ∃ u, (Y u).ph.fd = true ∧ VClock.le (nw hW').clock (Y u).fc = true)
    (d1 : x.ph.d1 = true → (Y 1).ph.fd = true ∧ VClock.le (Y 1).fc (c'[0]!) = true)
    (wk : x.wk = true → x.ph.wr = true)
    (sto : ∀ u, (Y u).ph = .st → (Y u).e = .out → x.ph.wt = true ∧ x.ph.cur = u)
    (last : x.wk = true → x.ph.wa = true → (Y x.ph.cur).ph.fd = true →
      (nw hE).Val (2 : BitVec 32) ∨ (Y x.ph.cur).ph = .st ∧ (Y x.ph.cur).e = .out)
    (isw : (nw hE).Val (2 : BitVec 32) → x.ph.wr = true ∧ (Y x.ph.cur).ph.fd = true)
    (nE : x.ph.wt = false → VClock.le (nw hE).clock (c'[0]!) = true)
    (zu : x.ph = .zr → (nw hE).Val (0 : BitVec 32)) : Facts (upd Y 0 x) hW' hE c' := by
  have h1 : upd Y 0 x 1 = Y 1 := upd_ne _ _ (by decide)
  have hcu : upd Y 0 x x.ph.cur = Y x.ph.cur := upd_ne _ _ (Ph.cur_ne _)
  -- the threads other than `main` stay
  have hfd : ∀ u, (upd Y 0 x u).ph.fd = true → upd Y 0 x u = Y u ∧ (Y u).ph.fd = true := fun u h => by
    by_cases e : u = 0
    · subst e; rw [upd_self, Ph.main_fd hx] at h; cases h
    · rw [upd_ne _ _ e] at h ⊢; exact ⟨rfl, h⟩
  have hfd' : ∀ u, (Y u).ph.fd = true → upd Y 0 x u = Y u := fun u h => by
    refine upd_ne _ _ fun e => ?_
    subst e; rw [Ph.main_fd h0] at h; cases h
  have hlv : ∀ u, (upd Y 0 x u).ph.lv = true → (Y u).ph.lv = true := fun u h => by
    by_cases e : u = 0
    · subst e; exact Ph.main_lv h0
    · rwa [upd_ne _ _ e] at h
  refine ⟨by rw [upd_self]; exact gv, fun u h => ?_, nW.imp id fun ⟨u, h, hle⟩ =>
      ⟨u, by rw [hfd' u h]; exact h, by rw [hfd' u h]; exact hle⟩, ?_, fun u h => ?_,
    fun u h1 h2 => ?_, ?_, fun j hj hcj hv => ?_, f.one, by rw [upd_self]; exact nE,
    by rw [upd_self]; exact zu, fun u h => (f.zl u (hlv u h)).trans (hc u)⟩
  · obtain ⟨e, h⟩ := hfd u h
    rw [e]; exact (gw u h).imp id fun hh v hv => hh v (hlv v hv)
  · rw [upd_self, h1]; exact d1
  · by_cases e : u = 0
    · subst e; rw [upd_self] at h ⊢; exact ⟨rfl, wk h⟩
    · rw [upd_ne _ _ e] at h; exact absurd (f.wk u h).1 e
  · have e : u ≠ 0 := by
      rintro rfl; rw [upd_self] at h1; rw [h1] at hx; cases hx
    rw [upd_ne _ _ e] at h1 h2
    obtain ⟨-, -, n, d⟩ := f.sto u h1 h2
    rw [upd_self]
    refine ⟨(sto u h1 h2).1, (sto u h1 h2).2, n, fun v hv => ?_⟩
    obtain ⟨e', hv⟩ := hfd v hv
    rw [e']; exact VClock.le_trans (d v hv) (hc u)
  · rw [upd_self, hcu]; exact last
  · have hjl := f.one j hj hcj hv
    rw [upd_self, hcu]
    obtain ⟨a, b⟩ := isw (nw_of hjl hv)
    refine ⟨a, b, fun u hu => ?_⟩
    obtain ⟨e', hu⟩ := hfd u hu
    rw [e']; exact (f.isw j hj hcj hv).2.2 u hu

/-- **A task's move to `x`** at the same writes, with the same finish. -/
theorem task {t : ThreadId} {x : X} (f : Facts Y hW hE c) (ht : t ≠ 0)
    (hfd : x.ph.fd = (Y t).ph.fd) (hfc : (Y t).ph.fd = true → x.fc = (Y t).fc)
    (hwk : x.wk = (Y t).wk) (hlv : x.ph.lv = true → (Y t).ph.lv = true)
    (hst : x.ph = .st ∧ x.e = .out ↔ (Y t).ph = .st ∧ (Y t).e = .out) :
    Facts (upd Y t x) hW hE c := by
  have h0 : upd Y t x 0 = Y 0 := upd_ne _ _ (Ne.symm ht)
  have hf : ∀ u, (upd Y t x u).ph.fd = (Y u).ph.fd := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self]; exact hfd
    · rw [upd_ne _ _ e]
  have hc : ∀ u, (Y u).ph.fd = true → (upd Y t x u).fc = (Y u).fc := fun u h => by
    by_cases e : u = t
    · subst e; rw [upd_self]; exact hfc h
    · rw [upd_ne _ _ e]
  have hl : ∀ u, (upd Y t x u).ph.lv = true → (Y u).ph.lv = true := fun u h => by
    by_cases e : u = t
    · subst e; rw [upd_self] at h; exact hlv h
    · rwa [upd_ne _ _ e] at h
  have hs : ∀ u, (upd Y t x u).ph = .st ∧ (upd Y t x u).e = .out ↔
      (Y u).ph = .st ∧ (Y u).e = .out := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self]; exact hst
    · rw [upd_ne _ _ e]
  refine ⟨?_, fun u h => ?_, f.nW.imp id fun ⟨u, h, hle⟩ =>
      ⟨u, by rw [hf]; exact h, by rw [hc u h]; exact hle⟩,
    ?_, fun u h => ?_, fun u h1 h2 => ?_, ?_, fun j hj hcj hv => ?_, f.one, by rw [h0]; exact f.nE,
    by rw [h0]; exact f.zu, fun u h => f.zl u (hl u h)⟩
  · have : pn (upd Y t x) = pn Y := by
      unfold pn X.fdn; rw [h0, hf]
    rw [this, h0]; exact f.gv
  · rw [hf] at h; rw [hc u h]; exact (f.gw u h).imp id fun hh v hv => hh v (hl v hv)
  · rw [h0, hf]; exact fun h => ⟨(f.d1 h).1, by rw [hc 1 (f.d1 h).1]; exact (f.d1 h).2⟩
  · rw [h0]; refine f.wk u ?_
    by_cases e : u = t
    · subst e; rw [upd_self, hwk] at h; exact h
    · rwa [upd_ne _ _ e] at h
  · obtain ⟨h1, h2⟩ := (hs u).mp ⟨h1, h2⟩
    obtain ⟨a, b, n, d⟩ := f.sto u h1 h2
    rw [h0]
    exact ⟨a, b, n, fun v hv => by rw [hf] at hv; rw [hc v hv]; exact d v hv⟩
  · rw [h0, hf]
    exact fun h1 h2 h3 => (f.last h1 h2 h3).imp id (hs _).mpr
  · obtain ⟨a, b, d⟩ := f.isw j hj hcj hv
    rw [h0, hf]
    exact ⟨a, b, fun u hu => by rw [hf] at hu; rw [hc u hu]; exact d u hu⟩

/-- **The round's task finishes** (`t`, to `x`): `x` is the setter iff `main` waits, with the clock
after the finish. -/
theorem finish {t : ThreadId} {x : X} {ent : Word.Entry} (f : Facts Y hW hE c)
    (hpos : 0 < hE.size) (ht : t ≠ 0) (he : (Y t).ph.early = true) (hcur : (Y 0).ph.cur = t)
    (hrun : (Y 0).ph.run = true) (hwt : (Y 0).ph.wa = true → (Y 0).ph.wt = true)
    (hd1 : (Y 0).ph.d1 = true → t ≠ 1)
    (hc : ∀ u : ThreadId, VClock.le (c[u]!) (c'[u]!) = true)
    (hacq : VClock.le (nw hW).relClock (c'[t]!) = true)
    (hck : ent.clock = c'[t]!) (hrel : VClock.le (c'[t]!) ent.relClock = true)
    (hrel' : VClock.le (nw hW).relClock ent.relClock = true)
    (hval : ent.Val (BitVec.ofNat 64 (Y 0).ph.wa.toNat))
    (hfc : x.fc = c'[t]!) (hwk : x.wk = false) (heo : x.e = .out)
    (hph : x.ph = if (Y 0).ph.wa then .st else .fin) :
    Facts (upd Y t x) (hW.push ent) hE c' := by
  have h0 : upd Y t x 0 = Y 0 := upd_ne _ _ (Ne.symm ht)
  have hnf : (Y t).ph.fd = false := by revert he; cases (Y t).ph <;> decide
  have hxf : x.ph.fd = true := by rw [hph]; split <;> rfl
  have hns : ¬ (nw hE).Val (2 : BitVec 32) := f.unset hpos (by rw [hcur]; exact hnf)
  have hor : ∀ u, (upd Y t x u).ph.fd = true → u = t ∨ u ≠ t ∧ upd Y t x u = Y u ∧ (Y u).ph.fd = true :=
    fun u h => by
      by_cases e : u = t
      · exact .inl e
      · rw [upd_ne _ _ e] at h ⊢; exact .inr ⟨e, rfl, h⟩
  have hl : ∀ u, (upd Y t x u).ph.lv = true → (Y u).ph.lv = true := fun u h => by
    by_cases e : u = t
    · subst e; exact Ph.early_lv he
    · rwa [upd_ne _ _ e] at h
  -- every earlier finish is below the task's clock
  have hall : ∀ u, (Y u).ph.fd = true → VClock.le (Y u).fc (c'[t]!) = true := fun u h =>
    (f.gw u h).elim (VClock.le_trans · hacq) fun h => VClock.le_trans (h t (Ph.early_lv he)) (hc t)
  refine ⟨?_, fun u h => ?_, .inr ⟨t, by rw [upd_self]; exact hxf, ?_⟩, fun h => ?_, fun u h => ?_,
    fun u h1 h2 => ?_, fun _ h2 _ => ?_, fun j hj hcj hv => ?_, f.one,
    fun h => ?_, by rw [h0]; exact f.zu, fun u h => (f.zl u (hl u h)).trans (hc u)⟩
  · have : pn (upd Y t x) = 0 := by
      unfold pn; rw [h0, hcur, upd_self, X.fdn_fd hxf]; split <;> rfl
    rw [this, h0, nw_push, Nat.mul_zero, Nat.zero_add]; exact hval
  · rw [nw_push]
    rcases hor u h with rfl | ⟨-, e, h⟩
    · rw [upd_self, hfc]; exact .inl hrel
    · rw [e]
      exact (f.gw u h).imp (VClock.le_trans · hrel') fun hh v hv => VClock.le_trans (hh v (hl v hv)) (hc v)
  · rw [nw_push, upd_self, hfc, hck]; exact VClock.le_refl _
  · rw [h0] at h
    rw [upd_ne _ _ (Ne.symm (hd1 h))]
    exact ⟨(f.d1 h).1, VClock.le_trans (f.d1 h).2 (hc 0)⟩
  · rw [h0]
    refine f.wk u ?_
    by_cases e : u = t
    · subst e; rw [upd_self, hwk] at h; cases h
    · rwa [upd_ne _ _ e] at h
  · rw [h0]
    by_cases e : u = t
    · subst e
      rw [upd_self, hph] at h1
      have hw : (Y 0).ph.wa = true := by
        cases hw : (Y 0).ph.wa
        · rw [hw] at h1; cases h1
        · rfl
      refine ⟨hwt hw, hcur, hns, fun v hv => ?_⟩
      rcases hor v hv with rfl | ⟨-, e, hv⟩
      · rw [upd_self, hfc]; exact VClock.le_refl _
      · rw [e]; exact hall v hv
    · rw [upd_ne _ _ e] at h1 h2
      exact absurd ((f.sto u h1 h2).2.1.symm.trans hcur) e
  · rw [h0] at h2 ⊢
    rw [hcur, upd_self]
    exact .inr ⟨by rw [hph, h2]; rfl, heo⟩
  · exact absurd (nw_of (f.one j hj hcj hv) hv) hns
  · rw [h0] at h; exact VClock.le_trans (f.nE h) (hc 0)

/-- **`main`'s spawn of the round's task** `k`, which starts with a clock above `main`'s. -/
theorem spawn {k : ThreadId} {x : X} (f : Facts Y hW hE c) (hk0 : k ≠ 0) (hk : Y k = {})
    (hx : (Y 0).ph = .sm1 ∧ x.ph = .w1 ∧ k = 1 ∨ (Y 0).ph = .sm2 ∧ x.ph = .w2 ∧ k = 2)
    (hwk : x.wk = false)
    (hc : ∀ u : ThreadId, VClock.le (c[u]!) (c'[u]!) = true)
    (hck : VClock.le (c[0]!) (c'[k]!) = true) :
    Facts (upd (upd Y k { ph := .lk }) 0 x) hW hE c' := by
  have h0 : upd (upd Y k { ph := .lk }) 0 x 0 = x := upd_self _ _ _
  have h0k : upd (upd Y k { ph := .lk }) 0 x k = { ph := .lk } := by rw [upd_ne _ _ hk0, upd_self]
  have hu : ∀ u, u ≠ 0 → u ≠ k → upd (upd Y k { ph := .lk }) 0 x u = Y u := fun u h1 h2 => by
    rw [upd_ne _ _ h1, upd_ne _ _ h2]
  have hm : x.ph.isMain = true := by rcases hx with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e] <;> rfl
  have hm0 : (Y 0).ph.isMain = true := by rcases hx with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> rfl
  have hcu : x.ph.cur = k ∧ (Y 0).ph.cur = k := by
    rcases hx with ⟨e, e', rfl⟩ | ⟨e, e', rfl⟩ <;> rw [e, e'] <;> exact ⟨rfl, rfl⟩
  have hfd : ∀ u, (upd (upd Y k { ph := .lk }) 0 x u).ph.fd = true →
      upd (upd Y k { ph := .lk }) 0 x u = Y u ∧ (Y u).ph.fd = true := fun u h => by
    by_cases e : u = 0
    · subst e; rw [h0, Ph.main_fd hm] at h; cases h
    by_cases e' : u = k
    · subst e'; rw [h0k] at h; cases h
    rw [hu u e e'] at h ⊢; exact ⟨rfl, h⟩
  have hfd' : ∀ u, (Y u).ph.fd = true → upd (upd Y k { ph := .lk }) 0 x u = Y u := fun u h => by
    refine hu u (fun e => ?_) (fun e => ?_)
    · subst e; rw [Ph.main_fd hm0] at h; cases h
    · subst e; rw [hk] at h; cases h
  have hns : ¬ (nw hE).Val (2 : BitVec 32) ∨ hE.size = 0 := by
    by_cases hp : 0 < hE.size
    · exact .inl (f.unset hp (by rw [hcu.2, hk]; rfl))
    · exact .inr (by omega)
  refine ⟨?_, fun u h => ?_, f.nW.imp (VClock.le_trans · (hc 0)) fun ⟨u, h, hle⟩ =>
      ⟨u, by rw [hfd' u h]; exact h, by rw [hfd' u h]; exact hle⟩, fun h => ?_, fun u h => ?_,
    fun u h1 h2 => ?_, fun h => ?_, fun j hj hcj hv => ?_, f.one, fun _ => ?_, fun h => ?_,
    fun u h => ?_⟩
  · have h1 : pn (upd (upd Y k { ph := .lk }) 0 x) = pn Y := by
      unfold pn; rw [h0, hcu.1, hcu.2, h0k, hk]
      rcases hx with ⟨e, e', -⟩ | ⟨e, e', -⟩ <;> rw [e, e'] <;> rfl
    have h2 : x.ph.wa = (Y 0).ph.wa := by
      rcases hx with ⟨e, e', -⟩ | ⟨e, e', -⟩ <;> rw [e, e'] <;> rfl
    rw [h1, h0, h2]; exact f.gv
  · obtain ⟨e, h⟩ := hfd u h
    rw [e]
    refine (f.gw u h).imp id fun hh v hv => ?_
    by_cases e0 : v = 0
    · subst e0; exact VClock.le_trans (hh 0 (Ph.main_lv hm0)) (hc 0)
    by_cases e' : v = k
    · subst e'; exact VClock.le_trans (hh 0 (Ph.main_lv hm0)) hck
    · rw [hu v e0 e'] at hv; exact VClock.le_trans (hh v hv) (hc v)
  · rw [h0] at h
    have hd : (Y 0).ph.d1 = true := by
      rcases hx with ⟨-, e', -⟩ | ⟨e, -, -⟩
      · rw [e'] at h; cases h
      · rw [e]; rfl
    obtain ⟨a, b⟩ := f.d1 hd
    rw [hfd' 1 a]; exact ⟨a, VClock.le_trans b (hc 0)⟩
  · exfalso
    by_cases e : u = 0
    · subst e; rw [h0, hwk] at h; cases h
    by_cases e' : u = k
    · subst e'; rw [h0k] at h; cases h
    rw [hu u e e'] at h; exact e (f.wk u h).1
  · exfalso
    have e : u ≠ 0 := by rintro rfl; rw [h0] at h1; rw [h1] at hm; cases hm
    have e' : u ≠ k := by rintro rfl; rw [h0k] at h1; cases h1
    rw [hu u e e'] at h1 h2
    have := (f.sto u h1 h2).1
    rcases hx with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at this <;> cases this
  · rw [h0, hwk] at h; cases h
  · rcases hns with h | h
    · exact absurd (nw_of (f.one j hj hcj hv) hv) h
    · omega
  · refine VClock.le_trans (f.nE ?_) (hc 0)
    rcases hx with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> rfl
  · rw [h0] at h
    rcases hx with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e] at h <;> cases h
  · by_cases e : u = 0
    · subst e; exact (f.zl 0 (Ph.main_lv hm0)).trans (hc 0)
    by_cases e' : u = k
    · subst e'; exact (f.zl 0 (Ph.main_lv hm0)).trans hck
    · rw [hu u e e'] at h; exact (f.zl u h).trans (hc u)

/-! ## The event's steps -/

/-- A thread's place in the event's code changes: every other part stays. -/
structure Moves (Y Y' : ThreadId → X) (t : ThreadId) (p : EPh) : Prop where
  ph : ∀ u, (Y' u).ph = (Y u).ph
  fc : ∀ u, (Y' u).fc = (Y u).fc
  wk : ∀ u, (Y' u).wk = (Y u).wk
  ne : ∀ u, u ≠ t → (Y' u).e = (Y u).e
  self : (Y' t).e = p

theorem Moves.pn {Y' : ThreadId → X} {t : ThreadId} {p : EPh} (h : Moves Y Y' t p) :
    pn Y' = pn Y := by unfold GroupRounds.pn X.fdn; rw [h.ph, h.ph]

/-- A step of the event's code, from what it does to the event's writes. -/
theorem event {Y' : ThreadId → X} {hE' : Array Word.Entry} {t : ThreadId} {p : EPh}
    (f : Facts Y hW hE c) (hm : Moves Y Y' t p)
    (hc : ∀ u : ThreadId, VClock.le (c[u]!) (c'[u]!) = true)
    (sto : ∀ u, (Y u).ph = .st → (Y' u).e = .out → (Y u).e = .out ∧ ¬ (nw hE').Val (2 : BitVec 32))
    (last : (Y 0).wk = true → (Y 0).ph.wa = true → (Y (Y 0).ph.cur).ph.fd = true →
      (nw hE').Val (2 : BitVec 32) ∨ (Y (Y 0).ph.cur).ph = .st ∧ (Y' (Y 0).ph.cur).e = .out)
    (one : ∀ j < hE'.size, FEvent.Cur hE' j → hE'[j]!.Val (2 : BitVec 32) → j = hE'.size - 1)
    (isw : (nw hE').Val (2 : BitVec 32) → (Y 0).ph.wr = true ∧ (Y (Y 0).ph.cur).ph.fd = true ∧
      ∀ u, (Y u).ph.fd = true → VClock.le (Y u).fc (nw hE').clock = true)
    (nE : (Y 0).ph.wt = false → VClock.le (nw hE').clock (c'[0]!) = true)
    (zu : (Y 0).ph = .zr → (nw hE').Val (0 : BitVec 32))
    (zl : ∀ u, (Y u).ph.lv = true → FEvent.ResetsLe hE' (c'[u]!)) : Facts Y' hW hE' c' := by
  have f' := f.mono hc
  refine ⟨by rw [hm.pn, hm.ph]; exact f'.gv, fun u h => ?_, f'.nW.imp id fun ⟨u, h, hle⟩ =>
      ⟨u, by rw [hm.ph]; exact h, by rw [hm.fc]; exact hle⟩, by rw [hm.ph, hm.ph, hm.fc]; exact f'.d1,
    fun u h => by rw [hm.wk] at h; rw [hm.ph]; exact f'.wk u h, fun u h1 h2 => ?_, ?_,
    fun j hj hcj hv => ?_, one, by rw [hm.ph]; exact nE, by rw [hm.ph]; exact zu,
    fun u h => zl u (by rwa [hm.ph] at h)⟩
  · rw [hm.ph] at h; rw [hm.fc]
    exact (f'.gw u h).imp id fun hh v hv => hh v (by rwa [hm.ph] at hv)
  · rw [hm.ph] at h1
    obtain ⟨h2, n⟩ := sto u h1 h2
    obtain ⟨a, b, -, d⟩ := f'.sto u h1 h2
    rw [hm.ph]
    exact ⟨a, b, n, fun v hv => by rw [hm.ph] at hv; rw [hm.fc]; exact d v hv⟩
  · rw [hm.wk, hm.ph, hm.ph]; exact last
  · have hjl := one j hj hcj hv
    obtain ⟨a, b, d⟩ := isw (nw_of hjl hv)
    rw [hm.ph, hm.ph]
    refine ⟨a, b, fun u hu => ?_⟩
    rw [hm.ph] at hu; rw [hm.fc]
    have := d u hu
    rwa [hjl]

/-- A thread with the waiter's role is `main`, which sets nothing. -/
theorem wk_st (f : Facts Y hW hE c) {t : ThreadId} (h : (Y t).wk = true) (hs : (Y t).ph = .st) :
    False := by
  obtain ⟨rfl, hr⟩ := f.wk t h
  rw [hs] at hr; cases hr

/-- **A step of the event's code that writes nothing**. -/
theorem quiet {Y' : ThreadId → X} {t : ThreadId} {p : EPh} (f : Facts Y hW hE c)
    (hm : Moves Y Y' t p) (hc : ∀ u : ThreadId, VClock.le (c[u]!) (c'[u]!) = true)
    (hn : EPh.Next (Y t).e p ((nw hE).Val (2 : BitVec 32)))
    (hw₀ : (Y t).e.Waiting → (Y t).wk = true) (hw₁ : p.Waiting → (Y t).wk = true) :
    Facts Y' hW hE c' := by
  refine f.event hm hc (fun u h1 h2 => ?_) (fun h1 h2 h3 => ?_) f.one
    (fun hv => ?_) (fun h => VClock.le_trans (f.nE h) (hc 0)) f.zu
    fun u h => (f.zl u h).trans (hc u)
  · have he : (Y u).e = .out := by
      by_cases e : u = t
      · subst e
        rw [hm.self] at h2; subst h2
        cases he : (Y u).e
        · rfl
        · exact (f.wk_st (hw₀ (by rw [he]; exact .inl rfl)) h1).elim
        · exact (f.wk_st (hw₀ (by rw [he]; exact .inr rfl)) h1).elim
        · rw [he] at hn; rcases hn with h | h <;> cases h
        · rw [he] at hn; cases hn
      · rwa [hm.ne u e] at h2
    exact ⟨he, (f.sto u h1 he).2.2.1⟩
  · rcases f.last h1 h2 h3 with h | ⟨hs, he⟩
    · exact .inl h
    by_cases e : (Y 0).ph.cur = t
    · rw [e] at hs he ⊢
      rw [he] at hn
      rw [hm.self]
      cases p with
      | out => exact .inr ⟨hs, rfl⟩
      | w0 => exact (f.wk_st (hw₁ (.inl rfl)) hs).elim
      | w1 => exact (f.wk_st (hw₁ (.inr rfl)) hs).elim
      | sw => exact hn.elim
      | sd => exact .inl hn
    · exact .inr ⟨hs, by rw [hm.ne _ e]; exact he⟩
  · have hj : hE.size - 1 < hE.size := by
      refine Nat.sub_lt (Nat.pos_of_ne_zero fun h => ?_) Nat.one_pos
      have : hE = #[] := Array.eq_empty_of_size_eq_zero h
      subst this; exact nw_empty hv
    exact f.isw _ hj FEvent.Cur.last hv

/-- **`main`'s `waiting` write.** -/
theorem waiting {Y' : ThreadId → X} {t : ThreadId} {p : EPh} {x : Word.Entry} (f : Facts Y hW hE c)
    (hm : Moves Y Y' t p) (hc : ∀ u : ThreadId, VClock.le (c[u]!) (c'[u]!) = true)
    (hw : (Y t).wk = true) (hx : x.Val (1 : BitVec 32)) (hck : x.clock = c'[t]!)
    (hns : ¬ (nw hE).Val (2 : BitVec 32)) : Facts Y' hW (hE.push x) c' := by
  obtain ⟨rfl, hwr⟩ := f.wk t hw
  have hx' : ∀ {b : BitVec 32}, b ≠ 1 → ¬ x.Val b := fun hb h => hb (FEvent.val_eq h hx)
  refine f.event hm hc (fun u h1 h2 => ?_) (fun h1 h2 h3 => ?_) (fun j hj hcj hv => ?_)
    (fun hv => ?_) (fun _ => ?_) (fun h => ?_)
    fun u h => ((f.zl u h).trans (hc u)).push fun h => absurd h (hx' (by decide))
  · have e : u ≠ 0 := by rintro rfl; rw [h1] at hwr; cases hwr
    rw [nw_push]
    exact ⟨by rwa [hm.ne u e] at h2, hx' (by decide)⟩
  · rw [hm.ne _ (Ph.cur_ne _)]
    exact .inr ((f.last h1 h2 h3).resolve_left hns)
  · rw [Array.size_push] at hj ⊢
    rcases (by omega : j < hE.size ∨ j = hE.size) with hj' | rfl
    · rw [Word.get_push_lt hj'] at hv
      exact absurd (nw_of (f.one j hj' hcj.of_push hv) hv) hns
    · omega
  · rw [nw_push] at hv; exact absurd hv (hx' (by decide))
  · rw [nw_push, hck]; exact VClock.le_refl _
  · rw [h] at hwr; cases hwr

/-- **The round's task sets the event.** -/
theorem set {Y' : ThreadId → X} {t : ThreadId} {p : EPh} {x : Word.Entry} (f : Facts Y hW hE c)
    (hm : Moves Y Y' t p) (hc : ∀ u : ThreadId, VClock.le (c[u]!) (c'[u]!) = true)
    (hs : (Y t).ph = .st) (he : (Y t).e = .out) (hp : p.Setting) (hx : x.Val (2 : BitVec 32))
    (hck : x.clock = c'[t]!) : Facts Y' hW (hE.push x) c' := by
  obtain ⟨hwt, hcu, hns, hd⟩ := f.sto t hs he
  have hwr : (Y 0).ph.wr = true := by revert hwt; cases (Y 0).ph <;> decide
  have hx' : ∀ {b : BitVec 32}, b ≠ 2 → ¬ x.Val b := fun hb h => hb (FEvent.val_eq h hx)
  refine f.event hm hc (fun u h1 h2 => ?_) (fun _ _ _ => .inl (by rw [nw_push]; exact hx))
    (fun j hj hcj hv => ?_) (fun hv => ⟨hwr, by rw [hcu, hs]; rfl, fun u hu => ?_⟩)
    (fun h => by rw [hwt] at h; cases h) (fun h => by rw [h] at hwt; cases hwt)
    fun u h => ((f.zl u h).trans (hc u)).push fun h => absurd h (hx' (by decide))
  · exfalso
    by_cases e : u = t
    · subst e; rw [hm.self] at h2; subst h2; rcases hp with h | h <;> cases h
    · rw [hm.ne u e] at h2; exact e ((f.sto u h1 h2).2.1.symm.trans hcu)
  · rw [Array.size_push] at hj ⊢
    rcases (by omega : j < hE.size ∨ j = hE.size) with hj' | rfl
    · rw [Word.get_push_lt hj'] at hv
      exact absurd (nw_of (f.one j hj' hcj.of_push hv) hv) hns
    · omega
  · rw [nw_push, hck]; exact VClock.le_trans (hd u hu) (hc t)

/-- **`main`'s reset of the event**, when no other thread may use the group. -/
theorem reset {Y' : ThreadId → X} {p : EPh} {x : Word.Entry} (f : Facts Y hW hE c)
    (hm : Moves Y Y' 0 p) (hc : ∀ u : ThreadId, VClock.le (c[u]!) (c'[u]!) = true)
    (hr : (Y 0).ph = .rs ∨ (Y 0).ph = .zr) (hsole : ∀ u, (Y u).ph.lv = true → u = 0)
    (hx : x.Val (0 : BitVec 32)) (hck : x.clock = c'[0]!) : Facts Y' hW (hE.push x) c' := by
  have hx' : ∀ {b : BitVec 32}, b ≠ 0 → ¬ x.Val b := fun hb h => hb (FEvent.val_eq h hx)
  refine f.event hm hc (fun u h1 h2 => ?_) (fun _ h _ => ?_) (fun j hj hcj _ => ?_)
    (fun hv => ?_) (fun _ => by rw [nw_push, hck]; exact VClock.le_refl _)
    (fun _ => by rw [nw_push]; exact hx) fun u h => ?_
  · exfalso
    have e : u ≠ 0 := by rintro rfl; rcases hr with h | h <;> rw [h] at h1 <;> cases h1
    rw [hm.ne u e] at h2
    have := (f.sto u h1 h2).1
    rcases hr with h | h <;> rw [h] at this <;> cases this
  · rcases hr with h' | h' <;> rw [h'] at h <;> cases h
  · have := hcj.push_unset hx
    rw [Array.size_push] at hj ⊢; omega
  · rw [nw_push] at hv; exact absurd hv (hx' (by decide))
  · obtain rfl := hsole u h
    exact ((f.zl 0 h).trans (hc 0)).push fun _ => by rw [hck]; exact VClock.le_refl _

/-! ## `main`'s steps on the group -/

/-- No thread but `main` may use the group after the first wait, before the second spawn. -/
theorem sole {m : Mem} (f : Facts Y hW hE c) (hs : Shape Y m)
    (h : (Y 0).ph = .s1 ∨ (Y 0).ph = .rs ∨ (Y 0).ph = .zr) :
    ∀ u, (Y u).ph.lv = true → u = 0 := fun u hu => by
  have h1 : (Y 0).ph.d1 = true := by rcases h with h | h | h <;> rw [h] <;> rfl
  have h2 := hs.none2 (by rcases h with h | h | h <;> rw [h] <;> rfl)
  rcases hs.lt (u := u) (fun e => by rw [e] at hu; cases hu) with rfl | rfl | rfl
  · rfl
  · rw [Ph.fd_lv (f.d1 h1).1] at hu; cases hu
  · rw [h2] at hu; cases hu

/-- The state's newest write happened before `main` where `main` alone may use the group. -/
theorem nW0 {m : Mem} (f : Facts Y hW hE c) (hs : Shape Y m)
    (h : (Y 0).ph = .s1 ∨ (Y 0).ph = .rs ∨ (Y 0).ph = .zr) :
    VClock.le (nw hW).clock (c[0]!) = true := by
  have h1 : (Y 0).ph.d1 = true := by rcases h with h | h | h <;> rw [h] <;> rfl
  have h2 := hs.none2 (by rcases h with h | h | h <;> rw [h] <;> rfl)
  rcases f.nW with h | ⟨u, hu, hle⟩
  · exact h
  rcases hs.task (Ph.fd_task hu) with rfl | rfl
  · exact VClock.le_trans hle (f.d1 h1).2
  · rw [h2] at hu; cases hu

/-- **`main`'s `startMany(1)`** in a round. -/
theorem startMany {m : Mem} {x : X} {ent : Word.Entry} (f : Facts Y hW hE c) (hs : Shape Y m)
    (hx : (Y 0).ph = .pre ∧ x.ph = .sm1 ∨ (Y 0).ph = .zr ∧ x.ph = .sm2) (hwk : x.wk = false)
    (hc : ∀ u : ThreadId, VClock.le (c[u]!) (c'[u]!) = true)
    (hrel : ent.relClock = (nw hW).relClock) (hck : ent.clock = c'[0]!)
    (hv : ent.Val (2 : BitVec 64)) : Facts (upd Y 0 x) (hW.push ent) hE c' := by
  have hcu : Y x.ph.cur = {} := by
    rcases hx with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h']
    · exact hs.none1 (by rw [h]; rfl)
    · exact hs.none2 (by rw [h]; rfl)
  have hwt : (Y 0).ph.wt = false := by rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl
  have hwr : (Y 0).ph.wr = false := by rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl
  refine f.main (by rcases hx with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> rfl) hs.2.1 hc ?_ ?_
    (.inl (by rw [nw_push, hck]; exact VClock.le_refl _)) (fun h => ?_) (fun h => by rw [hwk] at h; cases h)
    (fun u h1 h2 => by have := (f.sto u h1 h2).1; rw [hwt] at this; cases this)
    (fun h => by rw [hwk] at h; cases h) (fun h => ?_) (fun _ => VClock.le_trans (f.nE hwt) (hc 0))
    (fun h => by rcases hx with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h'] at h <;> cases h)
  · have : pn (upd Y 0 x) = 1 ∧ x.ph.wa = false := by
      unfold pn; rw [upd_self, upd_ne _ _ (Ph.cur_ne _), hcu]
      rcases hx with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> exact ⟨rfl, rfl⟩
    rw [this.1, this.2, nw_push]; exact hv
  · intro u hu
    rw [nw_push, hrel]
    exact (f.gw u hu).imp id fun hh v hv => VClock.le_trans (hh v hv) (hc v)
  · rcases hx with ⟨-, h'⟩ | ⟨h', -⟩
    · rw [h'] at h; cases h
    · obtain ⟨a, b⟩ := f.d1 (by rw [h']; rfl)
      exact ⟨a, VClock.le_trans b (hc 0)⟩
  · by_cases hp : 0 < hE.size
    · have := (f.isw _ (by omega) FEvent.Cur.last h).1
      rw [hwr] at this; cases this
    · have : hE = #[] := Array.eq_empty_of_size_eq_zero (by omega)
      subst this; exact (nw_empty h).elim

/-- **The `add(1)` of `main`'s wait** (acquire): it takes the waiter's role iff the round's finish is
pending; otherwise the wait is over. -/
theorem waitAdd {x : X} {ent : Word.Entry} (f : Facts Y hW hE c) (h0 : (Y 0).ph.isMain = true)
    (hpos : 0 < hE.size)
    (hx : (Y 0).ph = .w1 ∧ x.ph = (if (Y 1).ph.fd then .s1 else .e1) ∨ (Y 0).ph = .w2 ∧ x.ph = .e2)
    (hwk : x.wk = !(Y (Y 0).ph.cur).ph.fd)
    (hc : ∀ u : ThreadId, VClock.le (c[u]!) (c'[u]!) = true)
    (hacq : VClock.le (nw hW).relClock (c'[0]!) = true)
    (hrel : ent.relClock = (nw hW).relClock) (hck : ent.clock = c'[0]!)
    (hv : ent.Val (BitVec.ofNat 64 (2 * pn Y + 1))) : Facts (upd Y 0 x) (hW.push ent) hE c' := by
  have hwt : (Y 0).ph.wt = false := by rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl
  have hwr : (Y 0).ph.wr = false := by rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl
  have hcu : x.ph.cur = (Y 0).ph.cur ∧ x.ph.wa = true ∧ x.ph.wr = true ∧ x.ph.run = true ∧
      x.ph.isMain = true ∧ x.ph ≠ .zr := by
    rcases hx with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
    · split <;> decide
    · decide
  refine f.main hcu.2.2.2.2.1 h0 hc ?_ ?_
    (.inl (by rw [nw_push, hck]; exact VClock.le_refl _)) (fun h => ?_) (fun _ => hcu.2.2.1)
    (fun u h1 h2 => by have := (f.sto u h1 h2).1; rw [hwt] at this; cases this)
    (fun h _ h' => ?_) (fun h => ?_) (fun _ => VClock.le_trans (f.nE hwt) (hc 0))
    (fun h => absurd h hcu.2.2.2.2.2)
  · have : pn (upd Y 0 x) = pn Y := by
      unfold pn; rw [upd_self, upd_ne _ _ (Ph.cur_ne _), hcu.1, hcu.2.2.2.1]
      rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl
    rw [this, hcu.2.1, nw_push]; exact hv
  · intro u hu
    rw [nw_push, hrel]
    exact (f.gw u hu).imp id fun hh v hv => VClock.le_trans (hh v hv) (hc v)
  · rcases hx with ⟨-, h'⟩ | ⟨h', -⟩
    · cases hf : (Y 1).ph.fd
      · rw [h', hf] at h; cases h
      · exact ⟨rfl, (f.gw 1 hf).elim (VClock.le_trans · hacq) fun hh =>
          VClock.le_trans (hh 0 (Ph.main_lv h0)) (hc 0)⟩
    · obtain ⟨a, b⟩ := f.d1 (by rw [h']; rfl)
      exact ⟨a, VClock.le_trans b (hc 0)⟩
  · rw [hwk, ← hcu.1, h'] at h; cases h
  · have := (f.isw _ (by omega) FEvent.Cur.last h).1
    rw [hwr] at this; cases this

/-- **`main` after the event's wait of the first round**: the round's set happened before it. -/
theorem waited {x : X} (f : Facts Y hW hE c) (hpos : 0 < hE.size) (h0 : (Y 0).ph = .e1)
    (hx : x.ph = .s1) (hv : (nw hE).Val (2 : BitVec 32))
    (hle : VClock.le (nw hE).clock (c[0]!) = true) : Facts (upd Y 0 x) hW hE c := by
  obtain ⟨-, hf, hd⟩ := f.isw _ (by omega) FEvent.Cur.last hv
  rw [h0] at hf
  have hm : (Y 0).ph.isMain = true := by rw [h0]; rfl
  refine f.main (by rw [hx]; rfl) hm (fun _ => VClock.le_refl _) ?_ f.gw f.nW
    (fun _ => ⟨hf, VClock.le_trans (hd 1 hf) hle⟩) (fun _ => by rw [hx]; rfl)
    (fun u h1 h2 => absurd hv (f.sto u h1 h2).2.2.1) (fun _ _ _ => .inl hv)
    (fun _ => by rw [hx]; exact ⟨rfl, hf⟩) (fun _ => hle) (fun h => by rw [hx] at h; cases h)
  have : pn (upd Y 0 x) = pn Y := by
    unfold pn; rw [upd_self, upd_ne _ _ (Ph.cur_ne _), hx, h0]; rfl
  have := f.gv
  rw [h0] at this
  rw [hx, ‹pn (upd Y 0 x) = pn Y›]; exact this

/-- **`main`'s store of 0** to the group's state. -/
theorem clear {m : Mem} {x : X} {ent : Word.Entry} (f : Facts Y hW hE c) (hs : Shape Y m)
    (h0 : (Y 0).ph = .s1) (hx : x.ph = .rs)
    (hc : ∀ u : ThreadId, VClock.le (c[u]!) (c'[u]!) = true) (hck : ent.clock = c'[0]!)
    (hv : ent.Val (0 : BitVec 64)) : Facts (upd Y 0 x) (hW.push ent) hE c' := by
  have hsole := f.sole hs (.inl h0)
  obtain ⟨hf, hle⟩ := f.d1 (by rw [h0]; rfl)
  refine f.main (by rw [hx]; rfl) hs.2.1 hc ?_ (fun u hu => .inr fun v hv => ?_)
    (.inl (by rw [nw_push, hck]; exact VClock.le_refl _)) (fun _ => ⟨hf, VClock.le_trans hle (hc 0)⟩)
    (fun _ => by rw [hx]; rfl)
    (fun u h1 h2 => by have := (f.sto u h1 h2).1; rw [h0] at this; cases this)
    (fun _ h => by rw [hx] at h; cases h) (fun _ => by rw [hx]; exact ⟨rfl, hf⟩)
    (fun _ => VClock.le_trans (f.nE (by rw [h0]; rfl)) (hc 0)) (fun h => by rw [hx] at h; cases h)
  · have : pn (upd Y 0 x) = 0 := by unfold pn; rw [upd_self, hx]; rfl
    rw [this, hx, nw_push]; exact hv
  · obtain rfl := hsole v hv
    rcases hs.task (Ph.fd_task hu) with rfl | rfl
    · exact VClock.le_trans hle (hc 0)
    · rw [hs.none2 (by rw [h0]; rfl)] at hu; cases hu

/-- **`main` after the group's reset**: the event is unset. -/
theorem back {x : X} (f : Facts Y hW hE c) (h0 : (Y 0).ph = .rs) (hx : x.ph = .zr)
    (hwk : x.wk = false) (hv : (nw hE).Val (0 : BitVec 32)) : Facts (upd Y 0 x) hW hE c := by
  have hm : (Y 0).ph.isMain = true := by rw [h0]; rfl
  refine f.main (by rw [hx]; rfl) hm (fun _ => VClock.le_refl _) ?_ f.gw f.nW
    (fun _ => f.d1 (by rw [h0]; rfl)) (fun h => by rw [hwk] at h; cases h)
    (fun u h1 h2 => by have := (f.sto u h1 h2).1; rw [h0] at this; cases this)
    (fun h => by rw [hwk] at h; cases h)
    (fun h => absurd (FEvent.val_eq h hv) (by decide)) (fun _ => f.nE (by rw [h0]; rfl)) (fun _ => hv)
  have h1 : pn (upd Y 0 x) = 0 := by unfold pn; rw [upd_self, hx]; rfl
  have h2 : pn Y = 0 := by unfold pn; rw [h0]; rfl
  have := f.gv
  rw [h2, h0] at this
  rw [h1, hx]; exact this

/-- **`main`'s join calls and joins** after its second wait. -/
theorem join {x : X} (f : Facts Y hW hE c) (h0 : (Y 0).ph.dn = true) (hx : x.ph.dn = true)
    (hwk : x.wk = (Y 0).wk) (hc : ∀ u : ThreadId, VClock.le (c[u]!) (c'[u]!) = true) :
    Facts (upd Y 0 x) hW hE c' := by
  have key : ∀ p : Ph, p.dn = true → p.isMain = true ∧ p.cur = 2 ∧ p.run = true ∧ p.wa = true ∧
      p.wt = true ∧ p.wr = true ∧ p.d1 = true ∧ p ≠ .zr := by
    intro p h; cases p <;> first | decide | cases h
  obtain ⟨hm, hc0, hr0, hw0, -, -, hd0, -⟩ := key _ h0
  obtain ⟨hxm, hc1, hr1, hw1, ht1, hwr1, -, hz1⟩ := key _ hx
  have hcu : x.ph.cur = (Y 0).ph.cur := hc1.trans hc0.symm
  have f' := f.mono hc
  refine f.main hxm hm hc ?_ f'.gw f'.nW (fun _ => f'.d1 hd0)
    (fun _ => hwr1) (fun u h1 h2 => ⟨ht1, by rw [hcu]; exact (f.sto u h1 h2).2.1⟩)
    (fun h1 _ h3 => ?_) (fun h => ?_) (fun h => absurd (ht1.symm.trans h) (by decide))
    (fun h => absurd h hz1)
  · have h1 : pn (upd Y 0 x) = pn Y := by
      unfold pn; rw [upd_self, upd_ne _ _ (Ph.cur_ne _), hcu, hr0, hr1]
    have := f.gv
    rw [hw0] at this
    rw [h1, hw1]; exact this
  · rw [hcu] at h3 ⊢; exact f.last (hwk ▸ h1) hw0 h3
  · rw [hcu]
    by_cases hp : 0 < hE.size
    · exact ⟨hwr1, (f.isw _ (by omega) FEvent.Cur.last h).2.1⟩
    · have : hE = #[] := Array.eq_empty_of_size_eq_zero (by omega)
      subst this; exact (nw_empty h).elim

end Facts

end Zig.GroupRounds
