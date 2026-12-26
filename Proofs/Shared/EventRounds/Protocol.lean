import ZigLean.Sep.Sync.Mutex
import ZigLean.Sep.Sync.Event
import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Sep.Sync.LockTls
import ZigLean.Conc.Share

/-!
# The protocol of a client `twice`: one event, two rounds

`main` stores a `Box` (at `sPtr`: an `Io.Mutex` at 0, an `Io.Event` at 4, the value at 8), spawns a
task and waits on the event; it reads the value (3), **resets the event**, checks that it is not
set, spawns a second task, waits on the same event and reads 6; then it joins both tasks. A task
adds 3 to the value under the mutex and sets the event. This file is the protocol, as a client of
the contracts of the mutex (`MutexImpl`) and the event (`EventImpl`).

- **Ghost values** (`Gh = FLG × X`): the lock's part and `X`: the thread's place (`Ph`), its place in
  the event's code (`e`) and its instances of the program's `threadlocal` globals (`tls`).
- **The threads' records** (`Shape`) list these instances, and `main`'s are the program's
  (`TlsSite.tls`), so an implementation that keeps state of a thread in one finds it at every state of
  the protocol (`Shape.tls_main`, `Shape.tls_task`).
- **The event** `E`: `main` may wait (`wx`), a task at `st` may set (`sx`), and `main` at `rs` may
  reset (`rx`). The word is in the protocol's rest (`st.Rest`).
- **Rounds** (`Facts`): `main`'s place says which round it is (`Ph.two`), and so which task sets the
  event in it (`Ph.cur`). The newest write is `is_set` exactly when that task has set (`iss`). So
  after `main`'s wait the round's task has set (`d1`, `d2`) and its write, the only `is_set` write of
  the round (`one`), happened before `main` (`nw`): `main` may reset. The first task can still be in
  its `set` then (at its wake); it does not access the word again.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace Zig.EventRounds

/-- Where a thread is in the program. -/
inductive Ph where
  | none
  /-- `main` before its first spawn. -/
  | pre
  /-- `main` in the first round, before the end of its wait. -/
  | w1
  /-- `main` after its first wait. -/
  | s1
  /-- `main` before the end of its reset. -/
  | rs
  /-- `main` after its reset, before the second spawn. -/
  | zr
  /-- `main` in the second round, before the end of its wait. -/
  | w2
  /-- `main` after its second wait. -/
  | s2
  /-- `main` in its first join. -/
  | j1
  /-- `main` after its first join. -/
  | jn
  /-- `main` in its second join. -/
  | j2
  /-- A task before (or in) `lock`. -/
  | lk
  /-- A task that holds the mutex, before its store. -/
  | hl
  /-- A task after its store, before its `set`. -/
  | un
  /-- A task in its `set`. -/
  | st
  /-- A task after its `set`. -/
  | fin
  deriving DecidableEq

namespace Ph

def isMain : Ph → Bool
  | .pre | .w1 | .s1 | .rs | .zr | .w2 | .s2 | .j1 | .jn | .j2 => true
  | _ => false

def isTask : Ph → Bool
  | .lk | .hl | .un | .st | .fin => true
  | _ => false

/-- A task before its `set`. -/
def early : Ph → Bool
  | .lk | .hl | .un => true
  | _ => false

/-- A task stored the value. -/
def stored : Ph → Bool
  | .un | .st | .fin => true
  | _ => false

/-- `main` between its first and its second spawn. -/
def one : Ph → Bool
  | .w1 | .s1 | .rs | .zr => true
  | _ => false

/-- `main` after its second spawn. -/
def late : Ph → Bool
  | .w2 | .s2 | .j1 | .jn | .j2 => true
  | _ => false

/-- `main` in the second round. -/
def two : Ph → Bool
  | .zr | .w2 | .s2 | .j1 | .jn | .j2 => true
  | _ => false

/-- `main` after its first wait. -/
def d1 : Ph → Bool
  | .s1 | .rs | .zr | .w2 | .s2 | .j1 | .jn | .j2 => true
  | _ => false

/-- `main` after its second wait. -/
def d2 : Ph → Bool
  | .s2 | .j1 | .jn | .j2 => true
  | _ => false

/-- The first task's record while `main` is there: `main`'s join call consumes the handle. -/
def rec1 : Ph → ThreadRec
  | .j1 => { spawner := 0, joined := false, joiner := some 0 }
  | .jn | .j2 => { spawner := 0, joined := true, joiner := some 0 }
  | _ => { spawner := 0, joined := false }

/-- The second task's record while `main` is there. -/
def rec2 : Ph → ThreadRec
  | .j2 => { spawner := 0, joined := false, joiner := some 0 }
  | _ => { spawner := 0, joined := false }

/-- `main` after a wait of the round. -/
def sy : Ph → Bool
  | .s1 | .rs | .s2 => true
  | _ => false

/-- The task that sets the event in `main`'s round. -/
def cur (p : Ph) : ThreadId := if p.two then 2 else 1

theorem cur_ne (p : Ph) : p.cur ≠ 0 := by unfold cur; split <;> decide

theorem late_main {p : Ph} (h : p.late = true) : p.isMain = true := by
  cases p <;> simp [late, isMain] at h ⊢

theorem main_task {p : Ph} (h1 : p.isMain = true) (h2 : p.isTask = true) : False := by
  cases p <;> simp [isMain, isTask] at h1 h2

theorem early_task {p : Ph} (h : p.early = true) : p.isTask = true := by
  cases p <;> simp [early, isTask] at h ⊢

end Ph

/-- A thread's ghost value outside the lock (module doc). -/
structure X where
  ph : Ph := .none
  e : EPh := .out
  /-- A task's instances of the program's `threadlocal` globals, which its record lists. -/
  tls : Array (BlockId × BlockId) := #[]

abbrev Gh := FLG × X

/-- What a task added to the value. -/
def X.cnt (x : X) : Nat := if x.ph.stored then 3 else 0

/-- A task has set the event (it may still be at its wake). -/
def X.Pst (x : X) : Prop := x.e.Setting ∨ x.ph = .fin

/-- The threads that run the lock's code: out of the event's code, and not a task while it holds
the mutex for its own steps. -/
def ok (g : Gh) : Prop := g.2.e = .out ∧ g.2.ph ≠ .hl

section Shape

variable [TlsSite]

/-- The threads: `main`, and the tasks that it has spawned; it joined the first one at `jn`. Each record
lists its thread's `threadlocal` instances: `main`'s are the program's (`TlsSite.tls`). -/
def Shape (Y : ThreadId → X) (m : Mem) : Prop :=
  m.threads[0]? = some { spawner := 0, joined := true, tls := TlsSite.tls } ∧ (Y 0).ph.isMain ∧
  (∀ u, 3 ≤ u → Y u = {}) ∧
  ((m.threads.size = 1 ∧ (Y 0).ph = .pre ∧ Y 1 = {} ∧ Y 2 = {}) ∨
   (m.threads.size = 2 ∧ (Y 0).ph.one ∧
     m.threads[1]? = some { spawner := 0, joined := false, tls := (Y 1).tls } ∧
     (Y 1).ph.isTask ∧ Y 2 = {}) ∨
   (m.threads.size = 3 ∧ (Y 0).ph.late ∧ (Y 1).ph.isTask ∧ (Y 2).ph.isTask ∧
     m.threads[1]? = some { (Y 0).ph.rec1 with tls := (Y 1).tls } ∧
     m.threads[2]? = some { (Y 0).ph.rec2 with tls := (Y 2).tls }))

omit [TlsSite] in
/-- `omega` does not see through `ThreadId`. -/
theorem lt3 {u : Nat} (h : u < 3) : u = 0 ∨ u = 1 ∨ u = 2 := by omega

namespace Shape

variable {Y : ThreadId → X} {m : Mem}

/-- A thread with a place is one of the three. -/
theorem lt (h : Shape Y m) {u : ThreadId} (hu : (Y u).ph ≠ .none) : u = 0 ∨ u = 1 ∨ u = 2 :=
  lt3 (Nat.lt_of_not_le fun h3 => hu (by rw [h.2.2.1 u h3]))

theorem main (h : Shape Y m) {u : ThreadId} (hu : (Y u).ph.isMain = true) : u = 0 := by
  have hc := h.2.2.2
  have hn : ∀ v, Y v = {} ∨ (Y v).ph.isTask = true → v ≠ u := fun v hv e => by
    subst e
    rcases hv with hv | hv
    · rw [hv] at hu; cases hu
    · exact Ph.main_task hu hv
  rcases h.lt (fun e => by rw [e] at hu; cases hu) with e | e | e
  · exact e
  · refine absurd e.symm (hn 1 ?_)
    rcases hc with ⟨-, -, a, -⟩ | ⟨-, -, -, a, -⟩ | ⟨-, -, a, -⟩
    · exact .inl a
    · exact .inr a
    · exact .inr a
  · refine absurd e.symm (hn 2 ?_)
    rcases hc with ⟨-, -, -, a⟩ | ⟨-, -, -, -, a⟩ | ⟨-, -, -, a, -⟩
    · exact .inl a
    · exact .inl a
    · exact .inr a

theorem task (h : Shape Y m) {u : ThreadId} (hu : (Y u).ph.isTask = true) : u = 1 ∨ u = 2 := by
  rcases h.lt (fun e => by rw [e] at hu; cases hu) with rfl | e
  · exact (Ph.main_task h.2.1 hu).elim
  · exact e

/-- The second task is there only after `main`'s second spawn. -/
theorem late (h : Shape Y m) (hu : (Y 2).ph.isTask = true) : (Y 0).ph.late = true := by
  rcases h.2.2.2 with ⟨-, -, -, a⟩ | ⟨-, -, -, -, a⟩ | ⟨-, a, -⟩
  · rw [a] at hu; cases hu
  · rw [a] at hu; cases hu
  · exact a

theorem congr {Y' : ThreadId → X} {m' : Mem} (h : Shape Y m) (hth : m'.threads = m.threads)
    (hp : ∀ u, (Y' u).ph = (Y u).ph) (ht : ∀ u, (Y' u).tls = (Y u).tls)
    (he : ∀ u, Y u = {} → Y' u = {}) : Shape Y' m' := by
  obtain ⟨h0, hm, h3, hc⟩ := h
  refine ⟨by rw [hth]; exact h0, by rw [hp]; exact hm, fun u hu => he u (h3 u hu), ?_⟩
  rw [hth, hp 0, hp 1, hp 2, ht 1, ht 2]
  rcases hc with ⟨a, b, c, d⟩ | ⟨a, b, c, d, f⟩ | ⟨a, b, c, d, f, g⟩
  · exact .inl ⟨a, b, he 1 c, he 2 d⟩
  · exact .inr (.inl ⟨a, b, c, d, he 2 f⟩)
  · exact .inr (.inr ⟨a, b, c, d, f, g⟩)

/-- A task moves to another task's place, with the same `threadlocal` instances. -/
theorem updTask {t : ThreadId} {x : X} (h : Shape Y m) (ht : (Y t).ph.isTask = true)
    (hx : x.ph.isTask = true) (htl : x.tls = (Y t).tls) : Shape (upd Y t x) m := by
  have ht12 := h.task ht
  obtain ⟨h0, hm, h3, hc⟩ := h
  have h3' : ∀ u, 3 ≤ u → upd Y t x u = {} := fun u hu => by
    rw [upd_ne _ _ (by rcases ht12 with rfl | rfl <;> unfold ThreadId at * <;> omega)]; exact h3 u hu
  rcases ht12 with rfl | rfl
  · have e0 : upd Y 1 x 0 = Y 0 := upd_ne _ _ (by decide)
    have e2 : upd Y 1 x 2 = Y 2 := upd_ne _ _ (by decide)
    refine ⟨h0, by rw [e0]; exact hm, h3', ?_⟩
    rw [e0, e2, upd_self, htl]
    rcases hc with ⟨-, -, c, -⟩ | ⟨a, b, c, -, f⟩ | ⟨a, b, -, d, f⟩
    · rw [c] at ht; cases ht
    · exact .inr (.inl ⟨a, b, c, hx, f⟩)
    · exact .inr (.inr ⟨a, b, hx, d, f⟩)
  · have e0 : upd Y 2 x 0 = Y 0 := upd_ne _ _ (by decide)
    have e1 : upd Y 2 x 1 = Y 1 := upd_ne _ _ (by decide)
    refine ⟨h0, by rw [e0]; exact hm, h3', ?_⟩
    rw [e0, e1, upd_self, htl]
    rcases hc with ⟨-, -, -, d⟩ | ⟨-, -, -, -, f⟩ | ⟨a, b, c, -, f⟩
    · rw [d] at ht; cases ht
    · rw [f] at ht; cases ht
    · exact .inr (.inr ⟨a, b, c, hx, f⟩)

/-- `main` moves to another place between the same spawns and joins. -/
theorem updMain {x : X} (h : Shape Y m) (hx : x.ph.isMain = true) (h1 : (Y 0).ph = .pre → x.ph = .pre)
    (h2 : (Y 0).ph.one = true → x.ph.one = true) (h3 : (Y 0).ph.late = true → x.ph.late = true)
    (hj : (Y 0).ph.rec1 = x.ph.rec1 ∧ (Y 0).ph.rec2 = x.ph.rec2) : Shape (upd Y 0 x) m := by
  obtain ⟨h0, -, hn, hc⟩ := h
  have e1 : upd Y 0 x 1 = Y 1 := upd_ne _ _ (by decide)
  have e2 : upd Y 0 x 2 = Y 2 := upd_ne _ _ (by decide)
  refine ⟨h0, by rw [upd_self]; exact hx, fun u hu => ?_, ?_⟩
  · rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact hn u hu
  rw [e1, e2, upd_self]
  rcases hc with ⟨a, b, c, d⟩ | ⟨a, b, c, d, f⟩ | ⟨a, b, c, d, f, k⟩
  · exact .inl ⟨a, h1 b, c, d⟩
  · exact .inr (.inl ⟨a, h2 b, c, d, f⟩)
  · exact .inr (.inr ⟨a, h3 b, c, d, by rw [f, hj.1], by rw [k, hj.2]⟩)

/-- `main`'s join call or the end of its join, after both spawns: its next place names the records. -/
theorem join {x : X} {m' : Mem} (h : Shape Y m) (hl : (Y 0).ph.late = true) (hx : x.ph.late = true)
    (h0 : m'.threads[0]? = m.threads[0]?) (hs : m'.threads.size = m.threads.size)
    (h1 : m'.threads[1]? = some { x.ph.rec1 with tls := (Y 1).tls })
    (h2 : m'.threads[2]? = some { x.ph.rec2 with tls := (Y 2).tls }) :
    Shape (upd Y 0 x) m' := by
  obtain ⟨h00, -, hn, hc⟩ := h
  have e1 : upd Y 0 x 1 = Y 1 := upd_ne _ _ (by decide)
  have e2 : upd Y 0 x 2 = Y 2 := upd_ne _ _ (by decide)
  refine ⟨h0.trans h00, by rw [upd_self]; exact Ph.late_main hx, fun u hu => ?_, ?_⟩
  · rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact hn u hu
  rw [e1, e2, upd_self]
  rcases hc with ⟨-, b, -⟩ | ⟨-, b, -⟩ | ⟨a, -, c, d, -⟩
  · rw [b] at hl; cases hl
  · revert b hl; cases (Y 0).ph <;> simp [Ph.one, Ph.late]
  · exact .inr (.inr ⟨hs.trans a, hx, c, d, h1, h2⟩)

/-- The record of `main` lists its instances. -/
theorem tls_main (h : Shape Y m) : m.tlsOf 0 = TlsSite.tls := by unfold Mem.tlsOf; rw [h.1]; rfl

/-- The record of a task lists its instances. -/
theorem tls_task (h : Shape Y m) {t : ThreadId} (ht : (Y t).ph.isTask = true) :
    m.tlsOf t = (Y t).tls := by
  unfold Mem.tlsOf
  rcases h.task ht with rfl | rfl <;>
    rcases h.2.2.2 with ⟨-, -, a, b⟩ | ⟨-, -, a, -, b⟩ | ⟨-, -, -, -, a, b⟩
  · rw [a] at ht; cases ht
  · rw [a]; rfl
  · rw [a]; rfl
  · rw [b] at ht; cases ht
  · rw [b] at ht; cases ht
  · rw [b]; rfl

/-- **A task's start registers its instances** (`tlsEnter`). -/
theorem setTls (h : Shape Y m) {t : ThreadId} (ht : (Y t).ph.isTask = true)
    (ids : Array (BlockId × BlockId)) :
    Shape (upd Y t { Y t with tls := ids }) (m.setTls t ids) := by
  have ht12 := h.task ht
  obtain ⟨h0, hm, h3, hc⟩ := h
  have h3' : ∀ u, 3 ≤ u → upd Y t { Y t with tls := ids } u = {} := fun u hu => by
    rw [upd_ne _ _ (by rcases ht12 with rfl | rfl <;> unfold ThreadId at * <;> omega)]; exact h3 u hu
  unfold Shape
  simp only [Mem.setTls_getElem?, Mem.setTls_threads_size]
  rcases ht12 with rfl | rfl
  · rw [show upd Y 1 { Y 1 with tls := ids } 0 = Y 0 from upd_ne _ _ (by decide),
      show upd Y 1 { Y 1 with tls := ids } 2 = Y 2 from upd_ne _ _ (by decide), upd_self]
    refine ⟨h0, hm, h3', ?_⟩
    rcases hc with ⟨-, -, c, -⟩ | ⟨a, b, c, d, f⟩ | ⟨a, b, c, d, f, k⟩
    · rw [c] at ht; cases ht
    · exact .inr (.inl ⟨a, b, by rw [c]; rfl, d, f⟩)
    · exact .inr (.inr ⟨a, b, c, d, by rw [f]; rfl, k⟩)
  · rw [show upd Y 2 { Y 2 with tls := ids } 0 = Y 0 from upd_ne _ _ (by decide),
      show upd Y 2 { Y 2 with tls := ids } 1 = Y 1 from upd_ne _ _ (by decide), upd_self]
    refine ⟨h0, hm, h3', ?_⟩
    rcases hc with ⟨-, -, -, d⟩ | ⟨-, -, -, -, f⟩ | ⟨a, b, c, d, f, k⟩
    · rw [d] at ht; cases ht
    · rw [f] at ht; cases ht
    · exact .inr (.inr ⟨a, b, c, d, f, by rw [k]; rfl⟩)

end Shape

end Shape

/-! ## The rounds -/

/-- **The event's rounds**, for the threads' places `Y`, the word's writes `h` and the clocks `c`
(module doc). -/
structure Facts (Y : ThreadId → X) (h : Array Word.Entry) (c : Array VClock) : Prop where
  /-- Every reset happened before a task that will set the event. -/
  zl : ∀ u, (Y u).ph.early = true → FEvent.ResetsLe h (c[u]!)
  /-- An `is_set` write of the round is the newest write. -/
  one : ∀ j < h.size, FEvent.Cur h j → h[j]!.Val (2 : BitVec 32) → j = h.size - 1
  /-- The event is set exactly when the round's task has set it. -/
  iss : (Y 0).ph ≠ .rs → (h[h.size - 1]!.Val (2 : BitVec 32) ↔ (Y (Y 0).ph.cur).Pst)
  /-- After its waits, the tasks that `main` waited for have set the event. -/
  d1 : (Y 0).ph.d1 = true → (Y 1).Pst
  d2 : (Y 0).ph.d2 = true → (Y 2).Pst
  /-- After a wait of the round, the newest write happened before `main`. -/
  nw : (Y 0).ph.sy = true → VClock.le h[h.size - 1]!.clock (c[0]!) = true

theorem Facts.mono {Y : ThreadId → X} {h : Array Word.Entry} {c c' : Array VClock}
    (f : Facts Y h c) (hc : ∀ u : ThreadId, VClock.le (c[u]!) (c'[u]!) = true) : Facts Y h c' :=
  ⟨fun u hu => (f.zl u hu).trans (hc u), f.one, f.iss, f.d1, f.d2,
    fun hs => VClock.le_trans (f.nw hs) (hc 0)⟩

/-! ## The sync objects, at the program's site -/

variable [TlsSite]

/-- The value holds what the tasks added. -/
def R (Y : ThreadId → X) : FAssn :=
  up (pts (sPtr.add 8) 4 (BitVec.ofNat 32 ((Y 1).cnt + (Y 2).cnt)))

/-- The `Io.Mutex`: bytes 0..4 of the `Box`. -/
abbrev L : FLock Gh := FLock.prod StructSite.b 0 R 2 (.inr (.inl rfl))

/-- The event's state: bytes 4..8. -/
def EV : Word 32 4 := { b := StructSite.b, o := 4 }

theorem evKey_ne (m : Mem) : EV.key m ≠ L.key m :=
  Mem.wordKey_ne_off (o := 4) (o' := 0) (by decide) (by decide) (by decide) false false

/-- The event: its place is `X.e`; `main` may wait, a task at `st` may set, `main` at `rs` may
reset. -/
def E : FEvent Gh where
  W := EV
  ph g := g.2.e
  set g p := (g.1, { g.2 with e := p })
  ph_set _ _ := rfl
  set_set _ _ _ := rfl
  set_self _ := rfl
  wx g := g.2.ph.isMain = true
  wx_set _ _ := Iff.rfl
  sx g := g.2.ph = .st
  sx_set _ _ := Iff.rfl
  rx g := g.2.ph = .rs
  rx_set _ _ := Iff.rfl

/-- **The event's word's live set**: the event's own (`FEvent.Live`) and the tasks that will set
it. -/
def ELive (g : Gh) : Prop := g.2.ph.early = true ∨ E.Live g

/-- The live sets read only the places outside the lock. -/
theorem Live_snd {g g' : Gh} (h : g'.2 = g.2) : E.Live g' ↔ E.Live g := by
  show ((g'.2.ph.isMain = true ∨ g'.2.ph = .st ∨ g'.2.ph = .rs) ∧ ¬ g'.2.e.Setting) ↔
    ((g.2.ph.isMain = true ∨ g.2.ph = .st ∨ g.2.ph = .rs) ∧ ¬ g.2.e.Setting)
  rw [h]

theorem ELive_snd {g g' : Gh} (h : g'.2 = g.2) : ELive g' ↔ ELive g := by
  unfold ELive; rw [Live_snd h, h]

/-- The `Box`'s layout (`StructLo`): 12 bytes, align 4, no `io` prefix, the event's word in the
protocol's rest. -/
def st : StructLo where
  size := 12
  align := 4
  io := 0
  b := StructSite.b
  env := StructSite.env
  W := EV.In
  w_in _ h := ⟨h.1, by have := h.2.2; simp only [EV] at this; omega⟩

/-- The rest of the invariant (module doc). -/
structure U (G : ThreadId → Gh) (rX : Res) (m : Mem) : Prop where
  shape : Shape (fun u => (G u).2) m
  rest : st.Rest rX m
  blk : st.BlkOk m
  ev : EV.Ok m (fun u => ELive (G u))
  einv : E.Inv L G m
  facts : Facts (fun u => (G u).2) (EV.hist m) m.clocks
  /-- A thread waits only at the mutex or the event. -/
  q : ∀ w ∈ m.waiters, w.2 = L.key m ∨ w.2 = EV.key m

/-- The protocol, in strict mode; `taskOf` reads a task's argument from a spawn target. -/
def proto {Tgt : Type} (taskOf : Tgt → Option Ptr) : Proto Tgt Gh where
  inv G m := ∃ rX, L.Inv G rX m ∧ U G rX m
  init tgt g := taskOf tgt = some sPtr ∧ ∃ rp, plain rp ∧ g = (⟨.out, rp, rnil⟩, { ph := .lk })
  fin g := g.1.ph = .gone ∧ g.2.ph = .fin ∧ g.2.e = .out ∧ ∀ l, g.1.part.shared l = none
  strict := true
  joins g := g.1.ph = .out ∧ (g.2.ph = .j1 ∨ g.2.ph = .j2) ∧ g.2.e = .out

variable {Tgt : Type} {taskOf : Tgt → Option Ptr}

/-- **The protocol gives the environments of the sync objects**, from the globals in its rest. -/
theorem gives : (proto taskOf).Gives StructSite.env :=
  fun _ _ ⟨_, hi, hu⟩ => hu.rest.knows hi

/-- The event's word is apart from the mutex's. -/
theorem apE : EV.ApartL L.toLockWord := .inr (.inl (by simp [EV, L, FLock.prod]))

namespace U

variable {G G' : ThreadId → Gh} {rX rX' : Res} {m m' : Mem} {t : ThreadId}

/-- A setter is a task at `st`. -/
theorem setting (hu : U G rX m) {u : ThreadId} (h : (G u).2.e.Setting) : (G u).2.ph = .st :=
  hu.einv.sx u h

/-- A task that has set stored the value, and is before no `set`. -/
theorem pst (hu : U G rX m) {u : ThreadId} (h : (G u).2.Pst) :
    (G u).2.ph = .st ∨ (G u).2.ph = .fin :=
  h.imp hu.setting id

/-! ## Steps that keep the threads' places -/

/-- A stop keeps `U`: it reads no current thread. -/
theorem atStop (t : ThreadId) (hu : U G rX m) : U G rX { m with current := t } :=
  ⟨hu.shape, hu.rest, hu.blk, (hu.ev.fields_native (m' := { m with current := t })
      rfl rfl rfl rfl (fun _ => VClock.le_refl _)).1,
    hu.einv.frame (t := t) (fun _ _ => rfl) rfl rfl rfl rfl (fun _ => VClock.le_refl _)
      (Nat.le_refl _) id id hu.einv.fresh rfl rfl, hu.facts, hu.q⟩

/-- **`U` after a step that keeps the threads' places and the event's writes**, given the fields
that read the memory. -/
theorem congrX (hu : U G rX m) (hX : ∀ u, (G' u).2 = (G u).2) (hhE : EV.hist m' = EV.hist m)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hth : m'.threads = m.threads) (rest : st.Rest rX' m') (blk : st.BlkOk m')
    (ev : EV.Ok m' (fun u => ELive (G u))) (einv : E.Inv L G' m')
    (q : ∀ w ∈ m'.waiters, w.2 = L.key m' ∨ w.2 = EV.key m') : U G' rX' m' := by
  have hY : (fun u => (G' u).2) = fun u => (G u).2 := funext hX
  refine ⟨?_, rest, blk, ev.anti fun u h => (ELive_snd (hX u)).mp h, einv, ?_, q⟩
  · rw [hY]; unfold Shape at *; rw [hth]; exact hu.shape
  · rw [hY, hhE]; exact hu.facts.mono hclk

end U

theorem ev_notL {l : Zig.Loc} (h : EV.In l) : ¬ L.In l := fun ⟨_, _, h3⟩ => by
  have h3' : l.2 < 4 := h3.1
  have : 4 ≤ l.2 := h.2.1
  omega

/-- **A step of the lock's code keeps `U`** (`FLock.Fits.stable`). -/
theorem stable (G : ThreadId → Gh) (rX : Res) (m m' : Mem) (t : ThreadId) (p : LPh) (h : Res)
    (hok : ok (G t)) (_ : (L.ph (G t)).next p = true) (_ : L.Inv G rX m) (hu : U G rX m)
    (hs : L.Step t m m')
    (_ : L.ph (G t) = .holds → p ≠ .holds → L.Before m' (m.clocks[t]!))
    (_ : L.Transfer G rX m m' t p h) : U (upd G t (L.set (G t) p h)) rX m' := by
  obtain ⟨hwE, hhE⟩ := hu.ev.lockStep hs apE
  refine hu.congrX (fun u => congrFun (FLock.snd_set G t p h) u) hhE hs.clocks hs.threads
    (hu.rest.congr fun l hl => hs.heap (ev_notL hl)) (hu.blk.lstep rfl hs) hwE
    (hu.einv.lstep hu.ev apE (evKey_ne m) hok.1 (fun _ _ _ => rfl) (fun _ _ _ => Iff.rfl)
      (fun _ _ _ => Iff.rfl) hs) fun w hw => ?_
  rw [hs.key, hu.ev.key_of_addrs hs.addrs]
  by_cases hl : w.2 = L.key m
  · exact .inl hl
  · exact hu.q w ((hs.waiters_mem w hl).mp hw)

/-- The event's bytes are live. -/
theorem box_live {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U G rX m) {l : Zig.Loc}
    (hl : EV.In l) : m.heap l ≠ none := by
  obtain ⟨b, x⟩ := l
  obtain ⟨h1, -, h2⟩ := hl
  simp only [EV] at h1 h2; subst h1
  obtain ⟨blk, hb, hlv, hs, hk⟩ := hu.blk
  rw [StructLo.heap_blk (b := StructSite.b) hb hlv hk (by rw [hs]; show x < 12; omega)]; nofun

/-- The frame of a step on a part with the mutex's word and the rest has the event's bytes. -/
theorem frame_box {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U G rX m) {l : Zig.Loc}
    (hl : EV.In l) : (rsum (L.wordR m) rX).heap.erase l ≠ none :=
  StructLo.frame_rest (StructLo.rest_W hu.rest (fun _ => box_live hu) hl)

/-- **A native framed step of thread `t` on its own part** (a tick, a step of a sync object's code
on its own stack block, the holder's step on the value) keeps `U` at the same places. -/
theorem U_own {G G'' : ThreadId → Gh} {rX : Res} {m m' : Mem} {t : ThreadId} {g : Gh}
    (hu : U G rX m) (hs : FStepIn (rsum (L.wordR m) rX).heap.erase m m') (hL : L.Inv G'' rX m')
    (hX : g.2 = (G t).2) (hph : g.1.ph = (G t).1.ph) : U (upd G t g) rX m' := by
  have hX' : ∀ u, (upd G t g u).2 = (G u).2 := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self, hX]
    · rw [upd_ne _ _ e]
  have hcs : ∀ l, EV.In l → m'.heap l = m.heap l := StructLo.cells_same hu.blk hL hu.rest
  have hcov : ∀ l, EV.In l → (rsum (L.wordR m) rX).heap.erase l ≠ none := fun l hl => frame_box hu hl
  have hnE : ∀ l, EV.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm :=
    fun l hl => by rw [hcs l hl]
  have hhE := Word.hist_fstep hu.ev hs hcov hnE
  have hkE : EV.key m' = EV.key m := hu.ev.key_of_addrs hs.addrs
  obtain ⟨blk₀, hb₀, -⟩ := hu.blk
  have hkL : L.key m' = L.key m := L.key_of_addrs hs.addrs hb₀
  exact hu.congrX hX' hhE hs.clock hs.threads (hu.rest.congr hcs) (StructLo.blk_of hL hu.rest)
    (hu.ev.fstep hs hcov hnE)
    (hu.einv.frame (fun u hu => upd_ne _ _ hu) (by rw [upd_self]; exact congrArg (·.e) hX)
      (by rw [upd_self]; exact hph) hhE hs.waiters hs.clock (Nat.le_of_eq (by rw [hs.threads]))
      (fun h => by rw [upd_self]; show g.2.ph.isMain = true; rw [hX]; exact h)
      (fun h => by rw [upd_self]; show g.2.ph = .st; rw [hX]; exact h)
      (hu.einv.fresh.fstep hs (fun x h1 h2 => hcov _ ⟨rfl, h1, h2⟩)
        (fun i l hl => (hu.ev.loc i l hl).1)) hkE hkL
      (.inr fun h => .inl ((Live_snd hX).mp (by rwa [upd_self] at h))))
    (fun w hw => by rw [hs.waiters] at hw; rw [hkL, hkE]; exact hu.q w hw)

/-! ## A step of the event's code -/

/-- A setter stays a setter. -/
theorem next_set {g : Gh} {t : ThreadId} {p : EPh} {m m' : Mem} (hN : E.Next t g p m m')
    (h : g.2.e.Setting) : p.Setting := by
  rcases hN with ⟨-, hn⟩ | ⟨_, _, -, ⟨-, -, h0, -⟩ | ⟨-, -, -, h0, -⟩⟩ | ⟨-, h0, -⟩
  · have hn' : EPh.Next g.2.e p (E.IsSet m) := hn
    rcases h with h | h <;> rw [h] at hn' <;> simp only [EPh.Next] at hn'
    · exact hn'
    · exact .inr hn'
  all_goals
    have h0' : g.2.e = _ := h0
    rcases h with h | h <;> rw [h] at h0' <;> cases h0'

/-- **The rounds after a step of the event's code**: a waiter's `waiting` and a reset are `main`'s, an
`is_set` write is by the round's task, which had not set before. -/
theorem Facts.estep {G G' : ThreadId → Gh} {rX : Res} {m m' : Mem} {t : ThreadId} {p : EPh}
    (hu : U G rX m) (hGt : (G' t).2 = { (G t).2 with e := p }) (hG : ∀ u, u ≠ t → G' u = G u)
    (hI : E.Inv L G' m') (hN : E.Next t (G t) p m m')
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) :
    Facts (fun u => (G' u).2) (EV.hist m') m'.clocks := by
  have hph : ∀ u, (G' u).2.ph = (G u).2.ph := fun u => by
    by_cases e : u = t
    · subst e; rw [hGt]
    · rw [hG u e]
  have hsh : Shape (fun u => (G u).2) m := hu.shape
  have hf := hu.facts
  have hpos := FEvent.hist_pos hu.ev
  -- a task that has set stays so
  have hps : ∀ u, (G u).2.Pst → (G' u).2.Pst := fun u h => by
    rcases h with h | h
    · left
      by_cases e : u = t
      · subst e; rw [hGt]; exact next_set hN h
      · rw [hG u e]; exact h
    · right; rw [hph u]; exact h
  have d1' : (G' 0).2.ph.d1 = true → (G' 1).2.Pst := fun h => hps 1 (hf.d1 (by rw [hph 0] at h; exact h))
  have d2' : (G' 0).2.ph.d2 = true → (G' 2).2.Pst := fun h => hps 2 (hf.d2 (by rw [hph 0] at h; exact h))
  have hbr := FEvent.hist_pos hu.ev
  rcases hN with ⟨hh, hn⟩ | ⟨ord, v, hh, ⟨rfl, hw, h0, rfl⟩ | ⟨rfl, hsx, hrel, h0, hS⟩⟩ |
      ⟨hrx, h0, rfl, hlast, ord, hh⟩
  · -- no write
    replace hh : EV.hist m' = EV.hist m := hh
    rw [hh]
    refine ⟨fun u h => (hf.zl u (by rw [hph u] at h; exact h)).trans (hclk u), hf.one, fun h => ?_,
      d1', d2', fun h => VClock.le_trans (hf.nw (by rw [hph 0] at h; exact h)) (hclk 0)⟩
    rw [hph 0] at h ⊢
    refine (hf.iss h).trans ⟨hps _, fun hp => ?_⟩
    by_cases e : (G 0).2.ph.cur = t
    · rcases hp with hp | hp
      · rw [e, hGt] at hp
        have hn' : EPh.Next (G t).2.e p (E.IsSet m) := hn
        have hp' : p.Setting := hp
        show (G (G 0).2.ph.cur).2.Pst
        cases he : (G t).2.e <;> rw [he] at hn'
        · refine (hf.iss h).mp ?_
          rcases hp' with rfl | rfl
          · exact hn'.elim
          · exact hn'
        · rcases hp' with rfl | rfl <;> exact hn'.elim
        · rcases hp' with rfl | rfl <;> exact hn'.elim
        · rw [e]; exact .inl (.inl he)
        · rw [e]; exact .inl (.inr he)
      · rw [hph] at hp; exact .inr hp
    · rwa [hG _ e] at hp
  · -- `main`'s `waiting`
    replace hh : EV.hist m' = (EV.hist m).push
      (Word.rmwEnt m' t ord (EV.hist m)[(EV.hist m).size - 1]! (1 : BitVec 32)) := hh
    have ht : t = 0 := hsh.main hw
    subst ht
    have hx : (Word.rmwEnt m' 0 ord (EV.hist m)[(EV.hist m).size - 1]! (1 : BitVec 32)).Val
        (1 : BitVec 32) := FEvent.rmwEnt_val
    have hx0 : ∀ {b : BitVec 32}, b ≠ 1 → ¬ (Word.rmwEnt m' 0 ord
        (EV.hist m)[(EV.hist m).size - 1]! (1 : BitVec 32)).Val b :=
      fun hb h => hb (FEvent.val_eq h hx)
    have hold : ∀ j < (EV.hist m).size, FEvent.Cur (EV.hist m') j →
        ¬ (EV.hist m)[j]!.Val (2 : BitVec 32) := fun j hj hc h2 => by
      have := hI.mono j (EV.hist m).size 2 1 hc (by omega)
        (by show _ < (EV.hist m').size; rw [hh]; simp)
        (by show ((EV.hist m')[j]!).Val _; rw [hh, Word.get_push_lt hj]; exact h2)
        (by show ((EV.hist m')[(EV.hist m).size]!).Val _; rw [hh, Word.get_push_eq]; exact hx)
      exact absurd this (by decide)
    have hlst : (EV.hist m')[(EV.hist m').size - 1]! =
        Word.rmwEnt m' 0 ord (EV.hist m)[(EV.hist m).size - 1]! (1 : BitVec 32) := by
      rw [hh, Array.size_push, Nat.add_sub_cancel, Word.get_push_eq]
    refine ⟨fun u h => ?_, fun j hj hc h2 => ?_, fun h => ?_, d1', d2', fun _ => ?_⟩
    · rw [hh]
      exact ((hf.zl u (by rw [hph u] at h; exact h)).trans (hclk u)).push
        fun h => absurd h (hx0 (by decide))
    · by_cases hj' : j < (EV.hist m).size
      · refine absurd ?_ (hold j hj' hc)
        rwa [hh, Word.get_push_lt hj'] at h2
      · rw [hh, Array.size_push] at hj ⊢; omega
    · rw [hlst]
      refine iff_of_false (hx0 (by decide)) fun hp => ?_
      rw [hph 0] at h hp
      rw [hG _ (Ph.cur_ne _)] at hp
      refine hold ((EV.hist m).size - 1) (by omega) ?_ ((hf.iss h).mpr hp)
      rw [hh]; exact FEvent.Cur.last.push (hx0 (by decide))
    · rw [hlst]; exact VClock.le_refl _
  · -- the round's task sets the event
    replace hh : EV.hist m' = (EV.hist m).push
      (Word.rmwEnt m' t ord (EV.hist m)[(EV.hist m).size - 1]! (2 : BitVec 32)) := hh
    have hst : (G t).2.ph = .st := hsx
    have he0 : (G t).2.e = .out := h0
    have hnp : ¬ (G t).2.Pst := by
      rintro (h | h)
      · rw [he0] at h; rcases h with h | h <;> cases h
      · rw [hst] at h; cases h
    have hcur : (G 0).2.ph ≠ .rs ∧ (G 0).2.ph.cur = t := by
      rcases hsh.task (u := t) (by show (G t).2.ph.isTask = true; rw [hst]; rfl) with rfl | rfl
      · have : (G 0).2.ph.d1 = false := Bool.eq_false_iff.mpr fun h => hnp (hf.d1 h)
        revert this; unfold Ph.cur; cases (G 0).2.ph <;> decide
      · have : (G 0).2.ph.late = true :=
          hsh.late (by show (G 2).2.ph.isTask = true; rw [hst]; rfl)
        revert this; unfold Ph.cur; cases (G 0).2.ph <;> decide
    have hns : ¬ (EV.hist m)[(EV.hist m).size - 1]!.Val (2 : BitVec 32) := fun h =>
      hnp (hcur.2 ▸ (hf.iss hcur.1).mp h)
    have hlst : (EV.hist m')[(EV.hist m').size - 1]! =
        Word.rmwEnt m' t ord (EV.hist m)[(EV.hist m).size - 1]! (2 : BitVec 32) := by
      rw [hh, Array.size_push, Nat.add_sub_cancel, Word.get_push_eq]
    refine ⟨fun u h => ?_, fun j hj hc h2 => ?_, fun _ => ?_, d1', d2', fun h => ?_⟩
    · rw [hh]
      exact ((hf.zl u (by rw [hph u] at h; exact h)).trans (hclk u)).push
        fun h => absurd (FEvent.val_eq h FEvent.rmwEnt_val) (by decide)
    · by_cases hj' : j < (EV.hist m).size
      · rw [hh] at hc h2
        rw [Word.get_push_lt hj'] at h2
        exact absurd (hu.einv.isSet_of hj' hc.of_push h2) hns
      · rw [hh, Array.size_push] at hj ⊢; omega
    · rw [hlst]
      refine iff_of_true FEvent.rmwEnt_val ?_
      rw [hph 0, hcur.2, hGt]; exact .inl hS
    · exfalso
      rw [hph 0] at h
      have hs : (G 0).2.ph = .s1 ∨ (G 0).2.ph = .s2 := by
        have hr := hcur.1
        revert h hr; cases (G 0).2.ph <;> decide
      have hc := hcur.2
      rcases hs with hs | hs <;> rw [hs] at hc
      · exact hnp (hc ▸ hf.d1 (by show (G 0).2.ph.d1 = true; rw [hs]; rfl))
      · exact hnp (hc ▸ hf.d2 (by show (G 0).2.ph.d2 = true; rw [hs]; rfl))
  · -- `main`'s reset
    replace hh : EV.hist m' = (EV.hist m).push (Word.storeEnt m' t ord (0 : BitVec 32)) := hh
    have hrs : (G t).2.ph = .rs := hrx
    have ht : t = 0 := hsh.main (by show (G t).2.ph.isMain = true; rw [hrs]; rfl)
    subst ht
    have hlst : (EV.hist m')[(EV.hist m').size - 1]! = Word.storeEnt m' 0 ord (0 : BitVec 32) := by
      rw [hh, Array.size_push, Nat.add_sub_cancel, Word.get_push_eq]
    refine ⟨fun u h => ?_, fun j hj hc _ => ?_, fun h => absurd ((hph 0).trans hrs) h, d1', d2',
      fun _ => by rw [hlst]; exact VClock.le_refl _⟩
    · exfalso
      rw [hph u] at h
      rcases hsh.task (Ph.early_task h) with rfl | rfl
      · rcases hu.pst (hf.d1 (by show (G 0).2.ph.d1 = true; rw [hrs]; rfl)) with h' | h' <;>
          rw [h'] at h <;> cases h
      · have := hsh.late (Ph.early_task h)
        rw [hrs] at this; cases this
    · rw [hh] at hc
      have := hc.push_unset (Word.storeEnt_val EV)
      rw [hh, Array.size_push] at hj ⊢; omega

/-- **A step of the event's code keeps `U`** (`FLock.Fits.kstep` of `FEvent.prim`). -/
theorem estep (G : ThreadId → Gh) (rY : Res) (m m' : Mem) (t : ThreadId) (p : EPh) (q : LPh)
    (hu : U G (rsum (EV.cellsR m) rY) m) (hY : ∀ l, EV.In l → rY.heap l = none)
    (hs : E.MStep (E.Resets t G) t m m') (hN : E.Next t (G t) p m m') (hwL : L.WInv (L.pl G) m)
    (hI : E.Inv L (upd G t (L.set (E.set (G t) p) q rnil)) m') :
    U (upd G t (L.set (E.set (G t) p) q rnil)) (rsum (EV.cellsR m') rY) m' := by
  have hG : ∀ u, u ≠ t → upd G t (L.set (E.set (G t) p) q rnil) u = G u := fun u h => upd_ne _ _ h
  have hXt : (upd G t (L.set (E.set (G t) p) q rnil) t).2 = { (G t).2 with e := p } := by
    rw [upd_self]; rfl
  have hsh : Shape (fun u => (G u).2) m := hu.shape
  obtain ⟨hwE, -⟩ := hs.word hu.ev (fun h u hl => by
    have hrs : (G t).2.ph = .rs := h.1
    have ht : t = 0 := hsh.main (by show (G t).2.ph.isMain = true; rw [hrs]; rfl)
    subst ht
    rcases hl with hl | hl
    · exfalso
      rcases hsh.task (Ph.early_task hl) with rfl | rfl
      · rcases hu.pst (hu.facts.d1 (by show (G 0).2.ph.d1 = true; rw [hrs]; rfl)) with h' | h' <;>
          rw [h'] at hl <;> cases hl
      · have := hsh.late (Ph.early_task hl)
        rw [hrs] at this; cases this
    · exact h.2 u hl) (.inl rfl)
  have hEt : E.ph (upd G t (L.set (E.set (G t) p) q rnil) t) = p := by rw [upd_self]; rfl
  refine ⟨hsh.congr hs.threads (fun u => ?_) (fun u => ?_) fun u hu0 => ?_,
    StructLo.Rest.step (fun _ h => h) hu.rest rfl hY (fun l _ hw => hs.cells hw),
    hu.blk.of_block fun _ _ hb => hs.block hb, hwE.anti fun u h => ?_, hI,
    Facts.estep hu hXt hG hI hN hs.clocks, fun w hw => ?_⟩
  · by_cases e : u = t
    · subst e; rw [hXt]
    · rw [hG u e]
  · by_cases e : u = t
    · subst e; rw [hXt]
    · rw [hG u e]
  · -- a thread without a place stays out of the event's code
    by_cases e : u = t
    · subst e
      have hp : p = .out := by
        have hwx : p.Waiting → (G u).2.ph.isMain = true := fun hp => by
          have : (upd G u (L.set (E.set (G u) p) q rnil) u).2.ph.isMain = true :=
            hI.wx u (by rw [hEt]; exact hp)
          rwa [hXt] at this
        have hsx : p.Setting → (G u).2.ph = .st := fun hp => by
          have : (upd G u (L.set (E.set (G u) p) q rnil) u).2.ph = .st :=
            hI.sx u (by rw [hEt]; exact hp)
          rwa [hXt] at this
        rw [hu0] at hwx hsx
        cases p with
        | out => rfl
        | w0 => cases hwx (.inl rfl)
        | w1 => cases hwx (.inr rfl)
        | sw => cases hsx (.inl rfl)
        | sd => cases hsx (.inr rfl)
      rw [hXt, hu0, hp]
    · rw [hG u e]; exact hu0
  · by_cases e : u = t
    · subst e
      rw [upd_self] at h
      rcases h with h | ⟨hr, hn⟩
      · exact .inl h
      · exact .inr ⟨hr, fun hS => hn (next_set hN hS)⟩
    · rwa [hG u e] at h
  · have hkE : EV.key m' = EV.key m := hs.key
    have hkL : L.key m' = L.key m := hwL.blk.key_of_addrs hs.addrs
    rw [hkE, hkL]
    rcases hs.waiters hw with h' | rfl
    · exact hu.q w h'
    · exact .inr rfl

/-! ## The laws of the lock and the event -/

/-- **A native step of `t` on its own part** (the second step of `FPrim.ofWords`) keeps `U`. -/
theorem U_own_native {G : ThreadId → Gh} {rY : Res} {m m' : Mem} {t : ThreadId} {r : Res}
    (hu : U G (rsum (EV.cellsR m) rY) m) (hY : ∀ l, EV.In l → rY.heap l = none)
    (hs : FStepIn (rsum (L.wordR m) (rsum (EV.cellsR m) rY)).heap.erase m m')
    (hcW : ∀ l, EV.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm)
    (hh : EV.hist m' = EV.hist m)
    (hL : L.Inv (upd G t (L.setPart (G t) r)) (rsum (EV.cellsR m') rY) m') :
    U (upd G t (L.setPart (G t) r)) (rsum (EV.cellsR m') rY) m' := by
  have hX' : ∀ u, (upd G t (L.setPart (G t) r) u).2 = (G u).2 := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self]; rfl
    · rw [upd_ne _ _ e]
  obtain ⟨hbk', hcs⟩ := hu.rest.word_cells hu.blk hL
  have hcov : ∀ l, EV.In l → (rsum (L.wordR m) (rsum (EV.cellsR m) rY)).heap.erase l ≠ none :=
    fun l hl => frame_box hu hl
  have hkE : EV.key m' = EV.key m := hu.ev.key_of_addrs hs.addrs
  obtain ⟨blk₀, hb₀, -⟩ := hu.blk
  have hkL : L.key m' = L.key m := L.key_of_addrs hs.addrs hb₀
  exact hu.congrX hX' hh hs.clock hs.threads
    (StructLo.Rest.step (fun _ h => h) hu.rest rfl hY hcs) hbk' (hu.ev.fstep hs hcov hcW)
    (hu.einv.frame (fun u hu => upd_ne _ _ hu) (by rw [upd_self]; rfl) (by rw [upd_self]; rfl)
      hh hs.waiters hs.clock (Nat.le_of_eq (by rw [hs.threads]))
      (fun h => by rw [upd_self]; exact h) (fun h => by rw [upd_self]; exact h)
      (hu.einv.fresh.fstep hs (fun x h1 h2 => hcov _ ⟨rfl, h1, h2⟩)
        (fun i l hl => (hu.ev.loc i l hl).1)) hkE hkL
      (.inr fun h => .inl (by rw [upd_self] at h; exact h)))
    (fun w hw => by rw [hs.waiters] at hw; rw [hkL, hkE]; exact hu.q w hw)

/-- **A step on the caller's part keeps `U`** (`FLock.PartStep`, `Fits.pstep`). -/
theorem partStable (t : ThreadId) (G : ThreadId → Gh) (rX : Res) (m : Mem)
    (G' : ThreadId → Gh) (m' : Mem) (hs : L.PartStep t G rX m G' m')
    (hu : U G rX m) : ∃ rX', Res.Sim rX' rX ∧ U G' rX' m' := by
  obtain ⟨rY, hrX, hY⟩ := StructLo.Rest.split (fun _ h => h) hu.rest
  subst hrX
  obtain ⟨r, -, -, -, hfs, hG, hcW, -, hh, hi', hsim⟩ := hs.word hu.ev
  subst hG
  exact ⟨_, hsim, U_own_native hu hY hfs.cells hcW hh hi'⟩

/-- **The protocol has the lock**, for the threads that run its code (`ok`). -/
theorem fitsL : L.Fits (FPrim.empty Gh) (proto taskOf) U ok :=
  .ofLock (fun _ _ => Iff.rfl) (fun _ h => h.1) (fun _ h => h.1) (fun _ _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) stable (fun _ _ _ t _ hu => hu.atStop t) partStable
    (.of_R fun _ => .up _)

instance : (proto taskOf).ErrnoStable := fitsL.errnoStable

/-- **The protocol has the event** (the lock's laws as for `fitsL`). -/
theorem fitsE : L.Fits (E.prim L) (proto taskOf) U ok := { fitsL with
  kfin g h := by show g.2.e = _; rw [h.2.2.1]
  kjoins g h := by show g.2.e = _; rw [h.2.2]
  sub _ _ _ hu := ⟨hu.einv, fun _ hW => by
    subst hW
    exact ⟨hu.ev.anti fun _ h => .inr h, StructLo.Rest.split (S := st) (fun _ h => h) hu.rest⟩⟩
  apart _ hW := hW ▸ apE
  lph _ _ := rfl
  lpart _ _ := rfl
  lheld _ _ := rfl
  lR G t p r hr := by
    change R (fun u => (upd G t (E.set (G t) p) u).2) r
    have : (fun u => (upd G t (E.set (G t) p) u).2) =
        fun u => { (G u).2 with e := (if u = t then p else (G u).2.e) } := by
      funext u; unfold upd; split
      · rename_i e; subst e; rfl
      · rfl
    rw [this]; exact hr
  ph_l _ _ _ := rfl
  set_l _ _ _ _ := rfl
  ph_part _ _ := rfl
  set_part _ _ _ := rfl
  role_l _ _ _ _ := Iff.rfl
  role_part _ _ _ := Iff.rfl
  ok_calm _ _ _ h := h.elim
  kstep := by
    intro t G rX m G' rX' m' hs hu
    rcases hs with ⟨W, rY, rfl, rfl, rfl, hY, hI,
      ⟨p, q, h, ⟨-, rfl, hs, hN⟩, hwL, rfl⟩ | ⟨r, -, -, -, hs, hcW, -, hh, hL, rfl⟩⟩
    · exact estep G rY m m' t p q hu hY hs hN hwL hI
    · exact U_own_native hu hY hs.cells hcW hh hL }

end Zig.EventRounds
