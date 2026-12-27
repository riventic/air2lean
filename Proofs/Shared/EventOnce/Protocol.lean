import ZigLean.Sep.Sync.Event
import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Sep.Sync.LockTls
import ZigLean.Conc.Share

/-!
# The protocol of a client `once`: one event, one round, no mutex

`main` stores a `Box` that is an event and nothing else (at `sPtr`, 4 bytes), spawns a task that sets the
event, waits for it, reads whether it is set, and joins the task. This file is the protocol, as a client of
the contract of the event (`EventImpl`).

- **No lock**: the threads share no mutex, so the protocol's lock is the one without a word
  (`FLock.noWord`): it asks for no bytes, nobody runs its code (`ok` is `False`), and it protects nothing.
- **Ghost values** (`Gh = FLG × X`): the thread's part and `X`: the thread's place (`Ph`), its place in
  the event's code (`e`) and its instances of the program's `threadlocal` globals (`tls`), which its
  record lists (`Shape`).
- **The event** `E`: `main` may wait (`wx`), the task before its `set` may set (`sx`), and nobody resets
  it. The word is in the protocol's rest (`st.Rest`).
- **The round** (`Facts`): the newest write is `is_set` exactly when the task has set (`iss`). `main` at
  `s` has seen that: its wait returned (`dn`). `main` at `w` has not waited yet, or its wait ended without
  the event, and it knows nothing about it.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace Zig.EventOnce

/-- Where a thread is in the program. -/
inductive Ph where
  | none
  /-- `main` before its spawn. -/
  | pre
  /-- `main` after its spawn, without a wait that returned. -/
  | w
  /-- `main` after a wait that returned. -/
  | s
  /-- The task before (or in) its `set`. -/
  | st
  /-- `main` in its join. -/
  | j
  /-- The task after its `set`. -/
  | fin
  deriving DecidableEq

namespace Ph

def isMain : Ph → Bool
  | .pre | .w | .s | .j => true
  | _ => false

def isTask : Ph → Bool
  | .st | .fin => true
  | _ => false

/-- `main` after its spawn. -/
def run : Ph → Bool
  | .w | .s | .j => true
  | _ => false

/-- The task's joiner while `main` is there: `main` from its join call on. -/
def joiner : Ph → Option ThreadId
  | .j => some 0
  | _ => Option.none

theorem main_task {p : Ph} (h1 : p.isMain = true) (h2 : p.isTask = true) : False := by
  cases p <;> simp [isMain, isTask] at h1 h2

theorem run_main {p : Ph} (h : p.run = true) : p.isMain = true := by
  cases p <;> simp [run, isMain] at h ⊢

end Ph

/-- A thread's ghost value next to its part (module doc). -/
structure X where
  ph : Ph := .none
  e : EPh := .out
  /-- The task's instances of the program's `threadlocal` globals, which its record lists. -/
  tls : Array (BlockId × BlockId) := #[]

abbrev Gh := FLG × X

/-- The task has set the event (it may still be at its wake). -/
def X.Pst (x : X) : Prop := x.e.Setting ∨ x.ph = .fin

section Shape

variable [TlsSite]

/-- The threads: `main`, and the task after the spawn, not joined. Each record lists its thread's
`threadlocal` instances: `main`'s are the program's (`TlsSite.tls`). -/
def Shape (Y : ThreadId → X) (m : Mem) : Prop :=
  m.threads[0]? = some { spawner := 0, joined := true, tls := TlsSite.tls } ∧ (Y 0).ph.isMain ∧
  (∀ u, 2 ≤ u → Y u = {}) ∧
  ((m.threads.size = 1 ∧ (Y 0).ph = .pre ∧ Y 1 = {}) ∨
   (m.threads.size = 2 ∧ (Y 0).ph.run ∧
     m.threads[1]? =
       some { spawner := 0, joined := false, joiner := (Y 0).ph.joiner, tls := (Y 1).tls } ∧
     (Y 1).ph.isTask))

namespace Shape

variable {Y : ThreadId → X} {m : Mem}

/-- A thread with a place is one of the two. -/
theorem lt (h : Shape Y m) {u : ThreadId} (hu : (Y u).ph ≠ .none) : u = 0 ∨ u = 1 := by
  have : ¬ 2 ≤ u := fun h2 => hu (by rw [h.2.2.1 u h2])
  unfold ThreadId at *; omega

theorem main (h : Shape Y m) {u : ThreadId} (hu : (Y u).ph.isMain = true) : u = 0 := by
  rcases h.lt (fun e => by rw [e] at hu; cases hu) with e | rfl
  · exact e
  · rcases h.2.2.2 with ⟨-, -, a⟩ | ⟨-, -, -, a⟩
    · rw [a] at hu; cases hu
    · exact (Ph.main_task hu a).elim

theorem task (h : Shape Y m) {u : ThreadId} (hu : (Y u).ph.isTask = true) : u = 1 := by
  rcases h.lt (fun e => by rw [e] at hu; cases hu) with rfl | e
  · exact (Ph.main_task h.2.1 hu).elim
  · exact e

/-- `main` at a place after its spawn: the threads are the shape's second case. -/
theorem two (h : Shape Y m) (hr : (Y 0).ph.run = true) : m.threads.size = 2 ∧
    m.threads[1]? =
       some { spawner := 0, joined := false, joiner := (Y 0).ph.joiner, tls := (Y 1).tls } ∧
    (Y 1).ph.isTask = true := by
  rcases h.2.2.2 with ⟨-, a, -⟩ | ⟨a, -, b, c⟩
  · rw [a] at hr; cases hr
  · exact ⟨a, b, c⟩

theorem congr {Y' : ThreadId → X} {m' : Mem} (h : Shape Y m) (hth : m'.threads = m.threads)
    (hp : ∀ u, (Y' u).ph = (Y u).ph) (ht : ∀ u, (Y' u).tls = (Y u).tls)
    (he : ∀ u, Y u = {} → Y' u = {}) : Shape Y' m' := by
  obtain ⟨h0, hm, h2, hc⟩ := h
  refine ⟨by rw [hth]; exact h0, by rw [hp]; exact hm, fun u hu => he u (h2 u hu), ?_⟩
  rw [hth, hp 0, hp 1, ht 1]
  exact hc.imp (fun ⟨a, b, c⟩ => ⟨a, b, he 1 c⟩) id

/-- The task moves to another of its places, with the same `threadlocal` instances. -/
theorem updTask {t : ThreadId} {x : X} (h : Shape Y m) (ht : (Y t).ph.isTask = true)
    (hx : x.ph.isTask = true) (htl : x.tls = (Y t).tls) : Shape (upd Y t x) m := by
  obtain rfl := h.task ht
  obtain ⟨h0, hm, h2, hc⟩ := h
  have e0 : upd Y 1 x 0 = Y 0 := upd_ne _ _ (by decide)
  refine ⟨h0, by rw [e0]; exact hm, fun u hu => ?_, ?_⟩
  · rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact h2 u hu
  · rw [e0, upd_self, htl]
    rcases hc with ⟨-, -, c⟩ | ⟨a, b, c, -⟩
    · rw [c] at ht; cases ht
    · exact .inr ⟨a, b, c, hx⟩

/-- `main` moves to another place after its spawn. The move may be its join call. -/
theorem updMain {x : X} {m' : Mem} (h : Shape Y m) (h0 : (Y 0).ph.run = true)
    (hx : x.ph.run = true) (hj : JoinCall 1 (Y 0).ph.joiner x.ph.joiner m m') :
    Shape (upd Y 0 x) m' := by
  obtain ⟨a, b, c⟩ := h.two h0
  have e1 : upd Y 0 x 1 = Y 1 := upd_ne _ _ (by decide)
  refine ⟨(hj.ne (by decide)).trans h.1, by rw [upd_self]; exact Ph.run_main hx, fun u hu => ?_,
    .inr ?_⟩
  · rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact h.2.2.1 u hu
  · rw [e1, upd_self]; exact ⟨hj.size.trans a, hx, hj.row b, c⟩

/-- The record of the task lists its instances. -/
theorem tls_task (h : Shape Y m) {t : ThreadId} (ht : (Y t).ph.isTask = true) :
    m.tlsOf t = (Y t).tls := by
  obtain rfl := h.task ht
  unfold Mem.tlsOf
  rcases h.2.2.2 with ⟨-, -, a⟩ | ⟨-, -, a, -⟩
  · rw [a] at ht; cases ht
  · rw [a]; rfl

/-- **The task's start registers its instances** (`tlsEnter`). -/
theorem setTls (h : Shape Y m) {t : ThreadId} (ht : (Y t).ph.isTask = true)
    (ids : Array (BlockId × BlockId)) :
    Shape (upd Y t { Y t with tls := ids }) (m.setTls t ids) := by
  obtain rfl := h.task ht
  have hrec : ∀ i, (m.setTls 1 ids).threads[i]? =
      if 1 = i then (m.threads[i]?).map ({ · with tls := ids }) else m.threads[i]? := fun i => by
    simp only [Mem.setTls, Array.getElem?_modify]
  obtain ⟨h0, hm, h2, hc⟩ := h
  unfold Shape
  simp only [hrec, Mem.setTls_threads_size]
  rw [show upd Y 1 { Y 1 with tls := ids } 0 = Y 0 from upd_ne _ _ (by decide), upd_self]
  refine ⟨h0, hm, fun u hu => ?_, ?_⟩
  · rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact h2 u hu
  · rcases hc with ⟨-, -, c⟩ | ⟨a, b, c, d⟩
    · rw [c] at ht; cases ht
    · exact .inr ⟨a, b, by rw [c]; rfl, d⟩

end Shape

end Shape

/-! ## The round -/

/-- **The event's round**, for the threads' places `Y`, the word's writes `h` and the clocks `c`
(module doc). -/
structure Facts (Y : ThreadId → X) (h : Array Word.Entry) (c : Array VClock) : Prop where
  /-- An `is_set` write is the newest write. -/
  one : ∀ j < h.size, FEvent.Cur h j → h[j]!.Val (2 : BitVec 32) → j = h.size - 1
  /-- The event is set exactly when the task has set it. -/
  iss : h[h.size - 1]!.Val (2 : BitVec 32) ↔ (Y 1).Pst
  /-- After a wait that returned, the event is set, and that happened before `main`. -/
  dn : (Y 0).ph = .s → h[h.size - 1]!.Val (2 : BitVec 32) ∧
    VClock.le h[h.size - 1]!.clock (c[0]!) = true

theorem Facts.mono {Y : ThreadId → X} {h : Array Word.Entry} {c c' : Array VClock}
    (f : Facts Y h c) (hc : ∀ u : ThreadId, VClock.le (c[u]!) (c'[u]!) = true) : Facts Y h c' :=
  ⟨f.one, f.iss, fun hs => ⟨(f.dn hs).1, VClock.le_trans (f.dn hs).2 (hc 0)⟩⟩

/-! ## The event, at the program's site -/

variable [TlsSite]

/-- The lock without a word: the threads share no mutex. -/
abbrev L : FLock Gh := FLock.noWord X

/-- The event's state: the `Box`. -/
def EV : Word 32 4 := { b := StructSite.b, o := 0 }

/-- The event: its place is `X.e`; `main` may wait, the task at `st` may set. -/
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

theorem oneShot : E.OneShot := fun _ => id

/-- The event's live set reads only the places next to the part. -/
theorem Live_snd {g g' : Gh} (h : g'.2 = g.2) : E.Live g' ↔ E.Live g := by
  show ((g'.2.ph.isMain = true ∨ g'.2.ph = .st ∨ False) ∧ ¬ g'.2.e.Setting) ↔
    ((g.2.ph.isMain = true ∨ g.2.ph = .st ∨ False) ∧ ¬ g.2.e.Setting)
  rw [h]

/-- The `Box`'s layout (`StructLo`): 4 bytes, align 4, no `io` prefix, the event's word in the
protocol's rest. -/
def st : StructLo where
  size := 4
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
  ev : EV.Ok m (fun u => E.Live (G u))
  einv : E.Inv L G m
  facts : Facts (fun u => (G u).2) (EV.hist m) m.clocks
  /-- A thread waits only at the event. -/
  q : ∀ w ∈ m.waiters, w.2 = EV.key m

/-- The protocol, in strict mode; `taskOf` reads a task's argument from a spawn target. -/
def proto {Tgt : Type} (taskOf : Tgt → Option Ptr) : Proto Tgt Gh where
  inv G m := ∃ rX, L.Inv G rX m ∧ U G rX m
  init tgt g := taskOf tgt = some sPtr ∧ ∃ rp, plain rp ∧ g = (⟨.out, rp, rnil⟩, { ph := .st })
  fin g := g.1.ph = .gone ∧ g.2.ph = .fin ∧ g.2.e = .out ∧ ∀ l, g.1.part.shared l = none
  strict := true
  joins g := g.1.ph = .out ∧ g.2.ph = .j ∧ g.2.e = .out

variable {Tgt : Type} {taskOf : Tgt → Option Ptr}

/-- **The protocol gives the environment of the event**, from the globals in its rest. -/
theorem gives : (proto taskOf).Gives StructSite.env :=
  fun _ _ ⟨_, hi, hu⟩ => hu.rest.knows hi

/-- The event's word is apart from the lock without a word. -/
theorem apE : EV.ApartL L.toLockWord := .inr (.inr (show 0 + 4 ≤ 2 ^ 64 by decide))

namespace U

variable {G G' : ThreadId → Gh} {rX rX' : Res} {m m' : Mem} {t : ThreadId}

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
    (ev : EV.Ok m' (fun u => E.Live (G u))) (einv : E.Inv L G' m')
    (q : ∀ w ∈ m'.waiters, w.2 = EV.key m') : U G' rX' m' := by
  have hY : (fun u => (G' u).2) = fun u => (G u).2 := funext hX
  refine ⟨?_, rest, blk, ev.anti fun u h => (Live_snd (hX u)).mp h, einv, ?_, q⟩
  · rw [hY]; unfold Shape at *; rw [hth]; exact hu.shape
  · rw [hY, hhE]; exact hu.facts.mono hclk

end U

/-- The event's bytes are live. -/
theorem box_live {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U G rX m) {l : Zig.Loc}
    (hl : EV.In l) : m.heap l ≠ none := by
  obtain ⟨b, x⟩ := l
  obtain ⟨h1, -, h2⟩ := hl
  simp only [EV] at h1 h2; subst h1
  obtain ⟨blk, hb, hlv, hs, hk⟩ := hu.blk
  rw [StructLo.heap_blk (b := StructSite.b) hb hlv hk (by rw [hs]; show x < 4; omega)]; nofun

/-- The frame of a step on a part with the rest has the event's bytes. -/
theorem frame_box {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U G rX m) {l : Zig.Loc}
    (hl : EV.In l) : (rsum (L.wordR m) rX).heap.erase l ≠ none :=
  StructLo.frame_rest (StructLo.rest_W hu.rest (fun _ => box_live hu) hl)

/-! ## A step of the event's code -/

/-- A setter stays a setter. -/
theorem next_set {g : Gh} {t : ThreadId} {p : EPh} {m m' : Mem} (hN : E.Next t g p m m')
    (h : g.2.e.Setting) : p.Setting := by
  rcases hN with ⟨-, hn⟩ | ⟨_, _, -, ⟨-, -, h0, -⟩ | ⟨-, -, -, h0, -⟩⟩ | ⟨hr, -⟩
  · have hn' : EPh.Next g.2.e p (E.IsSet m) := hn
    rcases h with h | h <;> rw [h] at hn' <;> simp only [EPh.Next] at hn'
    · exact hn'
    · exact .inr hn'
  · have h0' : g.2.e = _ := h0
    rcases h with h | h <;> rw [h] at h0' <;> cases h0'
  · have h0' : g.2.e = _ := h0
    rcases h with h | h <;> rw [h] at h0' <;> cases h0'
  · exact hr.elim

/-- **The round after a step of the event's code**: a waiter's `waiting` is `main`'s, and an `is_set`
write is the task's, which had not set before. -/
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
  -- the task that has set stays so
  have hps : (G 1).2.Pst → (G' 1).2.Pst := fun h => by
    rcases h with h | h
    · left
      by_cases e : 1 = t
      · subst e; rw [hGt]; exact next_set hN h
      · rw [hG 1 e]; exact h
    · right; rw [hph 1]; exact h
  rcases hN with ⟨hh, hn⟩ | ⟨ord, v, hh, ⟨rfl, hw, h0, rfl⟩ | ⟨rfl, hsx, hrel, h0, hS⟩⟩ | ⟨hr, -⟩
  · -- no write
    replace hh : EV.hist m' = EV.hist m := hh
    rw [hh]
    refine ⟨hf.one, hf.iss.trans ⟨hps, fun hp => ?_⟩, fun h => ?_⟩
    · by_cases e : 1 = t
      · subst e
        rcases hp with hp | hp
        · rw [hGt] at hp
          have hn' : EPh.Next (G 1).2.e p (E.IsSet m) := hn
          have hp' : p.Setting := hp
          show (G 1).2.Pst
          cases he : (G 1).2.e <;> rw [he] at hn'
          · refine hf.iss.mp ?_
            rcases hp' with rfl | rfl
            · exact hn'.elim
            · exact hn'
          · rcases hp' with rfl | rfl <;> exact hn'.elim
          · rcases hp' with rfl | rfl <;> exact hn'.elim
          · exact .inl (.inl he)
          · exact .inl (.inr he)
        · rw [hph] at hp; exact .inr hp
      · rwa [hG _ e] at hp
    · obtain ⟨h1, h2⟩ := hf.dn (by rw [hph 0] at h; exact h)
      exact ⟨h1, VClock.le_trans h2 (hclk 0)⟩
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
    have hns : ¬ (EV.hist m)[(EV.hist m).size - 1]!.Val (2 : BitVec 32) :=
      hold _ (by omega) (by rw [hh]; exact FEvent.Cur.last.push (hx0 (by decide)))
    have hlst : (EV.hist m')[(EV.hist m').size - 1]! =
        Word.rmwEnt m' 0 ord (EV.hist m)[(EV.hist m).size - 1]! (1 : BitVec 32) := by
      rw [hh, Array.size_push, Nat.add_sub_cancel, Word.get_push_eq]
    refine ⟨fun j hj hc h2 => ?_, ?_, fun h => ?_⟩
    · by_cases hj' : j < (EV.hist m).size
      · refine absurd ?_ (hold j hj' hc)
        rwa [hh, Word.get_push_lt hj'] at h2
      · rw [hh, Array.size_push] at hj ⊢; omega
    · rw [hlst]
      refine iff_of_false (hx0 (by decide)) fun hp => hns (hf.iss.mpr ?_)
      rwa [hG 1 (by decide)] at hp
    · exact absurd (hf.dn (by rw [hph 0] at h; exact h)).1 hns
  · -- the task sets the event
    replace hh : EV.hist m' = (EV.hist m).push
      (Word.rmwEnt m' t ord (EV.hist m)[(EV.hist m).size - 1]! (2 : BitVec 32)) := hh
    have hst : (G t).2.ph = .st := hsx
    have he0 : (G t).2.e = .out := h0
    obtain rfl : t = 1 := hsh.task (by show (G t).2.ph.isTask = true; rw [hst]; rfl)
    have hns : ¬ (EV.hist m)[(EV.hist m).size - 1]!.Val (2 : BitVec 32) := fun h => by
      rcases hf.iss.mp h with (h | h) | h
      · cases he0.symm.trans h
      · cases he0.symm.trans h
      · cases hst.symm.trans h
    have hlst : (EV.hist m')[(EV.hist m').size - 1]! =
        Word.rmwEnt m' 1 ord (EV.hist m)[(EV.hist m).size - 1]! (2 : BitVec 32) := by
      rw [hh, Array.size_push, Nat.add_sub_cancel, Word.get_push_eq]
    refine ⟨fun j hj hc h2 => ?_, ?_, fun h => ?_⟩
    · by_cases hj' : j < (EV.hist m).size
      · rw [hh] at hc h2
        rw [Word.get_push_lt hj'] at h2
        exact absurd (hu.einv.isSet_of hj' hc.of_push h2) hns
      · rw [hh, Array.size_push] at hj ⊢; omega
    · rw [hlst]
      refine iff_of_true FEvent.rmwEnt_val ?_
      show (G' 1).2.Pst
      rw [hGt]; exact .inl hS
    · exact absurd (hf.dn (by rw [hph 0] at h; exact h)).1 hns
  · exact hr.elim

/-- **A step of the event's code keeps `U`** (`FLock.Fits.kstep` of `FEvent.prim`). -/
theorem estep (G : ThreadId → Gh) (rY : Res) (m m' : Mem) (t : ThreadId) (p : EPh) (q : LPh)
    (hu : U G (rsum (EV.cellsR m) rY) m) (hY : ∀ l, EV.In l → rY.heap l = none)
    (hs : E.MStep (E.Resets t G) t m m') (hN : E.Next t (G t) p m m')
    (hI : E.Inv L (upd G t (L.set (E.set (G t) p) q rnil)) m') :
    U (upd G t (L.set (E.set (G t) p) q rnil)) (rsum (EV.cellsR m') rY) m' := by
  have hG : ∀ u, u ≠ t → upd G t (L.set (E.set (G t) p) q rnil) u = G u := fun u h => upd_ne _ _ h
  have hXt : (upd G t (L.set (E.set (G t) p) q rnil) t).2 = { (G t).2 with e := p } := by
    rw [upd_self]; rfl
  obtain ⟨hwE, -⟩ := hs.word hu.ev (fun h _ _ => h.1.elim) (.inl rfl)
  have hEt : E.ph (upd G t (L.set (E.set (G t) p) q rnil) t) = p := by rw [upd_self]; rfl
  refine ⟨hu.shape.congr hs.threads (fun u => ?_) (fun u => ?_) fun u hu0 => ?_,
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
      exact ⟨h.1, fun hS => h.2 (next_set hN hS)⟩
    · rwa [hG u e] at h
  · have hkE : EV.key m' = EV.key m := hs.key
    rw [hkE]
    rcases hs.waiters hw with h' | rfl
    · exact hu.q w h'
    · rfl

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
  exact hu.congrX hX' hh hs.clock hs.threads
    (StructLo.Rest.step (fun _ h => h) hu.rest rfl hY hcs) hbk' (hu.ev.fstep hs hcov hcW)
    (hu.einv.frame (fun u hu => upd_ne _ _ hu) (by rw [upd_self]; rfl) (by rw [upd_self]; rfl)
      hh hs.waiters hs.clock (Nat.le_of_eq (by rw [hs.threads]))
      (fun h => by rw [upd_self]; exact h) (fun h => by rw [upd_self]; exact h)
      (hu.einv.fresh.fstep hs (fun x h1 h2 => hcov _ ⟨rfl, h1, h2⟩)
        (fun i l hl => (hu.ev.loc i l hl).1)) hkE (L.key_noWord FLock.noWord_hasWord m m'))
    (fun w hw => by rw [hs.waiters] at hw; rw [hkE]; exact hu.q w hw)

/-- **A step on the caller's part keeps `U`** (`FLock.PartStep`, `Fits.pstep`). -/
theorem partStable (t : ThreadId) (G : ThreadId → Gh) (rX : Res) (m : Mem)
    (G' : ThreadId → Gh) (m' : Mem) (hs : L.PartStep t G rX m G' m')
    (hu : U G rX m) : ∃ rX', Res.Sim rX' rX ∧ U G' rX' m' := by
  obtain ⟨rY, hrX, hY⟩ := StructLo.Rest.split (fun _ h => h) hu.rest
  subst hrX
  obtain ⟨r, -, -, -, hfs, hG, hcW, -, hh, hi', hsim⟩ := hs.word hu.ev
  subst hG
  exact ⟨_, hsim, U_own_native hu hY hfs.cells hcW hh hi'⟩

/-- **The protocol has the lock without a word**: no thread runs its code. -/
theorem fitsL : L.Fits (FPrim.empty Gh) (proto taskOf) U fun _ => False :=
  .ofLock (fun _ _ => Iff.rfl) (fun _ h => h.1) (fun _ h => h.1) (fun _ _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) (fun _ _ _ _ _ _ _ h => h.elim) (fun _ _ _ t _ hu => hu.atStop t) partStable
    (.of_R fun _ => .emp)

instance : (proto taskOf).ErrnoStable := fitsL.errnoStable

/-- **The protocol has the event.** -/
theorem fitsE : L.Fits (E.prim L) (proto taskOf) U fun _ => False := { fitsL with
  kfin g h := by show g.2.e = _; rw [h.2.2.1]
  kjoins g h := by show g.2.e = _; rw [h.2.2]
  sub _ _ _ hu := ⟨hu.einv, fun _ hW => by
    subst hW
    exact ⟨hu.ev, StructLo.Rest.split (S := st) (fun _ h => h) hu.rest⟩⟩
  apart _ hW := hW ▸ apE
  lph _ _ := rfl
  lpart _ _ := rfl
  lheld _ _ := rfl
  lR _ _ _ _ hr := hr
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
      ⟨p, q, h, ⟨-, rfl, hs, hN⟩, -, rfl⟩ | ⟨r, -, -, -, hs, hcW, -, hh, hL, rfl⟩⟩
    · exact estep G rY m m' t p q hu hY hs hN hI
    · exact U_own_native hu hY hs.cells hcW hh hL }

end Zig.EventOnce
