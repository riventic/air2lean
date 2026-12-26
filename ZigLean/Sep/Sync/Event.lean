import ZigLean.Sep.Sync.IoFutex

/-!
# The futex event, over full-state resources

A futex event (`Io.Event` of 0.16.0 and 0.17.1, `Thread.ResetEvent.FutexImpl` of 0.14.1 and
0.15.2): a `u32` word `W` with the values `unset` 0, `waiting` 1 and `is_set` 2. A waiter does an
acquire `cmpxchg(unset → waiting)` and then, while the word holds `waiting`, a futex wait and an
acquire load; a setter does a release `xchg(is_set)` and wakes every waiter if it read
`waiting`; a reset stores `unset`. This module is the component once for every protocol that has
such an event next to a lock (`FLock.Fits`, the event as a primitive over its word: `FEvent.prim`,
`FPrim.ofWords`), and the rules of the event's ops in generated code; an implementation of a Zig
version walks its code with them (`EventImpl`).

`FEvent γ` is the word and a thread's place in the event's code (`EPh`: `out`, `w0` registered
before its first write, `w1` it saw or wrote `waiting` and may sleep, `sw` a setter that read
`waiting` and has not woken yet, `sd` a setter after its set). `FEvent.Inv` is the event's
invariant: the writes are 0, 1, 2 and never get smaller in a round, the waiter saw a `waiting` write
of the current round (it happened before it), a thread in the futex queue at the word is at `w1`,
the newest write is `waiting` or a setter is at `sw` (no lost wakeup), each `is_set` write is a
release write (its release clock covers its writer's clock), and the release clocks grow along the
writes of a round (each is an RMW of the newest). A protocol keeps the event (`FLock.Fits` with
`E.prim L`): its rest `U` carries the invariant and has the word's cells (`Word.InRest`), and it is
stable under each step of the event's code (`MStep`, with the place change of the stepping thread
and what it writes: `Next`).

**Rounds.** A reset starts a round (`Cur`: the writes from the last `unset` on). It writes only when
the newest write happened before it (`MayReset`), and every reset happened before each thread that
may still use the word (`ResetsLe`, for the threads of `Live`), so no thread reads a write of an
earlier round. A client step that gives a thread a role shows that the resets happened before that
thread. An event that no thread may reset has one round (`OneShot`). A setter of an earlier round
may still be at its wake (`sw`) when the next round starts: its wake is no access to the word, and a
waiter that it wakes too early waits again.

**Setters.** The event's steps write only the waiter's `waiting` (`w0` → `w1`, a thread that may
wait), a setter's release `is_set` (`out` → `sw`/`sd`, a thread that may set) and a reset's `unset`
(at `out`, a thread that may reset); a thread at `sw` or `sd` writes nothing and leaves them only to
`sd` (`EPh.Next`), and `set` returns at `sd` (`EventImpl.set_wp`). So a set orders memory: each set
writes `is_set` at most once (not at all when it finds the event set), as a release write that
carries the setter's clock; a waiter that read an `is_set` write with acquire (`Synced`) has the
writer's clock of the round's first `is_set` write below its own (`Inv.synced_first`).
A protocol tells the setters apart by their ghost values: a thread that may not set (`sx`) does
not write `is_set`, and a thread at `sd` does not write it again until the protocol moves it
out (its own ghost step). Several setters are allowed; a client with several setters that need
their writes ordered before the waiter's reads shows which `is_set` write is the first.
A relaxed set and a set that writes twice make a `WaitGroup` race, and the contract excludes
both (`tests/roadmap/sync-contracts/EventSet.lean`).

**Roles.** `FEvent.wx` are the ghost values of the threads that may wait (the protocol says which
threads those are); the invariant keeps that each waiter and the writer of each `waiting` write
may wait (`Inv.wx`, `Inv.wby`), so a client with one such thread discharges `hone` and `hhb`
from the invariant. `FEvent.sx` are the ghost values of the threads that may set it: a setter (at
`sw` or `sd`, `EPh.Setting`) has one (`Inv.sx`), so a client can tell which threads are in the
setter's code. `FEvent.rx` are those that may reset it (by default none). The roles also make the
word's live set (`FEvent.Live`: a thread with a role, minus a setter that has set): a plain access
to the word (a whole read of the struct) need only be below those threads, and every access to the
word is by one of them (a peek takes a role). A step of the event's code changes the stepping
thread's lock place only for a waiter's sleep (`w1`, `away`), so the event's steps keep the places
of the other components of a protocol.

**Gone setters.** A setter may run the set path after it left the lock's protocol (lock place
`gone`, e.g. a `WaitGroup`'s last `finish` after its `fetchSub`): the set ops take the setter's
existence from its resumption (the scheduler resumes only a thread that exists), not from its lock
place, and a setter at `sw` exists (`Inv.swex`), so the waiter's liveness (`Fits.liveSet`) still
finds it.
**Lock steps.** A thread in the event's code runs no lock code: a client's
`FLock.Fits` `ok` excludes it, and then a lock step keeps the event's invariant
(`Inv.lstep`).

**Scope (one waiter at a time).** A thread enters the wait (`w0`) only when no other thread is
at `w0` or `w1` (`EPh.Waiting`), and after every `waiting` write so far happened before it (`hone`/`hhb` of
`Inv.enter`). Reason: the memory model's facts of a read (`Word.Ok.load`, `Ok.cas`) give the
happens-before floor of the read (`Word.Floor`), not the read-read coherence of `Mem.seen`, and a
full-state frame (`FStepIn`) does not keep `Mem.seen`; so a waiter whose `cmpxchg`
read another waiter's `waiting` without a happens-before edge could not exclude that its next
load reads `unset` (the code's `unreachable`). With one waiter, the waiter's own `waiting`
write (or one that happened before it) is in its floor. Several waiters are a follow-up.
Likewise only the threads with the setter role set the event (`EventImpl.set_wp` takes `E.sx`);
lifting both limits is the same follow-up.
-/

namespace Zig

open Conc Proto

/-- Where a thread is in an event's code (module doc). -/
inductive EPh where
  | out
  /-- A waiter before its first write or read of `waiting`. -/
  | w0
  /-- A waiter that wrote or saw `waiting`: it can sleep at the word. -/
  | w1
  /-- A setter whose `xchg` read `waiting`, before its wake. -/
  | sw
  /-- A setter after its set (its `is_set` write and wake, or its read of `is_set`): it does not
  write the word again (`EPh.Next`). -/
  | sd
  deriving DecidableEq

/-- A waiter's place. -/
def EPh.Waiting (p : EPh) : Prop := p = .w0 ∨ p = .w1

/-- A setter's place. -/
def EPh.Setting (p : EPh) : Prop := p = .sw ∨ p = .sd

/-- A waiter's place is not a setter's. -/
theorem EPh.Waiting.not_setting {p : EPh} (h : p.Waiting) : ¬ p.Setting := by
  rcases h with rfl | rfl <;> rintro (h | h) <;> cases h

/-- **A place change of a step of the event's code that writes nothing** (`s`: the event is
set): a setter at `sw` stays or is done (`sd`; its wake, and the invariant's `q` keeps that no
waiter is lost), a setter at `sd` stays, and only a thread out of the
event's code that finds it set goes to `sd` without its own write; `sw` and the other ways into
`sd` are a setter's `is_set` write (`FEvent.Next`). So a thread writes `is_set` at most once from
`out` before the client moves it out of `sd` (module doc, **Setters**). -/
def EPh.Next : EPh → EPh → Prop → Prop
  | .sw, p, _ => p = .sw ∨ p = .sd
  | .sd, p, _ => p = .sd
  | .out, .sd, s => s
  | _, .sw, _ => False
  | _, .sd, _ => False
  | _, _, _ => True

/-- A place change away from the setter's places and to none of them. -/
theorem EPh.Next.of_ne {a p : EPh} {s : Prop} (ha : a ≠ .sw) (ha' : a ≠ .sd) (hp : p ≠ .sw)
    (hp' : p ≠ .sd) : EPh.Next a p s := by
  cases a <;> cases p <;> first | trivial | contradiction

/-- A futex event (module doc): its word, and a thread's place in its code. -/
structure FEvent (γ : Type) extends FPlace γ EPh where
  W : Word 32 4
  /-- The ghost values of the threads that may wait at the event (the protocol's roles). -/
  wx : γ → Prop
  wx_set : ∀ g p, wx (set g p) ↔ wx g
  /-- The ghost values of the threads that may set the event (the protocol's roles). -/
  sx : γ → Prop
  sx_set : ∀ g p, sx (set g p) ↔ sx g
  /-- The ghost values of the threads that may reset the event. By default none: a one-shot event
  (`FEvent.OneShot`). -/
  rx : γ → Prop := fun _ => False
  rx_set : ∀ g p, rx (set g p) ↔ rx g := by intro _ _; exact Iff.rfl

/-- A protocol's roles at an event: who may wait, set and reset (`FEvent.role`). -/
inductive FEvent.Role where
  | wait
  | set
  | reset

namespace FEvent

/-! ## Rounds

A reset writes `unset` again. The writes from the last `unset` on are the event's current round
(`Cur`): in it the values never get smaller. A thread that every reset happened before
(`ResetsLe`) reads only writes of the current round (`Cur.of_floor`). -/

/-- Write `i` of the history `h` is of the current round: no later write is `unset`. -/
def Cur (h : Array Word.Entry) (i : Nat) : Prop :=
  ∀ k, i < k → k < h.size → ¬ h[k]!.Val (0 : BitVec 32)

/-- Every reset (an `unset` write after the first write) is below the clock `c`. -/
def ResetsLe (h : Array Word.Entry) (c : VClock) : Prop :=
  ∀ k, 0 < k → k < h.size → h[k]!.Val (0 : BitVec 32) → VClock.le h[k]!.clock c = true

theorem Cur.mono {h : Array Word.Entry} {i j : Nat} (hc : Cur h i) (hij : i ≤ j) : Cur h j :=
  fun k hk => hc k (Nat.lt_of_le_of_lt hij hk)

/-- The newest write is of the current round. -/
theorem Cur.last {h : Array Word.Entry} : Cur h (h.size - 1) := fun k h1 h2 => by omega

/-- An old write that is of the current round after a new write was before it. -/
theorem Cur.of_push {h : Array Word.Entry} {x : Word.Entry} {i : Nat} (hc : Cur (h.push x) i) :
    Cur h i := fun k h1 h2 hv => hc k h1 (by simp; omega) (by rwa [Word.get_push_lt h2])

/-- A new write other than `unset` keeps the current round. -/
theorem Cur.push {h : Array Word.Entry} {x : Word.Entry} {i : Nat} (hc : Cur h i)
    (hx : ¬ x.Val (0 : BitVec 32)) : Cur (h.push x) i := fun k h1 h2 hv => by
  rw [Array.size_push] at h2
  rcases (by omega : k < h.size ∨ k = h.size) with h3 | rfl
  · rw [Word.get_push_lt h3] at hv; exact hc k h1 h3 hv
  · rw [Word.get_push_eq] at hv; exact hx hv

/-- A new `unset` write starts a round: it is its only write. -/
theorem Cur.push_unset {h : Array Word.Entry} {x : Word.Entry} {i : Nat} (hc : Cur (h.push x) i)
    (hx : x.Val (0 : BitVec 32)) : h.size ≤ i := Nat.le_of_not_lt fun hi =>
  hc h.size hi (by simp) (by rwa [Word.get_push_eq])

/-- The release clocks grow along the writes of a round (`Inv.relMono`): kept by a write whose
release clock is above the newest one's (an RMW of it, `Word.rmwEnt_relLe`). -/
theorem Cur.relMono_push {h : Array Word.Entry} {x : Word.Entry}
    (hm : ∀ i j, Cur h i → i ≤ j → j < h.size → VClock.le h[i]!.relClock h[j]!.relClock = true)
    (hx : VClock.le h[h.size - 1]!.relClock x.relClock = true) :
    ∀ i j, Cur (h.push x) i → i ≤ j → j < (h.push x).size →
      VClock.le (h.push x)[i]!.relClock (h.push x)[j]!.relClock = true := fun i j hc hij hj => by
  rw [Array.size_push] at hj
  rcases (by omega : j < h.size ∨ j = h.size) with hj' | rfl
  · rw [Word.get_push_lt hj', Word.get_push_lt (by omega)]; exact hm i j hc.of_push hij hj'
  · rw [Word.get_push_eq]
    rcases (by omega : i < h.size ∨ i = h.size) with hi | rfl
    · rw [Word.get_push_lt hi]
      exact VClock.le_trans (hm i (h.size - 1) hc.of_push (by omega) (by omega)) hx
    · rw [Word.get_push_eq]; exact VClock.le_refl _

/-- A history of one round has no reset. -/
theorem Cur.resetsLe {h : Array Word.Entry} {c : VClock} (hc : Cur h 0) : ResetsLe h c :=
  fun k h1 h2 hv => absurd hv (hc k h1 h2)

/-- **A read by a thread that every reset happened before is of the current round.** -/
theorem Cur.of_floor {h : Array Word.Entry} {c : VClock} {j : Nat} (hz : ResetsLe h c)
    (hfl : Word.Floor h c j) : Cur h j := fun k h1 h2 hv => by
  have := hfl k h2 (hz k (by omega) h2 hv)
  omega

theorem ResetsLe.trans {h : Array Word.Entry} {c c' : VClock} (hz : ResetsLe h c)
    (hc : VClock.le c c' = true) : ResetsLe h c' :=
  fun k h1 h2 hv => VClock.le_trans (hz k h1 h2 hv) hc

/-- `ResetsLe` after a new write that is no reset or is below the clock. -/
theorem ResetsLe.push {h : Array Word.Entry} {x : Word.Entry} {c : VClock} (hz : ResetsLe h c)
    (hx : x.Val (0 : BitVec 32) → VClock.le x.clock c = true) : ResetsLe (h.push x) c :=
  fun k h1 h2 hv => by
    rw [Array.size_push] at h2
    rcases (by omega : k < h.size ∨ k = h.size) with h3 | rfl
    · rw [Word.get_push_lt h3] at hv ⊢; exact hz k h1 h3 hv
    · rw [Word.get_push_eq] at hv ⊢; exact hx hv

variable {γ : Type} (E : FEvent γ)

/-- The ghost values of the threads with a role (`FPrim.ofWords`). -/
abbrev role (i : Role) (g : γ) : Prop :=
  match i with
  | .wait => E.wx g
  | .set => E.sx g
  | .reset => E.rx g

/-- A thread with a role. -/
abbrev May (g : γ) : Prop := E.wx g ∨ E.sx g ∨ E.rx g

/-- No thread may reset the event. -/
abbrev OneShot : Prop := ∀ g, ¬ E.rx g

/-- The newest write of the word. -/
abbrev newest (m : Mem) : Word.Entry := (E.W.hist m)[(E.W.hist m).size - 1]!

/-- The event is set: its newest write is `is_set`. -/
def IsSet (m : Mem) : Prop := (E.newest m).Val (2 : BitVec 32)

/-- Thread `t` synchronized with a set of the current round: an `is_set` write of it happened
before `t` (its release clock is below `t`'s clock). An acquire read of `is_set` gives it
(`Synced.of_read`); a waiter that returns has it (`EventImpl.wait_wp`), so what happened before a
set happened before the waiter's next step. -/
def Synced (t : ThreadId) (m : Mem) : Prop :=
  ∃ j < (E.W.hist m).size, Cur (E.W.hist m) j ∧ (E.W.hist m)[j]!.Val (2 : BitVec 32) ∧
    VClock.le (E.W.hist m)[j]!.relClock (m.clocks[t]!) = true

/-- An acquire read of the write `j`, which is `is_set` of the current round (the facts of the
word's rules: the read write, its acquire, the unchanged history): the reader synchronized with a
set. -/
theorem Synced.of_read {E : FEvent γ} {t : ThreadId} {m₁ m' : Mem} {j : Nat} (hj : j < (E.W.hist m₁).size)
    (hcur : Cur (E.W.hist m₁) j) (hv : (E.W.hist m₁)[j]!.Val (2 : BitVec 32))
    (hacq : VClock.le (E.W.hist m₁)[j]!.relClock (m'.clocks[t]!) = true)
    (hh : E.W.hist m' = E.W.hist m₁) : E.Synced t m' :=
  ⟨j, by rw [hh]; exact hj, by rw [hh]; exact hcur, by rw [hh]; exact hv, by rw [hh]; exact hacq⟩

/-- `Synced` after a step that keeps the word's history and the clocks (a waiter's `free` of
its own stack block, `Proto.free_clocks`; a pure step, `Proto.lift_clocks`: `@[fsym_run]` facts). -/
theorem Synced.of_clocks {E : FEvent γ} {t : ThreadId} {m m' : Mem}
    (hh : E.W.hist m' = E.W.hist m) (hc : m'.clocks = m.clocks) (hs : E.Synced t m) :
    E.Synced t m' := by
  unfold Synced; rw [hh, hc]; exact hs

/-- **What a step of the event's code by `t` (at `g`, to the place `p`) writes** (module doc,
**Setters**): no write, with a place change of `EPh.Next`; one RMW of the newest write that is
the waiter's `waiting` (`w0` → `w1`, a thread that may wait) or a setter's release `is_set` (`out`
→ `sw`/`sd`, a thread that may set); or a reset's `unset` store, by a thread out of the event's
code that may reset, after the newest write happened before it. -/
def Next (t : ThreadId) (g : γ) (p : EPh) (m m' : Mem) : Prop :=
  (E.W.hist m' = E.W.hist m ∧ EPh.Next (E.ph g) p (E.IsSet m)) ∨
  (∃ (ord : AtomicOrder) (v : BitVec 32),
    E.W.hist m' = (E.W.hist m).push (Word.rmwEnt m' t ord (E.newest m) v) ∧
    ((v = 1 ∧ E.wx g ∧ E.ph g = .w0 ∧ p = .w1) ∨
     (v = 2 ∧ E.sx g ∧ ord.isRel = true ∧ E.ph g = .out ∧ p.Setting))) ∨
  (E.rx g ∧ E.ph g = .out ∧ p = .out ∧ E.W.Last { m with current := t } ∧
    ∃ ord : AtomicOrder,
      E.W.hist m' = (E.W.hist m).push (Word.storeEnt m' t ord (0 : BitVec 32)))

/-- **The word's live set** (`Word.Ok`): a thread that may wait, set or reset (the protocol's
roles), unless it is a setter that has set (`sw`, `sd`: it does not write or read the word there;
its wake is no access). A thread out of it does not access the word, so a plain access to it (a whole
read of the struct the event is in) need not be below that thread. A client step that puts a
thread in the set (gives it a role, or moves a setter from `sd` back to `out`: `Inv.toOut`) has
its rest show the word for the larger set (the plain accesses are below that thread). A thread
without a role does not access the word (`wp_peek` takes one). A thread out of the event's code
leaves the set by giving its roles up (`Inv.leave`, `Inv.leaveTo`; the word is fine for the
smaller set, `Live.ok_upd`), so a plain access after its last access need not be below it. -/
def Live (g : γ) : Prop := E.May g ∧ ¬ (E.ph g).Setting

/-- **Thread `t` may reset the event now**: it has the role, and no other thread may access the
word before the next ghost step that puts one in the live set (`Live`): no waiter, no setter that
has not set. A setter at its wake (`sw`) is no such thread, so an event is reused as soon as its
waiter returned. -/
def Resets (t : ThreadId) (G : ThreadId → γ) : Prop :=
  E.rx (G t) ∧ ∀ u, E.Live (G u) → u = t

/-- A step preserving the event's history preserves its set state. -/
theorem IsSet_of_hist_eq {m m' : Mem} (hh : E.W.hist m' = E.W.hist m)
    (hs : E.IsSet m) : E.IsSet m' := by
  simpa only [IsSet, newest, hh] using hs

/-- The event's invariant, with the lock's places (module doc). -/
structure Inv (L : FLock γ) (G : ThreadId → γ) (m : Mem) : Prop where
  /-- The writes are `unset`, `waiting` or `is_set`. -/
  vals : ∀ j < (E.W.hist m).size, ∃ k < 3, (E.W.hist m)[j]!.Val (BitVec.ofNat 32 k)
  /-- They never get smaller in a round. -/
  mono : ∀ i j (a b : BitVec 32), Cur (E.W.hist m) i → i ≤ j → j < (E.W.hist m).size →
    (E.W.hist m)[i]!.Val a → (E.W.hist m)[j]!.Val b → a.toNat ≤ b.toNat
  /-- One waiter at a time (module doc, scope). -/
  one : ∀ u v, (E.ph (G u)).Waiting → (E.ph (G v)).Waiting → u = v
  /-- Every `waiting` write of the current round happened before the waiter at `w0`. -/
  hb : ∀ u, E.ph (G u) = .w0 → ∀ j < (E.W.hist m).size, Cur (E.W.hist m) j →
    (E.W.hist m)[j]!.Val (1 : BitVec 32) → VClock.le (E.W.hist m)[j]!.clock (m.clocks[u]!) = true
  /-- A `waiting` write of the current round happened before the waiter at `w1`. -/
  seen : ∀ u, E.ph (G u) = .w1 → ∃ i < (E.W.hist m).size, Cur (E.W.hist m) i ∧
    (E.W.hist m)[i]!.Val (1 : BitVec 32) ∧ VClock.le (E.W.hist m)[i]!.clock (m.clocks[u]!) = true
  /-- Every reset happened before each thread that may still access the word. -/
  zle : ∀ u, E.Live (G u) → ResetsLe (E.W.hist m) (m.clocks[u]!)
  /-- A thread in the event's code is out of the lock's code, or a setter that left the lock for
  good (`gone`); a sleeping waiter is `away`. -/
  lp : ∀ u, E.ph (G u) ≠ .out →
    L.ph (G u) = .out ∨ ((E.ph (G u)).Setting ∧ L.ph (G u) = .gone) ∨
      (E.ph (G u) = .w1 ∧ L.ph (G u) = .away)
  /-- A waiter in the futex queue is at the word. -/
  qw : ∀ w ∈ m.waiters, E.ph (G w.1) = .w1 → w.2 = E.W.key m ∨ w.2 = L.key m
  /-- A thread in the futex queue at the word is a waiter, and the newest write is `waiting` or a
  setter will wake it (no lost wakeup). -/
  q : ∀ w ∈ m.waiters, w.2 = E.W.key m → E.ph (G w.1) = .w1 ∧
    ((E.newest m).Val (1 : BitVec 32) ∨ ∃ u, E.ph (G u) = .sw)
  /-- A setter at `sw` has set the event (one that is reset may be in a later round). -/
  swset : E.OneShot → ∀ u, E.ph (G u) = .sw → (E.newest m).Val (2 : BitVec 32)
  /-- An event that no thread may reset has one round. -/
  round : E.OneShot → Cur (E.W.hist m) 0
  /-- A waiter has a ghost value that may wait. -/
  wx : ∀ u, (E.ph (G u)).Waiting → E.wx (G u)
  /-- Each `waiting` write of the current round happened before a thread that may wait (it wrote
  it). -/
  wby : ∀ j < (E.W.hist m).size, Cur (E.W.hist m) j → (E.W.hist m)[j]!.Val (1 : BitVec 32) →
    ∃ u, E.wx (G u) ∧ VClock.le (E.W.hist m)[j]!.clock (m.clocks[u]!) = true
  /-- A setter (at `sw` or `sd`) has a ghost value that may set. -/
  sx : ∀ u, (E.ph (G u)).Setting → E.sx (G u)
  /-- Message ids at the word remain distinct and below the next fresh id. -/
  fresh : E.W.Fresh m
  /-- A setter at `sw` is a thread of the memory (`Fits.liveSet` names it as the thread that can
  go on; that it has not ended comes from the protocol's `fin`). -/
  swex : ∀ u, E.ph (G u) = .sw → u < m.threads.size
  /-- **Each `is_set` write is a release write**: its release clock covers its writer's clock at
  the write (the write's `clock`). -/
  rel : ∀ j < (E.W.hist m).size, (E.W.hist m)[j]!.Val (2 : BitVec 32) →
    VClock.le (E.W.hist m)[j]!.clock (E.W.hist m)[j]!.relClock = true
  /-- **The release sequence** of a round: each write after its first is an RMW of the newest, so a
  later write's release clock covers an earlier one's. -/
  relMono : ∀ i j, Cur (E.W.hist m) i → i ≤ j → j < (E.W.hist m).size →
    VClock.le (E.W.hist m)[i]!.relClock (E.W.hist m)[j]!.relClock = true

/-- **The event at its start**: every thread out of its code, no thread in the futex queue, and
the word has its first write, `unset`. -/
theorem Inv.start {L : FLock γ} {G : ThreadId → γ} {m : Mem} (hW : (E.W.hist m).size = 1)
    (hW0 : (E.W.hist m)[0]!.Val (0 : BitVec 32)) (hout : ∀ u, E.ph (G u) = .out)
    (hq : m.waiters = #[]) (hF : E.W.Fresh m) : E.Inv L G m where
  vals j hj := by obtain rfl : j = 0 := by omega
                  exact ⟨0, by decide, hW0⟩
  mono i j a b _ _ hj ha hb := by
    obtain rfl : j = 0 := by omega
    obtain rfl : i = 0 := by omega
    obtain rfl := Except.ok.inj (Option.some.inj (ha.symm.trans hb)); exact Nat.le_refl _
  one u _ h := by rw [hout u] at h; rcases h with h | h <;> cases h
  hb u h := by rw [hout u] at h; cases h
  seen u h := by rw [hout u] at h; cases h
  zle _ _ k _ hk := by omega
  round _ k _ hk := by omega
  lp u h := absurd (hout u) h
  qw w hw := by simp [hq] at hw
  q w hw := by simp [hq] at hw
  swset _ u h := by rw [hout u] at h; cases h
  wx u h := by rw [hout u] at h; rcases h with h | h <;> cases h
  wby j hj _ hv := by
    obtain rfl : j = 0 := by omega
    exact absurd (Except.ok.inj (Option.some.inj (hW0.symm.trans hv))) (by decide)
  sx u h := by rw [hout u] at h; rcases h with h | h <;> cases h
  swex u h := by rw [hout u] at h; cases h
  fresh := hF
  rel j hj hv := by
    obtain rfl : j = 0 := by omega
    exact absurd (Except.ok.inj (Option.some.inj (hW0.symm.trans hv))) (by decide)
  relMono i j _ hij hj := by
    obtain rfl : j = 0 := by omega
    obtain rfl : i = 0 := by omega
    exact VClock.le_refl _

/-- A place change keeps the roles: a thread is live at `p` when it has a role and `p` is no
setter's place. -/
theorem live_set {g : γ} {p : EPh} : E.Live (E.set g p) ↔ E.May g ∧ ¬ p.Setting := by
  unfold Live May; rw [E.wx_set, E.sx_set, E.rx_set, E.ph_set]

/-- **A change of `t`'s ghost value to `g` keeps `Inv.zle`** (`t` at `g₀` before): no thread may
reset the event, or `t` was live, or every reset happened before `t`. Only a client's ghost step
that makes a thread live has to show the last (as the client shows the word `Ok` for the larger
live set there). -/
abbrev MayLive (t : ThreadId) (g₀ g : γ) (m : Mem) : Prop :=
  E.OneShot ∨ (E.Live g → E.Live g₀ ∨ ResetsLe (E.W.hist m) (m.clocks[t]!))

variable {E} in
/-- `Inv.zle` for `t`'s new ghost value `g` (`MayLive`). -/
theorem Inv.zle_of {L : FLock γ} {G : ThreadId → γ} {m : Mem} (hI : E.Inv L G m) {t : ThreadId}
    {g : γ} (h : E.MayLive t (G t) g m) (hl : E.Live g) :
    ResetsLe (E.W.hist m) (m.clocks[t]!) :=
  h.elim (fun ho => (hI.round ho).resetsLe) fun h => (h hl).elim (hI.zle t) id

variable {E} in
/-- **A waiter is live** (`Inv.wx`). -/
theorem Inv.live {L : FLock γ} {G : ThreadId → γ} {m : Mem} (hI : E.Inv L G m) {u : ThreadId}
    (h : (E.ph (G u)).Waiting) : E.Live (G u) :=
  ⟨.inl (hI.wx u h), h.not_setting⟩

/-- A step of thread `t` in the event's code, as the protocol's rest sees it: no change, an op
at the word (a read, an RMW of the newest write, or, when `S`, a store that starts a round), the
futex wait's sleep, the return of a futex wait (woken, or at once), or a futex wake at the word. A
waiter with a timeout joins the queue at the word in the turn of its own compare (`queue`: that
compare is an `op` before it, and a wake left over from an earlier wait stays), and can leave its
futex wait by itself (`expire`): it goes off the queue at the word if it is still there, and takes a
wake that it has. An op and the sleep's compare access the word: they come with the word for `t`
alone (`t` is in the live set, so its access does not race; `Word.Ok.single`), and a step keeps the
word for every live set (`MStep.word`; a store takes that `t` is its only thread). -/
inductive MStep (S : Prop) (t : ThreadId) (m : Mem) : Mem → Prop
  | same : MStep S t m m
  | op {m' : Mem} : E.W.Ok { m with current := t } (· = t) →
      t < m.clocks.size → m.clocks.size = m.threads.size →
      E.W.Run { m with current := t } m' S →
      (E.W.hist m' = E.W.hist m ∨ ∃ x, E.W.hist m' = (E.W.hist m).push x) →
      MStep S t m m'
  | sleep {M : Mem} : E.W.Ok { m with current := t } (· = t) →
      t < m.clocks.size → m.clocks.size = m.threads.size →
      M = ({ m with current := t } : Mem).futexCompare E.W.b E.W.o →
      E.W.hist M = E.W.hist m →
      MStep S t m { M with waiters := M.waiters.push (t, E.W.key m) }
  | woken : MStep S t m { m with current := t, woken := m.woken.erase t }
  | resume : MStep S t m { m with current := t }
  | queue : m.waiters.any (·.1 == t) = false →
      MStep S t m { m with current := t, waiters := m.waiters.push (t, E.W.key m) }
  | expire : (∀ w ∈ m.waiters, w.1 = t → w.2 = E.W.key m) →
      MStep S t m { m with
        current := t, waiters := m.waiters.filter (·.1 != t), woken := m.woken.erase t }
  | wake {m' : Mem} (c : Nat) (cs : List Nat) :
      ((Thread.futexWake (E.W.key m) c cs).run { m with current := t }).run =
        some (.ok ((), m')) → MStep S t m m'

/-- **The event as a primitive next to the lock `L`** (`FPrim.ofWords`; a protocol keeps it:
`L.Fits (E.prim L) P U ok`). Its word is `W`; the roles are `wx`, `sx` and `rx` (`FEvent.role`); no
place is calm (`ok` may read every place). A step of its code is an `MStep` with the new place `p`
of the stepping thread, out of the lock's code or `away` in its own futex wait (at `w1`: a thread
in another primitive's futex wait does not step in the event's code), or `gone` (a setter that left
the lock for good stays `gone`), and its lock place `q`: only a waiter at `w1` goes `away`, while
it sleeps; it holds no lock resource. Its writes and place changes are those of `Next`: the
waiter's `waiting`, a setter's one release `is_set` (module doc, **Setters**) and a reset's `unset`
by the only live thread (`Resets`). A thread steps on
its own part (the stack blocks of the event's code: `wp_liftPart`) out of the lock's code. The
rest keeps the word for the live set `Live` (`Word.Ok`). -/
abbrev prim (L : FLock γ) : FPrim γ :=
  FPrim.ofWords L E.toFPlace .out (fun _ => False) E.role
    (· = E.W) (fun _ => E.Live) (E.Inv L)
    (fun _ t G p q h m m' =>
      (((L.ph (G t) = .out ∨ (L.ph (G t) = .away ∧ E.ph (G t) = .w1)) ∧
      (q = .out ∨ (q = .away ∧ p = .w1))) ∨ (L.ph (G t) = .gone ∧ q = .gone)) ∧ h = rnil ∧
      E.MStep (E.Resets t G) t m m' ∧ E.Next t (G t) p m m')
    (· = .out)

variable {E}

/-! ## A step of the event's code, as the memory sees it

From the actual native primitive run and its word facts: the threads stay, the
clocks grow, only the word's bytes change, a new access is at the word, each block stays as live,
as large and of the same kind, a lock's word apart from the event's keeps its location, a new
waiter is the stepping thread at the word, and a word at the event's or apart from it stays valid,
with a new write only at the event's word. -/

namespace MStep

variable {S : Prop} {t : ThreadId} {m m' : Mem}

theorem nextMsg (hs : E.MStep S t m m') : m.nextMsg ≤ m'.nextMsg := by
  cases hs with
  | @op M hw hc hcs hop _ =>
    have hs : FStepIn (fun _ => none) { m with current := t } m' := by
      exact Word.actualRun_fstep hw (.self hc hcs) hc (fun _ _ _ => rfl) hop
    exact hs.nextMsg
  | @sleep M _ _ _ hr _ =>
    subst M
    exact Nat.le_refl _
  | wake c cs h => rw [Proto.modify_ok h]; exact Nat.le_refl _
  | _ => exact Nat.le_refl _

/-- A step carries the existing atomic-location map at the explicitly named actor. -/
theorem atomics (hs : E.MStep S t m m') (hF : Heap)
    (hoff : ∀ x, E.W.o ≤ x → x < E.W.o + 4 → hF (E.W.b, x) = none) :
    ∃ σ, AMap hF { m with current := t } { m' with current := t } σ := by
  cases hs with
  | @op M hw hc hcs hop _ =>
    have hs : FStepIn hF { m with current := t } m' := by
      exact Word.actualRun_fstep hw (.self hc hcs) hc hoff hop
    obtain ⟨σ, ha⟩ := hs.atomics
    exact ⟨σ, ha.withCurrent (t := t) rfl⟩
  | @sleep M _ _ _ hr _ =>
    subst M
    exact ⟨some, AMap.of_eq rfl rfl⟩
  | wake c cs h => rw [Proto.modify_ok h]; exact ⟨some, AMap.of_eq rfl rfl⟩
  | _ => exact ⟨some, AMap.of_eq rfl rfl⟩

theorem threads (hs : E.MStep S t m m') : m'.threads = m.threads := by
  cases hs with
  | @op M hw hc hcs hop _ =>
    have hs : FStepIn (fun _ => none) { m with current := t } m' := by
      exact Word.actualRun_fstep hw (.self hc hcs) hc (fun _ _ _ => rfl) hop
    exact hs.threads
  | @sleep M _ _ _ hr _ =>
    subst M
    rfl
  | wake c cs h => rw [Proto.modify_ok h]
  | _ => rfl

theorem clocks (hs : E.MStep S t m m') (u : Nat) :
    VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true := by
  cases hs with
  | @op M hw hc hcs hop _ =>
    have hs : FStepIn (fun _ => none) { m with current := t } m' := by
      exact Word.actualRun_fstep hw (.self hc hcs) hc (fun _ _ _ => rfl) hop
    exact hs.clock u
  | @sleep M hw hc _ hr _ =>
    subst M
    exact (Word.compare_fstep (hF := fun _ => none)
      hw hc (fun _ _ _ => rfl)).clock u
  | wake c cs h => rw [Proto.modify_ok h]; exact VClock.le_refl _
  | _ => exact VClock.le_refl _

theorem cells (hs : E.MStep S t m m') {l : Zig.Loc} (hl : ¬ E.W.In l) : m'.heap l = m.heap l := by
  cases hs with
  | @op M hw hc hcs hop _ =>
    exact (Word.actualRun_rest hw (.self hc hcs) hc hop).heap l hl
  | @sleep M _ _ _ hr _ =>
    subst M
    rfl
  | wake c cs h => rw [Proto.modify_ok h]; rfl
  | _ => rfl

theorem fp (hs : E.MStep S t m m') {e : FootprintEntry} (he : e ∈ m'.footprint) :
    e ∈ m.footprint ∨ (e.block = E.W.b ∧ e.off = E.W.o ∧ e.len = 4) := by
  cases hs with
  | @op M hw hc hcs hop _ =>
    exact Word.actualRun_fpAt hw hop he
  | @sleep M _ _ _ hr _ =>
    rw [hr] at he
    exact Word.record_fpAt (W := E.W) (m := { m with current := t }) he
  | wake c cs h => rw [Proto.modify_ok h] at he; exact .inl he
  | _ => exact .inl he

/-- **A new access of a step of the event's code** is by the stepping thread, before its new
clock; a new write access comes with a write of the word (`Word.actualRun_fpWrite`), so a step that
keeps the word's history (`FEvent.Next`: a setter at `sw` or `sd`, a thread that may not write)
adds only reads. A client that bounds the writes to a block (a whole read of it later) needs this. -/
theorem fpNew (hs : E.MStep S t m m') {e : FootprintEntry} (he : e ∈ m'.footprint) :
    (∃ e₀ ∈ m.footprint, e.Narrows e₀) ∨ (e.tid = t ∧ VClock.le e.clock (m'.clocks[t]!) = true ∧
      (e.kind.isWrite = true → ∃ x, E.W.hist m' = (E.W.hist m).push x)) := by
  by_cases hm : e ∈ m.footprint
  · exact .inl ⟨e, hm, .refl e⟩
  cases hs with
  | @op M hw hc hcs hop _ =>
    have hst : FStepIn (fun _ => none) { m with current := t } m' :=
      Word.actualRun_fstep hw (.self hc hcs) hc (fun _ _ _ => rfl) hop
    rcases hst.fp e he with h | ⟨htid, -⟩
    · exact .inl h
    rcases hst.fpc e he with h | hcl
    · exact .inl h
    refine .inr ⟨htid, hcl, fun hk => ?_⟩
    rcases Word.actualRun_fpWrite hw (hcs ▸ hc : t < m.threads.size) rfl hcs hop he hk with h | h
    · exact absurd h hm
    · exact h
  | @sleep M hw hc _ hr _ =>
    have hst : FStepIn (fun _ => none) { m with current := t } M := by
      rw [hr]; exact Word.compare_fstep hw hc (fun _ _ _ => rfl)
    have he' : e ∈ M.footprint := he
    rcases hst.fp e he' with h | ⟨htid, -⟩
    · exact .inl h
    rcases hst.fpc e he' with h | hcl
    · exact .inl h
    refine .inr ⟨htid, hcl, fun hk => ?_⟩
    rw [hr] at he'
    rcases Array.mem_push.mp (show e ∈ (Mem.recordAt { m with current := t } E.W.b E.W.o 4
      .atomicRead).footprint from he') with he' | rfl
    · exact absurd he' hm
    · cases hk
  | wake c cs h => rw [Proto.modify_ok h] at he; exact absurd he hm
  | _ => exact absurd he hm

theorem block (hs : E.MStep S t m m') {b : BlockId} {blk : Block} (hb : m.blocks[b]? = some blk) :
    ∃ blk', m'.blocks[b]? = some blk' ∧ blk'.live = blk.live ∧
      blk'.bytes.size = blk.bytes.size ∧ blk'.kind = blk.kind := by
  cases hs with
  | @op M hw hc hcs hop _ =>
    exact Word.actualRun_block hw (.self hc hcs) hop hb
  | @sleep M _ _ _ hr _ =>
    subst M
    exact ⟨blk, hb, rfl, rfl, rfl⟩
  | wake c cs h => rw [Proto.modify_ok h]; exact ⟨blk, hb, rfl, rfl, rfl⟩
  | _ => exact ⟨blk, hb, rfl, rfl, rfl⟩

/-- A step keeps every block at its address (`FStepIn.addrs`). -/
theorem addrs (hs : E.MStep S t m m') : m.SameAddrs m' := by
  cases hs with
  | @op M hw hc hcs hop _ =>
    exact (Word.actualRun_fstep (hF := fun _ => none) hw (.self hc hcs) hc (fun _ _ _ => rfl) hop).addrs
  | @sleep M _ _ _ hr _ =>
    subst M
    exact .of_blocks rfl
  | wake c cs h => rw [Proto.modify_ok h]; exact .of_blocks rfl
  | _ => exact .of_blocks rfl

/-- A step keeps the word's futex key (`Word.Ok.key_of_addrs`). -/
theorem key (hs : E.MStep S t m m') : E.W.key m' = E.W.key m := by
  cases hs with
  | @op M hw hc hcs hop _ =>
    exact hw.key_of_addrs
      (Word.actualRun_fstep (hF := fun _ => none) hw (.self hc hcs) hc (fun _ _ _ => rfl) hop).addrs
  | @sleep M _ _ _ hr _ => subst M; rfl
  | wake c cs h => rw [Proto.modify_ok h]; rfl
  | _ => rfl

theorem lockLoc (hs : E.MStep S t m m') {L : LockWord} (hap : E.W.ApartL L) {i : Nat} {l : ALoc}
    (hl : L.Loc m i l) : L.Loc m' i l := by
  cases hs with
  | @op M hw hc hcs hop _ =>
    exact Word.actualRun_lockLoc hw (.self hc hcs) hop hap hl
  | @sleep M _ _ _ hr _ =>
    subst M
    exact hl
  | wake c cs h => rw [Proto.modify_ok h]; exact hl
  | _ => exact hl

theorem waiters (hs : E.MStep S t m m') {w : ThreadId × FutexKey} (hw : w ∈ m'.waiters) :
    w ∈ m.waiters ∨ w = (t, E.W.key m) := by
  cases hs with
  | @op M hv hc hcs hop _ =>
    have hstep : FStepIn (fun _ => none) { m with current := t } m' := by
      exact Word.actualRun_fstep hv (.self hc hcs) hc (fun _ _ _ => rfl) hop
    exact .inl (hstep.waiters ▸ hw)
  | @sleep M _ _ _ hr _ =>
    rw [hr] at hw
    rcases Array.mem_push.mp hw with hw | hw
    · exact .inl hw
    · exact .inr hw
  | wake c cs h => rw [Proto.modify_ok h] at hw; exact .inl (Array.mem_filter.mp hw).1
  | queue => exact Array.mem_push.mp hw
  | expire => exact .inl (Array.mem_filter.mp hw).1
  | _ => exact .inl hw

/-- A step of the event's code keeps the queue at another futex `p` exactly, when a thread queued
at `p` is not queued at the event's word (`hone`, for the wake: `FLock.futexWake_waitersAt`). -/
theorem waiters_at (hs : E.MStep S t m m') {p : FutexKey} (hp : p ≠ E.W.key m)
    (hone : ∀ w ∈ m.waiters, w.2 = p → ∀ w' ∈ m.waiters, w'.1 = w.1 → w'.2 ≠ E.W.key m) :
    m'.waiters.filter (·.2 == p) = m.waiters.filter (·.2 == p) := by
  cases hs with
  | @op M hv hc hcs hop _ =>
    have hstep : FStepIn (fun _ => none) { m with current := t } m' := by
      exact Word.actualRun_fstep hv (.self hc hcs) hc (fun _ _ _ => rfl) hop
    rw [hstep.waiters]
  | @sleep M _ _ _ hr _ =>
    subst hr
    apply Array.toList_inj.mp
    simp only [Array.toList_filter, Array.toList_push, List.filter_append, List.filter_cons,
      List.filter_nil, beq_eq_false_iff_ne.mpr (Ne.symm hp), Bool.false_eq_true, ↓reduceIte,
      List.append_nil]
    rfl
  | queue =>
    apply Array.toList_inj.mp
    simp only [Array.toList_filter, Array.toList_push, List.filter_append, List.filter_cons,
      List.filter_nil, beq_eq_false_iff_ne.mpr (Ne.symm hp), Bool.false_eq_true, ↓reduceIte,
      List.append_nil]
  | wake c cs h => exact FLock.futexWake_waitersAt (m := { m with current := t }) hone h
  | expire hq =>
    show (m.waiters.filter (·.1 != t)).filter (·.2 == p) = m.waiters.filter (·.2 == p)
    rw [Array.filter_filter, ← Array.toList_inj, Array.toList_filter, Array.toList_filter]
    refine List.filter_congr fun w hw => ?_
    rw [Bool.and_eq_left_iff_imp]
    intro h
    rw [bne_iff_ne]
    exact fun ht => hp ((beq_iff_eq.mp h).symm.trans (hq w (Array.mem_toList_iff.mp hw) ht))
  | _ => rfl

/-- A pending wake of another thread stays: only `t`'s own goes (`woken`), and a wake adds. -/
theorem woken_ne (hs : E.MStep S t m m') {u : ThreadId} (hu : u ≠ t)
    (h : m.woken.contains u = true) : m'.woken.contains u = true := by
  cases hs with
  | @op M hv hc hcs hop _ =>
    have hstep : FStepIn (fun _ => none) { m with current := t } m' := by
      exact Word.actualRun_fstep hv (.self hc hcs) hc (fun _ _ _ => rfl) hop
    rw [hstep.woken]; exact h
  | @sleep M _ _ _ hr _ =>
    subst hr
    exact h
  | woken => show (m.woken.erase t).contains u = true; rw [FLock.woken_erase hu]; exact h
  | expire => show (m.woken.erase t).contains u = true; rw [FLock.woken_erase hu]; exact h
  | wake c cs h' =>
    rw [Proto.modify_ok h']
    show (m.woken ++ _).contains u = true
    rw [Array.contains_iff_mem] at h ⊢
    exact Array.mem_append_left _ h
  | _ => exact h

/-- A shared word of any width apart from the event's (a client's other word, e.g. a
`WaitGroup`'s 64-bit state next to its event) stays valid, with the same history. -/
theorem wordApart {n' nb' : Nat} {V : Word n' nb'} {B : ThreadId → Prop} (hs : E.MStep S t m m')
    (hok : V.Ok m B) (hap : E.W.b ≠ V.b ∨ E.W.o + 4 ≤ V.o ∨ V.o + nb' ≤ E.W.o) :
    V.Ok m' B ∧ V.hist m' = V.hist m := by
  have hmem : ∀ l, ¬ E.W.In l → m'.heap l = m.heap l := fun _ hl => hs.cells hl
  have hk : ∀ {m₁ : Mem}, m₁.blocks = m.blocks → m₁.atomics = m.atomics →
      m₁.footprint = m.footprint → m₁.threads = m.threads → m₁.clocks = m.clocks →
      V.Ok m₁ B ∧ V.hist m₁ = V.hist m :=
    fun hb ha hf ht hc => hok.fields_native hb ha hf ht (fun u => by rw [hc]; exact VClock.le_refl _)
  obtain ⟨hv, hvHist⟩ := hok.fields_native (m' := { m with current := t })
    rfl rfl rfl rfl (fun _ => VClock.le_refl _)
  cases hs with
  | same => exact hk rfl rfl rfl rfl rfl
  | @op M hw hc hcs hop _ =>
    have hsteps : ∀ hF : Heap,
        (∀ x, E.W.o ≤ x → x < E.W.o + 4 → hF (E.W.b, x) = none) →
        FStepIn hF { m with current := t } m' := fun hF hoff =>
      Word.actualRun_fstep hw (.self hc hcs) hc hoff hop
    have hpres := Word.preserve_apart (W := E.W) hv hsteps hmem hap
    exact ⟨hpres.1, hpres.2.trans hvHist⟩
  | @sleep M hw hc _ hr _ =>
    have hsteps : ∀ hF : Heap,
        (∀ x, E.W.o ≤ x → x < E.W.o + 4 → hF (E.W.b, x) = none) →
        FStepIn hF { m with current := t } M := fun hF hoff => by
      rw [hr]; exact Word.compare_fstep hw hc hoff
    have hcells : ∀ l, ¬ E.W.In l → M.heap l = ({ m with current := t } : Mem).heap l :=
      fun l _ => by rw [hr]; rfl
    have hM := Word.preserve_apart (W := E.W) hv hsteps hcells hap
    obtain ⟨hw'', hh'⟩ := hM.1.fields_native
      (m' := { M with waiters := M.waiters.push (t, E.W.key m) })
      rfl rfl rfl rfl (fun _ => VClock.le_refl _)
    exact ⟨hw'', hh'.trans (hM.2.trans hvHist)⟩
  | woken => exact hk rfl rfl rfl rfl rfl
  | resume => exact hk rfl rfl rfl rfl rfl
  | queue _ => exact hk rfl rfl rfl rfl rfl
  | expire _ => exact hk rfl rfl rfl rfl rfl
  | wake c cs h => rw [Proto.modify_ok h]; exact hk rfl rfl rfl rfl rfl

/-- A step keeps a shared word at the event's or apart from it, with a new write only at the
event's. If it may store (`S`), `t` is the only thread of the live set `B` (`hS`; of the event's
live set, `Resets`). -/
theorem word {W' : Word 32 4} {B : ThreadId → Prop} (hs : E.MStep S t m m') (hok : W'.Ok m B)
    (hS : S → ∀ u, B u → u = t)
    (hap : W' = E.W ∨ E.W.b ≠ W'.b ∨ E.W.o + 4 ≤ W'.o ∨ W'.o + 4 ≤ E.W.o) :
    W'.Ok m' B ∧ (W'.hist m' = W'.hist m ∨ (W' = E.W ∧ ∃ x, W'.hist m' = (W'.hist m).push x)) := by
  rcases hap with rfl | hap
  case inr => exact (hs.wordApart hok hap).imp_right .inl
  have hk : ∀ {m₁ : Mem}, m₁.blocks = m.blocks → m₁.atomics = m.atomics →
      m₁.footprint = m.footprint → m₁.threads = m.threads → m₁.clocks = m.clocks →
      E.W.Ok m₁ B ∧ (E.W.hist m₁ = E.W.hist m ∨
        (E.W = E.W ∧ ∃ x, E.W.hist m₁ = (E.W.hist m).push x)) :=
    fun hb ha hf ht hc => (hok.fields_native hb ha hf ht
      (fun u => by rw [hc]; exact VClock.le_refl _)).imp_right .inl
  obtain ⟨hv, -⟩ := hok.fields_native (m' := { m with current := t })
    rfl rfl rfl rfl (fun _ => VClock.le_refl _)
  cases hs with
  | @op M hw hc hcs hop hh =>
    exact ⟨Word.actualRun_okOf hw hv (hcs ▸ hc) hcs hop hS, hh.imp id fun h => ⟨rfl, h⟩⟩
  | @sleep M hw hc hcs hr hh =>
    obtain ⟨hw'', hh'⟩ := (Word.actualRun_okOf (S := False) hw hv (hcs ▸ hc) hcs
      (.compare hr)).fields_native
      (m' := { M with waiters := M.waiters.push (t, E.W.key m) })
      rfl rfl rfl rfl (fun _ => VClock.le_refl _)
    exact ⟨hw'', .inl (hh'.trans hh)⟩
  | same | woken | resume | queue _ | expire _ => exact hk rfl rfl rfl rfl rfl
  | wake c cs h => rw [Proto.modify_ok h]; exact hk rfl rfl rfl rfl rfl

end MStep

/-! ## Facts of the writes -/

theorem val_eq {x : Word.Entry} {a b : BitVec 32} (ha : x.Val a) (hb : x.Val b) : a = b := by
  unfold Word.Entry.Val at ha hb; rw [ha] at hb; cases hb; rfl

theorem rmwEnt_val {M : Mem} {t : ThreadId} {ord : AtomicOrder} {last : Word.Entry}
    {v : BitVec 32} : (Word.rmwEnt M t ord last v).Val v := intOfBytes_rmw v

/-- The word has a write. -/
theorem hist_pos {W : Word 32 4} {m : Mem} {A : ThreadId → Prop} (hw : W.Ok m A) :
    0 < (W.hist m).size := by
  unfold Word.hist
  cases hf : m.atomics.findIdx? (fun l => l.block == W.b && l.off == W.o) with
  | none => simp
  | some i =>
    obtain ⟨-, h0, -⟩ := hw.loc i _ (Word.loc_of_find hf)
    simpa using h0

/-- A read of `b` at write `j` of the current round while the invariant holds: the newest write is
at least `b`. -/
theorem Inv.newest_ge {L : FLock γ} {G : ThreadId → γ} {m : Mem} (hI : E.Inv L G m)
    {j : Nat} {b : BitVec 32} (hj : j < (E.W.hist m).size) (hc : Cur (E.W.hist m) j)
    (hb : (E.W.hist m)[j]!.Val b) :
    ∃ k < 3, (E.newest m).Val (BitVec.ofNat 32 k) ∧ b.toNat ≤ k := by
  obtain ⟨k, hk, hv⟩ := hI.vals _ (by omega : (E.W.hist m).size - 1 < (E.W.hist m).size)
  refine ⟨k, hk, hv, ?_⟩
  have := hI.mono j _ b _ hc (by omega) (by omega) hb hv
  have hk' : (BitVec.ofNat 32 k).toNat = k := by simp; omega
  omega

/-- A read of `is_set` in the current round: the event is set. -/
theorem Inv.isSet_of {L : FLock γ} {G : ThreadId → γ} {m : Mem} (hI : E.Inv L G m)
    {j : Nat} (hj : j < (E.W.hist m).size) (hc : Cur (E.W.hist m) j)
    (hb : (E.W.hist m)[j]!.Val (2 : BitVec 32)) :
    E.IsSet m := by
  obtain ⟨k, hk, hv, hle⟩ := hI.newest_ge hj hc hb
  have : k = 2 := by simp at hle; omega
  subst this; exact hv

/-- A waiter at `w1` (with a `waiting` write `i` of the current round before it) reads at least
`waiting`. -/
theorem Inv.read_ge {L : FLock γ} {G : ThreadId → γ} {m : Mem} (hI : E.Inv L G m) {i j : Nat}
    {c : VClock} (hi : i < (E.W.hist m).size) (hcur : Cur (E.W.hist m) i) (hv : (E.W.hist m)[i]!.Val (1 : BitVec 32))
    (hc : VClock.le (E.W.hist m)[i]!.clock c = true) (hfl : Word.Floor (E.W.hist m) c j)
    (hj : j < (E.W.hist m).size) {b : BitVec 32} (hb : (E.W.hist m)[j]!.Val b) : 1 ≤ b.toNat := by
  have := hI.mono i j 1 b hcur (hfl i hi hc) hj hv hb
  simpa using this

/-- A write of the word is one of `unset`, `waiting` and `is_set`. -/
theorem Inv.val3 {L : FLock γ} {G : ThreadId → γ} {m : Mem} (hI : E.Inv L G m) {j : Nat}
    (hj : j < (E.W.hist m).size) {b : BitVec 32} (hb : (E.W.hist m)[j]!.Val b) :
    b = 0 ∨ b = 1 ∨ b = 2 := by
  obtain ⟨k, hk, hv⟩ := hI.vals j hj
  have := val_eq hb hv
  subst this
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-- **A waiter synchronized with a set is synchronized with the first set of the round**: the
writer's clock at the current round's first `is_set` write `j` is below the clock of a thread that
synchronized with a set (`Synced`; the release sequence, `Inv.rel` and `Inv.relMono`). A client with one setter whose
write read a value other than `is_set` knows its write is the first (`Inv.mono`), so what happened
before that set happened before the waiter's next step. -/
theorem Inv.synced_first {L : FLock γ} {G : ThreadId → γ} {m : Mem} {t : ThreadId}
    (hI : E.Inv L G m) (hs : E.Synced t m) {j : Nat} (hj : j < (E.W.hist m).size)
    (hc : Cur (E.W.hist m) j) (hv : (E.W.hist m)[j]!.Val (2 : BitVec 32))
    (hfirst : ∀ i < j, Cur (E.W.hist m) i → ¬ (E.W.hist m)[i]!.Val (2 : BitVec 32)) :
    VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true := by
  obtain ⟨j', hj', hc', hv', hle⟩ := hs
  have hjj : j ≤ j' := Nat.le_of_not_lt fun h => hfirst j' h hc' hv'
  exact VClock.le_trans (hI.rel j hj hv) (VClock.le_trans (hI.relMono j j' hc hjj hj') hle)

/-! ## The invariant after a step -/

variable {L : FLock γ}

/-- A change of `t`'s ghost value that keeps whether it may wait. -/
theorem wx_of {G G' : ThreadId → γ} {t : ThreadId} (hG : ∀ u, u ≠ t → G' u = G u)
    (h : E.wx (G t) → E.wx (G' t)) {u : ThreadId} (hu : E.wx (G u)) : E.wx (G' u) := by
  by_cases e : u = t
  · subst e; exact h hu
  · rw [hG u e]; exact hu

/-- `t` at a new place of the event's code may wait as before. -/
theorem wx_upd_set {G : ThreadId → γ} {t : ThreadId} {g : γ} {p : EPh} (hg : G t = g) :
    E.wx (G t) → E.wx (upd G t (E.set g p) t) := fun h => by
  rw [upd_self, E.wx_set, ← hg]; exact h

/-- `wby` after a step that keeps the writes and moves the clocks forward. -/
theorem Inv.wby_of {G G' : ThreadId → γ} {m m' : Mem} {t : ThreadId} (hI : E.Inv L G m)
    (hG : ∀ u, u ≠ t → G' u = G u) (h : E.wx (G t) → E.wx (G' t))
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    {j : Nat} (hj : j < (E.W.hist m).size) (hcur : Cur (E.W.hist m) j)
    (hv : (E.W.hist m)[j]!.Val (1 : BitVec 32)) :
    ∃ u, E.wx (G' u) ∧ VClock.le (E.W.hist m)[j]!.clock (m'.clocks[u]!) = true :=
  let ⟨u, hu, hc⟩ := hI.wby j hj hcur hv
  ⟨u, wx_of hG h hu, VClock.le_trans hc (hclk u)⟩

/-- `zle` after a step that keeps the writes and moves the clocks forward: `t` has it (`h`). -/
theorem Inv.zle_step {G G' : ThreadId → γ} {m m' : Mem} {t : ThreadId} (hI : E.Inv L G m)
    (hG : ∀ u, u ≠ t → G' u = G u)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (h : E.Live (G' t) → ResetsLe (E.W.hist m) (m'.clocks[t]!)) (u : ThreadId)
    (hu : E.Live (G' u)) : ResetsLe (E.W.hist m) (m'.clocks[u]!) := by
  by_cases e : u = t
  · subst e; exact h hu
  · rw [hG u e] at hu; exact (hI.zle u hu).trans (hclk u)

/-- Thread `t` enters the wait (`out` → `w0`), when no other thread is a waiter and every
`waiting` write of the current round happened before it (module doc, scope). -/
theorem Inv.enter {G : ThreadId → γ} {m : Mem} {t : ThreadId} {g : γ}
    (hI : E.Inv L (upd G t g) m) (hg : E.ph g = .out) (hgo : L.ph (E.set g .w0) = .out)
    (hwx : E.wx g) (hone : ∀ u, u ≠ t → ¬ (E.ph (G u)).Waiting)
    (hhb : ∀ j < (E.W.hist m).size, Cur (E.W.hist m) j →
      (E.W.hist m)[j]!.Val (1 : BitVec 32) →
      VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true) :
    E.Inv L (upd G t (E.set g .w0)) m := by
  have hnw : ∀ u, u ≠ t → ¬ (E.ph (upd G t (E.set g .w0) u)).Waiting := fun u hu hw => by
    rw [upd_ne _ _ hu] at hw
    exact hone u hu hw
  have hph : E.ph (upd G t (E.set g .w0) t) = .w0 := by rw [upd_self, E.ph_set]
  have hG : ∀ u, u ≠ t → upd G t (E.set g .w0) u = upd G t g u := fun u hu => by
    rw [upd_ne _ _ hu, upd_ne _ _ hu]
  have hwt : E.wx (upd G t g t) → E.wx (upd G t (E.set g .w0) t) := fun _ => by
    rw [upd_self]; exact (E.wx_set _ _).mpr hwx
  refine ⟨hI.vals, hI.mono, fun u v hu hv => ?_, fun u hu => ?_, fun u hu => ?_,
    hI.zle_step hG (fun _ => VClock.le_refl _) fun _ => hI.zle t (by
      rw [upd_self]; exact ⟨.inl hwx, by rw [hg]; rintro (h | h) <;> cases h⟩), fun u hu => ?_,
    fun w hw hp => ?_, fun w hw hp => ?_, fun ho u hu => ?_, hI.round,
    fun u hu => if e : u = t then by subst e; exact hwt (by rw [upd_self]; exact hwx)
      else absurd hu (hnw u e),
    fun j hj hc hv => hI.wby_of hG hwt (fun _ => VClock.le_refl _) hj hc hv,
    fun u hu => if e : u = t then by subst e; rw [hph] at hu; rcases hu with hu | hu <;> cases hu
      else by rw [hG u e] at hu ⊢; exact hI.sx u hu, hI.fresh,
    fun u hu => if e : u = t then by subst e; rw [hph] at hu; cases hu
      else by rw [hG u e] at hu; exact hI.swex u hu, hI.rel, hI.relMono⟩
  rotate_right
  · by_cases eu : u = t
    · subst eu; rw [hph] at hu; cases hu
    · rw [upd_ne _ _ eu] at hu; exact hI.swset ho u (by rw [upd_ne _ _ eu]; exact hu)
  · by_cases eu : u = t
    · by_cases ev : v = t
      · rw [eu, ev]
      · exact absurd hv (hnw v ev)
    · exact absurd hu (hnw u eu)
  · by_cases eu : u = t
    · subst eu; exact hhb
    · exact absurd (.inl hu) (hnw u eu)
  · by_cases eu : u = t
    · subst eu; rw [hph] at hu; cases hu
    · exact absurd (.inr hu) (hnw u eu)
  · by_cases eu : u = t
    · subst eu; exact .inl (by rw [upd_self]; exact hgo)
    · have := hI.lp u (by rwa [upd_ne _ _ eu] at hu ⊢)
      rwa [upd_ne _ _ eu] at this ⊢
  · by_cases e : w.1 = t
    · rw [e, hph] at hp; cases hp
    · rw [upd_ne _ _ e] at hp
      exact hI.qw w hw (by rw [upd_ne _ _ e]; exact hp)
  · obtain ⟨h1, h2⟩ := hI.q w hw hp
    have e : w.1 ≠ t := fun e => by rw [e, upd_self, hg] at h1; cases h1
    refine ⟨by rw [upd_ne _ _ e] at h1 ⊢; exact h1, ?_⟩
    rcases h2 with h | ⟨u, hu⟩
    · exact .inl h
    · have eu : u ≠ t := fun e => by rw [e, upd_self, hg] at hu; cases hu
      exact .inr ⟨u, by rw [upd_ne _ _ eu] at hu ⊢; exact hu⟩

/-- **`Inv.move` with the waiter role of `t` free**: `t` may wait where it is a waiter after the
step (`hwx'`), and each `waiting` write has its witness after the step (`hwby`, `Inv.wby`: a
thread that may wait and is above the write). `Inv.move` gives both from a role that `t` keeps;
`Inv.leave` takes the witness from the client, so `t` can give the role up. -/
theorem Inv.moveW {G G' : ThreadId → γ} {m m' : Mem} {t : ThreadId} (hI : E.Inv L G m)
    (hG : ∀ u, u ≠ t → G' u = G u) (hh : E.W.hist m' = E.W.hist m)
    (hwt : m'.waiters = m.waiters) (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hth : m.threads.size ≤ m'.threads.size)
    (hone : (E.ph (G' t)).Waiting → (E.ph (G t)).Waiting)
    (hw0 : E.ph (G' t) = .w0 → E.ph (G t) = .w0)
    (hw1 : E.ph (G' t) = .w1 → ∃ i < (E.W.hist m).size, Cur (E.W.hist m) i ∧
      (E.W.hist m)[i]!.Val (1 : BitVec 32) ∧
      VClock.le (E.W.hist m)[i]!.clock (m'.clocks[t]!) = true)
    (hzt : E.Live (G' t) → ResetsLe (E.W.hist m) (m'.clocks[t]!))
    (hsw : E.ph (G t) = .sw ↔ E.ph (G' t) = .sw)
    (hlpt : E.ph (G' t) ≠ .out →
      L.ph (G' t) = .out ∨ ((E.ph (G' t)).Setting ∧ L.ph (G' t) = .gone) ∨
        (E.ph (G' t) = .w1 ∧ L.ph (G' t) = .away))
    (htq : ∀ w ∈ m.waiters, w.1 = t →
      (E.ph (G' t) = .w1 → w.2 = E.W.key m ∨ w.2 = L.key m) ∧ (w.2 = E.W.key m → E.ph (G' t) = .w1))
    (hwx' : (E.ph (G' t)).Waiting → E.wx (G' t))
    (hwby : ∀ j < (E.W.hist m).size, Cur (E.W.hist m) j →
      (E.W.hist m)[j]!.Val (1 : BitVec 32) →
        ∃ u, E.wx (G' u) ∧ VClock.le (E.W.hist m)[j]!.clock (m'.clocks[u]!) = true)
    (hsxt : (E.ph (G' t)).Setting → E.sx (G' t))
    (hF : E.W.Fresh m') (hk : E.W.key m' = E.W.key m) (hkL : L.key m' = L.key m) :
    E.Inv L G' m' := by
  have key : ∀ x, (E.ph (G' x)).Waiting → (E.ph (G x)).Waiting := fun x hx => by
    by_cases e : x = t
    · subst e; exact hone hx
    · rwa [hG x e] at hx
  refine ⟨by rw [hh]; exact hI.vals, by rw [hh]; exact hI.mono,
    fun u v hu hv => hI.one u v (key u hu) (key v hv), fun u hu j hj hc hv => ?_, fun u hu => ?_,
    by rw [hh]; exact hI.zle_step hG hclk hzt,
    fun u hu => ?_, fun w hw hp => ?_, fun w hw hp => ?_, fun ho u hu => ?_,
    by rw [hh]; exact hI.round,
    fun u hu => if e : u = t then by subst e; exact hwx' hu
      else by rw [hG u e] at hu ⊢; exact hI.wx u hu,
    fun j hj hc hv => by rw [hh] at hj hc hv ⊢; exact hwby j hj hc hv,
    fun u hu => if e : u = t then by subst e; exact hsxt hu
      else by rw [hG u e] at hu ⊢; exact hI.sx u hu, hF,
    fun u hu => Nat.lt_of_lt_of_le (if e : u = t then by subst e; exact hI.swex u (hsw.mpr hu)
      else by rw [hG u e] at hu; exact hI.swex u hu) hth,
    by rw [hh]; exact hI.rel, by rw [hh]; exact hI.relMono⟩
  rotate_right
  · unfold FEvent.newest; rw [hh]
    by_cases e : u = t
    · subst e; exact hI.swset ho u (hsw.mpr hu)
    · rw [hG u e] at hu; exact hI.swset ho u hu
  · rw [hh] at hj hc hv ⊢
    have hu' : E.ph (G u) = .w0 := by
      by_cases e : u = t
      · subst e; exact hw0 hu
      · rwa [hG u e] at hu
    exact VClock.le_trans (hI.hb u hu' j hj hc hv) (hclk u)
  · rw [hh]
    by_cases e : u = t
    · subst e; exact hw1 hu
    · rw [hG u e] at hu
      obtain ⟨i, hi, hi', hv, hc⟩ := hI.seen u hu
      exact ⟨i, hi, hi', hv, VClock.le_trans hc (hclk u)⟩
  · by_cases e : u = t
    · subst e; exact hlpt hu
    · rw [hG u e] at hu ⊢; exact hI.lp u hu
  · rw [hwt] at hw; rw [hk, hkL]
    by_cases e : w.1 = t
    · exact (htq w hw e).1 (by rw [← e]; exact hp)
    · rw [hG _ e] at hp; exact hI.qw w hw hp
  · rw [hwt] at hw; rw [hk] at hp
    obtain ⟨h1, h2⟩ := hI.q w hw hp
    refine ⟨?_, ?_⟩
    · by_cases e : w.1 = t
      · rw [e]; exact (htq w hw e).2 hp
      · rw [hG _ e]; exact h1
    · unfold FEvent.newest; rw [hh]
      rcases h2 with h | ⟨u, hu⟩
      · exact .inl h
      · refine .inr ⟨u, ?_⟩
        by_cases e : u = t
        · subst e; exact hsw.mp hu
        · rw [hG u e]; exact hu

/-- A step of `t` that keeps the writes and the futex queue (a read, a return from a futex wait,
a change of `t`'s lock place): the other threads keep their ghost values, and `t` changes its
place as the premises say and keeps its waiter role (`hwxt`). -/
theorem Inv.move {G G' : ThreadId → γ} {m m' : Mem} {t : ThreadId} (hI : E.Inv L G m)
    (hG : ∀ u, u ≠ t → G' u = G u) (hh : E.W.hist m' = E.W.hist m)
    (hwt : m'.waiters = m.waiters) (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hth : m.threads.size ≤ m'.threads.size)
    (hone : (E.ph (G' t)).Waiting → (E.ph (G t)).Waiting)
    (hw0 : E.ph (G' t) = .w0 → E.ph (G t) = .w0)
    (hw1 : E.ph (G' t) = .w1 → ∃ i < (E.W.hist m).size, Cur (E.W.hist m) i ∧
      (E.W.hist m)[i]!.Val (1 : BitVec 32) ∧
      VClock.le (E.W.hist m)[i]!.clock (m'.clocks[t]!) = true)
    (hzt : E.Live (G' t) → ResetsLe (E.W.hist m) (m'.clocks[t]!))
    (hsw : E.ph (G t) = .sw ↔ E.ph (G' t) = .sw)
    (hlpt : E.ph (G' t) ≠ .out →
      L.ph (G' t) = .out ∨ ((E.ph (G' t)).Setting ∧ L.ph (G' t) = .gone) ∨
        (E.ph (G' t) = .w1 ∧ L.ph (G' t) = .away))
    (htq : ∀ w ∈ m.waiters, w.1 = t →
      (E.ph (G' t) = .w1 → w.2 = E.W.key m ∨ w.2 = L.key m) ∧ (w.2 = E.W.key m → E.ph (G' t) = .w1))
    (hwxt : E.wx (G t) → E.wx (G' t)) (hsxt : (E.ph (G' t)).Setting → E.sx (G' t))
    (hF : E.W.Fresh m') (hk : E.W.key m' = E.W.key m) (hkL : L.key m' = L.key m) :
    E.Inv L G' m' :=
  hI.moveW hG hh hwt hclk hth hone hw0 hw1 hzt hsw hlpt htq (fun h => hwxt (hI.wx t (hone h)))
    (fun _ hj hc hv => hI.wby_of hG hwxt hclk hj hc hv) hsxt hF hk hkL

/-- The waiter's successful `cmpxchg(unset → waiting)` (`w0` → `w1`). -/
theorem Inv.casOk {G G' : ThreadId → γ} {m m' : Mem} {t : ThreadId} {ord : AtomicOrder}
    (hI : E.Inv L G m) (hG : ∀ u, u ≠ t → G' u = G u) (ht0 : E.ph (G t) = .w0)
    (ht1 : E.ph (G' t) = .w1) (hlpt : L.ph (G' t) = .out)
    (hv0 : (E.newest m).Val (0 : BitVec 32))
    (hh : E.W.hist m' = (E.W.hist m).push (Word.rmwEnt m' t ord (E.newest m) (1 : BitVec 32)))
    (hwt : m'.waiters = m.waiters) (hnq : ∀ w ∈ m.waiters, w.1 ≠ t)
    (hpos : 0 < (E.W.hist m).size) (hth : m.threads.size ≤ m'.threads.size)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hwxt : E.wx (G t) → E.wx (G' t)) (hF : E.W.Fresh m') (hk : E.W.key m' = E.W.key m)
    (hkL : L.key m' = L.key m) :
    E.Inv L G' m' := by
  have hsz : (E.W.hist m').size = (E.W.hist m).size + 1 := by rw [hh]; simp
  have hold : ∀ j, j < (E.W.hist m).size → (E.W.hist m')[j]! = (E.W.hist m)[j]! := fun j hj => by
    rw [hh]; exact Word.get_push_lt hj
  have hnew : (E.W.hist m')[(E.W.hist m).size]!.Val (1 : BitVec 32) := by
    rw [hh, Word.get_push_eq]; exact rmwEnt_val
  -- `t` is the only waiter
  have hot : ∀ u, u ≠ t → ¬ (E.ph (G u)).Waiting := fun u hu hw => hu (hI.one u t hw (.inl ht0))
  have key : ∀ u, u ≠ t → ¬ (E.ph (G' u)).Waiting := fun u hu hw => by
    rw [hG u hu] at hw; exact hot u hu hw
  have hwx : E.wx (G' t) := hwxt (hI.wx t (.inl ht0))
  have hx0 : ¬ (Word.rmwEnt m' t ord (E.newest m) (1 : BitVec 32)).Val (0 : BitVec 32) :=
    fun hv => absurd (val_eq rmwEnt_val hv) (by decide)
  have hcu : ∀ i, Cur (E.W.hist m') i → Cur (E.W.hist m) i := fun i h => by
    rw [hh] at h; exact h.of_push
  refine ⟨fun j hj => ?_, fun i j a b hc hij hj ha hb => ?_, fun u v hu hv => ?_,
    fun u hu => ?_, fun u hu => ?_, fun u hu => by
      rw [hh]; exact (hI.zle_step hG hclk (fun _ => (hI.zle t (hI.live (.inl ht0))).trans
        (hclk t)) u hu).push fun hv => absurd hv hx0,
    fun u hu => ?_, fun w hw hp => ?_, fun w hw hp => ?_,
    fun ho u hu => ?_, by rw [hh]; exact fun ho => (hI.round ho).push hx0,
    fun u hu => if e : u = t then e ▸ hwx else absurd hu (key u e),
    fun j hj hc hv => ?_,
    fun u hu => if e : u = t then by subst e; rw [ht1] at hu; rcases hu with hu | hu <;> cases hu
      else by rw [hG u e] at hu ⊢; exact hI.sx u hu, hF,
    fun u hu => if e : u = t then by subst e; rw [ht1] at hu; cases hu
      else by rw [hG u e] at hu; exact Nat.lt_of_lt_of_le (hI.swex u hu) hth,
    by rw [hh]; exact Word.rel_push hI.rel fun hv => absurd (val_eq rmwEnt_val hv) (by decide),
    by rw [hh]; exact Cur.relMono_push hI.relMono Word.rmwEnt_relLe⟩
  rotate_right
  · -- the `waiting` writes: the new one is `t`'s
    rw [hsz] at hj
    rcases (by omega : j < (E.W.hist m).size ∨ j = (E.W.hist m).size) with hj' | rfl
    · rw [hold j hj'] at hv ⊢; exact hI.wby_of hG hwxt hclk hj' (hcu j hc) hv
    · refine ⟨t, hwx, ?_⟩
      rw [hh, Word.get_push_eq]; exact VClock.le_refl _
  rotate_right
  · -- no setter at `sw`: the newest write was `unset`
    exfalso
    have eu : u ≠ t := fun e => by rw [e, ht1] at hu; cases hu
    rw [hG u eu] at hu
    have := val_eq hv0 (hI.swset ho u hu); cases this
  · rw [hsz] at hj
    rcases (by omega : j < (E.W.hist m).size ∨ j = (E.W.hist m).size) with hj | rfl
    · rw [hold j hj]; exact hI.vals j hj
    · exact ⟨1, by omega, hnew⟩
  · rw [hsz] at hj
    rcases (by omega : j < (E.W.hist m).size ∨ j = (E.W.hist m).size) with hj' | rfl
    · rw [hold i (by omega)] at ha; rw [hold j hj'] at hb
      exact hI.mono i j a b (hcu i hc) hij hj' ha hb
    · have hb1 := val_eq hb hnew; subst hb1
      rcases (by omega : i < (E.W.hist m).size ∨ i = (E.W.hist m).size) with hi | rfl
      · rw [hold i hi] at ha
        have := hI.mono i _ a 0 (hcu i hc) (by omega) (by omega) ha hv0
        simp at this ⊢; omega
      · have := val_eq ha hnew; subst this; exact Nat.le_refl _
  · by_cases eu : u = t
    · by_cases ev : v = t
      · rw [eu, ev]
      · exact absurd hv (key v ev)
    · exact absurd hu (key u eu)
  · exfalso
    by_cases eu : u = t
    · subst eu; rw [ht1] at hu; cases hu
    · exact key u eu (.inl hu)
  · by_cases eu : u = t
    · subst eu
      refine ⟨(E.W.hist m).size, by omega, fun k _ _ => by omega, hnew, ?_⟩
      rw [hh, Word.get_push_eq]; exact VClock.le_refl _
    · exact absurd (.inr hu) (key u eu)
  · by_cases eu : u = t
    · subst eu; exact .inl hlpt
    · rw [hG u eu] at hu ⊢; exact hI.lp u hu
  · rw [hwt] at hw; rw [hk, hkL]
    have e := hnq w hw
    rw [hG _ e] at hp; exact hI.qw w hw hp
  · rw [hwt] at hw; rw [hk] at hp
    exfalso
    have e := hnq w hw
    exact hot _ e (.inr (hI.q w hw hp).1)

/-- A setter's release `xchg(is_set)` (`out` → `sw` if it read `waiting`, else `sd`). -/
theorem Inv.xchg {G G' : ThreadId → γ} {m m' : Mem} {t : ThreadId} {ord : AtomicOrder}
    (hI : E.Inv L G m) (hG : ∀ u, u ≠ t → G' u = G u) (ht0 : E.ph (G t) = .out)
    (ht1 : (E.ph (G' t)).Setting)
    (hsw : (E.newest m).Val (1 : BitVec 32) → E.ph (G' t) = .sw)
    (hlpt : L.ph (G' t) = .out ∨ L.ph (G' t) = .gone) (hrel : ord.isRel = true)
    (hh : E.W.hist m' = (E.W.hist m).push (Word.rmwEnt m' t ord (E.newest m) (2 : BitVec 32)))
    (hwt : m'.waiters = m.waiters) (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hth : m.threads.size ≤ m'.threads.size) (ht' : t < m'.threads.size)
    (hnq : ∀ w ∈ m.waiters, w.1 ≠ t) (hwxt : E.wx (G t) → E.wx (G' t))
    (hsx : E.sx (G' t)) (hF : E.W.Fresh m') (hk : E.W.key m' = E.W.key m)
    (hkL : L.key m' = L.key m) :
    E.Inv L G' m' := by
  have hsz : (E.W.hist m').size = (E.W.hist m).size + 1 := by rw [hh]; simp
  have hold : ∀ j, j < (E.W.hist m).size → (E.W.hist m')[j]! = (E.W.hist m)[j]! := fun j hj => by
    rw [hh]; exact Word.get_push_lt hj
  have hnew : (E.W.hist m')[(E.W.hist m).size]!.Val (2 : BitVec 32) := by
    rw [hh, Word.get_push_eq]; exact rmwEnt_val
  have hnw : ¬ (E.ph (G' t)).Waiting := fun hw => by
    rcases ht1 with h | h <;> rw [h] at hw <;> rcases hw with h | h <;> cases h
  have key : ∀ x, (E.ph (G' x)).Waiting → (E.ph (G x)).Waiting ∧ x ≠ t := fun x hx => by
    by_cases e : x = t
    · subst e; exact absurd hx hnw
    · rw [hG x e] at hx; exact ⟨hx, e⟩
  have hx0 : ¬ (Word.rmwEnt m' t ord (E.newest m) (2 : BitVec 32)).Val (0 : BitVec 32) :=
    fun hv => absurd (val_eq rmwEnt_val hv) (by decide)
  have hcu : ∀ i, Cur (E.W.hist m') i → Cur (E.W.hist m) i := fun i h => by
    rw [hh] at h; exact h.of_push
  refine ⟨fun j hj => ?_, fun i j a b hc hij hj ha hb => ?_, fun u v hu hv => ?_,
    fun u hu j hj hc hv => ?_, fun u hu => ?_, fun u hu => by
      rw [hh]; exact (hI.zle_step hG hclk (fun h => absurd ht1 h.2) u hu).push
        fun hv => absurd hv hx0,
    fun u hu => ?_, fun w hw hp => ?_, fun w hw hp => ?_,
    fun _ _ _ => ?_, by rw [hh]; exact fun ho => (hI.round ho).push hx0,
    fun u hu => wx_of hG hwxt (hI.wx u (key u hu).1), fun j hj hc hv => ?_,
    fun u hu => if e : u = t then by subst e; exact hsx
      else by rw [hG u e] at hu ⊢; exact hI.sx u hu, hF,
    fun u hu => if e : u = t then e ▸ ht'
      else by rw [hG u e] at hu; exact Nat.lt_of_lt_of_le (hI.swex u hu) hth,
    by rw [hh]; exact Word.rel_push hI.rel fun _ => Word.rmwEnt_rel hrel,
    by rw [hh]; exact Cur.relMono_push hI.relMono Word.rmwEnt_relLe⟩
  rotate_right
  · rw [hsz] at hj
    rcases (by omega : j < (E.W.hist m).size ∨ j = (E.W.hist m).size) with hj' | rfl
    · rw [hold j hj'] at hv ⊢; exact hI.wby_of hG hwxt hclk hj' (hcu j hc) hv
    · have := val_eq hv hnew; cases this
  rotate_right
  · unfold FEvent.newest; rw [hsz, Nat.add_sub_cancel]; exact hnew
  · rw [hsz] at hj
    rcases (by omega : j < (E.W.hist m).size ∨ j = (E.W.hist m).size) with hj | rfl
    · rw [hold j hj]; exact hI.vals j hj
    · exact ⟨2, by omega, hnew⟩
  · rw [hsz] at hj
    rcases (by omega : j < (E.W.hist m).size ∨ j = (E.W.hist m).size) with hj' | rfl
    · rw [hold i (by omega)] at ha; rw [hold j hj'] at hb
      exact hI.mono i j a b (hcu i hc) hij hj' ha hb
    · have hb2 := val_eq hb hnew; subst hb2
      rcases (by omega : i < (E.W.hist m).size ∨ i = (E.W.hist m).size) with hi | rfl
      · rw [hold i hi] at ha
        rcases hI.val3 hi ha with rfl | rfl | rfl <;> decide
      · have := val_eq ha hnew; subst this; exact Nat.le_refl _
  · exact hI.one u v (key u hu).1 (key v hv).1
  · have hu' := key u (.inl hu)
    rw [hG u hu'.2] at hu
    rw [hsz] at hj
    rcases (by omega : j < (E.W.hist m).size ∨ j = (E.W.hist m).size) with hj' | rfl
    · rw [hold j hj'] at hv ⊢
      exact VClock.le_trans (hI.hb u hu j hj' (hcu j hc) hv) (hclk u)
    · have := val_eq hv hnew; cases this
  · have hu' := key u (.inr hu)
    rw [hG u hu'.2] at hu
    obtain ⟨i, hi, hi', hv, hc⟩ := hI.seen u hu
    exact ⟨i, by omega, by rw [hh]; exact hi'.push hx0, by rw [hold i hi]; exact hv,
      by rw [hold i hi]; exact VClock.le_trans hc (hclk u)⟩
  · by_cases eu : u = t
    · subst eu
      rcases hlpt with h | h
      · exact .inl h
      · exact .inr (.inl ⟨ht1, h⟩)
    · rw [hG u eu] at hu ⊢; exact hI.lp u hu
  · rw [hwt] at hw; rw [hk, hkL]
    have e := hnq w hw
    rw [hG _ e] at hp; exact hI.qw w hw hp
  · rw [hwt] at hw; rw [hk] at hp
    have e := hnq w hw
    obtain ⟨h1, h2⟩ := hI.q w hw hp
    refine ⟨by rw [hG _ e]; exact h1, .inr ?_⟩
    rcases h2 with h | ⟨u, hu⟩
    · exact ⟨t, hsw h⟩
    · have eu : u ≠ t := fun e => by rw [e, ht0] at hu; cases hu
      exact ⟨u, by rw [hG u eu]; exact hu⟩

/-- The waiter's sleep at the word, which held `waiting`. -/
theorem Inv.sleep {G : ThreadId → γ} {m M : Mem} {t : ThreadId} (hI : E.Inv L G m)
    (ht : E.ph (G t) = .w1) (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (M.clocks[u]!) = true)
    (hwt : M.waiters = m.waiters) (hth : m.threads.size ≤ M.threads.size)
    (hh : E.W.hist M = E.W.hist m) (hv : (E.newest m).Val (1 : BitVec 32))
    (hF : E.W.Fresh M) (hk : E.W.key M = E.W.key m) (hkL : L.key M = L.key m) :
    E.Inv L G { M with waiters := M.waiters.push (t, E.W.key m) } := by
  have hh' : E.W.hist { M with waiters := M.waiters.push (t, E.W.key m) } = E.W.hist m := hh
  have hk' : E.W.key { M with waiters := M.waiters.push (t, E.W.key m) } = E.W.key m := hk
  have hkL' : L.key { M with waiters := M.waiters.push (t, E.W.key m) } = L.key m := hkL
  refine ⟨by rw [hh']; exact hI.vals, by rw [hh']; exact hI.mono, hI.one,
    fun u hu j hj hc hv => ?_, fun u hu => ?_,
    by rw [hh']; exact fun u hu => (hI.zle u hu).trans (hclk u), hI.lp, fun w hw hp => ?_,
    fun w hw hp => ?_,
    fun ho u hu => by unfold FEvent.newest; rw [hh']; exact hI.swset ho u hu,
    by rw [hh']; exact hI.round, hI.wx,
    fun j hj hc hv => by
      rw [hh'] at hj hc hv ⊢; exact hI.wby_of (t := t) (fun _ _ => rfl) id hclk hj hc hv,
    hI.sx, hF, fun u hu => Nat.lt_of_lt_of_le (hI.swex u hu) hth,
    by rw [hh']; exact hI.rel, by rw [hh']; exact hI.relMono⟩
  · rw [hh'] at hj hc hv ⊢; exact VClock.le_trans (hI.hb u hu j hj hc hv) (hclk u)
  · rw [hh']
    obtain ⟨i, hi, hi', hv, hc⟩ := hI.seen u hu
    exact ⟨i, hi, hi', hv, VClock.le_trans hc (hclk u)⟩
  · rw [hk', hkL']
    rcases Array.mem_push.mp hw with hw | rfl
    · rw [hwt] at hw; exact hI.qw w hw hp
    · exact .inl rfl
  · unfold FEvent.newest; rw [hh']; rw [hk'] at hp
    rcases Array.mem_push.mp hw with hw | rfl
    · rw [hwt] at hw; exact hI.q w hw hp
    · exact ⟨ht, .inl hv⟩

/-- Threads that leave the futex queue, with any change of the pending wakes: no other thread loses
a wake-up, because the event's invariant asks the newest write, not a pending wake, why a queued
waiter goes on (`Inv.q`). -/
theorem Inv.dequeue {G : ThreadId → γ} {m : Mem} (hI : E.Inv L G m) (t : ThreadId)
    {ws : Array (ThreadId × FutexKey)} (wk : Array ThreadId) (h : ∀ w ∈ ws, w ∈ m.waiters) :
    E.Inv L G { m with current := t, waiters := ws, woken := wk } :=
  { hI with
    qw := fun w hw => hI.qw w (h w hw)
    q := fun w hw => hI.q w (h w hw) }

/-- The setter's wake of every waiter at the word (`sw` → `sd`; one waiter at a time, so the
wake of at least one waiter empties the queue at the word). -/
theorem Inv.wake {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {g : γ} {c : Nat}
    {cs : List Nat} (hI : E.Inv L G m) (ht : E.ph (G t) = .sw) (hg : E.ph g = .sd)
    (hgo : L.ph g = .out ∨ L.ph g = .gone)
    (hc : 1 ≤ c) (hwxg : E.wx (G t) → E.wx g) (hsxg : E.sx (G t) → E.sx g)
    (h : ((Thread.futexWake (E.W.key m) c cs).run { m with current := t }).run =
      some (.ok ((), m'))) :
    E.Inv L (upd G t g) m' := by
  have hm' := Proto.modify_ok h
  subst hm'
  have hnw : ∀ x, (E.ph (upd G t g x)).Waiting → (E.ph (G x)).Waiting ∧ x ≠ t := fun x hx => by
    by_cases e : x = t
    · subst e; rw [upd_self, hg] at hx; rcases hx with h | h <;> cases h
    · rw [upd_ne _ _ e] at hx; exact ⟨hx, e⟩
  -- a waiter left at the word was woken
  have hgone : ∀ w ∈ m.waiters, w.2 = E.W.key m →
      (Thread.wakeSet m.waiters (E.W.key m) c cs).contains w.1 = true := fun w hw hp => by
    have hne : ((m.waiters.filter (·.2 == E.W.key m)).toList.map (·.1)) ≠ [] := by
      intro he
      have : w.1 ∈ ((m.waiters.filter (·.2 == E.W.key m)).toList.map (·.1)) :=
        List.mem_map.mpr ⟨w, by simp [hw, hp], rfl⟩
      rw [he] at this; cases this
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _
      (Thread.wakePick_ne_nil (cs := cs) (by omega : 0 < c) hne)
    have hu' : u ∈ Thread.wakeSet m.waiters (E.W.key m) c cs := by
      unfold Thread.wakeSet; exact List.mem_toArray.mpr hu
    obtain ⟨w', hw', hp', rfl⟩ := Thread.mem_wakeSet hu'
    have e : w'.1 = w.1 := hI.one _ _ (.inr (hI.q w' hw' hp').1) (.inr (hI.q w hw hp).1)
    rw [← e]; exact Array.contains_iff_mem.mpr hu'
  refine ⟨hI.vals, hI.mono, fun u v hu hv => hI.one u v (hnw u hu).1 (hnw v hv).1,
    fun u hu j hj hc hv => ?_, fun u hu => ?_,
    hI.zle_step (fun u hu => upd_ne _ _ hu) (fun _ => VClock.le_refl _) (fun h => by
      rw [upd_self] at h; exact absurd (.inr hg) h.2),
    fun u hu => ?_, fun w hw hp => ?_,
    fun w hw hp => ?_, fun ho u hu => ?_, hI.round,
    fun u hu => by have := hnw u hu; rw [upd_ne _ _ this.2]; exact hI.wx u this.1,
    fun j hj hc hv => hI.wby_of (fun u hu => upd_ne _ _ hu) (by rw [upd_self]; exact hwxg)
      (fun _ => VClock.le_refl _) hj hc hv,
    fun u hu => if e : u = t then by subst e; rw [upd_self]; exact hsxg (hI.sx u (.inl ht))
      else by rw [upd_ne _ _ e] at hu ⊢; exact hI.sx u hu, hI.fresh,
    fun u hu => if e : u = t then by subst e; rw [upd_self, hg] at hu; cases hu
      else by rw [upd_ne _ _ e] at hu; exact hI.swex u hu, hI.rel, hI.relMono⟩
  · have := hnw u (.inl hu); rw [upd_ne _ _ this.2] at hu; exact hI.hb u hu j hj hc hv
  · have := hnw u (.inr hu); rw [upd_ne _ _ this.2] at hu; exact hI.seen u hu
  · by_cases e : u = t
    · subst e; rw [upd_self] at hu ⊢
      rcases hgo with h | h
      · exact .inl h
      · exact .inr (.inl ⟨.inr hg, h⟩)
    · rw [upd_ne _ _ e] at hu ⊢; exact hI.lp u hu
  · simp only [Array.mem_filter] at hw
    by_cases e : w.1 = t
    · rw [e, upd_self, hg] at hp; cases hp
    · rw [upd_ne _ _ e] at hp; exact hI.qw w hw.1 hp
  · have hw' : w ∈ m.waiters ∧
        (Thread.wakeSet m.waiters (E.W.key m) c cs).contains w.1 = false := by
      simpa [Array.mem_filter] using hw
    rw [hgone w hw'.1 hp] at hw'
    cases hw'.2
  · by_cases e : u = t
    · subst e; rw [upd_self, hg] at hu; cases hu
    · rw [upd_ne _ _ e] at hu; exact hI.swset ho u hu

/-- **The reset** (`unset` stored by `t`, out of the event's code, when no other thread is live):
it starts a round, whose one write is below `t`'s clock. No thread is a waiter (waiters are
live); a setter may still be at its wake (`sw`). `hz`: every earlier reset happened before `t`
(`Inv.zle`, `t` is live). -/
theorem Inv.reset {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {ord : AtomicOrder}
    (hI : E.Inv L G m) (hrx : E.rx (G t)) (hsole : ∀ u, E.Live (G u) → u = t)
    (ht : E.ph (G t) = .out) (hlv : E.Live (G t))
    (hh : E.W.hist m' = (E.W.hist m).push (Word.storeEnt m' t ord (0 : BitVec 32)))
    (hwt : m'.waiters = m.waiters)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hth : m.threads.size ≤ m'.threads.size)
    (hF : E.W.Fresh m') (hk : E.W.key m' = E.W.key m) (hkL : L.key m' = L.key m) :
    E.Inv L G m' := by
  have hsz : (E.W.hist m').size = (E.W.hist m).size + 1 := by rw [hh]; simp
  have hold : ∀ j, j < (E.W.hist m).size → (E.W.hist m')[j]! = (E.W.hist m)[j]! := fun j hj => by
    rw [hh]; exact Word.get_push_lt hj
  have hnew : (E.W.hist m')[(E.W.hist m).size]!.Val (0 : BitVec 32) := by
    rw [hh, Word.get_push_eq]; exact Word.storeEnt_val E.W
  have hno : ∀ u, ¬ (E.ph (G u)).Waiting := fun u hu => by
    have e := hsole u (hI.live hu)
    subst e; rw [ht] at hu; rcases hu with h | h <;> cases h
  have hcu : ∀ i, i < (E.W.hist m').size → Cur (E.W.hist m') i → i = (E.W.hist m).size :=
    fun i hi h => by
      rw [hh] at h; have := h.push_unset (Word.storeEnt_val E.W); omega
  refine ⟨fun j hj => ?_, fun i j a b hc hij hj ha hb => ?_, fun u v hu _ => absurd hu (hno u),
    fun u hu => absurd (.inl hu) (hno u), fun u hu => absurd (.inr hu) (hno u), fun u hu => ?_,
    hI.lp, fun w _ hp => absurd (.inr hp) (hno w.1), fun w hw hp => ?_,
    fun ho => absurd hrx (ho _), fun ho => absurd hrx (ho _), hI.wx, fun j hj hc hv => ?_, hI.sx,
    hF, fun u hu => Nat.lt_of_lt_of_le (hI.swex u hu) hth,
    by rw [hh]; exact Word.rel_push hI.rel fun hv =>
      absurd (val_eq (Word.storeEnt_val E.W) hv) (by decide),
    fun i j hc hij hj => ?_⟩
  · rw [hsz] at hj
    rcases (by omega : j < (E.W.hist m).size ∨ j = (E.W.hist m).size) with hj | rfl
    · rw [hold j hj]; exact hI.vals j hj
    · exact ⟨0, by omega, hnew⟩
  · obtain rfl := hcu i (by omega) hc
    obtain rfl : j = (E.W.hist m).size := by omega
    have := val_eq ha hb; subst this; exact Nat.le_refl _
  · obtain rfl := hsole u hu
    rw [hh]
    exact ((hI.zle u hlv).trans (hclk u)).push fun _ => VClock.le_refl _
  · rw [hwt] at hw; rw [hk] at hp
    exact absurd (.inr (hI.q w hw hp).1) (hno w.1)
  · obtain rfl := hcu j hj hc
    exact absurd (val_eq hnew hv) (by decide)
  · obtain rfl := hcu i (by omega) hc
    obtain rfl : j = (E.W.hist m).size := by omega
    exact VClock.le_refl _

/-- A change of `t`'s ghost value that keeps its place in the event's code. -/
theorem Inv.relabel {G G' : ThreadId → γ} {m : Mem} {t : ThreadId} (hI : E.Inv L G m)
    (hG : ∀ u, u ≠ t → G' u = G u) (hph : E.ph (G' t) = E.ph (G t))
    (hlpt : E.ph (G' t) ≠ .out →
      L.ph (G' t) = .out ∨ ((E.ph (G' t)).Setting ∧ L.ph (G' t) = .gone) ∨
        (E.ph (G' t) = .w1 ∧ L.ph (G' t) = .away))
    (hwxt : E.wx (G t) → E.wx (G' t)) (hsxt : E.sx (G t) → E.sx (G' t))
    (hml : E.MayLive t (G t) (G' t) m := by first | exact .inl fun _ h => h | exact .inr .inl) :
    E.Inv L G' m :=
  hI.move hG rfl rfl (fun _ => VClock.le_refl _) (Nat.le_refl _) (by rw [hph]; exact id)
    (by rw [hph]; exact id) (fun h => hI.seen t (by rw [← hph]; exact h)) (hI.zle_of hml)
    (by rw [hph])
    hlpt (fun w hw e => ⟨fun h => hI.qw w hw (by rw [e, ← hph]; exact h),
      fun h => by rw [hph, ← e]; exact (hI.q w hw h).1⟩) hwxt
    (fun h => hsxt (hI.sx t (by rw [← hph]; exact h))) hI.fresh rfl rfl

/-- A step that keeps the writes and the futex queue and only moves the clocks forward (a step of
a thread on its own part), with a change of `t`'s ghost value that keeps its places. -/
theorem Inv.frame {G G' : ThreadId → γ} {m m' : Mem} {t : ThreadId} (hI : E.Inv L G m)
    (hG : ∀ u, u ≠ t → G' u = G u) (hph : E.ph (G' t) = E.ph (G t))
    (hlph : L.ph (G' t) = L.ph (G t)) (hh : E.W.hist m' = E.W.hist m)
    (hwt : m'.waiters = m.waiters)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hth : m.threads.size ≤ m'.threads.size)
    (hwxt : E.wx (G t) → E.wx (G' t)) (hsxt : E.sx (G t) → E.sx (G' t))
    (hF : E.W.Fresh m') (hk : E.W.key m' = E.W.key m) (hkL : L.key m' = L.key m)
    (hml : E.MayLive t (G t) (G' t) m := by first | exact .inl fun _ h => h | exact .inr .inl) :
    E.Inv L G' m' :=
  hI.move hG hh hwt hclk hth (by rw [hph]; exact id) (by rw [hph]; exact id)
    (fun h => let ⟨i, hi, hi', hv, hc⟩ := hI.seen t (by rw [← hph]; exact h)
      ⟨i, hi, hi', hv, VClock.le_trans hc (hclk t)⟩)
    (fun h => (hI.zle_of hml h).trans (hclk t)) (by rw [hph])
    (fun h => by rw [hph] at h ⊢; rw [hlph]; exact hI.lp t h)
    (fun w hw e => ⟨fun h => hI.qw w hw (by rw [e, ← hph]; exact h),
      fun h => by rw [hph, ← e]; exact (hI.q w hw h).1⟩) hwxt
    (fun h => hsxt (hI.sx t (by rw [← hph]; exact h))) hF hk hkL

/-- **A thread out of the event's code or done (`out`, `sd`) gets any ghost value there, also one
without its waiter role** (`g`, at `out` or `sd`; a client's own ghost step: a waiter that will
not wait again, e.g. before it ends). The writes and the queue stay. When the step makes `t` live,
every reset happened before it (`hml`, `MayLive`). `Inv.wby` is kept through the client's witness
`hwby`: each `waiting` write of the round happened before a thread that may wait after the step (the thread itself when it keeps the role, `Inv.toOut`; a thread that joined it and may
wait when it gives the role up). With neither role `t` is out of the word's live set
(`FEvent.Live`, `Live.ok_upd`), so a later plain access to the word need not be below it. At
`sd` the thread is out of the lock's code or gone from it (`hgo`) and may set (`hsx`). -/
theorem Inv.leave {G : ThreadId → γ} {m : Mem} {t : ThreadId} {g : γ} (hI : E.Inv L G m)
    (ht : E.ph (G t) = .out ∨ E.ph (G t) = .sd) (hg : E.ph g = .out ∨ E.ph g = .sd)
    (hgo : E.ph g = .sd → L.ph g = .out ∨ L.ph g = .gone) (hsx : E.ph g = .sd → E.sx g)
    (hwby : ∀ j < (E.W.hist m).size, Cur (E.W.hist m) j →
      (E.W.hist m)[j]!.Val (1 : BitVec 32) →
      ∃ u, E.wx (upd G t g u) ∧ VClock.le (E.W.hist m)[j]!.clock (m.clocks[u]!) = true)
    (hml : E.MayLive t (G t) g m := by first | exact .inl fun _ h => h | exact .inr .inl) :
    E.Inv L (upd G t g) m := by
  have hgt : E.ph (upd G t g t) = .out ∨ E.ph (upd G t g t) = .sd := by rw [upd_self]; exact hg
  have hnw : ¬ (E.ph (upd G t g t)).Waiting := fun h => by
    rcases hgt with e | e <;> rw [e] at h <;> rcases h with h | h <;> cases h
  refine hI.moveW (fun u hu => upd_ne _ _ hu) rfl rfl (fun _ => VClock.le_refl _) (Nat.le_refl _)
    (fun h => absurd h hnw) (fun h => ?_) (fun h => ?_)
    (fun h => hI.zle_of hml (by rwa [upd_self] at h))
    ⟨fun h => (by rcases ht with e | e <;> rw [e] at h <;> cases h), fun h => ?_⟩
    (fun h => ?_)
    (fun w hw e => ⟨fun h => ?_, fun h => by
      have := (hI.q w hw h).1; rw [e] at this; rcases ht with e' | e' <;> rw [e'] at this <;>
        cases this⟩)
    (fun h => absurd h hnw) hwby
    (fun h => by
      rw [upd_self] at h ⊢
      rcases h with e | e
      · rcases hg with e' | e' <;> rw [e'] at e <;> cases e
      · exact hsx e) hI.fresh rfl rfl
  all_goals first
    | (rcases hgt with e | e <;> rw [e] at h <;> cases h)
    | (rw [upd_self] at h ⊢
       have hsd : E.ph g = .sd := hg.resolve_left h
       rcases hgo hsd with e | e
       · exact .inl e
       · exact .inr (.inl ⟨.inr hsd, e⟩))

/-- **`Inv.leave` when each thread that may wait is below one that may wait after the step**
(`hle`; a thread that joined `t` and may wait covers `t`, which gives its role up): the witness
of each `waiting` write (`Inv.wby`) moves along `hle`. -/
theorem Inv.leaveTo {G : ThreadId → γ} {m : Mem} {t : ThreadId} {g : γ} (hI : E.Inv L G m)
    (ht : E.ph (G t) = .out ∨ E.ph (G t) = .sd) (hg : E.ph g = .out ∨ E.ph g = .sd)
    (hgo : E.ph g = .sd → L.ph g = .out ∨ L.ph g = .gone) (hsx : E.ph g = .sd → E.sx g)
    (hle : ∀ v, E.wx (G v) →
      ∃ u, E.wx (upd G t g u) ∧ VClock.le (m.clocks[v]!) (m.clocks[u]!) = true)
    (hml : E.MayLive t (G t) g m := by first | exact .inl fun _ h => h | exact .inr .inl) :
    E.Inv L (upd G t g) m :=
  hI.leave ht hg hgo hsx (fun j hj hcur hv =>
    let ⟨v, hv', hc⟩ := hI.wby j hj hcur hv
    let ⟨u, hu, hl⟩ := hle v hv'
    ⟨u, hu, VClock.le_trans hc hl⟩) hml

/-- **A thread out of the event's code or done (`out`, `sd`) gets a ghost value there** (`g`, at
`out` or `sd`; a client's own ghost step, e.g. a setter's end after its `set`, before it sets or
waits again, or a setter that finds the event set, `Fits.doneSet`): the writes and the queue stay,
it keeps its waiter role (`hwx`), and at `sd` it is out of the lock's code or gone from it (`hgo`)
and may set (`hsx`). -/
theorem Inv.toOut {G : ThreadId → γ} {m : Mem} {t : ThreadId} {g : γ} (hI : E.Inv L G m)
    (ht : E.ph (G t) = .out ∨ E.ph (G t) = .sd) (hg : E.ph g = .out ∨ E.ph g = .sd)
    (hgo : E.ph g = .sd → L.ph g = .out ∨ L.ph g = .gone) (hwx : E.wx (G t) → E.wx g)
    (hsx : E.ph g = .sd → E.sx g)
    (hml : E.MayLive t (G t) g m := by first | exact .inl fun _ h => h | exact .inr .inl) :
    E.Inv L (upd G t g) m :=
  hI.leave ht hg hgo hsx (fun _ hj hcur hv =>
    hI.wby_of (fun u hu => upd_ne _ _ hu) (by rw [upd_self]; exact hwx)
      (fun _ => VClock.le_refl _) hj hcur hv) hml

/-- **A thread out of the event's code gets another ghost value out of it** (`Inv.toOut` at
`out`; a client's change of its program place or part), keeping its waiter role. -/
theorem Inv.out_upd {G : ThreadId → γ} {m : Mem} {t : ThreadId} {g : γ} (hI : E.Inv L G m)
    (h₀ : E.ph (G t) = .out) (h₁ : E.ph g = .out) (hwx : E.wx (G t) → E.wx g)
    (hml : E.MayLive t (G t) g m := by first | exact .inl fun _ h => h | exact .inr .inl) :
    E.Inv L (upd G t g) m :=
  hI.toOut (.inl h₀) (.inl h₁) (fun h => by rw [h₁] at h; cases h) hwx
    (fun h => by rw [h₁] at h; cases h) hml

/-- **The word's live set after a ghost step of `t` that adds no thread to it** (`Inv.leave`: `t`
gives up its roles, or keeps them): the word is fine for the smaller set (`Word.Ok.anti`), so a
plain access to it need not be below `t` any more. -/
theorem Live.ok_upd {G : ThreadId → γ} {m : Mem} {t : ThreadId} {g : γ}
    (hw : E.W.Ok m (fun u => E.Live (G u))) (hl : E.Live g → E.Live (G t)) :
    E.W.Ok m (fun u => E.Live (upd G t g u)) :=
  hw.anti fun u hu => by
    by_cases e : u = t
    · subst e; rw [upd_self] at hu; exact hl hu
    · rwa [upd_ne _ _ e] at hu

/-- **A step of another component of the protocol** (a condition's code) by `t`, which keeps
`t`'s place in the event and the word's writes: `t` keeps its lock place or goes `out` of the
lock, and a new waiter in the futex queue is `t` at another word, not as the event's waiter. -/
theorem Inv.other {G G' : ThreadId → γ} {m m' : Mem} {t : ThreadId} (hI : E.Inv L G m)
    (hG : ∀ u, u ≠ t → G' u = G u) (hph : E.ph (G' t) = E.ph (G t))
    (hlpt : E.ph (G t) ≠ .out → L.ph (G' t) = L.ph (G t) ∨ L.ph (G' t) = .out)
    (hh : E.W.hist m' = E.W.hist m)
    (hwt : ∀ w ∈ m'.waiters, w ∈ m.waiters ∨ (w.1 = t ∧ w.2 ≠ E.W.key m ∧ E.ph (G t) ≠ .w1))
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hth : m.threads.size ≤ m'.threads.size)
    (hwxt : E.wx (G t) → E.wx (G' t)) (hsxt : E.sx (G t) → E.sx (G' t))
    (hF : E.W.Fresh m') (hk : E.W.key m' = E.W.key m) (hkL : L.key m' = L.key m)
    (hml : E.MayLive t (G t) (G' t) m := by first | exact .inl fun _ h => h | exact .inr .inl) :
    E.Inv L G' m' := by
  have hp : ∀ u, E.ph (G' u) = E.ph (G u) := fun u => by
    by_cases e : u = t
    · subst e; exact hph
    · rw [hG u e]
  refine ⟨by rw [hh]; exact hI.vals, by rw [hh]; exact hI.mono,
    fun u v hu hv => hI.one u v (by rw [← hp]; exact hu) (by rw [← hp]; exact hv),
    fun u hu j hj hc hv => ?_, fun u hu => ?_,
    by rw [hh]; exact hI.zle_step hG hclk fun h => (hI.zle_of hml h).trans (hclk t),
    fun u hu => ?_, fun w hw hq => ?_, fun w hw hq => ?_,
    fun ho u hu => ?_, by rw [hh]; exact hI.round,
    fun u hu => wx_of hG hwxt (hI.wx u (by rw [← hp]; exact hu)),
    fun j hj hc hv => by rw [hh] at hj hc hv ⊢; exact hI.wby_of hG hwxt hclk hj hc hv,
    fun u hu => ?_, hF,
    fun u hu => Nat.lt_of_lt_of_le (hI.swex u (by rw [← hp]; exact hu)) hth,
    by rw [hh]; exact hI.rel, by rw [hh]; exact hI.relMono⟩
  · rw [hp] at hu; rw [hh] at hj hc hv ⊢
    exact VClock.le_trans (hI.hb u hu j hj hc hv) (hclk u)
  · rw [hp] at hu; rw [hh]
    obtain ⟨i, hi, hi', hv, hc⟩ := hI.seen u hu
    exact ⟨i, hi, hi', hv, VClock.le_trans hc (hclk u)⟩
  · rw [hp] at hu
    by_cases e : u = t
    · subst e
      rcases hI.lp u hu with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hlpt hu with h' | h'
        · exact .inl (h'.trans h)
        · exact .inl h'
      · rcases hlpt hu with h' | h'
        · exact .inr (.inl ⟨by rw [hph]; exact h1, h'.trans h2⟩)
        · exact .inl h'
      · rcases hlpt hu with h' | h'
        · exact .inr (.inr ⟨by rw [hph]; exact h1, h'.trans h2⟩)
        · exact .inl h'
    · rw [hG u e] at ⊢; exact hI.lp u hu
  · rw [hp] at hq; rw [hk, hkL]
    rcases hwt w hw with h | ⟨e, -, hn⟩
    · exact hI.qw w h hq
    · rw [e] at hq; exact absurd hq hn
  · rw [hk] at hq
    rcases hwt w hw with h | ⟨-, hn, -⟩
    · obtain ⟨h1, h2⟩ := hI.q w h hq
      refine ⟨by rw [hp]; exact h1, ?_⟩
      unfold FEvent.newest; rw [hh]
      rcases h2 with h2 | ⟨v, hv⟩
      · exact .inl h2
      · exact .inr ⟨v, by rw [hp]; exact hv⟩
    · exact absurd hq hn
  · rw [hp] at hu; unfold FEvent.newest; rw [hh]; exact hI.swset ho u hu
  · rw [hp] at hu
    by_cases e : u = t
    · subst e; exact hsxt (hI.sx u hu)
    · rw [hG u e]; exact hI.sx u hu

/-- **A lock step of a thread out of the event's code** keeps the event's invariant: the word's
writes and the futex queue at it stay (for a client's `FLock.Fits.stable`, whose `ok` excludes
the threads in the event's code; module doc). -/
theorem Inv.lstep {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {p : LPh} {h : Res}
    {B : ThreadId → Prop} (hI : E.Inv L G m) (hw : E.W.Ok m B) (hap : E.W.ApartL L.toLockWord)
    (hkne : E.W.key m ≠ L.key m) (hout : E.ph (G t) = .out)
    (hph : ∀ g q h, E.ph (L.set g q h) = E.ph g)
    (hwx : ∀ g q h, E.wx (L.set g q h) ↔ E.wx g) (hsx : ∀ g q h, E.sx (L.set g q h) ↔ E.sx g)
    (hs : L.Step t m m')
    (hrx : ∀ g q h, E.rx (L.set g q h) ↔ E.rx g := by intro _ _ _; exact Iff.rfl) :
    E.Inv L (upd G t (L.set (G t) p h)) m' := by
  have hoff : L.Off (E.W.cellsR m).heap.erase := by
    intro x h1 h2
    have hn : ¬ E.W.In (L.b, x) := by
      rintro ⟨hb, h3, h4⟩
      rcases hap with hb' | h | h
      · exact hb' hb
      · omega
      · omega
    simp [FHeap.erase, Word.cellsR, cellsAt_none hn]
  obtain ⟨σ, hA⟩ := hs.atomics (E.W.cellsR m).heap.erase hoff
  have hF : E.W.Fresh m' := Word.Fresh.amap
    (m := { m with current := t }) (m' := { m' with current := t }) hI.fresh hA hs.nextMsg
    (fun x h1 h2 => by
      have hcell := cellsAt_some (W := E.W.In) (l := (E.W.b, x)) ⟨rfl, h1, h2⟩
        (hw.cellIn ⟨rfl, h1, h2⟩) (m := m)
      intro hnone
      exact hcell (Option.map_eq_none_iff.mp hnone))
    (fun i l hl => (hw.loc i l hl).1)
  have hh := (hw.lockStep hs hap).2
  have hp : ∀ u, E.ph (upd G t (L.set (G t) p h) u) = E.ph (G u) := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self, hph]
    · rw [upd_ne _ _ e]
  have hx : ∀ u, E.wx (upd G t (L.set (G t) p h) u) ↔ E.wx (G u) := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self, hwx]
    · rw [upd_ne _ _ e]
  have hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true := fun u => by
    by_cases e : u = t
    · subst e; exact hs.mine
    · rw [hs.others u e]; exact VClock.le_refl _
  have hwq : ∀ w ∈ m'.waiters, w.2 ≠ L.key m → w ∈ m.waiters := fun w hw' hl =>
    (hs.waiters_mem w hl).mp hw'
  have hk : E.W.key m' = E.W.key m := hw.key_of_addrs hs.addrs
  refine ⟨by rw [hh]; exact hI.vals, by rw [hh]; exact hI.mono,
    fun u v hu hv => hI.one u v (by rw [← hp]; exact hu) (by rw [← hp]; exact hv),
    fun u hu j hj hc hv => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun w hw' hq => ?_,
    fun w hw' hq => ?_, fun ho u hu => ?_, by rw [hh]; exact hI.round,
    fun u hu => (hx u).mpr (hI.wx u (by rw [← hp]; exact hu)),
    fun j hj hc hv => ?_, fun u hu => ?_, hF,
    fun u hu => by rw [hp] at hu; rw [hs.threads]; exact hI.swex u hu,
    by rw [hh]; exact hI.rel, by rw [hh]; exact hI.relMono⟩
  rotate_right
  · rw [hp] at hu
    by_cases e : u = t
    · subst e; rw [upd_self, hsx]; exact hI.sx u hu
    · rw [upd_ne _ _ e]; exact hI.sx u hu
  · rw [hp] at hu; rw [hh] at hj hc hv ⊢
    exact VClock.le_trans (hI.hb u hu j hj hc hv) (hclk u)
  · rw [hp] at hu; rw [hh]
    obtain ⟨i, hi, hi', hv, hc⟩ := hI.seen u hu
    exact ⟨i, hi, hi', hv, VClock.le_trans hc (hclk u)⟩
  · have hl : E.Live (G u) := by
      by_cases e : u = t
      · subst e; rw [upd_self] at hu
        exact ⟨hu.1.imp (hwx _ _ _).mp (Or.imp (hsx _ _ _).mp (hrx _ _ _).mp),
          by rw [← hph _ p h]; exact hu.2⟩
      · rwa [upd_ne _ _ e] at hu
    rw [hh]; exact (hI.zle u hl).trans (hclk u)
  · have e : u ≠ t := fun e => by rw [e, hp, hout] at hu; exact hu rfl
    rw [upd_ne _ _ e] at hu ⊢; exact hI.lp u hu
  · rw [hp] at hq; rw [hk, hs.key]
    by_cases hl : w.2 = L.key m
    · exact .inr hl
    · exact hI.qw w (hwq w hw' hl) hq
  · rw [hk] at hq
    obtain ⟨h1, h2⟩ := hI.q w (hwq w hw' (by rw [hq]; exact hkne)) hq
    refine ⟨by rw [hp]; exact h1, ?_⟩
    unfold FEvent.newest; rw [hh]
    rcases h2 with h2 | ⟨v, hv⟩
    · exact .inl h2
    · exact .inr ⟨v, by rw [hp]; exact hv⟩
  · rw [hp] at hu; unfold FEvent.newest; rw [hh]; exact hI.swset ho u hu
  · rw [hh] at hj hc hv ⊢
    obtain ⟨u, hu, hc⟩ := hI.wby j hj hc hv
    exact ⟨u, (hx u).mpr hu, VClock.le_trans hc (hclk u)⟩

/-- `g` at the place it has. -/
theorem set_of {g : γ} {p : EPh} (h : E.ph g = p) : E.set g p = g := h ▸ E.set_self g

theorem cur_eq {m : Mem} {t : ThreadId} (h : m.current = t) : { m with current := t } = m := by
  subst h; rfl

/-! ## The protocol after a step

The lemmas about a protocol that keeps the event (`L.Fits (E.prim L) P U ok`) are in the namespace
`FLock.Fits`, next to the generic ones of `FPrim.ofWords` (`Fits.back`, `Fits.atOp`,
`ZigLean/Sep/Sync/WordRules.lean`). -/

variable {Tgt : Type} {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- A sleeping waiter of a set event is not in a deadlock: a setter at `sw` runs. -/
theorem _root_.Zig.FLock.Fits.liveSet (hE : L.Fits (E.prim L) P U ok) {G : ThreadId → γ}
    {rX : Res}
    {m : Mem} {t : ThreadId} (hI : E.Inv L G m) (hL : L.Inv G rX m) (hU : U G rX m)
    (ht : E.ph (G t) = .w1) (hs : E.IsSet m) : P.Live t G m := by
  intro hin hall
  obtain ⟨w, hw, he⟩ := Array.any_eq_true'.mp hin
  have e : w.1 = t := by simpa using he
  have hp : w.2 = E.W.key m := by
    rcases hI.qw w hw (by rw [e]; exact ht) with h | h
    · exact h
    · exact absurd (Array.any_eq_true'.mpr ⟨w, hw, by simp [h]⟩) (hE.noWaits hL hU hall)
  rcases (hI.q w hw hp).2 with h1 | ⟨u, hu⟩
  · have := val_eq h1 hs; cases this
  · -- the setter is out of the lock's code or left it (`gone`): not in the futex queue
    have hlo : L.ph (G u) ≠ .wait ∧ L.ph (G u) ≠ .away ∧ L.ph (G u) ≠ .holdsAway := by
      rcases hI.lp u (by rw [hu]; decide) with h | ⟨-, h⟩ | ⟨h, -⟩
      · rw [h]; decide
      · rw [h]; decide
      · rw [hu] at h; cases h
    rcases hall u (hI.swex u hu) with h | h | h
    · rw [hE.kfin _ h] at hu; cases hu
    · have := hL.w.notQ (t := u) hlo.1 hlo.2.1 hlo.2.2
      rw [this] at h; cases h
    · rw [hE.kjoins _ h] at hu; cases hu

/-- After a step of the event's code by `t` at `out` of the lock or `gone` from it (`g`, new place
`p`): the protocol's invariant, from the lock's invariant after the step, the rest and the lock's
word invariant before it, and the event's invariant after it. -/
theorem _root_.Zig.FLock.Fits.backOut (hE : L.Fits (E.prim L) P U ok)
    {G₁ : ThreadId → γ}
    {rY : Res} {m₁ m' : Mem} {t : ThreadId} {g : γ} {p : EPh} (hg₁ : G₁ t = g)
    (hgo : L.ph g = .out ∨ L.ph g = .gone) (hU : U G₁ (rsum (E.W.cellsR m₁) rY) m₁)
    (hwL : L.WInv (L.pl G₁) m₁)
    (hY : ∀ l, E.W.In l → rY.heap l = none) (hs : E.MStep (E.Resets t G₁) t m₁ m') (hn : E.Next t g p m₁ m')
    (hL : L.Inv G₁ (rsum (E.W.cellsR m') rY) m') (hI : E.Inv L (upd G₁ t (E.set g p)) m') :
    P.inv (upd G₁ t (E.set g p)) m' := by
  subst hg₁
  exact hE.back rfl rfl ⟨hgo.imp (fun h => ⟨.inl h, .inl h⟩) fun h => ⟨h, h⟩,
    hL.idle t (by rcases hgo with h | h <;> rw [h] <;> decide), hs, hn⟩ hU hwL hY hL hI

/-- The facts at a stop of `t` (at `out` of the lock, or `gone` from it) before an op at the word:
the event's invariant, `t` is not in the futex queue, the word is `Ok`. -/
theorem _root_.Zig.FLock.Fits.atWord (hE : L.Fits (E.prim L) P U ok)
    {G₁ : ThreadId → γ}
    {rY : Res} {m₁ m' : Mem} {t : ThreadId} (hgo : L.ph (G₁ t) = .out ∨ L.ph (G₁ t) = .gone)
    (hU : U G₁ (rsum (E.W.cellsR m₁) rY) m₁) (hwait : m'.waiters = m₁.waiters)
    (hL : L.Inv G₁ (rsum (E.W.cellsR m') rY) m') :
    E.Inv L G₁ m₁ ∧ (∀ w ∈ m₁.waiters, w.1 ≠ t) ∧ E.W.Ok m₁ (fun u => E.Live (G₁ u)) :=
  let ⟨hI, hnq⟩ := hE.atOp hU (by rcases hgo with h | h <;> rw [h] <;> decide)
    (by rcases hgo with h | h <;> rw [h] <;> decide)
    (by rcases hgo with h | h <;> rw [h] <;> decide) hwait hL
  ⟨hI, hnq, ((hE.wRest rfl) _ _ _ hU).1⟩

/-- **A waiter is live** (at `w0` or `w1`: it may wait, `Inv.wx`). -/
theorem _root_.Zig.FLock.Fits.liveWaiter (hE : L.Fits (E.prim L) P U ok)
    {G : ThreadId → γ} {t : ThreadId} {g : γ} {m : Mem} (hi : P.inv (upd G t g) m)
    (hg : (E.ph g).Waiting) : E.Live g := by
  obtain ⟨rX, -, hU⟩ := (hE.inv _ _).mp hi
  have := (hE.wInv _ _ _ hU).live (u := t) (by rw [upd_self]; exact hg)
  rwa [upd_self] at this

/-- A thread out of the event's code that has a role is live. -/
theorem live_out {g : γ} (hg : E.ph g = .out) (hr : E.May g) : E.Live g :=
  ⟨hr, fun h => by rcases h with h | h <;> rw [hg] at h <;> cases h⟩

/-- The live set does not read the lock's place. -/
theorem _root_.Zig.FLock.Fits.live_l (hE : L.Fits (E.prim L) P U ok) {g : γ} {q : LPh}
    {h : Res} : E.Live (L.set g q h) ↔ E.Live g := by
  have hw : E.wx (L.set g q h) ↔ E.wx g := hE.role_l .wait g q h
  have hs : E.sx (L.set g q h) ↔ E.sx g := hE.role_l .set g q h
  have hr : E.rx (L.set g q h) ↔ E.rx g := hE.role_l .reset g q h
  unfold Live May
  rw [hw, hs, hr, show E.ph (L.set g q h) = E.ph g from hE.ph_l g q h]

/-- The live set does not read the thread's own part. -/
theorem _root_.Zig.FLock.Fits.live_part (hE : L.Fits (E.prim L) P U ok) {g : γ} {r : Res} :
    E.Live (L.setPart g r) ↔ E.Live g := by
  have hw : E.wx (L.setPart g r) ↔ E.wx g := hE.role_part .wait g r
  have hs : E.sx (L.setPart g r) ↔ E.sx g := hE.role_part .set g r
  have hr : E.rx (L.setPart g r) ↔ E.rx g := hE.role_part .reset g r
  unfold Live May
  rw [hw, hs, hr, show E.ph (L.setPart g r) = E.ph g from hE.ph_part g r]

/-- A waiter's read at the word (`w0` or `w1`) of write `j` with the value `b`: `unset` (only
at `w0`: it stays), `waiting` (it goes to `w1`), or `is_set` (it leaves; the event is set, and
an acquire read (`hacq`, the word rules' acquire fact) synchronized with a set: `Synced`). -/
theorem _root_.Zig.FLock.Fits.afterRead (hE : L.Fits (E.prim L) P U ok)
    {G₁ : ThreadId → γ}
    {rY : Res} {m₁ m' : Mem} {t : ThreadId} {g : γ} (hg₁ : G₁ t = g) (hgw : (E.ph g).Waiting)
    (hgo : L.ph g = .out)
    (hU : U G₁ (rsum (E.W.cellsR m₁) rY) m₁) (hwL : L.WInv (L.pl G₁) m₁)
    (hY : ∀ l, E.W.In l → rY.heap l = none)
    (hms : E.MStep (E.Resets t G₁) t m₁ m')
    (hA : ∀ hF, (∀ x, E.W.o ≤ x → x < E.W.o + 4 → hF (E.W.b, x) = none) →
      FStepIn hF m₁ m')
    (hS : E.W.Fresh m₁ → E.W.Fresh m' ∧ ∀ u, E.W.ownPos m₁ u ≤ E.W.ownPos m' u)
    (hL : L.Inv G₁ (rsum (E.W.cellsR m') rY) m')
    (hh : E.W.hist m' = E.W.hist m₁) {j : Nat} {b : BitVec 32} (hj : j < (E.W.hist m₁).size)
    (hv : (E.W.hist m₁)[j]!.Val b) (hfl : Word.Floor (E.W.hist m₁) (m₁.clocks[t]!) j)
    {ord : AtomicOrder}
    (hacq : ord.isAcq = true → VClock.le (E.W.hist m₁)[j]!.relClock (m'.clocks[t]!) = true) :
    (b = 0 ∧ E.ph g = .w0 ∧ P.inv (upd G₁ t (E.set g .w0)) m') ∨
    (b = 1 ∧ P.inv (upd G₁ t (E.set g .w1)) m') ∨
    (b = 2 ∧ E.IsSet m' ∧ (ord.isAcq = true → E.Synced t m') ∧
      P.inv (upd G₁ t (E.set g .out)) m') := by
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  obtain ⟨hI, hnq, -⟩ := hE.atWord (.inl (by rw [hg₁]; exact hgo)) hU hop.waiters hL
  have hclk := hop.clock
  have hlo : ∀ p, L.ph (upd G₁ t (E.set g p) t) = .out := fun p => by
    rw [upd_self, hE.lph]; exact hgo
  have hgt : E.ph (G₁ t) = E.ph g := by rw [hg₁]
  have hgn : E.ph g ≠ .sw ∧ E.ph g ≠ .sd := by
    rcases hgw with e | e <;> rw [e] <;> exact ⟨nofun, nofun⟩
  have hn : ∀ p, p ≠ .sw → p ≠ .sd → E.Next t g p m₁ m' := fun p hps hpd =>
    .inl ⟨hh, EPh.Next.of_ne hgn.1 hgn.2 hps hpd⟩
  -- `t` is live: every reset happened before it, so it read a write of the current round
  have hzt := hI.zle t (hI.live (by rw [hgt]; exact hgw))
  have hcj : Cur (E.W.hist m₁) j := .of_floor hzt hfl
  -- the new invariant at place `p`
  have hmv : ∀ p, p ≠ .sw → p ≠ .sd → ((E.ph (E.set g p)).Waiting → (E.ph g).Waiting) →
      (p = .w0 → E.ph g = .w0) →
      (p = .w1 → ∃ i < (E.W.hist m₁).size, Cur (E.W.hist m₁) i ∧
        (E.W.hist m₁)[i]!.Val (1 : BitVec 32) ∧
        VClock.le (E.W.hist m₁)[i]!.clock (m'.clocks[t]!) = true) →
      E.Inv L (upd G₁ t (E.set g p)) m' := fun p hps hpd h1 h2 h3 =>
    hI.move (fun u hu => upd_ne _ _ hu) hh hop.waiters hclk (Nat.le_of_eq (by rw [hop.threads]))
      (by rw [upd_self, hgt]; exact h1) (by rw [upd_self, hgt, E.ph_set]; exact h2)
      (by rw [upd_self, E.ph_set]; exact h3) (fun _ => hzt.trans (hclk t))
      (by
        rw [hgt, upd_self, E.ph_set]
        exact ⟨fun h => absurd h hgn.1, fun h => absurd h hps⟩)
      (fun _ => .inl (hlo p)) (fun w hw e => absurd e (hnq w hw)) (wx_upd_set hg₁)
      (fun h => by rw [upd_self, E.ph_set] at h; exact (h.elim hps hpd).elim) (hS hI.fresh).1
      hms.key (hwL.blk.key_of_addrs hms.addrs)
  rcases hI.val3 hj hv with rfl | rfl | rfl
  · -- `unset`: only at `w0`
    have hw0 : E.ph g = .w0 := by
      rcases hgw with e | e
      · exact e
      · obtain ⟨i, hi, hi', hv1, hc⟩ := hI.seen t (by rw [hgt]; exact e)
        have := hI.read_ge hi hi' hv1 hc hfl hj hv
        simp at this
    refine .inl ⟨rfl, hw0, hE.backOut hg₁ (.inl hgo) hU hwL hY hms (hn _ nofun nofun) hL
      (hmv .w0 nofun nofun (fun _ => hgw) (fun _ => hw0) (fun h => by cases h))⟩
  · refine .inr (.inl ⟨rfl, hE.backOut hg₁ (.inl hgo) hU hwL hY hms (hn _ nofun nofun) hL
      (hmv .w1 nofun nofun (fun _ => hgw) (fun h => by cases h) fun _ => ?_)⟩)
    rcases hgw with e | e
    · exact ⟨j, hj, hcj, hv,
        VClock.le_trans (hI.hb t (by rw [hgt]; exact e) j hj hcj hv) (hclk t)⟩
    · obtain ⟨i, hi, hi', hv1, hc⟩ := hI.seen t (by rw [hgt]; exact e)
      exact ⟨i, hi, hi', hv1, VClock.le_trans hc (hclk t)⟩
  · refine .inr (.inr ⟨rfl, IsSet_of_hist_eq E hh (hI.isSet_of hj hcj hv),
      fun ha => Synced.of_read hj hcj hv (hacq ha) hh,
      hE.backOut hg₁ (.inl hgo) hU hwL hY hms (hn _ nofun nofun) hL
      (hmv .out nofun nofun (by rw [E.ph_set]; intro h; rcases h with h | h <;> cases h)
        (fun h => by cases h) (fun h => by cases h))⟩)

/-- **A read by `t` (at `g`) that found the event not set** (`EventImpl.isSet_wp`): in some state
of the protocol with `t` at `g` and the same writes, no set of the current round had happened
before `t`. A client whose set happened before `t` so excludes the answer; without such an order
the answer says nothing about the event now. -/
def SeenUnset {Tgt : Type} (P : Proto Tgt γ) (t : ThreadId) (g : γ) (m' : Mem) : Prop :=
  ∃ G₁ m₁, G₁ t = g ∧ P.inv G₁ m₁ ∧ E.W.hist m' = E.W.hist m₁ ∧
    ∀ j < (E.W.hist m₁).size, Cur (E.W.hist m₁) j → (E.W.hist m₁)[j]!.Val (2 : BitVec 32) →
      ¬ VClock.le (E.W.hist m₁)[j]!.clock (m₁.clocks[t]!) = true

/-- What a read of `b` by a live thread out of the event's code tells: a read of `is_set` means
the event is set, and an acquire one synchronized with a set; another value was read before every
set that happened before the thread (`SeenUnset`). -/
abbrev PeekPost {Tgt : Type} (P : Proto Tgt γ) (t : ThreadId) (g : γ) (ord : AtomicOrder)
    (b : BitVec 32) (m' : Mem) : Prop :=
  (b = 2 → E.IsSet m' ∧ (ord.isAcq = true → E.Synced t m')) ∧ (b ≠ 2 → E.SeenUnset P t g m')

/-- A read at the word by a live thread out of the event's code (`g`, out of the lock's code or
gone from it): it stays (`PeekPost`). -/
theorem _root_.Zig.FLock.Fits.afterPeek (hE : L.Fits (E.prim L) P U ok)
    {G₁ : ThreadId → γ}
    {rY : Res} {m₁ m' : Mem} {t : ThreadId} {g : γ} (hg₁ : G₁ t = g) (hgx : E.ph g = .out)
    (hgo : L.ph g = .out ∨ L.ph g = .gone) (hr : E.May g)
    (hU : U G₁ (rsum (E.W.cellsR m₁) rY) m₁) (hL₁ : L.Inv G₁ (rsum (E.W.cellsR m₁) rY) m₁)
    (hY : ∀ l, E.W.In l → rY.heap l = none)
    (hms : E.MStep (E.Resets t G₁) t m₁ m')
    (hA : ∀ hF, (∀ x, E.W.o ≤ x → x < E.W.o + 4 → hF (E.W.b, x) = none) →
      FStepIn hF m₁ m')
    (hS : E.W.Fresh m₁ → E.W.Fresh m' ∧ ∀ u, E.W.ownPos m₁ u ≤ E.W.ownPos m' u)
    (hL : L.Inv G₁ (rsum (E.W.cellsR m') rY) m')
    (hh : E.W.hist m' = E.W.hist m₁) {j : Nat} {b : BitVec 32} (hj : j < (E.W.hist m₁).size)
    (hv : (E.W.hist m₁)[j]!.Val b) (hfl : Word.Floor (E.W.hist m₁) (m₁.clocks[t]!) j)
    {ord : AtomicOrder}
    (hacq : ord.isAcq = true → VClock.le (E.W.hist m₁)[j]!.relClock (m'.clocks[t]!) = true) :
    P.inv (upd G₁ t g) m' ∧ E.PeekPost P t g ord b m' := by
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  obtain ⟨hI, hnq, -⟩ := hE.atWord (by rw [hg₁]; exact hgo) hU hop.waiters hL
  have hwL := hL₁.w
  have hgt : E.ph (G₁ t) = .out := by rw [hg₁]; exact hgx
  have hzt := hI.zle t (by rw [hg₁]; exact live_out hgx hr)
  have hcj : Cur (E.W.hist m₁) j := .of_floor hzt hfl
  have hI' : E.Inv L (upd G₁ t (E.set g .out)) m' :=
    hI.move (fun u hu => upd_ne _ _ hu) hh hop.waiters hop.clock
      (Nat.le_of_eq (by rw [hop.threads])) (by rw [upd_self, E.ph_set, hgt]; exact id)
      (by rw [upd_self, E.ph_set]; intro h; cases h)
      (by rw [upd_self, E.ph_set]; intro h; cases h) (fun _ => hzt.trans (hop.clock t))
      (by rw [hgt, upd_self, E.ph_set])
      (by rw [upd_self, E.ph_set]; intro h; exact absurd rfl h) (fun w hw e => absurd e (hnq w hw))
      (wx_upd_set hg₁) (by rw [upd_self, E.ph_set]; intro h; rcases h with h | h <;> cases h)
      (hS hI.fresh).1 hms.key (hwL.blk.key_of_addrs hms.addrs)
  have := hE.backOut hg₁ hgo hU hwL hY hms (.inl ⟨hh, by rw [hgx]; trivial⟩) hL hI'
  rw [set_of hgx] at this
  refine ⟨this, fun hb => ?_, fun hb => ⟨G₁, m₁, hg₁, (hE.inv _ _).mpr ⟨_, hL₁, hU⟩, hh,
    fun i hi hci hvi hle => ?_⟩⟩
  · subst hb
    exact ⟨IsSet_of_hist_eq E hh (hI.isSet_of hj hcj hv), fun ha =>
      Synced.of_read hj hcj hv (hacq ha) hh⟩
  · -- the set that happened before `t` is below the read's floor
    have := hI.mono i j 2 b hci (hfl i hi hle) hj hvi hv
    rcases hI.val3 hj hv with rfl | rfl | rfl
    · simp at this
    · simp at this
    · exact hb rfl

/-- The waiter's successful `cmpxchg(unset → waiting)`: it goes to `w1`. -/
theorem _root_.Zig.FLock.Fits.afterCasOk (hE : L.Fits (E.prim L) P U ok)
    {G₁ : ThreadId → γ}
    {rY : Res} {m₁ m' : Mem} {t : ThreadId} {g : γ} {ord : AtomicOrder} (hg₁ : G₁ t = g)
    (hg : E.ph g = .w0) (hgo : L.ph g = .out)
    (hU : U G₁ (rsum (E.W.cellsR m₁) rY) m₁) (hwL : L.WInv (L.pl G₁) m₁)
    (hY : ∀ l, E.W.In l → rY.heap l = none)
    (hms : E.MStep (E.Resets t G₁) t m₁ m')
    (hA : ∀ hF, (∀ x, E.W.o ≤ x → x < E.W.o + 4 → hF (E.W.b, x) = none) →
      FStepIn hF m₁ m')
    (hS : E.W.Fresh m₁ → E.W.Fresh m' ∧ ∀ u, E.W.ownPos m₁ u ≤ E.W.ownPos m' u)
    (hL : L.Inv G₁ (rsum (E.W.cellsR m') rY) m')
    (hv : (E.newest m₁).Val (0 : BitVec 32))
    (hh : E.W.hist m' = (E.W.hist m₁).push (Word.rmwEnt m' t ord (E.newest m₁) (1 : BitVec 32))) :
    P.inv (upd G₁ t (E.set g .w1)) m' := by
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  obtain ⟨hI, hnq, hw₁⟩ := hE.atWord (.inl (by rw [hg₁]; exact hgo)) hU hop.waiters hL
  have hwx : E.wx g := by
    have := hI.wx t (by rw [hg₁, hg]; exact .inl rfl); rwa [hg₁] at this
  refine hE.backOut hg₁ (.inl hgo) hU hwL hY hms
    (.inr (.inl ⟨ord, 1, hh, .inl ⟨rfl, hwx, hg, rfl⟩⟩))
    hL (hI.casOk (fun u hu => upd_ne _ _ hu) (by rw [hg₁]; exact hg)
      (by rw [upd_self, E.ph_set]) (by rw [upd_self, hE.lph]; exact hgo) hv hh hop.waiters hnq
      (hist_pos hw₁) (Nat.le_of_eq (by rw [hop.threads])) hop.clock (wx_upd_set hg₁) (hS hI.fresh).1
      hms.key (hwL.blk.key_of_addrs hms.addrs))

/-- A setter's release `xchg(is_set)`, by a thread out of the event's code (`g`, out of the lock's
code or gone from it), that read `o`: the event is set, and the setter is at `sw` if it read
`waiting` (it must wake), else done (`sd`). -/
theorem _root_.Zig.FLock.Fits.afterXchg (hE : L.Fits (E.prim L) P U ok)
    {G₁ : ThreadId → γ}
    {rY : Res} {m₁ m' : Mem} {t : ThreadId} {g : γ} {ord : AtomicOrder} (hg₁ : G₁ t = g)
    (hgx : E.ph g = .out) (hgo : L.ph g = .out ∨ L.ph g = .gone) (hsx : E.sx g)
    (hrel : ord.isRel = true)
    (hct : t < m₁.clocks.size)
    (hU : U G₁ (rsum (E.W.cellsR m₁) rY) m₁) (hwL : L.WInv (L.pl G₁) m₁)
    (hY : ∀ l, E.W.In l → rY.heap l = none)
    (hms : E.MStep (E.Resets t G₁) t m₁ m')
    (hA : ∀ hF, (∀ x, E.W.o ≤ x → x < E.W.o + 4 → hF (E.W.b, x) = none) →
      FStepIn hF m₁ m')
    (hS : E.W.Fresh m₁ → E.W.Fresh m' ∧ ∀ u, E.W.ownPos m₁ u ≤ E.W.ownPos m' u)
    (hL : L.Inv G₁ (rsum (E.W.cellsR m') rY) m')
    {o : BitVec 32} (hv : (E.newest m₁).Val o)
    (hh : E.W.hist m' = (E.W.hist m₁).push (Word.rmwEnt m' t ord (E.newest m₁) (2 : BitVec 32))) :
    E.IsSet m' ∧ ((o = 1 ∧ P.inv (upd G₁ t (E.set g .sw)) m') ∨
      (o ≠ 1 ∧ P.inv (upd G₁ t (E.set g .sd)) m')) := by
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  obtain ⟨hI, hnq, -⟩ := hE.atWord (by rw [hg₁]; exact hgo) hU hop.waiters hL
  have hgt : E.ph (G₁ t) = .out := by rw [hg₁]; exact hgx
  have hset : E.IsSet m' := by
    unfold FEvent.IsSet FEvent.newest; rw [hh]
    simp only [Array.size_push, Nat.add_sub_cancel]
    rw [Word.get_push_eq]; exact rmwEnt_val
  have hx : ∀ p, p.Setting → ((E.newest m₁).Val (1 : BitVec 32) → p = .sw) →
      E.Inv L (upd G₁ t (E.set g p)) m' := fun p hp h1 =>
    hI.xchg (fun u hu => upd_ne _ _ hu) hgt (by rw [upd_self, E.ph_set]; exact hp)
      (by rw [upd_self, E.ph_set]; exact h1) (by rw [upd_self, hE.lph]; exact hgo) hrel hh
      hop.waiters hop.clock (Nat.le_of_eq (by rw [hop.threads]))
      (by rw [← hL.w.csize, hop.size]; exact hct) hnq (wx_upd_set hg₁)
      (by rw [upd_self, E.sx_set]; exact hsx) (hS hI.fresh).1 hms.key
      (hwL.blk.key_of_addrs hms.addrs)
  have hn : ∀ p, p.Setting → E.Next t g p m₁ m' := fun p hp =>
    .inr (.inl ⟨ord, 2, hh, .inr ⟨rfl, hsx, hrel, hgx, hp⟩⟩)
  refine ⟨hset, ?_⟩
  by_cases ho : o = 1
  · subst ho
    exact .inl ⟨rfl, hE.backOut hg₁ hgo hU hwL hY hms (hn _ (.inl rfl)) hL
      (hx .sw (.inl rfl) fun _ => rfl)⟩
  · exact .inr ⟨ho, hE.backOut hg₁ hgo hU hwL hY hms (hn _ (.inr rfl)) hL (hx .sd (.inr rfl) fun h1 =>
      absurd (val_eq hv h1) ho)⟩

/-- **The event is unset by `t`'s reset**: its newest write is `unset` and happened before `t`, so
it is the only write of the round. -/
def ResetBy (t : ThreadId) (m : Mem) : Prop :=
  (E.newest m).Val (0 : BitVec 32) ∧ VClock.le (E.newest m).clock (m.clocks[t]!) = true

/-- **The reset** (`unset` stored) by a live thread out of the event's code (`g`, out of the
lock's code or gone from it) that may reset, when no other thread is live and the newest write
happened before it: it stays, and the event is unset. -/
theorem _root_.Zig.FLock.Fits.afterReset (hE : L.Fits (E.prim L) P U ok)
    {G₁ : ThreadId → γ}
    {rY : Res} {m₁ m' : Mem} {t : ThreadId} {g : γ} {ord : AtomicOrder} (hg₁ : G₁ t = g)
    (hc₁ : m₁.current = t) (hgx : E.ph g = .out) (hgo : L.ph g = .out ∨ L.ph g = .gone)
    (hrx : E.rx g) (hsole : ∀ u, E.Live (G₁ u) → u = t)
    (hlast : E.W.Last m₁)
    (hU : U G₁ (rsum (E.W.cellsR m₁) rY) m₁) (hwL : L.WInv (L.pl G₁) m₁)
    (hY : ∀ l, E.W.In l → rY.heap l = none)
    (hms : E.MStep (E.Resets t G₁) t m₁ m')
    (hA : ∀ hF, (∀ x, E.W.o ≤ x → x < E.W.o + 4 → hF (E.W.b, x) = none) →
      FStepIn hF m₁ m')
    (hS : E.W.Fresh m₁ → E.W.Fresh m' ∧ ∀ u, E.W.ownPos m₁ u ≤ E.W.ownPos m' u)
    (hL : L.Inv G₁ (rsum (E.W.cellsR m') rY) m')
    (hh : E.W.hist m' = (E.W.hist m₁).push (Word.storeEnt m' t ord (0 : BitVec 32))) :
    P.inv (upd G₁ t g) m' ∧ E.ResetBy t m' := by
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  obtain ⟨hI, -, -⟩ := hE.atWord (by rw [hg₁]; exact hgo) hU hop.waiters hL
  have hI' : E.Inv L G₁ m' :=
    hI.reset (by rw [hg₁]; exact hrx) hsole (by rw [hg₁]; exact hgx)
      (by rw [hg₁]; exact live_out hgx (.inr (.inr hrx))) hh hop.waiters hop.clock
      (Nat.le_of_eq (by rw [hop.threads])) (hS hI.fresh).1 hms.key
      (hwL.blk.key_of_addrs hms.addrs)
  have hs : upd G₁ t (E.set g .out) = G₁ := by rw [set_of hgx, ← hg₁, upd_same]
  have := hE.backOut (p := .out) hg₁ hgo hU hwL hY hms
    (.inr (.inr ⟨hrx, hgx, rfl, by rw [cur_eq hc₁]; exact hlast, ord, hh⟩)) hL
    (by rw [hs]; exact hI')
  rw [set_of hgx] at this
  refine ⟨this, ?_⟩
  unfold ResetBy newest
  rw [hh, Array.size_push, Nat.add_sub_cancel, Word.get_push_eq]
  exact ⟨Word.storeEnt_val E.W, VClock.le_refl _⟩

/-- A thread enters the wait (`out` → `w0`; module doc, scope). -/
theorem _root_.Zig.FLock.Fits.enterWait (hE : L.Fits (E.prim L) P U ok) {G : ThreadId → γ}
    {m : Mem}
    {t : ThreadId} {g : γ} (hgx : E.ph g = .out) (hgo : L.ph g = .out) (hwx : E.wx g)
    (hone : ∀ u, u ≠ t → ¬ (E.ph (G u)).Waiting)
    (hhb : ∀ j < (E.W.hist m).size, Cur (E.W.hist m) j →
      (E.W.hist m)[j]!.Val (1 : BitVec 32) →
      VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true)
    (hi : P.inv (upd G t g) m) : P.inv (upd G t (E.set g .w0)) m := by
  obtain ⟨rX, hL, hU⟩ := (hE.inv _ _).mp hi
  obtain ⟨-, rY, rfl, hY⟩ := (hE.wRest rfl) _ _ _ hU
  have hI := hE.wInv _ _ _ hU
  have := hE.backOut (p := .w0) (upd_self G t g) (.inl hgo) hU hL.w hY .same
    (.inl ⟨rfl, by rw [hgx]; trivial⟩)
    hL (by rw [upd_upd]; exact hI.enter hgx (by rw [hE.lph]; exact hgo) hwx hone hhb)
  rwa [upd_upd] at this

/-- **A waiter gives up its wait** (`w1` → `out`, no write; a wait that timed out or was canceled):
the word stays `waiting`, and a set that comes later wakes nobody. Nothing says whether the event is
set: a set may have come after the waiter's last read. -/
theorem _root_.Zig.FLock.Fits.leaveWait (hE : L.Fits (E.prim L) P U ok) {G : ThreadId → γ}
    {m : Mem} {t : ThreadId} {g : γ} (hg : E.ph g = .w1) (hgo : L.ph g = .out)
    (hi : P.inv (upd G t g) m) : P.inv (upd G t (E.set g .out)) m := by
  obtain ⟨rX, hL, hU⟩ := (hE.inv _ _).mp hi
  obtain ⟨-, rY, rfl, hY⟩ := (hE.wRest rfl) _ _ _ hU
  have hI := hE.wInv _ _ _ hU
  have hgt : E.ph (upd G t g t) = .w1 := by rw [upd_self]; exact hg
  have hnq : ∀ w ∈ m.waiters, w.1 ≠ t := (hE.atWord (by rw [upd_self]; exact .inl hgo) hU rfl hL).2.1
  have hx : E.ph (upd G t (E.set g .out) t) = .out := by rw [upd_self, E.ph_set]
  have := hE.backOut (p := .out) (upd_self G t g) (.inl hgo) hU hL.w hY .same
    (.inl ⟨rfl, by rw [hg]; trivial⟩) hL (by
      rw [upd_upd]
      exact hI.move (fun u hu => by rw [upd_ne _ _ hu, upd_ne _ _ hu]) rfl rfl
        (fun _ => VClock.le_refl _) (Nat.le_refl _)
        (fun h => by rw [hx] at h; rcases h with h | h <;> cases h)
        (fun h => by rw [hx] at h; cases h) (fun h => by rw [hx] at h; cases h)
        (fun _ => hI.zle t (hI.live (.inr hgt)))
        ⟨fun h => by (rw [hgt] at h; cases h), fun h => by (rw [hx] at h; cases h)⟩
        (fun h => absurd hx h) (fun w hw e => absurd e (hnq w hw))
        (fun h => by rw [upd_self] at h ⊢; exact (E.wx_set _ _).mpr h)
        (fun h => by rw [hx] at h; rcases h with h | h <;> cases h) hI.fresh rfl rfl)
  rwa [upd_upd] at this

/-- **A setter that finds the event set is done** (`out` → `sd`, no write: `EPh.Next`), e.g.
after a read of `is_set` (0.15.2's `set`). -/
theorem _root_.Zig.FLock.Fits.doneSet (hE : L.Fits (E.prim L) P U ok) {G : ThreadId → γ}
    {m : Mem} {t : ThreadId} {g : γ} (hgx : E.ph g = .out) (hgo : L.ph g = .out ∨ L.ph g = .gone)
    (hsx : E.sx g) (hs : E.IsSet m) (hi : P.inv (upd G t g) m) :
    P.inv (upd G t (E.set g .sd)) m := by
  obtain ⟨rX, hL, hU⟩ := (hE.inv _ _).mp hi
  obtain ⟨-, rY, rfl, hY⟩ := (hE.wRest rfl) _ _ _ hU
  have hI := hE.wInv _ _ _ hU
  have := hE.backOut (p := .sd) (upd_self G t g) hgo hU hL.w hY .same
    (.inl ⟨rfl, by rw [hgx]; exact hs⟩) hL
    (hI.toOut (t := t) (g := E.set g .sd) (by rw [upd_self]; exact .inl hgx)
      (.inr (E.ph_set _ _)) (fun _ => by rw [hE.lph]; exact hgo)
      (by rw [upd_self, E.wx_set]; exact id) (fun _ => (E.sx_set _ _).mpr hsx)
      (.inr fun h => absurd (.inr (E.ph_set _ _)) h.2))
  rwa [upd_upd] at this

/-- The setter's wake at the word (`sw` → `sd`), of at least one waiter. -/
theorem _root_.Zig.FLock.Fits.afterWake (hE : L.Fits (E.prim L) P U ok)
    {G₁ : ThreadId → γ}
    {rX : Res} {m₁ m' : Mem} {t : ThreadId} {g : γ} {c : Nat} {cs : List Nat} (hg₁ : G₁ t = g)
    (hg : E.ph g = .sw) (hgo : L.ph g = .out ∨ L.ph g = .gone) (hc : 1 ≤ c) (hU : U G₁ rX m₁)
    (hwL : L.WInv (L.pl G₁) m₁)
    (hw : ((Thread.futexWake (E.W.key m₁) c cs).run { m₁ with current := t }).run =
      some (.ok ((), m'))) (hL : L.Inv G₁ rX m') :
    m'.current = t ∧ (E.OneShot → E.IsSet m') ∧ P.inv (upd G₁ t (E.set g .sd)) m' := by
  have hm' := Proto.modify_ok hw
  obtain ⟨-, rY, rfl, hY⟩ := (hE.wRest rfl) _ _ _ hU
  have hI := hE.wInv _ _ _ hU
  have hcl : E.W.cellsR m' = E.W.cellsR m₁ := Word.cellsR_congr (by rw [hm'])
  have hh : E.W.hist m' = E.W.hist m₁ := by rw [hm']; rfl
  refine ⟨by rw [hm'], ?_, hE.backOut hg₁ hgo hU hwL hY (.wake c cs hw)
    (.inl ⟨hh, by rw [hg]; exact .inr rfl⟩) (by rw [hcl]; exact hL) ?_⟩
  · exact fun ho => IsSet_of_hist_eq E hh (hI.swset ho t (by rw [hg₁]; exact hg))
  exact hI.wake (by rw [hg₁]; exact hg) (E.ph_set _ _) (by rw [hE.lph]; exact hgo) hc
    (fun h => (E.wx_set _ _).mpr (by rw [← hg₁]; exact h))
    (fun h => (E.sx_set _ _).mpr (by rw [← hg₁]; exact h)) hw

/-! ## The ops of the event's code in generated code (`WP`) -/

variable {σ : Type} {s : σ} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}

/-- The waiter's `cmpxchg(unset → waiting)` at `w0`, with a decode (`cmpxchgAsC`, `Io.Event`): on
success it is at `w1`; on failure it read `waiting` (`w1`) or `is_set` (out, set). -/
theorem wp_casAs {α : Type} [Packed α 32] (hE : L.Fits (E.prim L) P U ok)
    {succ fail : AtomicOrder} {exp new : α} (he : Packed.toBits exp = (0 : BitVec 32))
    (hn : Packed.toBits new = (1 : BitVec 32))
    (hdec : ∀ b : BitVec 32, (b = 0 ∨ b = 1 ∨ b = 2) →
      ∃ r, (Packed.ofBits? (α := α) b).run = some (.ok r))
    (hg : E.ph g = .w0) (hgo : L.ph g = .out) (hi : P.inv (upd G t g) m)
    {Q : Option α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = t →
      (P.inv (upd G₁ t (E.set g .w1)) m' → Q (none, s) G₁ m' k) ∧
      (∀ b r, (Packed.ofBits? (α := α) b).run = some (.ok r) →
        (b = 1 ∧ P.inv (upd G₁ t (E.set g .w1)) m') ∨
        (b = 2 ∧ E.IsSet m' ∧ (fail.isAcq = true → E.Synced t m') ∧
          P.inv (upd G₁ t (E.set g .out)) m') → Q (some r, s) G₁ m' k))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((cmpxchgAsC succ fail 4 E.W.ptr exp new : CM Tgt σ (Option α)).run s) Q G m n := by
  have hlv := hE.liveWaiter hi (.inl hg)
  refine FLock.wp_wordCasAs hE (hE.wRest rfl) (hE.wAp rfl) hi
    (fun G₁ rY m₁ _ _ hU j hj b hv => hdec b ((hE.wInv _ _ _ hU).val3 hj hv)) (hlv := hlv)
    fun k hk G₁ rY m₁ m' hg₁ hc₁ hU hiL hY _ hw₀ hct hrun hA hS hL =>
      have hwL := hiL.w
      let hop := hA (fun _ => none) (fun _ _ _ => rfl)
      let hms := MStep.op (E := E) (S := E.Resets t G₁) (t := t) (m := m₁) (m' := m')
        (by rw [FEvent.cur_eq hc₁]; exact hw₀.single (hg₁ ▸ hlv)) hct hwL.csize (by
          rw [FEvent.cur_eq hc₁]
          rcases hrun with ⟨c, r, hr⟩
          exact .cas hr)
      ⟨fun hv _ hh _ _hR => ?_,
      fun j b r hne hd hj hv hfl hacq hh _hR => ?_⟩
  · rw [he] at hv; rw [hn] at hh
    exact (h k hk G₁ m' (hop.current.trans hc₁)).1
      (hE.afterCasOk hg₁ hg hgo hU hwL hY (hms (.inr ⟨_, hh⟩)) hA hS hL hv hh)
  · rcases hE.afterRead hg₁ (.inl hg) hgo hU hwL hY (hms (.inl hh)) hA hS hL hh hj hv hfl hacq with
      ⟨rfl, -⟩ | h1 | h1
    · exact absurd he.symm hne
    · exact (h k hk G₁ m' (hop.current.trans hc₁)).2 b r hd (.inl h1)
    · exact (h k hk G₁ m' (hop.current.trans hc₁)).2 b r hd (.inr h1)

/-- The waiter's `cmpxchg(unset → waiting)` at `w0` on bits (`cmpxchgC`,
`Thread.ResetEvent`). -/
theorem wp_cas (hE : L.Fits (E.prim L) P U ok) {succ fail : AtomicOrder}
    {exp new : BitVec 32} (he : exp = 0) (hn : new = 1)
    (hg : E.ph g = .w0) (hgo : L.ph g = .out) (hi : P.inv (upd G t g) m)
    {Q : Option (BitVec 32) × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = t →
      (P.inv (upd G₁ t (E.set g .w1)) m' → Q (none, s) G₁ m' k) ∧
      (∀ b, (b = 1 ∧ P.inv (upd G₁ t (E.set g .w1)) m') ∨
        (b = 2 ∧ E.IsSet m' ∧ (fail.isAcq = true → E.Synced t m') ∧
          P.inv (upd G₁ t (E.set g .out)) m') → Q (some b, s) G₁ m' k))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((cmpxchgC (n := 32) succ fail 4 E.W.ptr exp new : CM Tgt σ _).run s) Q G m n := by
  subst he hn
  have hlv := hE.liveWaiter hi (.inl hg)
  refine FLock.wp_wordCas hE (hE.wRest rfl) (hE.wAp rfl) hi (hlv := hlv)
    fun k hk G₁ rY m₁ m' hg₁ hc₁ hU hiL hY _ hw₀ hct hrun hA hS hL =>
      have hwL := hiL.w
      let hop := hA (fun _ => none) (fun _ _ _ => rfl)
      let hms := MStep.op (E := E) (S := E.Resets t G₁) (t := t) (m := m₁) (m' := m')
        (by rw [FEvent.cur_eq hc₁]; exact hw₀.single (hg₁ ▸ hlv)) hct hwL.csize (by
          rw [FEvent.cur_eq hc₁]
          rcases hrun with ⟨c, r, hr⟩
          exact .cas hr)
      ⟨fun hv _ hh _ _hR => ?_,
      fun j b hne hj hv hfl hacq hh _hR => ?_⟩
  · exact (h k hk G₁ m' (hop.current.trans hc₁)).1
      (hE.afterCasOk hg₁ hg hgo hU hwL hY (hms (.inr ⟨_, hh⟩)) hA hS hL hv hh)
  · rcases hE.afterRead hg₁ (.inl hg) hgo hU hwL hY (hms (.inl hh)) hA hS hL hh hj hv hfl hacq with
      ⟨rfl, -⟩ | h1 | h1
    · exact absurd rfl hne
    · exact (h k hk G₁ m' (hop.current.trans hc₁)).2 b (.inl h1)
    · exact (h k hk G₁ m' (hop.current.trans hc₁)).2 b (.inr h1)

/-- A waiter's load at the word (`w0` or `w1`; `atomicLoadC`). -/
theorem wp_load (hE : L.Fits (E.prim L) P U ok) {ord : AtomicOrder}
    (hg : (E.ph g).Waiting) (hgo : L.ph g = .out) (hi : P.inv (upd G t g) m)
    {Q : BitVec 32 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' b, m'.current = t →
      (b = 0 ∧ E.ph g = .w0 ∧ P.inv (upd G₁ t (E.set g .w0)) m') ∨
      (b = 1 ∧ P.inv (upd G₁ t (E.set g .w1)) m') ∨
      (b = 2 ∧ E.IsSet m' ∧ (ord.isAcq = true → E.Synced t m') ∧
        P.inv (upd G₁ t (E.set g .out)) m') → Q (b, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicLoadC (n := 32) ord 4 E.W.ptr : CM Tgt σ (BitVec 32)).run s) Q G m n :=
  have hlv := hE.liveWaiter hi hg
  FLock.wp_wordLoad hE (hE.wRest rfl) (hE.wAp rfl) hi (hlv := hlv)
    fun k hk G₁ rY m₁ m' b j hg₁ hc₁ hU hiL hY hj hv hfl hacq hh _ hw₀ hct hrun hA hS _hR hL =>
      have hwL := hiL.w
      let hop := hA (fun _ => none) (fun _ _ _ => rfl)
      h k hk G₁ m' b (hop.current.trans hc₁) (hE.afterRead hg₁ hg hgo hU hwL hY (by
        refine .op (by rw [FEvent.cur_eq hc₁]; exact hw₀.single (hg₁ ▸ hlv)) hct
          hwL.csize ?_ (.inl hh)
        rw [FEvent.cur_eq hc₁]
        exact (by rcases hrun with ⟨c, hr⟩; exact .load hr)) hA hS hL hh hj hv hfl hacq)

/-- A waiter's load at the word with a decode (`atomicLoadAsC`). -/
theorem wp_loadAs {α : Type} [Packed α 32] (hE : L.Fits (E.prim L) P U ok)
    {ord : AtomicOrder}
    (hdec : ∀ b : BitVec 32, (b = 0 ∨ b = 1 ∨ b = 2) →
      ∃ r, (Packed.ofBits? (α := α) b).run = some (.ok r))
    (hg : (E.ph g).Waiting) (hgo : L.ph g = .out) (hi : P.inv (upd G t g) m)
    {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' b r, m'.current = t →
      (Packed.ofBits? (α := α) b).run = some (.ok r) →
      (b = 0 ∧ E.ph g = .w0 ∧ P.inv (upd G₁ t (E.set g .w0)) m') ∨
      (b = 1 ∧ P.inv (upd G₁ t (E.set g .w1)) m') ∨
      (b = 2 ∧ E.IsSet m' ∧ (ord.isAcq = true → E.Synced t m') ∧
        P.inv (upd G₁ t (E.set g .out)) m') → Q (r, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicLoadAsC α ord 4 E.W.ptr : CM Tgt σ α).run s) Q G m n :=
  have hlv := hE.liveWaiter hi hg
  FLock.wp_wordLoadAs hE (hE.wRest rfl) (hE.wAp rfl) hi
    (fun G₁ rY m₁ _ _ hU j hj b hv => hdec b ((hE.wInv _ _ _ hU).val3 hj hv))
    (hlv := hlv)
    fun k hk G₁ rY m₁ m' b r j hg₁ hc₁ hU hiL hY hd hj hv hfl hacq hh _ hw₀ hct hrun hA hS _hR hL =>
      have hwL := hiL.w
      let hop := hA (fun _ => none) (fun _ _ _ => rfl)
      h k hk G₁ m' b r (hop.current.trans hc₁) hd
        (hE.afterRead hg₁ hg hgo hU hwL hY (by
        refine .op (by rw [FEvent.cur_eq hc₁]; exact hw₀.single (hg₁ ▸ hlv)) hct
          hwL.csize ?_ (.inl hh)
        rw [FEvent.cur_eq hc₁]
        exact (by rcases hrun with ⟨c, hr⟩; exact .load hr)) hA hS hL hh hj hv hfl hacq)

/-- The facts of `afterPeek` at a stop of a load rule (`FLock.wp_wordLoad`, `wp_wordLoadAs`). -/
private theorem peekStop (hE : L.Fits (E.prim L) P U ok) {ord : AtomicOrder}
    (hg : E.ph g = .out) (hgo : L.ph g = .out ∨ L.ph g = .gone) (hr : E.May g)
    {G₁ : ThreadId → γ} {rY : Res} {m₁ m' : Mem} {b : BitVec 32} {j : Nat} (hg₁ : G₁ t = g)
    (hc₁ : m₁.current = t) (hU : U G₁ (rsum (E.W.cellsR m₁) rY) m₁)
    (hiL : L.Inv G₁ (rsum (E.W.cellsR m₁) rY) m₁) (hY : ∀ l, E.W.In l → rY.heap l = none)
    (hj : j < (E.W.hist m₁).size) (hv : (E.W.hist m₁)[j]!.Val b)
    (hfl : Word.Floor (E.W.hist m₁) (m₁.clocks[t]!) j)
    (hacq : ord.isAcq = true → VClock.le (E.W.hist m₁)[j]!.relClock (m'.clocks[t]!) = true)
    (hh : E.W.hist m' = E.W.hist m₁) (hw₀ : E.W.Ok m₁ (fun u => E.Live (G₁ u)))
    (hct : t < m₁.clocks.size)
    (hrun : ∃ c, ((atomicLoadAt (n := 32) c ord 4 E.W.ptr).run m₁).run = some (.ok (b, m')))
    (hA : ∀ hF, (∀ x, E.W.o ≤ x → x < E.W.o + 4 → hF (E.W.b, x) = none) → FStepIn hF m₁ m')
    (hS : E.W.Fresh m₁ → E.W.Fresh m' ∧ ∀ u, E.W.ownPos m₁ u ≤ E.W.ownPos m' u)
    (hL : L.Inv G₁ (rsum (E.W.cellsR m') rY) m') :
    P.inv (upd G₁ t g) m' ∧ E.PeekPost P t g ord b m' :=
  hE.afterPeek hg₁ hg hgo hr hU hiL hY (by
    refine .op (by
      rw [FEvent.cur_eq hc₁]; exact hw₀.single (hg₁ ▸ live_out hg hr)) hct hiL.w.csize ?_ (.inl hh)
    rw [FEvent.cur_eq hc₁]
    exact (by rcases hrun with ⟨c, hr⟩; exact .load hr)) hA hS hL hh hj hv hfl hacq

/-- A load at the word by a thread out of the event's code (`atomicLoadC`), out of the lock's code
or gone from it, that has a role (live: `FEvent.Live`). -/
theorem wp_peek (hE : L.Fits (E.prim L) P U ok) {ord : AtomicOrder}
    (hg : E.ph g = .out) (hgo : L.ph g = .out ∨ L.ph g = .gone) (hr : E.May g)
    (hi : P.inv (upd G t g) m)
    {Q : BitVec 32 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' b, m'.current = t → P.inv (upd G₁ t g) m' →
      E.PeekPost P t g ord b m' → Q (b, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicLoadC (n := 32) ord 4 E.W.ptr : CM Tgt σ (BitVec 32)).run s) Q G m n :=
  FLock.wp_wordLoad hE (hE.wRest rfl) (hE.wAp rfl) hi (hlv := live_out hg hr)
    fun k hk G₁ rY m₁ m' b j hg₁ hc₁ hU hiL hY hj hv hfl hacq hh _ hw₀ hct hrun hA hS _hR hL =>
      let ⟨h1, h2⟩ := peekStop hE hg hgo hr hg₁ hc₁ hU hiL hY hj hv hfl hacq hh hw₀ hct hrun hA hS hL
      h k hk G₁ m' b ((hA (fun _ => none) (fun _ _ _ => rfl)).current.trans hc₁) h1 h2

/-- `wp_peek` with a decode (`atomicLoadAsC`, `Io.Event.isSet`). -/
theorem wp_peekAs {α : Type} [Packed α 32] (hE : L.Fits (E.prim L) P U ok) {ord : AtomicOrder}
    (hdec : ∀ b : BitVec 32, (b = 0 ∨ b = 1 ∨ b = 2) →
      ∃ r, (Packed.ofBits? (α := α) b).run = some (.ok r))
    (hg : E.ph g = .out) (hgo : L.ph g = .out ∨ L.ph g = .gone) (hr : E.May g)
    (hi : P.inv (upd G t g) m)
    {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' b r, m'.current = t → (b = 0 ∨ b = 1 ∨ b = 2) →
      (Packed.ofBits? (α := α) b).run = some (.ok r) → P.inv (upd G₁ t g) m' →
      E.PeekPost P t g ord b m' → Q (r, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicLoadAsC α ord 4 E.W.ptr : CM Tgt σ α).run s) Q G m n :=
  FLock.wp_wordLoadAs hE (hE.wRest rfl) (hE.wAp rfl) hi
    (fun G₁ rY m₁ _ _ hU j hj b hv => hdec b ((hE.wInv _ _ _ hU).val3 hj hv))
    (hlv := live_out hg hr)
    fun k hk G₁ rY m₁ m' b r j hg₁ hc₁ hU hiL hY hd hj hv hfl hacq hh _ hw₀ hct hrun hA hS _hR hL =>
      let ⟨h1, h2⟩ := peekStop hE hg hgo hr hg₁ hc₁ hU hiL hY hj hv hfl hacq hh hw₀ hct hrun hA hS hL
      h k hk G₁ m' b r ((hA (fun _ => none) (fun _ _ _ => rfl)).current.trans hc₁)
        ((hE.wInv _ _ _ hU).val3 hj hv) hd h1 h2

/-- **`t` (at `g`) may reset the event** in every state of the protocol where it is at `g`: it has
the role (`rx`), no other thread may access the word (`Resets`), and the newest write happened
before it. A waiter that returned from the round's last use has it: the setters set (they are at
`sw`, `sd` or gave their role up) and it synchronized with the round's one `is_set` write. -/
abbrev MayReset {Tgt : Type} (P : Proto Tgt γ) (t : ThreadId) (g : γ) : Prop :=
  ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → E.Resets t G₁ ∧ E.W.Last { m₁ with current := t }

/-- A thread that may reset the event has the role. -/
theorem MayReset.rx {Tgt : Type} {P : Proto Tgt γ} (h : E.MayReset P t g)
    (hi : P.inv (upd G t g) m) : E.rx g := by
  have := (h _ _ (upd_self G t g) hi).1.1
  rwa [upd_self] at this

/-- The post of a store rule (`FLock.StorePost`) for a reset of the event. -/
private theorem resetPost (hE : L.Fits (E.prim L) P U ok) {ord : AtomicOrder} {v : BitVec 32}
    (hv : v = 0) (hg : E.ph g = .out) (hgo : L.ph g = .out ∨ L.ph g = .gone)
    (hrx : E.rx g) (hres : E.MayReset P t g)
    {Q : (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t g) m' → E.ResetBy t m' →
      Q G₁ m' k) :
    FLock.StorePost L E.W E.Live U t g ord v n Q := by
  subst hv
  intro k hk G₁ rY m₁ m' hg₁ hc₁ hU hiL hY _ hh _ hw₀ hct hlast hrun hA hS hL
  have hres₁ := hres G₁ m₁ hg₁ ((hE.inv _ _).mpr ⟨_, hiL, hU⟩)
  obtain ⟨h1, h2⟩ := hE.afterReset hg₁ hc₁ hg hgo hrx hres₁.1.2 hlast hU hiL.w hY
    (by
      refine .op (by
        rw [FEvent.cur_eq hc₁]
        exact hw₀.single (hg₁ ▸ live_out hg (.inr (.inr hrx)))) hct hiL.w.csize ?_
        (.inr ⟨_, hh⟩)
      rw [FEvent.cur_eq hc₁]
      obtain ⟨c, x, hr⟩ := hrun
      exact .store hres₁.1 hlast hr) hA hS hL hh
  exact h k hk G₁ m' ((hA (fun _ => none) (fun _ _ _ => rfl)).current.trans hc₁) h1 h2

/-- **The reset** (`atomicStoreC` of `unset`, `Thread.ResetEvent.reset`; module doc, **Resets**)
by a live thread out of the event's code that may reset now (`MayReset`): it starts a round. -/
theorem wp_reset (hE : L.Fits (E.prim L) P U ok) {ord : AtomicOrder} {v : BitVec 32} (hv : v = 0)
    (hg : E.ph g = .out) (hgo : L.ph g = .out ∨ L.ph g = .gone)
    (hres : E.MayReset P t g) (hi : P.inv (upd G t g) m)
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t g) m' → E.ResetBy t m' →
      Q ((), s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicStoreC ord 4 E.W.ptr v : CM Tgt σ Unit).run s) Q G m n :=
  FLock.wp_wordStore hE (hE.wRest rfl) (hE.wAp rfl) hi
    (fun G₁ m₁ hg₁ hi₁ => ⟨(hres G₁ m₁ hg₁ hi₁).1.2, (hres G₁ m₁ hg₁ hi₁).2⟩)
    (resetPost hE hv hg hgo (hres.rx hi) hres h) hcost (live_out hg (.inr (.inr (hres.rx hi))))

/-- `wp_reset` for a store of a packed value (`atomicStoreAsC`, `Io.Event.reset`). -/
theorem wp_resetAs {α : Type} [Packed α 32] (hE : L.Fits (E.prim L) P U ok) {ord : AtomicOrder}
    {v : α} (hv : Packed.toBits v = (0 : BitVec 32))
    (hg : E.ph g = .out) (hgo : L.ph g = .out ∨ L.ph g = .gone)
    (hres : E.MayReset P t g) (hi : P.inv (upd G t g) m)
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t g) m' → E.ResetBy t m' →
      Q ((), s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicStoreAsC ord 4 E.W.ptr v : CM Tgt σ Unit).run s) Q G m n :=
  FLock.wp_wordStoreAs hE (hE.wRest rfl) (hE.wAp rfl) hi
    (fun G₁ m₁ hg₁ hi₁ => ⟨(hres G₁ m₁ hg₁ hi₁).1.2, (hres G₁ m₁ hg₁ hi₁).2⟩)
    (resetPost hE hv hg hgo (hres.rx hi) hres h) hcost (live_out hg (.inr (.inr (hres.rx hi))))

/-- A setter's `xchg(is_set)` with a decode (`atomicRmwAsC`, `Io.Event`), by a thread out of the
event's code: the event is set; the setter is at `sw` if it read `waiting`, else done (`sd`). -/
theorem wp_xchgAs {α : Type} [Packed α 32] (hE : L.Fits (E.prim L) P U ok)
    {ord : AtomicOrder} {v : α} (hv2 : Packed.toBits v = (2 : BitVec 32))
    (hdec : ∀ b : BitVec 32, (b = 0 ∨ b = 1 ∨ b = 2) →
      ∃ r, (Packed.ofBits? (α := α) b).run = some (.ok r))
    (hg : E.ph g = .out) (hgo : L.ph g = .out ∨ L.ph g = .gone) (hsx : E.sx g)
    (hrel : ord.isRel = true) (hi : P.inv (upd G t g) m)
    {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' o r, m'.current = t → (o = 0 ∨ o = 1 ∨ o = 2) →
      (Packed.ofBits? (α := α) o).run = some (.ok r) → E.IsSet m' →
      (o = 1 ∧ P.inv (upd G₁ t (E.set g .sw)) m') ∨
      (o ≠ 1 ∧ P.inv (upd G₁ t (E.set g .sd)) m') → Q (r, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicRmwAsC .xchg ord 4 E.W.ptr v : CM Tgt σ α).run s) Q G m n :=
  have hlv := live_out (E := E) hg (.inr (.inl hsx))
  FLock.wp_wordRmwAs hE (hE.wRest rfl) (hE.wAp rfl) hi
    (fun G₁ rY m₁ _ _ hU b hv => hdec b ((hE.wInv _ _ _ hU).val3
      (by have := hist_pos ((hE.wRest rfl) _ _ _ hU).1; omega) hv))
    (hlv := hlv)
    fun k hk G₁ rY m₁ m' o r hg₁ hc₁ hU hiL hY hd hv _ hh _ _ hw₀ hct hrun hA hS _hR hL => by
      have hwL := hiL.w
      have hop := hA (fun _ => none) (fun _ _ _ => rfl)
      have hh' : E.W.hist m' = (E.W.hist m₁).push
          (Word.rmwEnt m' t ord (E.newest m₁) (2 : BitVec 32)) := by
        rw [hh, ← hv2]; rfl
      obtain ⟨hs, h1⟩ := hE.afterXchg hg₁ hg hgo hsx hrel hct hU hwL hY (by
        refine .op (by
          rw [FEvent.cur_eq hc₁]; exact hw₀.single (hg₁ ▸ hlv)) hct
          hwL.csize ?_ (.inr ⟨_, hh'⟩)
        rw [FEvent.cur_eq hc₁]
        exact (by rcases hrun with ⟨c, hr⟩; exact .rmw hr)) hA hS hL hv hh'
      exact h k hk G₁ m' o r (hop.current.trans hc₁) ((hE.wInv _ _ _ hU).val3
        (by have := hist_pos ((hE.wRest rfl) _ _ _ hU).1; omega) hv) hd hs h1

/-- A setter's `xchg(2)` on bits (`atomicRmwC`, `Thread.ResetEvent`). -/
theorem wp_xchg (hE : L.Fits (E.prim L) P U ok) {signed : Bool}
    {ord : AtomicOrder} {v : BitVec 32} (hv2 : v = 2)
    (hg : E.ph g = .out) (hgo : L.ph g = .out ∨ L.ph g = .gone) (hsx : E.sx g)
    (hrel : ord.isRel = true) (hi : P.inv (upd G t g) m)
    {Q : BitVec 32 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' o, m'.current = t → E.IsSet m' →
      (o = 1 ∧ P.inv (upd G₁ t (E.set g .sw)) m') ∨
      (o ≠ 1 ∧ P.inv (upd G₁ t (E.set g .sd)) m') → Q (o, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicRmwC .xchg signed ord 4 E.W.ptr v : CM Tgt σ (BitVec 32)).run s) Q G m n :=
  have hlv := live_out (E := E) hg (.inr (.inl hsx))
  FLock.wp_wordRmw hE (hE.wRest rfl) (hE.wAp rfl) hi (hlv := hlv)
    fun k hk G₁ rY m₁ m' o hg₁ hc₁ hU hiL hY hv _ hh _ _ hw₀ hct hrun hA hS _hR hL => by
      have hwL := hiL.w
      have hop := hA (fun _ => none) (fun _ _ _ => rfl)
      have hh' : E.W.hist m' = (E.W.hist m₁).push
          (Word.rmwEnt m' t ord (E.newest m₁) (2 : BitVec 32)) := by
        rw [hh, ← hv2]; rfl
      obtain ⟨hs, h1⟩ := hE.afterXchg hg₁ hg hgo hsx hrel hct hU hwL hY (by
        refine .op (by
          rw [FEvent.cur_eq hc₁]; exact hw₀.single (hg₁ ▸ hlv)) hct
          hwL.csize ?_ (.inr ⟨_, hh'⟩)
        rw [FEvent.cur_eq hc₁]
        exact (by rcases hrun with ⟨c, hr⟩; exact .rmw hr)) hA hS hL hv hh'
      exact h k hk G₁ m' o (hop.current.trans hc₁) hs h1

/-- The setter's wake at the word (`std.Io`'s `futexWake`, at least one waiter) at `sw`: it leaves
(`IoFutexImpl.wakeWord_wp`). Its part pays the wake; a gone setter exists by the event's invariant
(`Inv.swex`) and is not joined (`hjoin`, THR-12). The operations `O` are `F`'s in every memory of the
protocol. -/
theorem wp_wake {ι : Type} {O : IoFutexOps Tgt ι} {F : IoFutexImpl Tgt} {io : ι}
    (hO : ∀ ⦃G m⦄, P.inv G m → O.AgreesAt F io m) (hE : L.Fits (E.prim L) P U ok)
    {c : BitVec 32} (hc : 1 ≤ c.toNat) (hg : E.ph g = .sw) (hgo : L.ph g = .out ∨ L.ph g = .gone)
    (hpre : F.wakePre t (L.part g))
    (hjoin : L.ph g = .gone → ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → joinedB m₁ t = false)
    (hcur : m.current = t) (hi : P.inv (upd G t g) m)
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → (E.OneShot → E.IsSet m') →
      P.inv (upd G₁ t (E.set g .sd)) m' → Q ((), s) G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((O.wakeC io E.W.ptr c : CM Tgt σ Unit).run s) Q G m n :=
  (hO hi).wp_wakeC (WP.callC (F.wakeWord_wp ⟨⟩ hE (hE.wRest rfl) (hE.wAp rfl) hcost hc hpre
    (fun hgn G₁ m₁ hg₁ hi₁ => by
      obtain ⟨rX, -, hU⟩ := (hE.inv _ _).mp hi₁
      exact ⟨(hE.wInv _ _ _ hU).swex t (by rw [hg₁]; exact hg), hjoin hgn G₁ m₁ hg₁ hi₁⟩)
    hcur hi fun d hd G₁ _ m₁ _ _ m' hg₁ hU hwL hj hw hL => by
      obtain ⟨c', hc', hw'⟩ := Thread.futexWake_pos_of_min (m := { m₁ with current := t }) hc hj hw
      obtain ⟨h1, h2, h3⟩ := hE.afterWake hg₁ hg hgo hc' hU hwL hw' hL
      exact h d hd G₁ m' h1 h2 h3)) hc

/-! ### The waiter's futex wait at `w1`: its facts for `IoFutexImpl.waitWord_wp`, `wp_wordOsWait` -/

/-- The event's invariant when the waiter at `w1` changes its lock place between `out` and `away`
(`g'`, its value with the roles of the one before). -/
private theorem waitMove (hE : L.Fits (E.prim L) P U ok) {G : ThreadId → γ} {m : Mem} {q : LPh}
    {h : Res} (hq : q = .out ∨ q = .away) (hI : E.Inv L G m) (hg : E.ph (G t) = .w1) :
    E.Inv L (upd G t (L.set (G t) q h)) m :=
  hI.relabel (fun _ hu => upd_ne _ _ hu) (by rw [upd_self, hE.ph_l])
    (fun _ => by
      rw [upd_self, hE.ph_l, L.ph_set]
      exact hq.imp id fun h => .inr ⟨hg, h⟩)
    (fun h => by rw [upd_self]; exact (hE.role_l .wait _ _ _).mpr h)
    (fun h => by rw [upd_self]; exact (hE.role_l .set _ _ _).mpr h)
    (.inr fun h => .inl (by rw [upd_self] at h; exact hE.live_l.mp h))

/-- The waiter at `w1` (`g`, out of the lock's code) goes `away` while it waits. -/
theorem waitAway (hE : L.Fits (E.prim L) P U ok) (hg : E.ph g = .w1) (hgo : L.ph g = .out)
    (G : ThreadId → γ) (rX : Res) (m : Mem) (hU : U (upd G t g) rX m)
    (hwL : L.WInv (L.pl (upd G t g)) m) :
    U (upd G t (L.set g .away rnil)) rX m := by
  obtain ⟨-, rY, rfl, hY⟩ := (hE.wRest rfl) _ _ _ hU
  have hI := hE.wInv _ _ _ hU
  have := hE.wStep (G := upd G t g) (rY := rY) (m := m) (m' := m) (t := t) (p := .w1)
    (q := .away) (h := rnil) rfl
    ⟨.inl ⟨.inl (by rw [upd_self]; exact hgo), .inr ⟨rfl, rfl⟩⟩, rfl, .same,
      .inl ⟨rfl, by rw [upd_self, hg]; trivial⟩⟩
    hU hwL hY
  have hI' := waitMove hE (h := rnil) (.inr rfl) hI (by rw [upd_self]; exact hg)
  rw [upd_self, upd_upd, set_of hg] at this
  rw [upd_self, upd_upd] at hI'
  exact this hI'

/-- **`x` is the ghost value `g` of a client's thread inside an operation**: its places in the
event's and the lock's code and its part can differ, what the client keeps besides them is `g`'s. -/
inductive Moved (L : FLock γ) (E : FEvent γ) (g : γ) : γ → Prop
  | refl : Moved L E g g
  | place {x : γ} (p : EPh) : Moved L E g x → Moved L E g (E.set x p)
  | lock {x : γ} (q : LPh) (h : Res) : Moved L E g x → Moved L E g (L.set x q h)
  | part {x : γ} (r : Res) : Moved L E g x → Moved L E g (L.setPart x r)

theorem Moved.trans {x y : γ} (h : E.Moved L g x) (h' : E.Moved L x y) : E.Moved L g y := by
  induction h' with
  | refl => exact h
  | place p _ ih => exact .place p ih
  | lock q r _ ih => exact .lock q r ih
  | part r _ ih => exact .part r ih

/-- **A waiter that entered at `g` and sleeps at an event that is not set is in no deadlock**: the
client's premise of `EventImpl.wait_wp_resource`. The client knows its thread's own place from
`Moved`, so a thread that waits in one round and resets in another shows it for its place in the
wait. -/
abbrev SleepLive {Tgt : Type} (L : FLock γ) (E : FEvent γ) (P : Proto Tgt γ) (t : ThreadId)
    (g : γ) : Prop :=
  ∀ G₁ m₁, E.Moved L g (G₁ t) → E.ph (G₁ t) = .w1 → L.ph (G₁ t) = .away → P.inv G₁ m₁ →
    ¬ E.IsSet m₁ → P.Live t G₁ m₁

theorem SleepLive.moved {g' : γ} (h : E.SleepLive L P t g) (hm : E.Moved L g g') :
    E.SleepLive L P t g' := fun G₁ m₁ hm' => h G₁ m₁ (hm.trans hm')

/-- `SleepLive` of a client whose waiter's sleep is no deadlock at any of its places. -/
theorem SleepLive.of_places (h : ∀ G₁ m₁, E.ph (G₁ t) = .w1 → L.ph (G₁ t) = .away →
    P.inv G₁ m₁ → ¬ E.IsSet m₁ → P.Live t G₁ m₁) : E.SleepLive L P t g := fun G₁ m₁ _ => h G₁ m₁

/-- The waiter asleep at `w1` is not in a deadlock: a set event's (`Fits.liveSet`), or by the
client's `hlive`. -/
theorem waitLive (hE : L.Fits (E.prim L) P U ok) (hg : E.ph g = .w1)
    (hlive : E.SleepLive L P t g) (G₁ : ThreadId → γ) (m₁ : Mem) (hg₁ : G₁ t = L.set g .away rnil)
    (hi₁ : P.inv G₁ m₁) : P.Live t G₁ m₁ := by
  have hga : E.ph (L.set g .away rnil) = .w1 := by rw [hE.ph_l]; exact hg
  by_cases hs : E.IsSet m₁
  · obtain ⟨rX, hL, hU⟩ := (hE.inv _ _).mp hi₁
    exact hE.liveSet (hE.wInv _ _ _ hU) hL hU (by rw [hg₁]; exact hga) hs
  · exact hlive G₁ m₁ (hg₁ ▸ .lock .away rnil .refl) (by rw [hg₁]; exact hga)
      (by rw [hg₁, L.ph_set]) hi₁ hs

/-- The waiter at `w1` sleeps: the word held `waiting`. -/
theorem waitSleep (hE : L.Fits (E.prim L) P U ok) {e : BitVec 32} (he : e = 1)
    (hg : E.ph g = .w1) (G₁ : ThreadId → γ) (rY : Res) (m₁ M : Mem)
    (hg₁ : G₁ t = L.set g .away rnil) (hU : U G₁ (rsum (E.W.cellsR m₁) rY) m₁)
    (hwL : L.WInv (L.pl G₁) m₁)
    (hY : ∀ l, E.W.In l → rY.heap l = none) (_ : m₁.woken.contains t = false)
    (_ : m₁.waiters.any (·.1 == t) = false)
    (hw₀ : E.W.Ok { m₁ with current := t } (fun u => E.Live (G₁ u))) (hct : t < m₁.clocks.size)
    (hrecord : M = ({ m₁ with current := t } : Mem).futexCompare E.W.b E.W.o)
    (hf : M.atomics = m₁.atomics ∧ M.seen = m₁.seen ∧ M.nextMsg = m₁.nextMsg)
    (hh : E.W.hist M = E.W.hist m₁) (_ : E.W.Ok M (fun u => E.Live (G₁ u)))
    (hbl : M.blocks = m₁.blocks) (hU32 : E.W.Holds m₁ e) :
    U G₁ (rsum (E.W.cellsR m₁) rY) { M with waiters := M.waiters.push (t, E.W.key m₁) } := by
  have hop : FStepIn (fun _ => none) { m₁ with current := t } M := by
    rw [hrecord]
    exact Word.compare_fstep hw₀ hct (fun _ _ _ => rfl)
  have hga : E.ph (L.set g .away rnil) = .w1 := by rw [hE.ph_l]; exact hg
  have hgq : ∀ q, L.set (E.set (L.set g .away rnil) .w1) q rnil = L.set g q rnil := fun q => by
    rw [set_of hga, L.set_set]
  have hI := hE.wInv _ _ _ hU
  have hw₁ := ((hE.wRest rfl) _ _ _ hU).1
  have hv : (E.newest m₁).Val (1 : BitVec 32) := by rw [he] at hU32; exact hw₁.holds_last.mp hU32
  have hst := hE.wStep (G := G₁) (rY := rY) (m := m₁) (t := t) (p := .w1) (q := .away)
    (h := rnil) rfl ⟨.inl ⟨.inr ⟨by rw [hg₁, L.ph_set], by rw [hg₁]; exact hga⟩, .inr ⟨rfl, rfl⟩⟩,
      rfl, .sleep (hw₀.single (hI.live (by rw [hg₁, hga]; exact .inr rfl))) hct hwL.csize hrecord hh,
      .inl ⟨hh, by rw [hg₁, hga]; trivial⟩⟩ hU hwL hY
  rw [hg₁, hgq, ← hg₁, upd_same, Word.cellsR_congr (W := E.W) (show
    ({ M with waiters := M.waiters.push (t, E.W.key m₁) } : Mem).blocks = m₁.blocks from hbl)] at hst
  exact hst (hI.sleep (by rw [hg₁]; exact hga) hop.clock hop.waiters
    (Nat.le_of_eq (by rw [hop.threads])) hh hv
    (hI.fresh.of_eq hf.1 (Nat.le_of_eq hf.2.2.symm))
    (Mem.wordKey_of_blocks hbl _ _ _) (Mem.wordKey_of_blocks hbl _ _ _))

/-- The kernel's compare at the word (`Os.futexWord`, an atomic read) by the waiter at `w1`, out
of the lock's code: it stays at `w1`. -/
theorem waitCompare (hE : L.Fits (E.prim L) P U ok) (hg : E.ph g = .w1) (hgo : L.ph g = .out)
    (G₁ : ThreadId → γ) (rY : Res) (m₁ m' : Mem) (hg₁ : G₁ t = g)
    (hU : U G₁ (rsum (E.W.cellsR m₁) rY) m₁) (hwL : L.WInv (L.pl G₁) m₁)
    (hY : ∀ l, E.W.In l → rY.heap l = none)
    (hh : E.W.hist m' = E.W.hist m₁) (hms : E.MStep (E.Resets t G₁) t m₁ m')
    (hA : ∀ hF, (∀ x, E.W.o ≤ x → x < E.W.o + 4 → hF (E.W.b, x) = none) →
      FStepIn hF m₁ m')
    (hS : E.W.Fresh m₁ → E.W.Fresh m' ∧ ∀ u, E.W.ownPos m₁ u ≤ E.W.ownPos m' u)
    (hL : L.Inv G₁ (rsum (E.W.cellsR m') rY) m') : P.inv G₁ m' := by
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  obtain ⟨hI, -, -⟩ := hE.atWord (.inl (by rw [hg₁]; exact hgo)) hU hop.waiters hL
  have := hE.backOut (p := .w1) hg₁ (.inl hgo) hU hwL hY hms (.inl ⟨hh, by rw [hg]; trivial⟩) hL (by
    rw [set_of hg, ← hg₁, upd_same]
    exact hI.frame (t := t) (fun _ _ => rfl) rfl rfl hh hop.waiters hop.clock
      (Nat.le_of_eq (by rw [hop.threads])) id id
      (hS hI.fresh).1 hms.key (hwL.blk.key_of_addrs hms.addrs))
  rwa [set_of hg, ← hg₁, upd_same] at this

/-- An interrupt's delivery (`Os.takeInterrupt`) by the current thread `t`, out of the lock's code,
keeps the protocol's invariant (`Fits.wOs`). -/
theorem waitOs (hE : L.Fits (E.prim L) P U ok) (hgo : L.ph g = .out) (G₁ : ThreadId → γ)
    (m₁ : Mem) (b : Bool) (o : OsState) (hg₁ : G₁ t = g) (hc : m₁.current = t) (hi : P.inv G₁ m₁)
    (hclock : o.clockReads = m₁.os.clockReads) :
    P.inv G₁ { m₁.leaveSc b with os := o } :=
  hE.wOs rfl (fun G' m' b' o' hI => hI.frame (t := t) (m' := { m'.leaveSc b' with os := o' })
     (fun _ _ => rfl) rfl rfl rfl rfl (fun _ => VClock.le_refl _) (Nat.le_refl _) id id hI.fresh
     rfl rfl)
    (show L.ph (G₁ t) = .out by rw [hg₁]; exact hgo) hc hi b o hclock

/-- The waiter is back at `w1`, out of the lock's code: after the kernel's read, a wake that was
pending, or a spurious return. -/
theorem waitBack (hE : L.Fits (E.prim L) P U ok) (hg : E.ph g = .w1) (hgo : L.ph g = .out)
    (hheld : L.held g = rnil) (G₁ : ThreadId → γ) (rY : Res) (m₁ M : Mem)
    (hg₁ : G₁ t = L.set g .away rnil) (hU : U G₁ (rsum (E.W.cellsR m₁) rY) m₁)
    (hwL : L.WInv (L.pl G₁) m₁)
    (hY : ∀ l, E.W.In l → rY.heap l = none) (_ : m₁.waiters.any (·.1 == t) = false)
    (hf : M.atomics = m₁.atomics ∧ M.seen = m₁.seen ∧ M.nextMsg = m₁.nextMsg)
    (hM : M = { m₁ with current := t, woken := m₁.woken.erase t } ∨ M = { m₁ with current := t } ∨
      (E.W.Ok { m₁ with current := t } (fun u => E.Live (G₁ u)) ∧ t < m₁.clocks.size ∧
        M = ({ m₁ with current := t } : Mem).futexCompare E.W.b E.W.o ∧
        E.W.hist M = E.W.hist m₁ ∧ E.W.Ok M (fun u => E.Live (G₁ u)) ∧ M.blocks = m₁.blocks)) :
    U (upd G₁ t g) (rsum (E.W.cellsR m₁) rY) M := by
  have hga : E.ph (L.set g .away rnil) = .w1 := by rw [hE.ph_l]; exact hg
  have hI := hE.wInv _ _ _ hU
  have hms : E.MStep (E.Resets t G₁) t m₁ M := by
    rcases hM with rfl | rfl | ⟨hw₀, hct, hr, hh, -, _⟩
    · exact .woken
    · exact .resume
    · exact .op (hw₀.single (hI.live (by rw [hg₁, hga]; exact .inr rfl))) hct
        hwL.csize (.compare hr) (.inl hh)
  have hwait : M.waiters = m₁.waiters := by
    rcases hM with rfl | rfl | ⟨_, _, hr, _, _, _⟩
    · rfl
    · rfl
    · rw [hr]; rfl
  have hclk := hms.clocks
  have hgq : ∀ q, L.set (E.set (L.set g .away rnil) .w1) q rnil = L.set g q rnil := fun q => by
    rw [set_of hga, L.set_set]
  have hgo' : L.set g .out rnil = g := by
    have := L.set_self g; rwa [hgo, hheld] at this
  · have hbl : M.blocks = m₁.blocks := by
      rcases hM with rfl | rfl | ⟨-, -, -, -, -, hb⟩
      · rfl
      · rfl
      · exact hb
    have hst := hE.wStep (G := G₁) (rY := rY) (m := m₁) (m' := M) (t := t) (p := .w1)
      (q := .out) (h := rnil) rfl
        ⟨.inl ⟨.inr ⟨by rw [hg₁, L.ph_set], by rw [hg₁]; exact hga⟩, .inl rfl⟩, rfl, ?_, ?_⟩ hU hwL hY
    · rw [hg₁, hgq, hgo'] at hst
      rw [Word.cellsR_congr (W := E.W) hbl] at hst
      refine hst (hI.move (G' := upd G₁ t g) (fun u hu => upd_ne _ _ hu) ?_ ?_ ?_
        (Nat.le_of_eq (by rw [hms.threads])) (by rw [upd_self, hg₁, hga, hg]; exact id)
        (by rw [upd_self, hg]; intro h; cases h) (fun _ => ?_)
        (fun _ => (hI.zle t (hI.live (by rw [hg₁, hga]; exact .inr rfl))).trans (hclk t))
        (by rw [hg₁, hga, upd_self, hg])
        (fun _ => .inl (by rw [upd_self]; exact hgo))
        (fun w hw e => ⟨fun _ => hI.qw w hw (by rw [e, hg₁]; exact hga),
          fun hp => by rw [upd_self]; exact hg⟩)
        (fun h => by rw [upd_self]; rw [hg₁] at h; exact (hE.role_l .wait _ _ _).mp h)
        (fun h => by rw [upd_self, hg] at h; rcases h with h | h <;> cases h)
        (hI.fresh.of_eq hf.1 (Nat.le_of_eq hf.2.2.symm))
        (Mem.wordKey_of_blocks hbl _ _ _) (Mem.wordKey_of_blocks hbl _ _ _))
      · exact Word.hist_congr hf.1 hbl
      · exact hwait
      · exact hclk
      · obtain ⟨i, hi, hi', hv, hc⟩ := hI.seen t (by rw [hg₁]; exact hga)
        exact ⟨i, hi, hi', hv, VClock.le_trans hc (hclk t)⟩
    · exact hms
    · exact .inl ⟨Word.hist_congr hf.1 hbl, by rw [hg₁, hga]; trivial⟩

/-! The two further facts of a wait that can end by itself (`IoFutexImpl.CancelWaitAt`; the OS wait
with a timeout, `FLock.Fits.wordTimedSleep` and `wordTimedEnd`). Neither needs that the sleep is no
deadlock. -/

/-- **The waiter at `w1` joins the futex queue in the turn of its own compare**, whatever wake it has
left over from an earlier wait: the word held `waiting`. -/
theorem waitSleepTimed (hE : L.Fits (E.prim L) P U ok) {e : BitVec 32} (he : e = 1)
    (hg : E.ph g = .w1) (hgo : L.ph g = .out) (G₁ : ThreadId → γ) (rY : Res) (m₁ : Mem)
    (hg₁ : G₁ t = g) (hc₁ : m₁.current = t) (hU : U G₁ (rsum (E.W.cellsR m₁) rY) m₁)
    (hwL : L.WInv (L.pl G₁) m₁) (hY : ∀ l, E.W.In l → rY.heap l = none)
    (hnq : m₁.waiters.any (·.1 == t) = false) (hw : E.W.Ok m₁ (fun u => E.Live (G₁ u)))
    (hv : E.W.Holds m₁ e) :
    U (upd G₁ t (L.set g .away rnil)) (rsum (E.W.cellsR m₁) rY)
      { m₁ with waiters := m₁.waiters.push (t, E.W.key m₁) } := by
  have hI := hE.wInv _ _ _ hU
  have hI' := waitMove hE (h := rnil) (.inr rfl) hI (by rw [hg₁]; exact hg)
  rw [hg₁] at hI'
  have hcur : ({ m₁ with current := t, waiters := m₁.waiters.push (t, E.W.key m₁) } : Mem) =
      { m₁ with waiters := m₁.waiters.push (t, E.W.key m₁) } := by rw [← hc₁]
  have hst := hE.wStep (G := G₁) (rY := rY) (m := m₁) (t := t) (p := .w1) (q := .away) (h := rnil)
    rfl ⟨.inl ⟨.inl (by rw [hg₁]; exact hgo), .inr ⟨rfl, rfl⟩⟩, rfl, .queue hnq,
      .inl ⟨rfl, by rw [hg₁, hg]; trivial⟩⟩ hU hwL hY
  rw [hg₁, set_of hg, hcur] at hst
  exact hst (hI'.sleep (by rw [upd_self, hE.ph_l]; exact hg) (fun _ => VClock.le_refl _) rfl
    (Nat.le_refl _) rfl (hw.holds_last.mp (he ▸ hv)) hI.fresh rfl rfl)

/-- **The waiter's futex wait ends**, at any time and for any reason: it is back at `w1`, off the
futex queue and with a wake that it has. It learns nothing of the event from this. -/
theorem waitEndTimed (hE : L.Fits (E.prim L) P U ok) (hg : E.ph g = .w1) (hgo : L.ph g = .out)
    (hheld : L.held g = rnil) (G₁ : ThreadId → γ) (rY : Res) (m₁ : Mem)
    (hg₁ : G₁ t = L.set g .away rnil) (hU : U G₁ (rsum (E.W.cellsR m₁) rY) m₁)
    (hwL : L.WInv (L.pl G₁) m₁) (hY : ∀ l, E.W.In l → rY.heap l = none) :
    U (upd G₁ t g) (rsum (E.W.cellsR m₁) rY)
      { m₁ with
        current := t, waiters := m₁.waiters.filter (·.1 != t), woken := m₁.woken.erase t } := by
  have hI := hE.wInv _ _ _ hU
  have hga : E.ph (G₁ t) = .w1 := by rw [hg₁, hE.ph_l]; exact hg
  have ha : L.ph (G₁ t) = .away := by rw [hg₁, L.ph_set]
  have hgo' : L.set (G₁ t) .out rnil = g := by
    have := L.set_self g; rw [hgo, hheld] at this; rw [hg₁, L.set_set, this]
  have hI' := waitMove hE (h := rnil) (.inl rfl) hI hga
  -- `t` is queued only at the word: at the lock's word a queued thread is at `wait`
  have hkey : ∀ w ∈ m₁.waiters, w.1 = t → w.2 = E.W.key m₁ := fun w hw hwt =>
    (hI.qw w hw (by rw [hwt]; exact hga)).resolve_right fun hk => by
      have hp : L.ph (G₁ w.1) = .wait := by
        rcases hwL.fq w hw with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · exact absurd hk h
        · exact absurd hk h
      rw [hwt, ha] at hp; cases hp
  have hst := hE.wStep (G := G₁) (rY := rY) (m := m₁) (t := t) (p := .w1) (q := .out) (h := rnil)
    rfl ⟨.inl ⟨.inr ⟨ha, hga⟩, .inl rfl⟩, rfl, .expire hkey,
      .inl ⟨rfl, by rw [hga]; trivial⟩⟩ hU hwL hY
  rw [set_of hga, hgo'] at hst
  rw [hgo'] at hI'
  exact hst (hI'.dequeue t _ fun w hw => (Array.mem_filter.mp hw).1)

/-- The waiter's kernel compare (`Os.futexWord`) at `w1`, out of the lock's code: it stays at
`w1` (`waitCompare`, for the read's run). -/
theorem waitRead (hE : L.Fits (E.prim L) P U ok) (hg : E.ph g = .w1) (hgo : L.ph g = .out)
    (hlv : E.Live g) (G₁ : ThreadId → γ) (rY : Res) (m₁ m' : Mem) (hg₁ : G₁ t = g)
    (hc₁ : m₁.current = t) (hU : U G₁ (rsum (E.W.cellsR m₁) rY) m₁) (hwL : L.WInv (L.pl G₁) m₁)
    (hY : ∀ l, E.W.In l → rY.heap l = none) (hh : E.W.hist m' = E.W.hist m₁)
    (hw' : E.W.Ok m' (fun u => E.Live (G₁ u))) (hw₀ : E.W.Ok m₁ (fun u => E.Live (G₁ u)))
    (hct : t < m₁.clocks.size)
    (hrun : E.W.Run m₁ m')
    (hA : ∀ hF, (∀ x, E.W.o ≤ x → x < E.W.o + 4 → hF (E.W.b, x) = none) → FStepIn hF m₁ m')
    (hS : E.W.Fresh m₁ → E.W.Fresh m' ∧ ∀ u, E.W.ownPos m₁ u ≤ E.W.ownPos m' u)
    (hL : L.Inv G₁ (rsum (E.W.cellsR m') rY) m') : P.inv G₁ m' :=
  waitCompare hE hg hgo G₁ rY m₁ m' hg₁ hU hwL hY hh (by
    refine .op (by rw [FEvent.cur_eq hc₁]; exact hw₀.single (hg₁ ▸ hlv)) hct hwL.csize ?_
      (.inl hh)
    rw [FEvent.cur_eq hc₁]
    exact hrun.of_noStore) hA hS hL

/-- **The waiter's futex wait** at the word with the value `waiting` (`std.Io`'s
`futexWaitUncancelable`, `IoFutexImpl.waitWord_wp`), at `w1`, the current thread: it goes on at
`w1`. A set event's sleeper is not in a deadlock (`Fits.liveSet`); for an event that is not set,
the client shows it (`hlive`). The operations `O` are `F`'s in every memory of the protocol. -/
theorem wp_wait {ι : Type} {O : IoFutexOps Tgt ι} {F : IoFutexImpl Tgt} {io : ι}
    (hO : ∀ ⦃G m⦄, P.inv G m → O.AgreesAt F io m) (hE : L.Fits (E.prim L) P U ok) {ε : Type}
    {w : Nat} [Packed ε w] {e : ε} (he : (Packed.toBits e).setWidth 32 = (1 : BitVec 32))
    (hg : E.ph g = .w1) (hgo : L.ph g = .out) (hc : m.current = t)
    (hpre : F.waitPre t (L.part g)) (hi : P.inv (upd G t g) m)
    (hlive : E.SleepLive L P t g)
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t g) m' → Q ((), s) G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((O.waitC io E.W.ptr e : CM Tgt σ Unit).run s) Q G m n :=
  -- the facts hold at every part of the thread, where it stands at the same places
  have hgr : ∀ r, E.ph (L.setPart g r) = .w1 := fun r => (hE.ph_part _ _).trans hg
  have hgor : ∀ r, L.ph (L.setPart g r) = .out := fun r => (L.ph_setPart _ _).trans hgo
  have hlv : ∀ r, E.Live (L.setPart g r) := fun r =>
    hE.live_part.mpr (hE.liveWaiter hi (.inr hg))
  have hself : ∀ r, (E.prim L).pl.set (L.setPart g r) ((E.prim L).pl.ph g) = L.setPart g r :=
    fun r => by rw [← hE.ph_part g r, (E.prim L).pl.set_self]
  (hO hi).wp_waitC <| WP.callC (F.waitWord_wp ⟨⟩ ((E.prim L).pl.ph g) hE (hE.wRest rfl) (hE.wAp rfl)
    hcost hgo hc hpre hi
    (fun r G₁ m₁ b o hg₁ => waitOs hE (hgor r) G₁ m₁ b o
      (by rw [hself, or_self] at hg₁; exact hg₁))
    (fun r G₁ m₁ hg₁ _ hi₁ => by rw [hself, ← hg₁, upd_same]; exact hi₁)
    (fun r => waitRead hE (hgr r) (hgor r) (hlv r)) (fun r => waitAway hE (hgr r) (hgor r))
    (fun r => waitLive hE (hgr r) (hlive.moved (.part r .refl))) (fun r => waitSleep hE he (hgr r))
    (fun r => by
      rw [hself]
      exact waitBack hE (hgr r) (hgor r) ((L.held_setPart _ _).trans (hE.heldOut hgo hi)))
    hlv (fun r => hE.live_l.mpr (hlv r)) (by rw [(E.prim L).pl.set_self]; exact h))

/-- **The waiter's untimed OS futex wait** (`Os.futexWait`, OSF-01; std's translated
`Thread.Futex.wait`) at the word with the value `waiting`, at `w1`, the current thread: it goes on
at `w1` with a result other than `timedOut`. A set event's sleeper is not in a deadlock
(`Fits.liveSet`); for an event that is not set, the client shows it (`hlive`). -/
theorem wp_osWait (hE : L.Fits (E.prim L) P U ok) {e : BitVec 32} (he : e = 1)
    (hg : E.ph g = .w1) (hgo : L.ph g = .out) (hc : m.current = t) (hi : P.inv (upd G t g) m)
    (hlive : E.SleepLive L P t g)
    {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ r G₁ m', m'.current = t → r ≠ .timedOut → P.inv (upd G₁ t g) m' →
      Q r G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (Os.futexWait E.W.ptr e false : ConcM Tgt Os.WaitResult) Q G m n :=
  have hlv := hE.liveWaiter hi (.inr hg)
  FLock.wp_wordOsWait hE (hE.wRest rfl) (hE.wAp rfl) hgo hc hi (waitOs hE hgo)
    (hlv := hlv) (hlva := hE.live_l.mpr hlv) (waitRead hE hg hgo hlv) (waitAway hE hg hgo)
    (waitLive hE hg hlive) (waitSleep hE he hg) (waitBack hE hg hgo (hE.heldOut hgo hi)) h

/-- **The setter's OS futex wake** (`Os.futexWake`, OSF-02; std's translated `Thread.Futex.wake`)
of up to `w ≥ 1` waiters (or all) at the word, at `sw`: after a wake of `j` waiters, within the
request (`j ≤ c` for `w = some c`), it is done (`sd`; a one-shot event is set);
after a spurious `EINTR` (macOS; nobody woken) it is still at `sw` (std wakes again). -/
theorem wp_osWake (hE : L.Fits (E.prim L) P U ok) {w : Option Nat}
    (hw : ∀ k, w = some k → 1 ≤ k) {spurious : Bool} (hg : E.ph g = .sw)
    (hgo : L.ph g = .out ∨ L.ph g = .gone)
    (hi : P.inv (upd G t g) m) {Q : Option Nat → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ r G₁ m', m'.current = t →
      ((∃ j, r = some j ∧ ∀ c, w = some c → j ≤ c) ∧ (E.OneShot → E.IsSet m') ∧
        P.inv (upd G₁ t (E.set g .sd)) m' ∨
       spurious = true ∧ r = none ∧ P.inv (upd G₁ t g) m') → Q r G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (Os.futexWake E.W.ptr false w spurious : ConcM Tgt (Option Nat)) Q G m n :=
  FLock.wp_wordOsWake hE (hE.wRest rfl) (hE.wAp rfl) hi fun k hk G₁ rX m₁ hg₁ hU hwL =>
    ⟨fun cs m' hr hL => by
      obtain ⟨c, hc, hr'⟩ := Os.futexWake_pos (m := { m₁ with current := t }) hw hr
      obtain ⟨h1, h2, h3⟩ := hE.afterWake hg₁ hg hgo hc hU hwL hr' hL
      exact h k hk _ G₁ m' h1 (.inl ⟨⟨_, rfl, fun _ hc => Os.wakeSize_le_some hc _⟩, h2, h3⟩),
     fun hs hic => h k hk none G₁ _ rfl (.inr ⟨hs, rfl, hic⟩)⟩

/-- The native event reconstruction shared by ordinary and cur-aware caller-part steps.
The native producer retains the ACTUAL complete rest, word history and ownership. -/
private theorem liftPartPost (hE : L.Fits (E.prim L) P U ok) {rY r' : Res} {m' : Mem}
    (hgo : L.ph g = .out) (hc : m.current = t)
    (hU : U (upd G t g) (rsum (E.W.cellsR m) rY) m)
    (hL : L.Inv (upd G t g) (rsum (E.W.cellsR m) rY) m)
    (hY : ∀ l, E.W.In l → rY.heap l = none)
    (hs : FStepIn (rsum (L.wordR m) (rsum (E.W.cellsR m) rY)).owned m m'
      ((rsum (L.wordR m) (rsum (E.W.cellsR m) rY)).shared.inter
        (rsum (L.part g) (L.held g)).shared))
    (hcW : ∀ l, E.W.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm)
    (hw' : E.W.Ok m' (fun u => E.Live (upd G t g u))) (hh : E.W.hist m' = E.W.hist m)
    (hL' : L.Inv (upd G t (L.setPart g r')) (rsum (E.W.cellsR m') rY) m') :
    P.inv (upd G t (L.setPart g r')) m' := by
  have hw := ((hE.wRest rfl) _ _ _ hU).1
  have hwF : ∀ x, E.W.o ≤ x → x < E.W.o + 4 →
      (rsum (L.wordR m) (rsum (E.W.cellsR m) rY)).heap.erase (E.W.b, x) ≠ none := by
    intro x h1 h2
    have := cellsAt_some (W := E.W.In) (l := (E.W.b, x)) ⟨rfl, h1, h2⟩
      (hw.cellIn ⟨rfl, h1, h2⟩) (m := m)
    simp only [rsum, FHeap.erase, FHeap.union_apply, ne_eq, Option.map_eq_none_iff,
      Option.or_eq_none_iff, not_and]
    intro _ h; exact absurd h this
  have hI' : E.Inv L (upd G t (L.setPart g r')) m' :=
    (hE.wInv _ _ _ hU).frame (t := t) (fun u hu => by rw [upd_ne _ _ hu, upd_ne _ _ hu])
      (by rw [upd_self, upd_self, hE.ph_part]) (by rw [upd_self, upd_self, L.ph_setPart])
      hh hs.waiters hs.clock (Nat.le_of_eq (by rw [hs.threads]))
      (fun h => by rw [upd_self] at h ⊢; exact (hE.role_part .wait _ _).mpr h)
      (fun h => by rw [upd_self] at h ⊢; exact (hE.role_part .set _ _).mpr h)
      ((hE.wInv _ _ _ hU).fresh.fstep hs.cells hwF (fun i l hl => (hw.loc i l hl).1))
      (hw.key_of_addrs hs.addrs)
      (hL.w.blk.key_of_addrs hs.addrs)
      (.inr fun h => .inl (by rw [upd_self] at h ⊢; exact hE.live_part.mp h))
  have hU' := hE.wOwn (G := upd G t g) (t := t) (r := r') rfl
    (by rw [upd_self]; exact hgo) hU hL hY hc (by rw [upd_self]; exact hs) hcW hw' hh
    (by rw [upd_self, upd_upd]; exact hL') (by rw [upd_self, upd_upd]; exact hI')
  rw [upd_self, upd_upd] at hU'
  exact (hE.inv _ _).mpr ⟨_, hL', hU'⟩

/-- **A step of a thread on its own part** in the event's code (`g`, out of the lock's code; a
stack block: `allocStack`, its stores and loads, `free`), with a thread triple: its part becomes
the triple's post (`FLock.setPart`; `Fits.wOwn`). -/
theorem wp_liftPart (hE : L.Fits (E.prim L) P U ok) {α : Type} {x : MemM α}
    {Pa : FAssn} {Qa : α → FAssn} {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (hgo : L.ph g = .out) (hi : P.inv (upd G t g) m) (hc : m.current = t)
    (htt : FTTriple Pa x Qa) (hp : Pa (L.part g))
    (h : ∀ a m' r', (x.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      E.W.hist m' = E.W.hist m → P.inv (upd G t (L.setPart g r')) m' → Q a G m' n)
    (hret : P.Partial ∨ FTTReturns Pa x := by
      first
        | exact .inl (.inl rfl)
        | exact .inl (.inr rfl)
        | assumption
        | exact .inl (by assumption)
        | exact .inl (.inr (by assumption))
        | exact .inl (.inl (by assumption))) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n :=
  FLock.wp_liftPartW hE (hE.wRest rfl) (.inl hgo) hi hc htt hp
    (fun a m' r' rY hr hq hc' hU hL hY hs hcW hw' hh hL' => by
      exact h a m' r' hr hq hc' hh (liftPartPost hE hgo hc hU hL hY hs hcW hw' hh hL')) hret

/-- A cur-aware local step on the event caller's actual part. The same native reconstruction
handles ordinary and stack-budgeted steps; cur is removed before the invariant is returned. -/
theorem wp_liftPartCur (hE : L.Fits (E.prim L) P U ok) {α : Type} {x : MemM α}
    {Pa : FAssn} {Qa : α → FAssn} {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (hgo : L.ph g = .out) (hi : P.inv (upd G t g) m) (hc : m.current = t)
    (htt : FTTriple (Pa ⋆ cur t) x (fun a => Qa a ⋆ cur t)) (hp : Pa (L.part g))
    (h : ∀ a m' r', (x.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      E.W.hist m' = E.W.hist m → P.inv (upd G t (L.setPart g r')) m' → Q a G m' n)
    (hret : P.Partial ∨ FTTReturns (Pa ⋆ cur t) x := by
      first
        | exact .inl (.inl rfl)
        | exact .inl (.inr rfl)
        | assumption
        | exact .inl (by assumption)
        | exact .inl (.inr (by assumption))
        | exact .inl (.inl (by assumption))) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n :=
  FLock.wp_liftPartWCur hE (hE.wRest rfl) (.inl hgo) hi hc htt hp
    (fun a m' r' rY hr hq hc' hU hL hY hs hcW hw' hh hL' => by
      exact h a m' r' hr hq hc' hh (liftPartPost hE hgo hc hU hL hY hs hcW hw' hh hL')) hret

/-- `wp_liftPart` for a step of generated code (`liftM`). -/
theorem wp_liftPartM (hE : L.Fits (E.prim L) P U ok) {α : Type} {x : MemM α}
    {Pa : FAssn} {Qa : α → FAssn} {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hgo : L.ph g = .out) (hi : P.inv (upd G t g) m) (hc : m.current = t)
    (htt : FTTriple Pa x Qa) (hp : Pa (L.part g))
    (h : ∀ a m' r', (x.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      E.W.hist m' = E.W.hist m → P.inv (upd G t (L.setPart g r')) m' → Q (a, s) G m' n)
    (hret : P.Partial ∨ FTTReturns Pa x := by
      first
        | exact .inl (.inl rfl)
        | exact .inl (.inr rfl)
        | assumption
        | exact .inl (by assumption)
        | exact .inl (.inr (by assumption))
        | exact .inl (.inl (by assumption))) :
    P.WP t ((liftM x : CM Tgt σ α).run s) Q G m n := by
  show P.WP t (ConcM.liftMem x >>= fun a => pure (a, s)) Q G m n
  exact WP.bind (wp_liftPart hE hgo hi hc htt hp (fun a m' r' hr hq hc' hh hi' =>
    WP.pure' (h a m' r' hr hq hc' hh hi')) hret)

/-- The cur-aware caller-part rule for a generated `liftM` step. -/
theorem wp_liftPartCurM (hE : L.Fits (E.prim L) P U ok) {α : Type} {x : MemM α}
    {Pa : FAssn} {Qa : α → FAssn} {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hgo : L.ph g = .out) (hi : P.inv (upd G t g) m) (hc : m.current = t)
    (htt : FTTriple (Pa ⋆ cur t) x (fun a => Qa a ⋆ cur t)) (hp : Pa (L.part g))
    (h : ∀ a m' r', (x.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      E.W.hist m' = E.W.hist m → P.inv (upd G t (L.setPart g r')) m' → Q (a, s) G m' n)
    (hret : P.Partial ∨ FTTReturns (Pa ⋆ cur t) x := by
      first
        | exact .inl (.inl rfl)
        | exact .inl (.inr rfl)
        | assumption
        | exact .inl (by assumption)
        | exact .inl (.inr (by assumption))
        | exact .inl (.inl (by assumption))) :
    P.WP t ((liftM x : CM Tgt σ α).run s) Q G m n := by
  show P.WP t (ConcM.liftMem x >>= fun a => pure (a, s)) Q G m n
  exact WP.bind (wp_liftPartCur hE hgo hi hc htt hp (fun a m' r' hr hq hc' hh hi' =>
    WP.pure' (h a m' r' hr hq hc' hh hi')) hret)

/-- A thread's own part at another place of the event's code is its part (the place is no part:
`Fits.lpart`), for an operation's post that returns the caller's exact part
(`EventImpl.set_wp_resource`). -/
theorem setPart_set_self (hE : L.Fits (E.prim L) P U ok) (g : γ) (p : EPh) :
    L.setPart (E.set g p) (L.part g) = E.set g p := by
  have hpart : L.part g = L.part (E.set g p) := (hE.lpart g p).symm
  rw [hpart, L.setPart_self]

/-- **A gone setter's hypothesis** (premise THR-12, `EventImpl.set_wp_resource`): if the setter
`t` (`g`) is `gone` for the lock, it is not joined in any state of the protocol where it is at a
place of the event's code. -/
abbrev GoneUnjoined {Tgt : Type} (L : FLock γ) (E : FEvent γ) (P : Proto Tgt γ) (t : ThreadId)
    (g : γ) : Prop :=
  L.ph g = .gone → ∀ G₁ m₁ q, G₁ t = E.set g q → P.inv G₁ m₁ → joinedB m₁ t = false

/-- A join call (`Thread.claim`) keeps the event's invariant. -/
theorem Inv.claim {G : ThreadId → γ} {m : Mem} {u : ThreadId} {rec : ThreadRec}
    (h : E.Inv L G m) : E.Inv L G (m.claimed u rec) :=
  { h with swex := by simpa using h.swex }

end FEvent

/-- **An event implementation** in generated code: its `wait`, `set`, `reset` and `isSet`, with the
rules that a client uses, for every protocol that has the event next to a lock
(`L.Fits (E.prim L) P U ok`) and counts no turns.

- `wait_wp`: a thread out of the event's and the lock's code, with a ghost value that may wait
  (`FEvent.wx`), that waits returns when the event is set. It enters only as the only waiter (no
  other thread at `w0`/`w1`), after every `waiting` write of the round (`hone`, `hhb`; the scope of
  the module doc), and the client shows that its sleep at an event that is not set is not a deadlock
  (`FEvent.SleepLive`: in the states that differ from its own only in its places). The
   implementation proves its actual caller-resource admission, including owned stack room when it
   keeps a deadline block. A Plain caller has a permanent exact-part specialization; unmetered alone
   neither supplies stack room nor bounds retries. The waiter returns synchronized with a set
   (`FEvent.Synced`: it read an `is_set` write with acquire), so what happened before the set
   happened before the waiter's next step: a set that writes orders memory, not only control.
- `set_wp`: a thread out of the event's code, with a ghost value that may set (`FEvent.sx`), that
   sets it returns done (`sd`), with its exact caller part (`set_pre`/`set_post`), and with the
   event set if no thread may reset it (`FEvent.OneShot`; otherwise a reset may come before the
   return). Its steps are the event's (`FEvent.prim`, `FEvent.Next`): at most one write, a release
   `is_set` from `out`, so a client that tracks a clock below the setter's sees it in that write (the write's `clock`, below its release clock: `Inv.rel`) and, with `Inv.synced_first`, below
   the waiter's after its `wait`. A set that finds the event set already (0.15.2's peek,
   `Fits.doneSet`) writes nothing: a client with several setters shows which write is the first.
   To set or wait again, the client moves the thread from `sd` back to `out` by its own ghost
   step (`Inv.toOut`), which puts it in the word's live set again (`FEvent.Live`). The setter is out of the lock's code, or it left the lock for
   good (`gone`: a task after its last access to the lock's resource, a detached thread). Its
   caller part needs a positive unmetered fragment: an implementation's wake may tick (std's
   translated macOS `Thread.Futex.DarwinImpl.wake` under `Thread.ResetEvent.set` is a loop that
   repeats `__ulock_wake` on `EINTR`; maintainer decision 2026-11-24, audit S6 finding 4, option
   (a)). Every implementation admits such a part and returns it exactly (`set_unmetered_pre`,
   `set_unmetered_post`), as `CondImpl.signal`. A setter that is `gone` for the lock still owns
   its part until it is joined, and pays there (`FLock.Fits.wp_tick_exactUnjoined`): for such a
   setter the client shows that it is not joined in any state where it is at a place of the
   event's code (premise THR-12, docs/premises.md; maintainer decision 2026-11-25, option (ii')).
   The scheduler cannot supply it: `Thread.detach` marks a running thread joined.
- `reset_wp`: a thread out of the event's code that may reset it (`FEvent.MayReset`) starts a new
  round.
- `isSet_wp`: a thread with a role reads whether the event is set.

`wait_wp_resource` and `set_wp_resource` state caller parts the same way as the mutex and
condition (`LockRules`, "Caller parts of composite operations"); `EventImpl.wait_wp` (a Plain
caller) and `EventImpl.set_wp` (a positive unmetered fragment) are derived. The posts are about
the actual caller part, not an assertion implicitly closed under adding or removing resources. -/
structure EventImpl (Tgt : Type) (ι : Type := Io) where
  wait : Ptr → ι → ConcM Tgt Unit
  set : Ptr → ι → ConcM Tgt Unit
  reset : Ptr → ConcM Tgt Unit
  isSet : Ptr → ConcM Tgt Bool
  /-- What the memory must hold for this code to run with an `Io` value (`LockRules`, "The
  environment of an implementation"). -/
  env : ι → FAssn := fun _ => FAssn.emp
  env_persistent : ∀ io, Persistent (env io) := by intro _; exact Persistent.emp
  wait_pre : ThreadId → FAssn
  wait_post : ThreadId → Res → FAssn
  wait_plain_pre : ∀ (t : ThreadId) (r : Res), r.Plain → wait_pre t r
  wait_plain_post : ∀ (t : ThreadId) (r r' : Res), r.Plain → wait_post t r r' → r' = r
  set_pre : ThreadId → FAssn
  set_post : ThreadId → Res → FAssn
  /-- A caller part with a positive unmetered fragment admits `set` (the minimal resource of an
  emitted wake loop that ticks). -/
  set_unmetered_pre : ∀ (t : ThreadId) (r : Res), 0 < r.gh.ac.frag .unmetered → set_pre t r
  /-- `set` returns such a caller part exactly. -/
  set_unmetered_post : ∀ (t : ThreadId) (r r' : Res), 0 < r.gh.ac.frag .unmetered →
    set_post t r r' → r' = r
  wait_wp_resource : ∀ {γ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}, L.Fits (E.prim L) P U ok →
    P.cost = none → ∀ {p : Ptr}, p = E.W.ptr → ∀ (t : ThreadId) (g : γ), E.ph g = .out →
    L.ph g = .out → E.wx g → ∀ (io : ι), P.Gives (env io) →
    ∀ (G : ThreadId → γ) (m : Mem) (d : Nat),
    (∀ u, u ≠ t → ¬ (E.ph (G u)).Waiting) →
    (∀ j < (E.W.hist m).size, FEvent.Cur (E.W.hist m) j →
      (E.W.hist m)[j]!.Val (1 : BitVec 32) → VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true) →
    E.SleepLive L P t g →
    wait_pre t (L.part g) → P.inv (upd G t g) m →
    P.WP t (wait p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧ E.IsSet m' ∧
      E.Synced t m' ∧ ∃ r', wait_post t (L.part g) r' ∧ P.inv (upd G' t (L.setPart g r')) m')
      G m d
  set_wp_resource : ∀ {γ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}, L.Fits (E.prim L) P U ok →
    P.cost = none → ∀ {p : Ptr}, p = E.W.ptr → ∀ (t : ThreadId) (g : γ), E.ph g = .out →
    (L.ph g = .out ∨ L.ph g = .gone) → E.sx g → E.GoneUnjoined L P t g →
    ∀ (io : ι), P.Gives (env io) →
    ∀ (G : ThreadId → γ) (m : Mem) (d : Nat),
    set_pre t (L.part g) → P.inv (upd G t g) m →
    P.WP t (set p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧ (E.OneShot → E.IsSet m') ∧
      ∃ r', set_post t (L.part g) r' ∧ P.inv (upd G' t (L.setPart (E.set g .sd) r')) m') G m d
  /-- **The reset**: after it the event is unset (`FEvent.ResetBy`), in a new round. -/
  reset_wp : ∀ {γ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}, L.Fits (E.prim L) P U ok →
    P.cost = none → ∀ {p : Ptr}, p = E.W.ptr → ∀ (t : ThreadId) (g : γ), E.ph g = .out →
    (L.ph g = .out ∨ L.ph g = .gone) → E.MayReset P t g →
    ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), P.inv (upd G t g) m →
    P.WP t (reset p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧ E.ResetBy t m' ∧
      P.inv (upd G' t g) m') G m d
  /-- **Whether the event is set**: `true` means that it is, and that the caller synchronized with
  a set; `false` means that no set of the round happened before the caller (`FEvent.SeenUnset`). -/
  isSet_wp : ∀ {γ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}, L.Fits (E.prim L) P U ok →
    P.cost = none → ∀ {p : Ptr}, p = E.W.ptr → ∀ (t : ThreadId) (g : γ), E.ph g = .out →
    (L.ph g = .out ∨ L.ph g = .gone) → E.May g →
    ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), P.inv (upd G t g) m →
    P.WP t (isSet p) (fun b G' m' d' => d' < d ∧ m'.current = t ∧
      (b = true → E.IsSet m' ∧ E.Synced t m') ∧ (b = false → E.SeenUnset P t g m') ∧
      P.inv (upd G' t g) m') G m d

namespace EventImpl

/-- The exact-part set rule for a caller part with a positive unmetered fragment: the
implementation returns that part exactly (`set_unmetered_post`). -/
theorem set_wp (I : EventImpl Tgt ι) {γ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}
    (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = E.W.ptr)
    (t : ThreadId) (g : γ) (hg : E.ph g = .out) (hgo : L.ph g = .out ∨ L.ph g = .gone)
    (hsx : E.sx g) (hjoin : E.GoneUnjoined L P t g) (io : ι)
    (hgv : P.Gives (I.env io)) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hu : 0 < (L.part g).gh.ac.frag .unmetered) (hi : P.inv (upd G t g) m) :
    P.WP t (I.set p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧ (E.OneShot → E.IsSet m') ∧
      P.inv (upd G' t (E.set g .sd)) m') G m d := by
  refine WP.mono ?_ (I.set_wp_resource hE hcost hp t g hg hgo hsx hjoin io hgv G m d
    (I.set_unmetered_pre t (L.part g) hu) hi)
  rintro _ G' m' d' ⟨hd, hc, hset, r', hr, hi'⟩
  have he := I.set_unmetered_post t (L.part g) r' hu hr
  subst r'
  rw [FEvent.setPart_set_self hE] at hi'
  exact ⟨hd, hc, hset, hi'⟩

/-- The exact-part wait rule for a concrete Plain caller, derived from the implementation's
actual endpoint entailments. Its intermediate deadline/stack resources remain genuine. -/
theorem wait_wp (I : EventImpl Tgt ι) {γ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}
    (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = E.W.ptr)
    (t : ThreadId) (g : γ) (hg : E.ph g = .out) (hgo : L.ph g = .out) (hwx : E.wx g)
    (io : ι) (hgv : P.Gives (I.env io)) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hone : ∀ u, u ≠ t → ¬ (E.ph (G u)).Waiting)
    (hhb : ∀ j < (E.W.hist m).size, FEvent.Cur (E.W.hist m) j →
      (E.W.hist m)[j]!.Val (1 : BitVec 32) → VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true)
    (hlive : E.SleepLive L P t g)
    (hplain : (L.part g).Plain) (hi : P.inv (upd G t g) m) :
    P.WP t (I.wait p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧ E.IsSet m' ∧
      E.Synced t m' ∧ P.inv (upd G' t g) m') G m d := by
  refine WP.mono ?_ (I.wait_wp_resource hE hcost hp t g hg hgo hwx io hgv G m d
    hone hhb hlive (I.wait_plain_pre t (L.part g) hplain) hi)
  rintro _ G' m' d' ⟨hd, hc, hset, hsy, r', hr, hi'⟩
  have he := I.wait_plain_post t (L.part g) r' hplain hr
  subst r'
  exact ⟨hd, hc, hset, hsy, by simpa only [L.setPart_self] using hi'⟩

end EventImpl

end Zig
