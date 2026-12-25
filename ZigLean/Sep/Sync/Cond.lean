import ZigLean.Sep.Sync.CondInv

/-!
# The futex-epoch condition, over full-state resources

A condition variable with a futex epoch (`Io.Condition` of 0.16.0 and 0.17.1,
`Thread.Condition.FutexImpl` of 0.15.2), for any number of waiters and signallers. The places
(`CPh`), the condition's words and roles (`FCond`) and its invariant (`FCond.Inv`, the history
fields H1–H3 and the count) are in `ZigLean/Sep/Sync/CondInv.lean`; this module is the
condition as a primitive next to its mutex (`FCond.prim`, `FPrim.ofWords`), the protocol that
keeps it (`FCond.Fits`: `FLock.Fits` with the condition as its primitive, and the window), the
rules of the condition's ops in generated code, and the contract that an implementation of a
Zig version proves (`CondImpl`).

**The window** (PR397 ruling 6264821278): a waiter's futex compare is against its saved epoch
value, so it can miss its wake if exactly a multiple of `2^32` epoch increments happen inside
its save-to-enqueue window. The contract asks the protocol for fewer: every registered waiter on
its way to its futex wait, `reg i jr false e`, neither queued at the epoch nor woken, has
`(C.Ep.hist m).size ≤ i + 2^32` in every state its rest allows (`Fits.win`). A queued waiter, a
woken one, or one back from its futex wait (`sn`) has its compare behind it and is not asked. The
client bounds it in its rest `U`, by its own ghost accounting (`CondImpl` has no cost resource,
`P.cost = none`). The primitive helps: a signaller reaches `inc` only at its own post, the step
that pushes its state write (`SigStep`, `SigStep.inc_fresh`), and each `epoch += 1` is its step
`inc → wk` (`FCond.prim`); so each epoch write follows a post of its own, and a client that
bounds its posts bounds the epoch writes (the Handoff client: one post, at most two epoch
writes). The bound counts from the waiter's saved write, which may lag behind the newest: its
load reads a write at or after its floor, every epoch write that happened before it (`SigStep`).
When every epoch write happened before the mutex's holder (`FLock.WordHB`), the waiter, which
holds the mutex at its load, saves the newest write (`ld_newest`), so a client with at most one
registered waiter at a time bounds the window by its posts per registration. With two or more
registered waiters, one that does not reach its futex wait (not scheduled, or reloading an older
write in its wait loop) keeps its saved write while the others go on, so that count is not enough
for a long-running client (register C14, ledger `cond-window-multi-waiter`). A waiter that stays
queued under an unfair wake, and its wake when it comes, are not asked (above).

**The two waits.** `CondImpl.wait` is `waitUncancelable` (0.16.0, 0.17.1) and
`Thread.Condition.wait` (0.15.2). The cancelable `Io.Condition.wait` of 0.17.1 leaves on cancel by
`deregister`, `(w, s) → (w - 1, min s (w - 1))`, with a wake for another waiter if a signal stays
behind (section "The canceled waiter"). Only the threads at `FCond.cx` may; a protocol without a
cancelable wait has none. The cancelable wait of 0.16.0 leaves with `waiters -= 1` alone and can
leave `signals > waiters`, which this primitive does not admit: it has no contract (register C14).

**The client's part.** Roles: `FCond.sx` are the ghost values that may signal (`Inv.sx`),
`FCond.cx` those whose wait may be canceled. A thread in the condition's critical code (`en`,
`ld`) holds the mutex (`Inv.crit`); one in its signal code (`sl`, `inc`, `wk`) is outside or
holding the mutex (`Inv.lp`); both run no lock code, so a client's `Fits` `ok` excludes them
(`CPh.busy`, `Fits.ok_calm`) and a lock step keeps the invariant (`Inv.lstep`). A step of the
condition's code keeps the client's rest `U` given the code's transition (`CPh.Next`, at `cx` also
`CPh.Leave`; the entry `out → en` is the client's `hent` of `CondImpl.wait_wp`) and the epoch's
writes (they change only at a signaller's `epoch += 1`, its step `inc → wk`: `FCond.prim`,
`Fits.wStep`), and the waiter's load and registration and a signaller's entry and post are the
code's (`SigStep`).
-/

namespace Zig

open Conc Proto

namespace FCond

variable {γ : Type} (C : FCond γ)

/-- **The condition's live set**: a thread in the condition's code, or one out of it that is not
`gone` from the mutex `L`. A thread that was joined, or that left the mutex for good, accesses the
words no more, so the words need no access history that lets it (`Word.Ok`'s live set): a program
creates the condition after it joined earlier threads. -/
def Live (L : FLock γ) (g : γ) : Prop := C.ph g = .out → L.ph g ≠ .gone

variable {C} in
/-- A thread in the condition's code is live. -/
theorem live_of {L : FLock γ} {g : γ} {p : CPh} (hg : C.ph g = p) (hp : p ≠ .out := by nofun) :
    C.Live L g := fun h => absurd (hg.symm.trans h) hp

variable {C} in
/-- The live set reads the thread's two places. -/
theorem Live.congr {L : FLock γ} {g g' : γ} (hc : C.ph g' = C.ph g) (hl : L.ph g' = L.ph g)
    (h : C.Live L g') : C.Live L g := by unfold Live at h ⊢; rwa [hc, hl] at h

variable {C} in
/-- A change of thread `t`'s ghost value that keeps it live or not live makes no thread live
(`Word.Ok.anti`: the words stay valid for the live threads). -/
theorem Live.of_upd {L : FLock γ} {G : ThreadId → γ} {t : ThreadId} {g' : γ}
    (hl : C.Live L g' → C.Live L (G t)) (u : ThreadId) (h : C.Live L (upd G t g' u)) :
    C.Live L (G u) := by
  by_cases hu : u = t
  · subst hu; rw [upd_self] at h; exact hl h
  · rwa [upd_ne _ _ hu] at h

/-- A step of thread `t` in the condition's code, as the protocol's rest sees it: no change, an
op at the word `W` (the state or the epoch: a read, or an RMW of the newest write), the futex
wait's sleep at the epoch, the return of a futex wait, or a futex wake at the epoch. A waiter with a
timeout joins the queue at the epoch in the turn of its own compare (`queue`: that compare is an `op`
before it, and a wake left over from an earlier wait stays; that the word holds the waiter's saved
value is a fact of its place, which the invariant after the step has). It can leave its futex wait by
itself (`expire`): it goes off the queue at the epoch if it is still there, and takes a wake that it
has. An op and the sleep's compare come with the word for `t` alone (`t` is live, so its access does not race;
`Word.Ok.single`), and a step keeps the words for every live set (`MStep.word`). -/
inductive MStep (W : Word 32 4) (t : ThreadId) (m : Mem) : Mem → Prop
  | same : MStep W t m m
  | op {m' : Mem} : W.Ok { m with current := t } (· = t) →
      t < m.clocks.size →
      W.Run { m with current := t } m' →
      m.clocks.size = m.threads.size →
      (W.hist m' = W.hist m ∨ ∃ (ord : AtomicOrder) (v : BitVec 32),
        W.hist m' = (W.hist m).push
          (Word.rmwEnt m' t ord (W.hist m)[(W.hist m).size - 1]! v)) →
      MStep W t m m'
  | sleep {M : Mem} : C.Ep.Ok { m with current := t } (· = t) →
      t < m.clocks.size →
      M = ({ m with current := t } : Mem).futexCompare C.Ep.b C.Ep.o →
      C.Ep.hist M = C.Ep.hist m → m.clocks.size = m.threads.size →
      MStep W t m { M with waiters := M.waiters.push (t, C.Ep.key m) }
  | woken : MStep W t m { m with current := t, woken := m.woken.erase t }
  | resume : MStep W t m { m with current := t }
  | queue : m.waiters.any (·.1 == t) = false →
      MStep W t m { m with current := t, waiters := m.waiters.push (t, C.Ep.key m) }
  | expire : (∀ w ∈ m.waiters, w.1 = t → w.2 = C.Ep.key m) →
      MStep W t m { m with
        current := t, waiters := m.waiters.filter (·.1 != t), woken := m.woken.erase t }
  | wake {m' : Mem} (c : Nat) (cs : List Nat) :
      ((Thread.futexWake (C.Ep.key m) c cs).run { m with current := t }).run =
        some (.ok ((), m')) → MStep W t m m'

/-- **The steps of the condition's code that record a write, as the code takes them** (thread
`t` from the place `a` to `b`, the memory from `m` to `m'`):
- the waiter's load `en → ld i e` reads epoch write `i` at or after its floor, every epoch write
  that happened before `t` (`Word.Floor`; `wp_ldEp`, from `Word.Ok.load`);
- the waiter's registration `ld → reg i jr sn e` is the step that pushes the state write `jr`,
  `t`'s own RMW (`Fits.afterReg`);
- a signaller's entry `out → sl h c` takes the call snapshot, the state's writes and `t`'s clock
  at the entry (`Fits.enterSl`);
- a signaller's post `sl → inc q n h`, and a canceled waiter's deregistration that owes a wake
  `reg i jr sn e → inc q n h` (`CPh.Leave`), is the step that pushes the state write `q`, `t`'s own
  RMW (`Fits.afterPost`, `Fits.afterLeave`); the deregistration's write still has a signal, so
  another waiter is registered.

The other transitions are not constrained here. Without the post's case a signaller could take
`sl → inc q` again at an old post `q` by a ghost-only step and raise the epoch without bound, past
every registered waiter's window (`Fits.win`); with it, and the epoch's writes only at
`inc → wk` (`prim`), each `epoch += 1` follows a post of its own (`SigStep.inc_fresh`). Without
the load's case a waiter that waits again could save an old epoch write while the epoch grows
(one write per wait); with it, a waiter that holds the mutex saves the newest write when every
epoch write happened before the mutex's holder (`ld_newest`, from the lock's word invariant that
the step carries, `FPrim.ofWords`). -/
def SigStep (t : ThreadId) : CPh → CPh → Mem → Mem → Prop
  | .en, .ld i _, m, _ => Word.Floor (C.Ep.hist m) (m.clocks[t]!) i
  | .ld _ _, .reg _ jr _ _, m, m' =>
      jr = (C.S.hist m).size ∧ ∃ x, C.S.hist m' = (C.S.hist m).push x
  | .out, .sl h c, m, _ => h = C.S.hist m ∧ c = m.clocks[t]!
  | .sl _ _, .inc q _ _, m, m' =>
      q = (C.S.hist m).size ∧ ∃ x, C.S.hist m' = (C.S.hist m).push x
  | .reg _ _ _ _, .inc q _ _, m, m' =>
      q = (C.S.hist m).size ∧ ∃ x, C.S.hist m' = (C.S.hist m).push x ∧ 0 < sOf x
  | _, _, _, _ => True

/-- **The condition as a primitive next to its mutex `L`** (`FPrim.ofWords`; a protocol keeps it:
`C.Fits L P U ok`). Its words are the state and the epoch; the roles are `sx` (`true`) and `cx`
(`false`); the calm places are those out of the busy code (`ok` reads no other place: a thread out
of the busy code runs lock code). A step of its code at a word `W` is an `MStep` with the stepping
thread's transition (`CPh.Next`, or `CPh.Leave` of a thread whose wait may be canceled), its lock
place and resource (the same, or `out`/`away` around a futex wait: only a waiter goes `away`, and
only a registered waiter comes back from it: a thread in another primitive's futex wait does not
step in this one's code), the epoch's writes (they change only
at a signaller's `epoch += 1`, its step `inc q n h → wk n q h`), and the waiter's load and
registration and a signaller's entry and post as the code takes them (`SigStep`); it carries the
lock's word invariant before it. A step from `out` is by a thread that is not `gone` from the lock
(`signal`, `broadcast` and `wait` run out of the lock's code or holding it), so with the lock's
word invariant it is not joined (`prim_step_unjoined`: a client keeps a fact about a joined
thread, e.g. its clock, over every step of the condition); the rest keeps both words for the same
threads, the live set `Live` (`Word.Ok`). Inside the busy code the lock place
follows from `Inv.crit`/`Inv.lp`; a registered waiter's (`reg`) is not stated (its rules take
none). A thread steps on its own part (a stack block of the condition's
code) out of the lock's code or holding the lock. -/
abbrev prim (L : FLock γ) : FPrim γ :=
  FPrim.ofWords L C.toFPlace .out (fun p => p.busy = false)
    (fun (sig : Bool) g => cond sig (C.sx g) (C.cx g))
    (fun W => W = C.S ∨ W = C.Ep) (fun _ => C.Live L) (C.Inv L)
    (fun W t G p q h m m' =>
      (CPh.Next (C.ph (G t)) p ∨ (C.cx (G t) ∧ CPh.Leave (C.ph (G t)) p)) ∧
      ((q = L.ph (G t) ∧ h = L.held (G t)) ∨
        ((L.ph (G t) = .out ∨ (L.ph (G t) = .away ∧ (C.ph (G t)).isReg = true)) ∧
          (q = .out ∨ (q = .away ∧ p.waits = true)) ∧
          h = rnil)) ∧
      C.MStep W t m m' ∧
      (C.Ep.hist m' = C.Ep.hist m ∨ ∃ q n h, C.ph (G t) = .inc q n h ∧ p = .wk n q h) ∧
      C.SigStep t (C.ph (G t)) p m m' ∧ C.Live L (G t))
    (fun q => q = .out ∨ q = .holds)

/-- **The window** (module doc): every registered waiter on its way to its futex wait
(`reg i jr false e`, neither queued at the epoch nor woken) has fewer than `2^32` epoch writes
after its saved one, in every state the rest `U` allows. -/
def Win (U : (ThreadId → γ) → Res → Mem → Prop) : Prop :=
  ∀ G rX m, U G rX m → ∀ u i jr e, C.ph (G u) = .reg i jr false e → C.qd m u = false →
    m.woken.contains u = false → (C.Ep.hist m).size ≤ i + 4294967296

/-- **A protocol that keeps the condition** next to its mutex `L`: `FLock.Fits` with the
condition as its primitive, and the window (`Win`). -/
structure Fits (L : FLock γ) {Tgt : Type} (P : Proto Tgt γ)
    (U : (ThreadId → γ) → Res → Mem → Prop) (ok : γ → Prop) : Prop
    extends FLock.Fits L (C.prim L) P U ok where
  win : C.Win U

variable {C}

/-- A step that keeps the place is not a signaller's entry or post. -/
theorem SigStep.refl {t : ThreadId} (a : CPh) (m m' : Mem) : C.SigStep t a a m m' := by
  cases a <;> trivial

/-- **A step of the condition by a thread out of its code is by a live thread** (`prim`): it
exists and was not joined. A step of its code from `out` is by a thread not `gone` from the lock,
whose lock's word invariant before the step makes it live (`LockWord.WInv.live`); a step on its
own part is out of the lock's code or holding the lock (`FLock.Inv.ht`). So a client's rest keeps
a fact about a joined thread at `out` (its clock below `main`'s between two joins) over every step
of the condition (`Fits.kstep`). -/
theorem prim_step_unjoined {L : FLock γ} {G G' : ThreadId → γ} {rX rX' : Res} {m m' : Mem}
    {t : ThreadId} (hs : (C.prim L).Step t G rX m G' rX' m') (hout : C.ph (G t) = .out) :
    t < m.threads.size ∧ joinedB m t = false := by
  obtain ⟨-, -, -, -, -, -, -, ⟨-, -, -, ⟨-, -, -, -, -, hgo⟩, hwL, -⟩ |
    ⟨-, hat, hL, -⟩⟩ := hs
  · exact hwL.live t (hgo hout)
  · exact hL.ht (by rcases hat with h | h <;> rw [h] <;> decide)

/-- A thread joined at `out` takes no step of the condition (`prim_step_unjoined`). -/
theorem prim_step_not_joined {L : FLock γ} {G G' : ThreadId → γ} {rX rX' : Res} {m m' : Mem}
    {t : ThreadId} (hout : C.ph (G t) = .out) (hj : joinedB m t = true) :
    ¬ (C.prim L).Step t G rX m G' rX' m' := fun hs => by
  rw [(prim_step_unjoined hs hout).2] at hj; cases hj

/-- **A signaller's post is its own new write** (for a client's rest `U`, `Fits.kstep`): a step
of the condition's code (`prim`) by `t` from `sl sh c` to `inc q n h`, from a state with the
invariant to one with it (`G'` changes only `t`), pushes the state write `q`, after the call's
writes (`sh.size ≤ q`), and it is a post: `signals` rose (`waiters` is kept by the count). -/
theorem SigStep.inc_fresh {L : FLock γ} {G G' : ThreadId → γ} {t : ThreadId} {m m' : Mem}
    {sh : Array Word.Entry} {c : VClock} {q n : Nat} {h : Array Word.Entry}
    (ht : C.ph (G t) = .sl sh c) (ht' : C.ph (G' t) = .inc q n h)
    (hG : ∀ u, u ≠ t → G' u = G u) (hs : C.SigStep t (C.ph (G t)) (C.ph (G' t)) m m')
    (hI : C.Inv L G m) (hI' : C.Inv L G' m') :
    q = (C.S.hist m).size ∧ (∃ x, C.S.hist m' = (C.S.hist m).push x) ∧ sh.size ≤ q ∧ 0 < q ∧
      sOf (C.S.hist m')[q - 1]! < sOf (C.S.hist m')[q]! := by
  rw [ht, ht'] at hs
  obtain ⟨hq, x, hx⟩ := hs
  have hpos := hI.spos
  have hsz : (C.S.hist m').size = q + 1 := by rw [hx, hq]; simp
  have hprev : (C.S.hist m')[q - 1]! = C.lastS m := by
    rw [hx, hq]; exact Word.get_push_lt (by omega)
  have hlast : C.lastS m' = (C.S.hist m')[q]! := by
    unfold FCond.lastS; rw [hsz, Nat.add_sub_cancel]
  have hnr : ∀ T, C.nreg G' T = C.nreg G T := fun T => tsum_congr fun u _ => by
    by_cases hu : u = t
    · subst hu; rw [ht, ht']; rfl
    · rw [hG u hu]
  obtain ⟨T, hT, hw, -⟩ := hI.cnt
  obtain ⟨T', hT', hw', -⟩ := hI'.cnt
  have hww : wOf (C.S.hist m')[q]! = wOf (C.S.hist m')[q - 1]! := by
    rw [← hlast, hprev, hw, hw', ← nreg_ext hT (Nat.le_max_left T T'),
      ← nreg_ext hT' (Nat.le_max_right T T'), hnr]
  have hst := hI'.steps (q - 1) (by omega)
  rw [show q - 1 + 1 = q by omega] at hst
  refine ⟨hq, ⟨x, hx⟩, ?_, by omega, ?_⟩
  · have := (hI.snap t sh (by rw [ht]; rfl)).size_le; omega
  · unfold SStep at hst; omega

/-! ## The epoch's writes and the mutex's holder

A client whose signallers raise the epoch holding the mutex (a semaphore) keeps
`FLock.WordHB L C.Ep` in its rest (`FLock.WordHB.step`/`lstep`); it gives `ld_newest`. -/

/-- **At a step of the condition's code from `en` to `ld i e`, the waiter read the newest epoch
write** (for a client's rest `U`, `Fits.kstep`), when every epoch write happened before the
mutex's holder (`FLock.WordHB`) before the step: the step carries the lock's word invariant before
it (`FPrim.ofWords`), the waiter holds the mutex (`Inv.crit`), its load has its floor (`SigStep`),
and the write it read is one of the epoch's (`Inv.ld` after the step, which keeps the epoch's
writes), so `FLock.WordHB.last`. `hphl`, `hphp`: the lock's place and part leave the condition's
place (`FLock.Fits.ph_l`, `ph_part`). -/
theorem ld_newest {L : FLock γ} {t : ThreadId} {G G' : ThreadId → γ} {rX rX' : Res}
    {m m' : Mem} (hE : L.WordHB C.Ep G m) (hphl : ∀ g q h, C.ph (L.set g q h) = C.ph g)
    (hphp : ∀ g r, C.ph (L.setPart g r) = C.ph g) (hst : (C.prim L).Step t G rX m G' rX' m')
    (hI : C.Inv L G m) {i : Nat} {e : BitVec 32} (hg : C.ph (G t) = .en)
    (hg' : C.ph (G' t) = .ld i e) :
    i = (C.Ep.hist m).size - 1 ∧ C.Ep.hist m' = C.Ep.hist m := by
  obtain ⟨W, rY, -, rfl, rfl, -, hI', ⟨p, q, h, ⟨-, -, -, hEp, hsg, -⟩, hw, rfl⟩ |
    ⟨r, -, -, -, -, -, -, -, -, rfl⟩⟩ := hst
  · have hp : p = .ld i e := by
      have := hg'; rw [upd_self, hphl] at this; exact (C.ph_set _ _).symm.trans this
    subst hp
    rw [hg] at hsg hEp
    have hEh : C.Ep.hist m' = C.Ep.hist m :=
      hEp.resolve_right (by rintro ⟨_, _, _, h, _⟩; cases h)
    have hi := (hI'.ld t i e hg').1
    rw [hEh] at hi
    exact ⟨hE.last hw (hI.crit t (by rw [hg]; rfl)) hi hsg, hEh⟩
  · rw [upd_self, hphp, hg] at hg'; cases hg'

/-! ## A step of the condition's code, as the memory sees it

As for the event (`FEvent.MStep.threads`, …), with the op at the word `W` and the futex wait and
wake at the epoch: only `W`'s bytes change, a new access is at `W` or at the epoch, a lock's word
apart from both keeps its location, a new waiter is the stepping thread at the epoch, and a word
at or apart from each of them stays valid, with a new write only at `W`. -/

namespace MStep

variable {W : Word 32 4} {t : ThreadId} {m m' : Mem}

theorem nextMsg (hs : C.MStep W t m m') : m.nextMsg ≤ m'.nextMsg := by
  cases hs with
  | @op M hw hc hop hcs _ =>
    have hs : FStepIn (fun _ => none) { m with current := t } m' := by
      exact Word.actualRun_fstep hw (.self hc hcs) hc (fun _ _ _ => rfl) hop
    exact hs.nextMsg
  | @sleep M _ _ hr _ _ =>
    subst M
    exact Nat.le_refl _
  | wake c cs h => rw [Proto.modify_ok h]; exact Nat.le_refl _
  | _ => exact Nat.le_refl _

/-- An op changes views only at `W`; a scheduler wait keeps atomic locations and views exactly.
The map always names the actual actor explicitly. -/
theorem atomics (hs : C.MStep W t m m') (hF : Heap)
    (hW : ∀ x, W.o ≤ x → x < W.o + 4 → hF (W.b, x) = none) :
    ∃ σ, AMap hF { m with current := t } { m' with current := t } σ := by
  cases hs with
  | @op M hw hc hop hcs _ =>
    have hs : FStepIn hF { m with current := t } m' := by
      exact Word.actualRun_fstep hw (.self hc hcs) hc hW hop
    obtain ⟨σ, ha⟩ := hs.atomics
    exact ⟨σ, ha.withCurrent (t := t) rfl⟩
  | @sleep M _ _ hr _ _ =>
    subst M
    exact ⟨some, AMap.of_eq rfl rfl⟩
  | wake c cs h => rw [Proto.modify_ok h]; exact ⟨some, AMap.of_eq rfl rfl⟩
  | _ => exact ⟨some, AMap.of_eq rfl rfl⟩

theorem threads (hs : C.MStep W t m m') : m'.threads = m.threads := by
  cases hs with
  | @op M hw hc hop hcs _ =>
    have hs : FStepIn (fun _ => none) { m with current := t } m' := by
      exact Word.actualRun_fstep hw (.self hc hcs) hc (fun _ _ _ => rfl) hop
    exact hs.threads
  | @sleep M _ _ hr _ _ =>
    subst M
    rfl
  | wake c cs h => rw [Proto.modify_ok h]
  | _ => rfl

theorem clocks (hs : C.MStep W t m m') (u : Nat) :
    VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true := by
  cases hs with
  | @op M hw hc hop hcs _ =>
    have hs : FStepIn (fun _ => none) { m with current := t } m' := by
      exact Word.actualRun_fstep hw (.self hc hcs) hc (fun _ _ _ => rfl) hop
    exact hs.clock u
  | @sleep M hw hc hr _ _ =>
    subst M
    exact (Word.compare_fstep (hF := fun _ => none)
      hw hc (fun _ _ _ => rfl)).clock u
  | wake c cs h => rw [Proto.modify_ok h]; exact VClock.le_refl _
  | _ => exact VClock.le_refl _

/-- Only the stepping thread's clock changes. -/
theorem others (hs : C.MStep W t m m') {u : Nat} (hu : u ≠ t) :
    m'.clocks[u]! = m.clocks[u]! := by
  cases hs with
  | @op M hw hc hop hcs _ =>
    have hs : FStepIn (fun _ => none) { m with current := t } m' := by
      exact Word.actualRun_fstep hw (.self hc hcs) hc (fun _ _ _ => rfl) hop
    exact hs.others u hu
  | @sleep M hw hc hr _ _ =>
    subst M
    exact (Word.compare_fstep (hF := fun _ => none)
      hw hc (fun _ _ _ => rfl)).others u hu
  | wake c cs h => rw [Proto.modify_ok h]
  | _ => rfl

theorem cells (hs : C.MStep W t m m') {l : Zig.Loc} (hl : ¬ W.In l) : m'.heap l = m.heap l := by
  cases hs with
  | @op M hw hc hop hcs _ =>
    exact (Word.actualRun_rest hw (.self hc hcs) hc hop).heap l hl
  | @sleep M _ _ hr _ _ =>
    subst M
    rfl
  | wake c cs h => rw [Proto.modify_ok h]; rfl
  | _ => rfl

theorem fp (hs : C.MStep W t m m') {e : FootprintEntry} (he : e ∈ m'.footprint) :
    e ∈ m.footprint ∨ (e.block = W.b ∧ e.off = W.o ∧ e.len = 4) ∨
      (e.block = C.Ep.b ∧ e.off = C.Ep.o ∧ e.len = 4) := by
  cases hs with
  | @op M hw _ hop _ _ =>
    exact (Word.actualRun_fpAt hw hop he).imp_right .inl
  | @sleep M _ _ hr _ _ =>
    rw [hr] at he
    exact (Word.record_fpAt (W := C.Ep) (m := { m with current := t }) he).imp_right .inr
  | wake c cs h => rw [Proto.modify_ok h] at he; exact .inl he
  | _ => exact .inl he

theorem block (hs : C.MStep W t m m') {b : BlockId} {blk : Block} (hb : m.blocks[b]? = some blk) :
    ∃ blk', m'.blocks[b]? = some blk' ∧ blk'.live = blk.live ∧
      blk'.bytes.size = blk.bytes.size ∧ blk'.kind = blk.kind := by
  cases hs with
  | @op M hw hc hop hcs _ =>
    exact Word.actualRun_block hw (.self hc hcs) hop hb
  | @sleep M _ _ hr _ _ =>
    subst M
    exact ⟨blk, hb, rfl, rfl, rfl⟩
  | wake c cs h => rw [Proto.modify_ok h]; exact ⟨blk, hb, rfl, rfl, rfl⟩
  | _ => exact ⟨blk, hb, rfl, rfl, rfl⟩

theorem lockLoc (hs : C.MStep W t m m') {L : LockWord} (hW : W.ApartL L) (hE : C.Ep.ApartL L)
    {i : Nat} {l : ALoc} (hl : L.Loc m i l) : L.Loc m' i l := by
  cases hs with
  | @op M hw hc hop hcs _ =>
    exact Word.actualRun_lockLoc hw (.self hc hcs) hop hW hl
  | @sleep M _ _ hr _ _ =>
    subst M
    exact hl
  | wake c cs h => rw [Proto.modify_ok h]; exact hl
  | _ => exact hl

/-- A step keeps every block at its address (`FStepIn.addrs`). -/
theorem addrs (hs : C.MStep W t m m') : m.SameAddrs m' := by
  cases hs with
  | @op M hw hc hop hcs _ =>
    exact (Word.actualRun_fstep (hF := fun _ => none) hw (.self hc hcs) hc (fun _ _ _ => rfl) hop).addrs
  | @sleep M _ _ hr _ _ =>
    subst M
    exact .of_blocks rfl
  | wake c cs h => rw [Proto.modify_ok h]; exact .of_blocks rfl
  | _ => exact .of_blocks rfl

/-- A step keeps a word's futex key (`Word.Ok.key_of_addrs`). -/
theorem key {W' : Word 32 4} {A : ThreadId → Prop} (hs : C.MStep W t m m') (hok : W'.Ok m A) :
    W'.key m' = W'.key m :=
  hok.key_of_addrs hs.addrs

theorem waiters (hs : C.MStep W t m m') {w : ThreadId × FutexKey} (hw : w ∈ m'.waiters) :
    w ∈ m.waiters ∨ w = (t, C.Ep.key m) := by
  cases hs with
  | @op M hv hc hop hcs _ =>
    have hstep : FStepIn (fun _ => none) { m with current := t } m' := by
      exact Word.actualRun_fstep hv (.self hc hcs) hc (fun _ _ _ => rfl) hop
    exact .inl (hstep.waiters ▸ hw)
  | @sleep M _ _ hr _ _ =>
    rw [hr] at hw
    rcases Array.mem_push.mp hw with hw | hw
    · exact .inl hw
    · exact .inr hw
  | wake c cs h => rw [Proto.modify_ok h] at hw; exact .inl (Array.mem_filter.mp hw).1
  | queue => exact (Array.mem_push.mp hw)
  | expire => exact .inl (Array.mem_filter.mp hw).1
  | _ => exact .inl hw

/-- A step of the condition's code keeps another thread's pending wake. -/
theorem woken_ne (hs : C.MStep W t m m') {u : ThreadId} (hu : u ≠ t)
    (h : m.woken.contains u = true) : m'.woken.contains u = true := by
  cases hs with
  | @op M hv hc hop hcs _ =>
    have hstep : FStepIn (fun _ => none) { m with current := t } m' := by
      exact Word.actualRun_fstep hv (.self hc hcs) hc (fun _ _ _ => rfl) hop
    rw [hstep.woken]; exact h
  | @sleep M _ _ hr _ _ =>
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

/-- A step of the condition's code keeps the queue at another futex `p` exactly, when a thread
queued at `p` is not queued at the epoch (`hone`, for the wake: `FLock.futexWake_waitersAt`). -/
theorem waiters_at (hs : C.MStep W t m m') {p : FutexKey} (hp : p ≠ C.Ep.key m)
    (hone : ∀ w ∈ m.waiters, w.2 = p → ∀ w' ∈ m.waiters, w'.1 = w.1 → w'.2 ≠ C.Ep.key m) :
    m'.waiters.filter (·.2 == p) = m.waiters.filter (·.2 == p) := by
  cases hs with
  | @op M hv hc hop hcs _ =>
    have hstep : FStepIn (fun _ => none) { m with current := t } m' := by
      exact Word.actualRun_fstep hv (.self hc hcs) hc (fun _ _ _ => rfl) hop
    rw [hstep.waiters]
  | @sleep M _ _ hr _ _ =>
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

/-- A word stays valid for its live set `A`; its writes stay, or the step's op at it adds the
stepping thread's RMW write (at its clock after the step). -/
theorem word_rmw {W' : Word 32 4} {A : ThreadId → Prop} (hs : C.MStep W t m m') (hok : W'.Ok m A)
    (hW : W' = W ∨ W.b ≠ W'.b ∨ W.o + 4 ≤ W'.o ∨ W'.o + 4 ≤ W.o)
    (hE : W' = C.Ep ∨ C.Ep.b ≠ W'.b ∨ C.Ep.o + 4 ≤ W'.o ∨ W'.o + 4 ≤ C.Ep.o) :
    W'.Ok m' A ∧ (W'.hist m' = W'.hist m ∨ (W' = W ∧ ∃ (ord : AtomicOrder) (v : BitVec 32),
      W'.hist m' = (W'.hist m).push (Word.rmwEnt m' t ord (W'.hist m)[(W'.hist m).size - 1]! v))) := by
  have hmem : ∀ l, ¬ W.In l → m'.heap l = m.heap l := fun _ hl => hs.cells hl
  have hk : ∀ {m₁ : Mem}, m₁.blocks = m.blocks → m₁.atomics = m.atomics →
      m₁.footprint = m.footprint → m₁.threads = m.threads → m₁.clocks = m.clocks →
      W'.Ok m₁ A ∧ (W'.hist m₁ = W'.hist m ∨ (W' = W ∧ ∃ (ord : AtomicOrder) (v : BitVec 32),
        W'.hist m₁ = (W'.hist m).push (Word.rmwEnt m₁ t ord (W'.hist m)[(W'.hist m).size - 1]! v))) :=
    fun hb ha hf ht hc => by
      obtain ⟨hw', hh⟩ := hok.fields_native hb ha hf ht
        (fun u => by rw [hc]; exact VClock.le_refl _)
      exact ⟨hw', .inl hh⟩
  cases hs with
  | same => exact hk rfl rfl rfl rfl rfl
  | @op M hw hc hop hcs hh =>
    obtain ⟨hv, hvHist⟩ := hok.fields_native (m' := { m with current := t })
      rfl rfl rfl rfl (fun _ => VClock.le_refl _)
    rcases hW with rfl | hap
    · exact ⟨Word.actualRun_okOf hw hv (hcs ▸ hc) hcs hop, hh.imp id fun h => ⟨rfl, h⟩⟩
    · have hsteps : ∀ hF : Heap,
          (∀ x, W.o ≤ x → x < W.o + 4 → hF (W.b, x) = none) →
          FStepIn hF { m with current := t } m' := by
        intro hF hoff
        exact Word.actualRun_fstep hw (.self hc hcs) hc hoff hop
      have hpres := Word.preserve_apart (W := W) hv hsteps hmem hap
      exact ⟨hpres.1, .inl (hpres.2.trans hvHist)⟩
  | @sleep M hw hc hr hh hcs =>
    obtain ⟨hv, hvHist⟩ := hok.fields_native (m' := { m with current := t })
      rfl rfl rfl rfl (fun _ => VClock.le_refl _)
    have hM : W'.Ok M A ∧ W'.hist M = W'.hist m := by
      rcases hE with rfl | hap
      · exact ⟨Word.actualRun_okOf (S := False) hw hv (hcs ▸ hc) hcs (.compare hr), hh⟩
      · have hsteps : ∀ hF : Heap,
            (∀ x, C.Ep.o ≤ x → x < C.Ep.o + 4 → hF (C.Ep.b, x) = none) →
            FStepIn hF { m with current := t } M := by
          intro hF hoff
          rw [hr]
          exact Word.compare_fstep hw hc hoff
        have hcells : ∀ l, ¬ C.Ep.In l →
            M.heap l = ({ m with current := t } : Mem).heap l :=
          fun l _ => by rw [hr]; rfl
        have hpres := Word.preserve_apart (W := C.Ep) hv hsteps hcells hap
        exact ⟨hpres.1, hpres.2.trans hvHist⟩
    obtain ⟨hw'', hh'⟩ := hM.1.fields_native
      (m' := { M with waiters := M.waiters.push (t, C.Ep.key m) })
      rfl rfl rfl rfl (fun _ => VClock.le_refl _)
    exact ⟨hw'', .inl (hh'.trans hM.2)⟩
  | woken => exact hk rfl rfl rfl rfl rfl
  | resume => exact hk rfl rfl rfl rfl rfl
  | queue _ => exact hk rfl rfl rfl rfl rfl
  | expire _ => exact hk rfl rfl rfl rfl rfl
  | wake c cs h => rw [Proto.modify_ok h]; exact hk rfl rfl rfl rfl rfl

theorem word {W' : Word 32 4} {A : ThreadId → Prop} (hs : C.MStep W t m m') (hok : W'.Ok m A)
    (hW : W' = W ∨ W.b ≠ W'.b ∨ W.o + 4 ≤ W'.o ∨ W'.o + 4 ≤ W.o)
    (hE : W' = C.Ep ∨ C.Ep.b ≠ W'.b ∨ C.Ep.o + 4 ≤ W'.o ∨ W'.o + 4 ≤ C.Ep.o) :
    W'.Ok m' A ∧ (W'.hist m' = W'.hist m ∨ (W' = W ∧ ∃ x, W'.hist m' = (W'.hist m).push x)) := by
  obtain ⟨hok', h | ⟨hw, _, _, e⟩⟩ := hs.word_rmw hok hW hE
  · exact ⟨hok', .inl h⟩
  · exact ⟨hok', .inr ⟨hw, _, e⟩⟩

end MStep

/-! ## Generic facts of the words -/

variable {L : FLock γ} {Tgt : Type} {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop}
  {ok : γ → Prop} {t : ThreadId}

/-- An op of a live thread at a word of the condition: its `MStep`. -/
theorem mstep_op {W : Word 32 4} {A : ThreadId → Prop} {m₁ m' : Mem} (hc : m₁.current = t)
    (hw : W.Ok m₁ A) (hlv : A t) (hct : t < m₁.clocks.size)
    (hop : (W.Run m₁ m')) (hcs : m₁.clocks.size = m₁.threads.size)
    (hh : W.hist m' = W.hist m₁ ∨ ∃ (ord : AtomicOrder) (v : BitVec 32),
      W.hist m' = (W.hist m₁).push (Word.rmwEnt m' t ord (W.hist m₁)[(W.hist m₁).size - 1]! v)) :
    C.MStep W t m₁ m' :=
  .op (by rw [FEvent.cur_eq hc]; exact hw.single hlv) hct (by rw [FEvent.cur_eq hc]; exact hop)
    hcs hh

theorem add_one_ne (e : BitVec 32) : e + 1 ≠ e := by bv_omega

/-- `g` at the place it has. -/
theorem set_of {g : γ} {p : CPh} (h : C.ph g = p) : C.set g p = g := h ▸ C.set_self g

/-- The epoch's pointer is the condition's plus 4. -/
theorem ptr_ep : C.S.ptr.add 4 = C.Ep.ptr := by
  simp only [Word.ptr, Ptr.add, C.ep_b, C.ep_o]; congr 1

/-- A byte of the epoch is not the state's. -/
theorem ep_notS {l : Zig.Loc} (hl : C.Ep.In l) : ¬ C.S.In l := by
  obtain ⟨-, h2, -⟩ := hl
  rintro ⟨-, -, h3⟩
  have := C.ep_o
  omega

/-- The condition's cells stay (up to `Cell.norm`) over a step with the lock's invariant after
it, with the same rest (the cells are in the rest: `FCond.prim`'s `Sub`; `FLock.Inv.cellsN`). -/
theorem cells_of_inv {G G' : ThreadId → γ} {rX : Res} {m m' : Mem}
    (hsub : (C.prim L).Sub G rX m) (hL' : L.Inv G' rX m') :
    ∀ W, (W = C.S ∨ W = C.Ep) → ∀ l, W.In l →
      (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm := by
  intro W hW l hl
  obtain ⟨hw, rY, hrX, -⟩ := hsub.2 W hW
  rw [hrX] at hL'
  exact hL'.cellsN hl (hw.cellIn hl)

/-- The words' writes stay over a holder's step with the condition's cells. -/
theorem hist_hold {G : ThreadId → γ} {rX : Res} {m m' : Mem} (hsub : (C.prim L).Sub G rX m)
    (hfs : FStepIn (rsum (L.wordR m) rX).heap.erase m m')
    (hcells : ∀ W, (W = C.S ∨ W = C.Ep) → ∀ l, W.In l →
      (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm)
    {W : Word 32 4} (hW : W = C.S ∨ W = C.Ep) : W.hist m' = W.hist m := by
  obtain ⟨hw, rY, hrX, -⟩ := hsub.2 W hW
  refine Word.hist_fstep hw hfs (fun l hl => ?_) (hcells W hW)
  have := cellsAt_some (W := W.In) hl (hw.cellIn hl) (m := m)
  rw [hrX]
  simp only [FHeap.erase, FHeap.union_apply, ne_eq, Option.map_eq_none_iff,
    Option.or_eq_none_iff, not_and, Word.cellsR] at this ⊢
  intro _ h; exact absurd h this

/-- The epoch's pointer is formed from the condition's (`&cond.epoch`, MM-3). -/
theorem _root_.Zig.FLock.Fits.projE (hC : L.Fits (C.prim L) P U ok) {G : ThreadId → γ}
    {m : Mem}
    (hi : P.inv G m) : (ptrProject C.S.ptr (·.add 4)).run m = pure (C.S.ptr.add 4, m) := by
  obtain ⟨rX, -, hU⟩ := (hC.inv _ _).mp hi
  obtain ⟨blk, hblk, -, hsz, -⟩ := ((hC.wRest (.inr rfl)) _ _ _ hU).1.blk
  rw [C.ep_b] at hblk
  have := C.ep_o
  exact ptrProject_add_run (inBounds_of (b := C.S.b) rfl hblk (by simp [Word.ptr])
    (by simp [Word.ptr]; omega)) (inBounds_of (b := C.S.b) rfl hblk
    (by simp [Word.ptr, Ptr.add]; omega) (by simp [Word.ptr, Ptr.add]; omega))

/-- `&cond.epoch` as a step (`projE`): no stop, the epoch's pointer, the memory unchanged. The
invariant may hold at other ghost values than the step's (`upd G t g` at a stop). -/
theorem _root_.Zig.FLock.Fits.wp_projE (hC : L.Fits (C.prim L) P U ok)
    {G₀ G : ThreadId → γ} {m : Mem} {n : Nat} {Q : Ptr → (ThreadId → γ) → Mem → Nat → Prop}
    (hi : P.inv G₀ m) (h : Q (C.S.ptr.add 4) G m n) :
    P.WP t (ConcM.liftMem (ptrProject C.S.ptr (·.add 4)) : ConcM Tgt Ptr) Q G m n := by
  have hr : ((ptrProject C.S.ptr (·.add 4)).run m).run = some (.ok (C.S.ptr.add 4, m)) := by
    rw [hC.projE hi]; rfl
  refine WP.liftMem (fun e he => ?_) (fun a m' he => ?_) fun hn => ?_
  · rw [hr] at he; cases he
  · rw [hr] at he; cases he; exact ⟨rfl, h⟩
  · rw [hr] at hn; cases hn

/-! ## The protocol after a step -/

/-- An op at the state keeps the epoch's writes. -/
theorem _root_.Zig.FLock.Fits.keepE (hC : L.Fits (C.prim L) P U ok) {G : ThreadId → γ}
    {rX : Res} {m m' : Mem} (hU : U G rX m) (hms : C.MStep C.S t m m') :
    C.Ep.hist m' = C.Ep.hist m := by
  obtain ⟨_, hh⟩ := hms.word ((hC.wRest (.inr rfl)) _ _ _ hU).1
    (.inr (.inr (.inl (by have := C.ep_o; omega)))) (.inl rfl)
  rcases hh with hh | ⟨he, _⟩
  · exact hh
  · have ho := congrArg (fun w : Word 32 4 => w.o) he
    have := C.ep_o
    omega

/-- An op at the epoch keeps the state's writes. -/
theorem _root_.Zig.FLock.Fits.keepS (hC : L.Fits (C.prim L) P U ok) {G : ThreadId → γ}
    {rX : Res} {m m' : Mem} (hU : U G rX m) (hms : C.MStep C.Ep t m m') :
    C.S.hist m' = C.S.hist m := by
  obtain ⟨_, hh⟩ := hms.word ((hC.wRest (.inl rfl)) _ _ _ hU).1
    (.inr (.inr (.inr (by have := C.ep_o; omega)))) (.inr (.inr (.inr (by have := C.ep_o; omega))))
  rcases hh with hh | ⟨he, _⟩
  · exact hh
  · have ho := congrArg (fun w : Word 32 4 => w.o) he
    have := C.ep_o
    omega

/-- A step that keeps the block addresses keeps the epoch's futex key (`Word.Ok.key_of_addrs`). -/
theorem _root_.Zig.FLock.Fits.keyE (hC : L.Fits (C.prim L) P U ok) {G : ThreadId → γ}
    {rX : Res} {m m' : Mem} (hU : U G rX m) (h : m.SameAddrs m') : C.Ep.key m' = C.Ep.key m :=
  ((hC.wRest (.inr rfl)) _ _ _ hU).1.key_of_addrs h

/-- After a step of the condition's code by `t` (`g`, new place `p`) that keeps `t`'s lock
place (from `out` not `gone`): the protocol's invariant, from the lock's invariant after the step,
the rest and the lock's word invariant before it, and the condition's invariant after it. -/
theorem _root_.Zig.FLock.Fits.backC (hC : L.Fits (C.prim L) P U ok)
    {G₁ : ThreadId → γ}
    {rY : Res} {m₁ m' : Mem} {g : γ} {p : CPh} {W : Word 32 4}
    (hW : W = C.S ∨ W = C.Ep) (hg₁ : G₁ t = g) (hgo : C.Live L g)
    (hn : CPh.Next (C.ph g) p)
    (hsg : C.SigStep t (C.ph g) p m₁ m')
    (hU : U G₁ (rsum (W.cellsR m₁) rY) m₁) (hwL : L.WInv (L.pl G₁) m₁)
    (hY : ∀ l, W.In l → rY.heap l = none) (hs : C.MStep W t m₁ m')
    (hEp : C.Ep.hist m' = C.Ep.hist m₁ ∨ ∃ q n h, C.ph g = .inc q n h ∧ p = .wk n q h)
    (hL : L.Inv G₁ (rsum (W.cellsR m') rY) m') (hI : C.Inv L (upd G₁ t (C.set g p)) m') :
    P.inv (upd G₁ t (C.set g p)) m' := by
  subst hg₁
  exact hC.back hW rfl ⟨.inl hn, .inl ⟨rfl, rfl⟩, hs, hEp, hsg, hgo⟩ hU hwL hY hL hI

/-- **A thread enters the wait** (`out` → `en`) holding the mutex: `hroom`, fewer than `65535`
waiters are registered (the state's `u16` count; a protocol bounds its waiters); `hent`, the
client's rest allows the entry. No other thread need be out of the condition's code. -/
theorem _root_.Zig.FLock.Fits.enterEn (hC : L.Fits (C.prim L) P U ok) {G : ThreadId → γ}
    {m : Mem} {g : γ} (hgx : C.ph g = .out) (hgh : L.ph g = .holds)
    (hroom : ∀ T, (∀ u, T ≤ u → C.ph (upd G t g u) = .out) → C.nreg (upd G t g) T < 65535)
    (hent : ∀ rX, U (upd G t g) rX m → C.Inv L (upd G t (C.set g .en)) m →
      U (upd G t (C.set g .en)) rX m)
    (hi : P.inv (upd G t g) m) : P.inv (upd G t (C.set g .en)) m := by
  obtain ⟨rX, hL, hU⟩ := (hC.inv _ _).mp hi
  have hnq : ∀ w ∈ m.waiters, w.1 ≠ t := by
    have := hL.w.notQ (t := t) (show L.ph (upd G t g t) ≠ .wait by rw [upd_self, hgh]; decide)
      (show L.ph (upd G t g t) ≠ .away by rw [upd_self, hgh]; decide)
      (show L.ph (upd G t g t) ≠ .holdsAway by rw [upd_self, hgh]; decide)
    exact FLock.notQ_mem this
  have hI₀ := hC.wInv _ _ _ hU
  have hI := hI₀.quiet (t := t) (g' := C.set g .en) (m' := m)
    (by rw [upd_self, hgx]; trivial) (by rw [C.ph_set]; trivial) rfl rfl rfl rfl
    rfl (fun _ => VClock.le_refl _) hnq (fun i e h => by rw [C.ph_set] at h; cases h)
    (fun _ => ⟨by rw [hC.lph]; exact hgh, by
      obtain ⟨T, hT, hw, -⟩ := hI₀.cnt; rw [hw]; exact hroom T hT, fun u hu => by
      cases hc : (C.ph (upd G t g u)).crit
      · rfl
      · have h1 := hI₀.crit u hc
        have h2 : L.ph (upd G t g t) = .holds := by rw [upd_self, hgh]
        exact absurd (hL.w.one u t (LPh.held_of_holds h1) (LPh.held_of_holds h2)) hu⟩)
    (fun _ => (hL.ht (t := t) (by rw [upd_self, hgh]; decide)).1)
    (fun _ _ h => by rw [C.ph_set] at h; cases h) rfl rfl
  rw [upd_upd] at hI
  have hL' := hL.relabel (t := t) (g := C.set g .en) (by rw [upd_self, hC.lph])
    (by rw [upd_self, hC.lpart]) (by rw [upd_self, hC.lheld]) (fun r hr => by
      have := hC.lR (upd G t g) t .en r hr; rwa [upd_self] at this)
  rw [upd_upd] at hL'
  exact (hC.inv _ _).mpr ⟨rX, hL', hent rX hU hI⟩

/-! ## The ops of the condition's code in generated code (`WP`) -/

variable {σ : Type} {s : σ} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}

/-- The waiter's acquire load of the epoch at `en` (holding the mutex): it reads a write `i` its
view allows (not only the newest), at or after its floor (`SigStep`), `ld i b`, and acquires
it. -/
theorem wp_ldEp (hC : L.Fits (C.prim L) P U ok) (hg : C.ph g = .en)
    (hgh : L.ph g = .holds) (hi : P.inv (upd G t g) m)
    {Q : BitVec 32 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' b i, m'.current = t →
      P.inv (upd G₁ t (C.set g (.ld i b))) m' → Q (b, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicLoadC (n := 32) .acquire 4 C.Ep.ptr : CM Tgt σ (BitVec 32)).run s) Q G m n :=
  FLock.wp_wordLoad hC (hC.wRest (.inr rfl)) (hC.wAp (.inr rfl)) hi (hlv := live_of hg)
    fun k hk G₁ rY m₁ m' b j hg₁ hc₁ hU hiL hY hj hv hfl hacq hh _ hw₀ hct hrun hA _hS _hR hL => by
      have hwL := hiL.w
      have hop := hA (fun _ => none) (fun _ _ _ => rfl)
      have hms : C.MStep C.Ep t m₁ m' := mstep_op hc₁ hw₀ (hg₁ ▸ live_of hg) hct
        (by rcases hrun with ⟨c, hr⟩; exact .load hr) hwL.csize (.inl hh)
      obtain ⟨hI, hnq⟩ := hC.atOp hU (by rw [hg₁, hgh]; decide) (by rw [hg₁, hgh]; decide)
        (by rw [hg₁, hgh]; decide) hop.waiters hL
      have hcr : (C.ph (G₁ t)).crit = true := by rw [hg₁, hg]; rfl
      refine h k hk G₁ m' b j (hop.current.trans hc₁) (hC.backC (.inr rfl) hg₁ (live_of hg)
        (by rw [hg]; exact True.intro) (by rw [hg]; exact hfl) hU hwL hY hms (.inl hh) hL ?_)
      have hI' := hI.quiet (t := t) (g' := C.set g (.ld j b)) (m' := m')
        (by rw [hg₁, hg]; trivial) (by rw [C.ph_set]; trivial)
        (hC.keepS hU hms) hh hop.waiters hop.woken hop.threads hop.clock hnq
        (fun i e h' => by rw [C.ph_set] at h'; cases h'; exact ⟨hj, hv, hacq rfl⟩)
        (fun _ => ⟨by rw [hC.lph]; exact hgh, hI.room t hcr, fun u hu => by
          cases hc : (C.ph (G₁ u)).crit
          · rfl
          · exact absurd (hI.crit1 u t hc hcr) hu⟩)
        (fun _ => hI.ex t (by rw [hg₁, hg]; exact nofun))
        (fun _ _ h => by rw [C.ph_set] at h; cases h) (hC.keyE hU hms.addrs)
        (hwL.blk.key_of_addrs hms.addrs)
      exact hI'

/-- The `waiters` and `signals` of a state value with `s ≤ w < 65535` (the facts `wp_reg` gives
for the value it read; Zig's `assert(prev_state.waiters < maxInt(u16))`). -/
def RegOld (b : BitVec 32) : Prop := b.toNat % 65536 < 65535 ∧ b.toNat / 65536 ≤ b.toNat % 65536

/-- The waiter's `waiters += 1` at `ld i e` (after it, `reg i jr false e` with `jr` the new
write): it reads the newest state, with room for one more waiter (`RegOld`). -/
theorem _root_.Zig.FLock.Fits.afterReg (hC : L.Fits (C.prim L) P U ok)
    {G₁ : ThreadId → γ}
    {rY : Res} {m₁ m' : Mem} {i : Nat} {e : BitVec 32} {ord : AtomicOrder} {old : BitVec 32}
    (hg₁ : G₁ t = g) (hg : C.ph g = .ld i e) (hgh : L.ph g = .holds)
    (hU : U G₁ (rsum (C.S.cellsR m₁) rY) m₁) (hwL : L.WInv (L.pl G₁) m₁)
    (hY : ∀ l, C.S.In l → rY.heap l = none)
    (hms : C.MStep C.S t m₁ m')
    (hA : ∀ hF, (∀ x, C.S.o ≤ x → x < C.S.o + 4 → hF (C.S.b, x) = none) →
      FStepIn hF m₁ m')
    (hL : L.Inv G₁ (rsum (C.S.cellsR m') rY) m')
    (hv : (C.lastS m₁).Val old)
    (hh : C.S.hist m' = (C.S.hist m₁).push (Word.rmwEnt m' t ord (C.lastS m₁) (old + 1))) :
    RegOld old ∧ P.inv (upd G₁ t (C.set g (.reg i (C.S.hist m₁).size false e))) m' := by
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  obtain ⟨hI, -⟩ := hC.atOp hU (by rw [hg₁, hgh]; decide) (by rw [hg₁, hgh]; decide)
        (by rw [hg₁, hgh]; decide) hop.waiters hL
  have hcr : (C.ph (G₁ t)).crit = true := by rw [hg₁, hg]; rfl
  have hold : val (C.lastS m₁) = old := val_of hv
  have hroom := hI.room t hcr
  have hsw := hI.s_le_w
  unfold wOf at hroom hsw; unfold sOf at hsw
  rw [hold] at hroom hsw
  refine ⟨⟨hroom, hsw⟩, hC.backC (.inl rfl) hg₁ (live_of hg)
    (by rw [hg]; exact ⟨rfl, rfl, rfl⟩)
    (by rw [hg]; exact ⟨rfl, _, hh⟩) hU hwL hY hms (.inl (hC.keepE hU hms)) hL ?_⟩
  exact hI.register (by rw [hg₁]; exact hg) (by rw [C.ph_set]) hh
    (by rw [hold]; exact FEvent.rmwEnt_val) (VClock.le_refl _) (hC.keepE hU hms) hop.waiters
    hop.woken hop.threads (hC.keyE hU hms.addrs) (hwL.blk.key_of_addrs hms.addrs) hop.clock

/-- The waiter's `waiters += 1` on bits (`atomicRmwC`, `Thread.Condition`). -/
theorem wp_reg (hC : L.Fits (C.prim L) P U ok) {i : Nat} {e : BitVec 32}
    (hg : C.ph g = .ld i e) (hgh : L.ph g = .holds) (hi : P.inv (upd G t g) m)
    {Q : BitVec 32 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' jr old, m'.current = t → RegOld old →
      P.inv (upd G₁ t (C.set g (.reg i jr false e))) m' → Q (old, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicRmwC .add false .relaxed 4 C.S.ptr (1 : BitVec 32) : CM Tgt σ (BitVec 32)).run s)
      Q G m n :=
  FLock.wp_wordRmw hC (hC.wRest (.inl rfl)) (hC.wAp (.inl rfl)) hi (hlv := live_of hg)
    fun k hk G₁ rY m₁ m' old hg₁ hc₁ hU hiL hY hv _ hh _ _ hw₀ hct hrun hA _hS _hR hL => by
      have hwL := hiL.w
      have hop := hA (fun _ => none) (fun _ _ _ => rfl)
      obtain ⟨hro, hi'⟩ := hC.afterReg hg₁ hg hgh hU hwL hY (mstep_op hc₁ hw₀ (hg₁ ▸ live_of hg) hct
        (by rcases hrun with ⟨c, hr⟩; exact .rmw hr) hwL.csize
        (.inr ⟨_, _, hh⟩)) hA hL hv hh
      exact h k hk G₁ m' _ old (hop.current.trans hc₁) hro hi'

/-- The waiter's `waiters += 1` with a decode (`atomicRmwAsC`, `Io.Condition`): `v` encodes one
waiter, and every state value with room decodes (`hdec`). -/
theorem wp_regAs {α : Type} [Packed α 32] (hC : L.Fits (C.prim L) P U ok) {i : Nat}
    {e : BitVec 32} {v : α} (hv1 : Packed.toBits v = (1 : BitVec 32))
    (hdec : ∀ b : BitVec 32, RegOld b → ∃ r, (Packed.ofBits? (α := α) b).run = some (.ok r))
    (hg : C.ph g = .ld i e) (hgh : L.ph g = .holds) (hi : P.inv (upd G t g) m)
    {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' jr old r, m'.current = t → RegOld old →
      (Packed.ofBits? (α := α) old).run = some (.ok r) →
      P.inv (upd G₁ t (C.set g (.reg i jr false e))) m' → Q (r, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicRmwAsC .add .relaxed 4 C.S.ptr v : CM Tgt σ α).run s) Q G m n :=
  FLock.wp_wordRmwAs hC (hC.wRest (.inl rfl)) (hC.wAp (.inl rfl)) hi
    (fun G₁ rY m₁ hg₁ hc₁ hU b hb => by
      have hI := hC.wInv _ _ _ hU
      have hcr : (C.ph (G₁ t)).crit = true := by rw [hg₁, hg]; rfl
      have hroom := hI.room t hcr
      have hsw := hI.s_le_w
      unfold wOf at hroom hsw; unfold sOf at hsw
      rw [val_of hb] at hroom hsw
      exact hdec b ⟨hroom, hsw⟩) (hlv := live_of hg)
    fun k hk G₁ rY m₁ m' old r hg₁ hc₁ hU hiL hY hd hv _ hh _ _ hw₀ hct hrun hA _hS _hR hL => by
      have hwL := hiL.w
      have hop := hA (fun _ => none) (fun _ _ _ => rfl)
      rw [hv1] at hh
      obtain ⟨hro, hi'⟩ := hC.afterReg hg₁ hg hgh hU hwL hY (mstep_op hc₁ hw₀ (hg₁ ▸ live_of hg) hct
        (by rcases hrun with ⟨c, hr⟩; exact .rmw hr) hwL.csize
        (.inr ⟨_, _, hh⟩)) hA hL hv hh
      exact h k hk G₁ m' _ old r (hop.current.trans hc₁) hro hd hi'

/-- A state value `(w, s)` with `s ≤ w` (H1: every state write has one). -/
def SOk (b : BitVec 32) : Prop := b.toNat / 65536 ≤ b.toNat % 65536

/-- A state value that a registered waiter reads: `s ≤ w` (H1), and it is counted itself. -/
def LOk (b : BitVec 32) : Prop := SOk b ∧ 0 < b.toNat % 65536

/-- Every state write that a registered waiter's view allows counts it (`Inv.regw`). -/
theorem Inv.lok {G : ThreadId → γ} {m : Mem} (hI : C.Inv L G m) {i jr j : Nat} {sn : Bool}
    {e b : BitVec 32} (ht : C.ph (G t) = .reg i jr sn e) (hj : j < (C.S.hist m).size)
    (hv : (C.S.hist m)[j]!.Val b) (hfl : Word.Floor (C.S.hist m) (m.clocks[t]!) j) : LOk b := by
  obtain ⟨-, -, -, hjr, hc⟩ := hI.reg t i jr sn e ht
  have hsv := (hI.sv j hj).2
  have hw := hI.regw t i jr sn e ht j (hfl jr hjr hc) hj
  unfold sOf at hsv; unfold wOf at hsv hw
  rw [val_of hv] at hsv hw
  exact ⟨hsv, hw⟩

/-- The waiter's place after it read the state value `b` at `reg i jr true e`: it goes back to
its futex wait (`sn := false`, the loop-back) when `b` has no signal. -/
abbrev afterRead (i jr : Nat) (e b : BitVec 32) : CPh := .reg i jr (decide (b.toNat / 65536 ≠ 0)) e

/-- **The waiter's read of the state** at `reg i jr true e` (a relaxed load, or a failed
`cmpxchg`), of a write `j` at or after its floor, with no write: with no signal it loops back
(`Inv.loopBack`), else it stays. -/
theorem _root_.Zig.FLock.Fits.afterReadS (hC : L.Fits (C.prim L) P U ok)
    {G₁ : ThreadId → γ} {rY : Res} {m₁ m' : Mem} {i jr j : Nat} {e b : BitVec 32}
    (hg₁ : G₁ t = g) (hg : C.ph g = .reg i jr true e)
    (hU : U G₁ (rsum (C.S.cellsR m₁) rY) m₁) (hwL : L.WInv (L.pl G₁) m₁)
    (hY : ∀ l, C.S.In l → rY.heap l = none)
    (hms : C.MStep C.S t m₁ m')
    (hA : ∀ hF, (∀ x, C.S.o ≤ x → x < C.S.o + 4 → hF (C.S.b, x) = none) →
      FStepIn hF m₁ m')
    (hL : L.Inv G₁ (rsum (C.S.cellsR m') rY) m')
    (hj : j < (C.S.hist m₁).size) (hv : (C.S.hist m₁)[j]!.Val b)
    (hfl : Word.Floor (C.S.hist m₁) (m₁.clocks[t]!) j) (hh : C.S.hist m' = C.S.hist m₁) :
    LOk b ∧ P.inv (upd G₁ t (C.set g (afterRead i jr e b))) m' := by
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  have hI := hC.wInv _ _ _ hU
  have hE := hC.keepE hU hms
  have hk := hC.keyE hU hms.addrs
  have hkL := hwL.blk.key_of_addrs hms.addrs
  refine ⟨hI.lok (by rw [hg₁]; exact hg) hj hv hfl, ?_⟩
  by_cases hs : b.toNat / 65536 = 0
  · have hp : afterRead i jr e b = .reg i jr false e := by simp [afterRead, hs]
    rw [hp]
    exact hC.backC (.inl rfl) hg₁ (live_of hg) (by rw [hg]; exact ⟨rfl, Nat.le_refl _⟩)
      (by rw [hg]; exact True.intro)
      hU hwL hY hms (.inl hE) hL (hI.loopBack (by rw [hg₁]; exact hg) (by rw [C.ph_set]) hh hE
        hop.waiters hop.woken hop.threads hk hkL hop.clock hj hfl
        (by unfold sOf; rw [val_of hv]; exact hs))
  · have hp : afterRead i jr e b = .reg i jr true e := by simp [afterRead, hs]
    rw [hp, ← hg, set_of rfl]
    have hI' := hI.stay hh hE hk hkL (by rw [hop.waiters])
      (fun w hw _ => by rw [hop.waiters] at hw; exact hw)
      (fun u _ hw => by rw [hop.woken]; exact hw) (by rw [hop.threads]; exact Nat.le_refl _) hop.clock
    have := hC.backC (p := C.ph g) (.inl rfl) hg₁ (live_of hg) (CPh.Next.refl _)
      (SigStep.refl _ _ _) hU hwL hY hms (.inl hE) hL
      (by rw [set_of rfl, ← hg₁, upd_same]; exact hI')
    rwa [set_of rfl] at this

/-- The waiter's relaxed load of the state at `reg i jr true e` (`atomicLoadC`,
`Thread.Condition`). -/
theorem wp_loadS (hC : L.Fits (C.prim L) P U ok) {i jr : Nat}
    {e : BitVec 32} (hg : C.ph g = .reg i jr true e)
    (hi : P.inv (upd G t g) m) {Q : BitVec 32 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' b, m'.current = t → LOk b →
      P.inv (upd G₁ t (C.set g (afterRead i jr e b))) m' → Q (b, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicLoadC (n := 32) .relaxed 4 C.S.ptr : CM Tgt σ (BitVec 32)).run s) Q G m n :=
  FLock.wp_wordLoad hC (hC.wRest (.inl rfl)) (hC.wAp (.inl rfl)) hi (hlv := live_of hg)
    fun k hk G₁ rY m₁ m' b j hg₁ hc₁ hU hiL hY hj hv hfl _ hh _ hw₀ hct hrun hA _hS _hR hL => by
      have hwL := hiL.w
      have hop := hA (fun _ => none) (fun _ _ _ => rfl)
      obtain ⟨hok, hi'⟩ := hC.afterReadS hg₁ hg hU hwL hY (mstep_op hc₁ hw₀ (hg₁ ▸ live_of hg) hct
        (by rcases hrun with ⟨c, hr⟩; exact .load hr) hwL.csize (.inl hh)) hA hL hj hv hfl hh
      exact h k hk G₁ m' b (hop.current.trans hc₁) hok hi'

/-- The decode of every state value (`SOk`, H1). -/
theorem dec_of {α : Type} [Packed α 32]
    (hdec : ∀ b : BitVec 32, SOk b → ∃ r, (Packed.ofBits? (α := α) b).run = some (.ok r))
    {G₁ : ThreadId → γ} {m₁ : Mem} (hI : C.Inv L G₁ m₁) :
    ∀ j < (C.S.hist m₁).size, ∀ b, (C.S.hist m₁)[j]!.Val b →
      ∃ r, (Packed.ofBits? (α := α) b).run = some (.ok r) :=
  fun j hj b hv => hdec b (by
    have hsv := (hI.sv j hj).2
    unfold sOf wOf at hsv; rw [val_of hv] at hsv; exact hsv)

/-- The waiter's relaxed load of the state with a decode (`atomicLoadAsC`, `Io.Condition`). -/
theorem wp_loadSAs {α : Type} [Packed α 32] (hC : L.Fits (C.prim L) P U ok)
    (hdec : ∀ b : BitVec 32, SOk b → ∃ r, (Packed.ofBits? (α := α) b).run = some (.ok r))
    {i jr : Nat} {e : BitVec 32} (hg : C.ph g = .reg i jr true e)
    (hi : P.inv (upd G t g) m) {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' b r, m'.current = t →
      (Packed.ofBits? (α := α) b).run = some (.ok r) → SOk b →
      P.inv (upd G₁ t (C.set g (afterRead i jr e b))) m' → Q (r, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicLoadAsC α .relaxed 4 C.S.ptr : CM Tgt σ α).run s) Q G m n :=
  FLock.wp_wordLoadAs hC (hC.wRest (.inl rfl)) (hC.wAp (.inl rfl)) hi
    (fun _ _ _ _ _ hU => dec_of hdec (hC.wInv _ _ _ hU)) (hlv := live_of hg)
    fun k hk G₁ rY m₁ m' b r j hg₁ hc₁ hU hiL hY hd hj hv hfl _ hh _ hw₀ hct hrun hA _hS _hR hL => by
      have hwL := hiL.w
      have hop := hA (fun _ => none) (fun _ _ _ => rfl)
      obtain ⟨hok, hi'⟩ := hC.afterReadS hg₁ hg hU hwL hY (mstep_op hc₁ hw₀ (hg₁ ▸ live_of hg) hct
        (by rcases hrun with ⟨c, hr⟩; exact .load hr) hwL.csize (.inl hh)) hA hL hj hv hfl hh
      exact h k hk G₁ m' b r (hop.current.trans hc₁) hd hok.1 hi'

/-- A consume's value: `(w, s) - (1, 1)` with `0 < s ≤ w`. -/
theorem consume_val {b : BitVec 32} (hs : 0 < b.toNat / 65536) (hok : SOk b) :
    (b - 0x10001).toNat % 65536 + 1 = b.toNat % 65536 ∧
      (b - 0x10001).toNat / 65536 + 1 = b.toNat / 65536 := by
  unfold SOk at hok
  have h1 : 65537 ≤ b.toNat := by omega
  have h2 : (b - 0x10001).toNat = b.toNat - 65537 := by bv_omega
  rw [h2]; omega

/-- **The waiter takes a signal**: its successful `cmpxchg((w, s) → (w - 1, s - 1))` at
`reg i jr true e` with `0 < s` (the loop's guard): it is out of the condition's code. -/
theorem _root_.Zig.FLock.Fits.afterConsume (hC : L.Fits (C.prim L) P U ok)
    {G₁ : ThreadId → γ} {rY : Res} {m₁ m' : Mem} {i jr : Nat} {e exp : BitVec 32}
    {ord : AtomicOrder}
    (hg₁ : G₁ t = g) (hg : C.ph g = .reg i jr true e)
    (hU : U G₁ (rsum (C.S.cellsR m₁) rY) m₁) (hwL : L.WInv (L.pl G₁) m₁)
    (hY : ∀ l, C.S.In l → rY.heap l = none)
    (hms : C.MStep C.S t m₁ m')
    (hA : ∀ hF, (∀ x, C.S.o ≤ x → x < C.S.o + 4 → hF (C.S.b, x) = none) →
      FStepIn hF m₁ m')
    (hL : L.Inv G₁ (rsum (C.S.cellsR m') rY) m')
    (hs : 0 < exp.toNat / 65536) (hv : (C.lastS m₁).Val exp)
    (hh : C.S.hist m' = (C.S.hist m₁).push (Word.rmwEnt m' t ord (C.lastS m₁) (exp - 0x10001))) :
    P.inv (upd G₁ t (C.set g .out)) m' := by
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  have hI := hC.wInv _ _ _ hU
  have hok : SOk exp := by
    have := hI.s_le_w; unfold sOf wOf at this; rw [val_of hv] at this; exact this
  obtain ⟨hw1, hs1⟩ := consume_val hs hok
  have hxv : (Word.rmwEnt m' t ord (C.lastS m₁) (exp - 0x10001)).Val (exp - 0x10001) :=
    FEvent.rmwEnt_val
  exact hC.backC (.inl rfl) hg₁ (live_of hg) (by rw [hg]; exact True.intro)
    (by rw [hg]; exact True.intro) hU hwL hY hms (.inl (hC.keepE hU hms)) hL (hI.consume (by rw [hg₁]; exact hg) (by rw [C.ph_set]) hh
      (by rw [val_of hxv]; exact hxv) (by unfold wOf; rw [val_of hxv, val_of hv]; exact hw1)
      (by unfold sOf; rw [val_of hxv, val_of hv]; exact hs1)
      (hC.keepE hU hms) hop.waiters hop.woken hop.threads (hC.keyE hU hms.addrs)
      (hwL.blk.key_of_addrs hms.addrs) hop.clock)

/-- The waiter's weak `cmpxchg((w, s) → (w - 1, s - 1))` (acquire) at `reg i jr true e` with
`0 < s`, on bits (`Thread.Condition`): on success it is out; on failure it read a state value
(`afterReadS`). -/
theorem wp_consume (hC : L.Fits (C.prim L) P U ok) {succ fail : AtomicOrder}
    {exp new : BitVec 32} (hs : 0 < exp.toNat / 65536) (hnew : new = exp - 0x10001) {i jr : Nat}
    {e : BitVec 32} (hg : C.ph g = .reg i jr true e)
    (hi : P.inv (upd G t g) m) {Q : Option (BitVec 32) × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = t →
      (P.inv (upd G₁ t (C.set g .out)) m' → Q (none, s) G₁ m' k) ∧
      (∀ b, LOk b → P.inv (upd G₁ t (C.set g (afterRead i jr e b))) m' →
        Q (some b, s) G₁ m' k))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((cmpxchgWeakC (n := 32) succ fail 4 C.S.ptr exp new : CM Tgt σ _).run s) Q G m n := by
  subst hnew
  exact FLock.wp_wordWeakCas hC (hC.wRest (.inl rfl)) (hC.wAp (.inl rfl)) hi (hlv := live_of hg)
    fun k hk G₁ rY m₁ m' hg₁ hc₁ hU hiL hY _ hw₀ hct hrun hA _hS hL =>
      have hwL := hiL.w
      let hop := hA (fun _ => none) (fun _ _ _ => rfl)
      let hms := mstep_op (C := C) hc₁ hw₀ (hg₁ ▸ live_of hg) hct
        (by rcases hrun with ⟨c, r, hr⟩; exact .weakCas hr)
        hwL.csize
      ⟨fun hv _ hh _ _hR =>
        (h k hk G₁ m' (hop.current.trans hc₁)).1
          (hC.afterConsume hg₁ hg hU hwL hY (hms (.inr ⟨_, _, hh⟩)) hA hL hs hv hh),
       fun j b hj hv hfl _ hh _hR =>
        let r := hC.afterReadS hg₁ hg hU hwL hY (hms (.inl hh)) hA hL hj hv hfl hh
        (h k hk G₁ m' (hop.current.trans hc₁)).2 b r.1 r.2⟩

/-- The waiter's weak `cmpxchg((w, s) → (w - 1, s - 1))` with a decode (`cmpxchgWeakAsC`,
`Io.Condition`), as `wp_consume`. -/
theorem wp_consumeAs {α : Type} [Packed α 32] (hC : L.Fits (C.prim L) P U ok)
    (hdec : ∀ b : BitVec 32, SOk b → ∃ r, (Packed.ofBits? (α := α) b).run = some (.ok r))
    {succ fail : AtomicOrder} {exp new : α} {i jr : Nat} {e : BitVec 32}
    (hs : 0 < (Packed.toBits exp).toNat / 65536)
    (hnew : Packed.toBits new = Packed.toBits exp - 0x10001)
    (hg : C.ph g = .reg i jr true e) (hi : P.inv (upd G t g) m)
    {Q : Option α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = t →
      (P.inv (upd G₁ t (C.set g .out)) m' → Q (none, s) G₁ m' k) ∧
      (∀ b r, (Packed.ofBits? (α := α) b).run = some (.ok r) → SOk b →
        P.inv (upd G₁ t (C.set g (afterRead i jr e b))) m' → Q (some r, s) G₁ m' k))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((cmpxchgWeakAsC succ fail 4 C.S.ptr exp new : CM Tgt σ (Option α)).run s) Q G m n :=
  FLock.wp_wordWeakCasAs hC (hC.wRest (.inl rfl)) (hC.wAp (.inl rfl)) hi
    (fun _ _ _ _ _ hU => dec_of hdec (hC.wInv _ _ _ hU)) (hlv := live_of hg)
    fun k hk G₁ rY m₁ m' hg₁ hc₁ hU hiL hY _ hw₀ hct hrun hA _hS hL =>
      have hwL := hiL.w
      let hop := hA (fun _ => none) (fun _ _ _ => rfl)
      let hms := mstep_op (C := C) hc₁ hw₀ (hg₁ ▸ live_of hg) hct
        (by rcases hrun with ⟨c₀, r, hr⟩; exact .weakCas hr)
        hwL.csize
      ⟨fun hv _ hh _ _hR =>
        (h k hk G₁ m' (hop.current.trans hc₁)).1
          (hC.afterConsume hg₁ hg hU hwL hY (hms (.inr ⟨_, _, hh⟩)) hA hL hs hv
            (by rw [hh, hnew])),
       fun j b r hd hj hv hfl _ hh _hR =>
        let r' := hC.afterReadS hg₁ hg hU hwL hY (hms (.inl hh)) hA hL hj hv hfl hh
        (h k hk G₁ m' (hop.current.trans hc₁)).2 b r hd r'.1.1 r'.2⟩

/-! ## The signaller

`signal` (and `broadcast`) from its call: the entry `out → sl h c` takes the call snapshot
(`Fits.enterSl`: the state's writes and the signaller's clock at the call, decision B' on PR #599,
comment 6633467470); a read of a served state (`waiters ≤ signals`) returns (`afterSRead`); a post
goes to `inc q n h` with `h` the writes right after it (`Fits.afterPost`); `epoch += 1` to
`wk n q h` (`wp_bump`); the wake out (`wp_wakeEp`, `wp_osWakeEp`). The snapshot gives the history
post of `CondImpl.signal_wp` (`SigPost`), which the read or the post shows and a later state keeps
(`SigPost.extend`). -/

/-- A state write with `waiters ≤ signals`: no registered waiter lacks a signal. -/
def Served (x : Word.Entry) : Prop := wOf x ≤ sOf x

variable (C) in
/-- **The signaller's history post** for its call snapshot (the state's writes `h` and its clock
`c` at the call): `h` is a prefix of the state's writes, and a write `k` at or after every write
of `h` that happened before the call (`Word.Floor h c k`) is served, or, unless `all`, a post
(`signals` rose). `signal` returns with `all = false`, `broadcast` with `all = true`. -/
def SigPost (h : Array Word.Entry) (c : VClock) (all : Bool) (m : Mem) : Prop :=
  C.S.Prefix h m ∧ ∃ k, k < (C.S.hist m).size ∧ Word.Floor h c k ∧
    (Served (C.S.hist m)[k]! ∨
      (all = false ∧ 0 < k ∧ sOf (C.S.hist m)[k - 1]! < sOf (C.S.hist m)[k]!))

/-- The history post stays one while the writes grow. -/
theorem SigPost.extend {h : Array Word.Entry} {c : VClock} {all : Bool} {m m' : Mem}
    (hp : C.SigPost h c all m) (hx : C.S.Extends m m') : C.SigPost h c all m' := by
  obtain ⟨hpre, k, hk, hfl, hs⟩ := hp
  have hsz := Word.Prefix.size_le hx
  refine ⟨hpre.extend hx, k, by omega, hfl, ?_⟩
  rw [Word.Prefix.get hx hk]
  rcases hs with hs | ⟨ha, h0, hlt⟩
  · exact .inl hs
  · exact .inr ⟨ha, h0, by rw [Word.Prefix.get hx (by omega)]; exact hlt⟩

/-- The `broadcast` post gives the `signal` one. -/
theorem SigPost.mono {h : Array Word.Entry} {c : VClock} {all : Bool} {m : Mem}
    (hp : C.SigPost h c true m) : C.SigPost h c all m := by
  obtain ⟨hpre, k, hk, hfl, hs⟩ := hp
  exact ⟨hpre, k, hk, hfl, hs.elim .inl fun h => absurd h.1 Bool.noConfusion⟩

variable (C) in
/-- **One waiter, signalled**: the newest state write is `(1, 1)` (`SigPost.one`). -/
def Signalled (m : Mem) : Prop := (C.lastS m).Val (0x10001 : BitVec 32)

theorem Signalled.congr {m m' : Mem} (h : C.S.hist m' = C.S.hist m) :
    C.Signalled m' ↔ C.Signalled m := by
  unfold Signalled; rw [lastS_congr h]

/-- Signalled: one waiter and one signal. -/
theorem Signalled.ws {m : Mem} (h : C.Signalled m) :
    wOf (C.lastS m) = 1 ∧ sOf (C.lastS m) = 1 := by
  unfold Signalled at h
  unfold wOf sOf; rw [val_of h]; decide

theorem Signalled.sated {m : Mem} (h : C.Signalled m) : C.Sated m := by
  have := h.ws; unfold Sated; omega

/-- Under the invariant (every state write is a `u32`), signalled is `waiters = signals = 1`. -/
theorem Inv.signalled_iff {G : ThreadId → γ} {m : Mem} (hI : C.Inv L G m) :
    C.Signalled m ↔ wOf (C.lastS m) = 1 ∧ sOf (C.lastS m) = 1 := by
  refine ⟨Signalled.ws, fun ⟨hw, hs⟩ => ?_⟩
  have hv := (hI.sv ((C.S.hist m).size - 1) (by have := hI.spos; omega)).1
  have hval : val (C.lastS m) = (0x10001 : BitVec 32) := by
    unfold sOf at hs; unfold wOf at hw
    apply BitVec.eq_of_toNat_eq
    have := (val (C.lastS m)).isLt
    show _ = 65537
    omega
  unfold Signalled; rw [← hval]; exact hv

/-- **A signal or a broadcast with any number of waiters**: if a state write `jr` happened before
the call (`hseen`) and the client's invariant has no registration after it (`hnr`: `waiters` does
not rise from a write at or after `jr` to the next; the history fact the client keeps in its rest
`U`), then at the return the waiters without a signal (`waiters - signals` of the newest state)
are none after a `broadcast` (`all`), and after a `signal` at most the waiters at `jr` less one
(none if there was none). The
write `k` of the history post is at or after `jr` (its floor); it is served, or a post
(`signals ≥ 1` of at most `waiters jr`), and from it on nothing raises `waiters - signals`
(`Inv.unserved_le`): a woken waiter's consume lowers both counts. `SigPost.sated` is the
broadcast's case and `SigPost.one` the signal's with one waiter. -/
theorem SigPost.unserved {G : ThreadId → γ} {h : Array Word.Entry} {c : VClock} {all : Bool}
    {m : Mem} {jr : Nat} (hp : C.SigPost h c all m) (hI : C.Inv L G m) (hjr : jr < h.size)
    (hseen : VClock.le h[jr]!.clock c = true)
    (hnr : ∀ p, jr ≤ p → p + 1 < (C.S.hist m).size →
      wOf (C.S.hist m)[p + 1]! ≤ wOf (C.S.hist m)[p]!) :
    wOf (C.lastS m) ≤ sOf (C.lastS m) + (if all then 0 else wOf (C.S.hist m)[jr]! - 1) := by
  obtain ⟨-, k, hk, hfl, hs⟩ := hp
  have hjk : jr ≤ k := hfl jr hjr hseen
  have hpos := hI.spos
  obtain ⟨hwk, -⟩ := hI.unserved_le (k := jr) (k - jr) (by omega)
    fun p h1 h2 => hnr p h1 (by omega)
  rw [show jr + (k - jr) = k by omega] at hwk
  obtain ⟨-, hul⟩ := hI.unserved_le (k := k) ((C.S.hist m).size - 1 - k) (by omega)
    fun p h1 h2 => hnr p (by omega) (by omega)
  rw [show k + ((C.S.hist m).size - 1 - k) = (C.S.hist m).size - 1 by omega] at hul
  have hsk := (hI.sv k hk).2
  show wOf (C.S.hist m)[(C.S.hist m).size - 1]! ≤ sOf (C.S.hist m)[(C.S.hist m).size - 1]! + _
  rcases hs with hs | ⟨ha, h0, hlt⟩
  · unfold Served at hs
    exact Nat.le_trans (by omega) (Nat.le_add_right _ _)
  · subst ha
    show _ ≤ _ + (wOf (C.S.hist m)[jr]! - 1)
    omega

/-- The newest rise of a sequence (of a history's waiter counts: the newest registration, the
`jr` of `SigPost.sated`): some index `j` below `N` is `0` or a rise, and the sequence does not
rise after it. -/
theorem newest_rise (f : Nat → Nat) : ∀ N, 0 < N → ∃ j < N, (j = 0 ∨ f (j - 1) < f j) ∧
    ∀ p, j ≤ p → p + 1 < N → f (p + 1) ≤ f p
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => ⟨0, Nat.one_pos, .inl rfl, fun p _ hp => absurd hp (by omega)⟩
  | N + 2, _ => by
    obtain ⟨j, hj, hr, hle⟩ := newest_rise f (N + 1) (Nat.succ_pos N)
    by_cases hlt : f N < f (N + 1)
    · exact ⟨N + 1, by omega, .inr (by simpa using hlt), fun p hp1 hp2 => absurd hp2 (by omega)⟩
    · refine ⟨j, by omega, hr, fun p hp1 hp2 => ?_⟩
      by_cases hp : p + 1 < N + 1
      · exact hle p hp1 hp
      · obtain rfl : p = N := by omega
        omega

/-- **A broadcast with any number of waiters**: if a state write `jr` happened before the call
and no waiter registers after it (`SigPost.unserved`), then at the return every registered waiter
has its signal: the newest state has `signals = waiters`. Without a later registration a later
state has it too (`Inv.unserved_le`). -/
theorem SigPost.sated {G : ThreadId → γ} {h : Array Word.Entry} {c : VClock} {m : Mem} {jr : Nat}
    (hp : C.SigPost h c true m) (hI : C.Inv L G m) (hjr : jr < h.size)
    (hseen : VClock.le h[jr]!.clock c = true)
    (hnr : ∀ p, jr ≤ p → p + 1 < (C.S.hist m).size →
      wOf (C.S.hist m)[p + 1]! ≤ wOf (C.S.hist m)[p]!) :
    C.Sated m := by
  have hu : wOf (C.S.hist m)[(C.S.hist m).size - 1]! ≤
      sOf (C.S.hist m)[(C.S.hist m).size - 1]! + 0 := hp.unserved hI hjr hseen hnr
  have hsw := (hI.sv ((C.S.hist m).size - 1) (by have := hI.spos; omega)).2
  show sOf (C.S.hist m)[(C.S.hist m).size - 1]! = wOf (C.S.hist m)[(C.S.hist m).size - 1]!
  omega

/-- **A signal with one waiter** (maintainer decision 6625654179): if a waiter's
registration `jr` happened before the call (`hseen`) and the client's invariant has one waiter
from it on (`hw1`: every state write from `jr` has `waiters = 1`; the singleton fact the client
keeps in its rest `U`), the newest state is `(1, 1)`: the waiter is signalled. The instance of
`SigPost.unserved` with one waiter at `jr`: fewer than one waiter is without a signal. -/
theorem SigPost.one {G : ThreadId → γ} {h : Array Word.Entry} {c : VClock} {m : Mem} {jr : Nat}
    (hp : C.SigPost h c false m) (hI : C.Inv L G m) (hjr : jr < h.size)
    (hseen : VClock.le h[jr]!.clock c = true)
    (hw1 : ∀ p, jr ≤ p → p < (C.S.hist m).size → wOf (C.S.hist m)[p]! = 1) :
    C.Signalled m := by
  have hpos := hI.spos
  have hsz := hp.1.size_le
  have hu : wOf (C.S.hist m)[(C.S.hist m).size - 1]! ≤
      sOf (C.S.hist m)[(C.S.hist m).size - 1]! + (wOf (C.S.hist m)[jr]! - 1) :=
    hp.unserved hI hjr hseen fun p h1 h2 => by
      rw [hw1 p h1 (by omega), hw1 (p + 1) (by omega) h2]; exact Nat.le_refl _
  have hj := hw1 jr (Nat.le_refl _) (by omega)
  have hw := hw1 ((C.S.hist m).size - 1) (by omega) (by omega)
  have hsw := (hI.sv ((C.S.hist m).size - 1) (by omega)).2
  exact hI.signalled_iff.mpr ⟨hw, by show sOf (C.S.hist m)[(C.S.hist m).size - 1]! = 1; omega⟩

/-- A read's floor at the reader's clock covers a snapshot of the writes taken at a clock below
it. -/
theorem floor_snap {W : Word 32 4} {h : Array Word.Entry} {c c' : VClock} {m : Mem} {j : Nat}
    (hp : W.Prefix h m) (hc : VClock.le c c' = true) (hf : Word.Floor (W.hist m) c' j) :
    Word.Floor h c j := fun k hk hle => by
  have := Word.Prefix.size_le hp
  exact hf k (by omega) (by rw [Word.Prefix.get hp hk]; exact VClock.le_trans hle hc)

/-- **A thread enters `signal`** (`out → sl h c`, no step of the memory) outside or holding the
mutex: its place takes the call snapshot, the state's writes and its clock. -/
theorem _root_.Zig.FLock.Fits.enterSl (hC : L.Fits (C.prim L) P U ok) {G : ThreadId → γ}
    {m : Mem} {g : γ} (hgx : C.ph g = .out) (hgo : L.ph g = .out ∨ L.ph g = .holds)
    (hsx : C.sx g) (hi : P.inv (upd G t g) m) :
    P.inv (upd G t (C.set g (.sl (C.S.hist m) (m.clocks[t]!)))) m := by
  obtain ⟨rX, hL, hU⟩ := (hC.inv _ _).mp hi
  obtain ⟨-, rY, rfl, hY⟩ := (hC.wRest (.inl rfl)) _ _ _ hU
  have hI := hC.wInv _ _ _ hU
  have hlt : L.ph (upd G t g t) ≠ .wait ∧ L.ph (upd G t g t) ≠ .away ∧
      L.ph (upd G t g t) ≠ .holdsAway := by
    rw [upd_self]; rcases hgo with h | h <;> rw [h] <;> decide
  have hnq : ∀ w ∈ m.waiters, w.1 ≠ t := FLock.notQ_mem (hL.w.notQ hlt.1 hlt.2.1 hlt.2.2)
  have hI' := hI.quiet (t := t) (g' := C.set g (.sl (C.S.hist m) (m.clocks[t]!))) (m' := m)
    (by rw [upd_self, hgx]; trivial) (by rw [C.ph_set]; trivial) rfl rfl rfl rfl rfl
    (fun _ => VClock.le_refl _) hnq (fun i e h => by rw [C.ph_set] at h; cases h)
    (fun h => by rw [C.ph_set] at h; cases h)
    (fun _ => (hL.ht (t := t) (by rw [upd_self]; rcases hgo with h | h <;> rw [h] <;> decide)).1)
    (fun sh c h => by
      rw [C.ph_set] at h; cases h
      exact ⟨by rw [hC.lph]; exact hgo, by rw [C.sx_set]; exact hsx, Word.Prefix.self m,
        VClock.le_refl _⟩) rfl rfl
  rw [upd_upd] at hI'
  have := hC.backC (.inl rfl) (upd_self G t g) (p := .sl (C.S.hist m) (m.clocks[t]!))
    (fun _ => by rcases hgo with h | h <;> rw [h] <;> decide)
    (by rw [hgx]; exact True.intro) (by rw [hgx]; exact ⟨rfl, rfl⟩) hU hL.w hY .same (.inl rfl) hL
    (by rw [upd_upd]; exact hI')
  rwa [upd_upd] at this

/-- The signaller's place after it read the state value `b` at `sl h c`: out when `b` is served
(it returns), else still at `sl h c` (it posts or reads again). -/
abbrev afterSRead (h : Array Word.Entry) (c : VClock) (b : BitVec 32) : CPh :=
  if b.toNat % 65536 ≤ b.toNat / 65536 then .out else .sl h c

/-- **The signaller's read of the state** at `sl h c` (a relaxed load, or a failed `cmpxchg`), of
a write `j` at or after its floor, with no write: a served value gives the history post, and the
signaller returns (`out`); else it stays. -/
theorem _root_.Zig.FLock.Fits.afterReadSl (hC : L.Fits (C.prim L) P U ok)
    {G₁ : ThreadId → γ} {rY : Res} {m₁ m' : Mem} {sh : Array Word.Entry} {c : VClock} {j : Nat}
    {b : BitVec 32} (hg₁ : G₁ t = g) (hg : C.ph g = .sl sh c)
    (hU : U G₁ (rsum (C.S.cellsR m₁) rY) m₁) (hwL : L.WInv (L.pl G₁) m₁)
    (hY : ∀ l, C.S.In l → rY.heap l = none)
    (hms : C.MStep C.S t m₁ m')
    (hA : ∀ hF, (∀ x, C.S.o ≤ x → x < C.S.o + 4 → hF (C.S.b, x) = none) →
      FStepIn hF m₁ m')
    (hL : L.Inv G₁ (rsum (C.S.cellsR m') rY) m')
    (hj : j < (C.S.hist m₁).size) (hv : (C.S.hist m₁)[j]!.Val b)
    (hfl : Word.Floor (C.S.hist m₁) (m₁.clocks[t]!) j) (hh : C.S.hist m' = C.S.hist m₁) :
    SOk b ∧ (b.toNat % 65536 ≤ b.toNat / 65536 → ∀ all, C.SigPost sh c all m') ∧
      P.inv (upd G₁ t (C.set g (afterSRead sh c b))) m' := by
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  have hI := hC.wInv _ _ _ hU
  have hE := hC.keepE hU hms
  have hk := hC.keyE hU hms.addrs
  have hkL := hwL.blk.key_of_addrs hms.addrs
  have hgt : C.ph (G₁ t) = .sl sh c := by rw [hg₁]; exact hg
  have hsv := (hI.sv j hj).2
  unfold sOf wOf at hsv
  rw [val_of hv] at hsv
  have hpre : C.S.Prefix sh m₁ := hI.snap t sh (by rw [hgt]; rfl)
  have hfl' : Word.Floor sh c j := floor_snap hpre (hI.snapC t sh c hgt) hfl
  refine ⟨hsv, fun hb all => ⟨hpre.extend (.of_eq hh), j, by rw [hh]; exact hj, hfl', .inl ?_⟩, ?_⟩
  · unfold Served wOf sOf; rw [hh, val_of hv]; exact hb
  by_cases hb : b.toNat % 65536 ≤ b.toNat / 65536
  · have hp : afterSRead sh c b = .out := by simp [afterSRead, hb]
    rw [hp]
    have hlp := hI.lp t (by rw [hgt]; rfl)
    obtain ⟨-, hnq⟩ := hC.atOp hU (by rcases hlp with h | h <;> rw [h] <;> decide)
      (by rcases hlp with h | h <;> rw [h] <;> decide)
      (by rcases hlp with h | h <;> rw [h] <;> decide) hop.waiters hL
    exact hC.backC (.inl rfl) hg₁ (live_of hg) (by rw [hg]; exact True.intro)
      (by rw [hg]; exact True.intro) hU hwL hY hms (.inl hE) hL (hI.quiet (t := t) (g' := C.set g .out) (m' := m') (by rw [hgt]; trivial)
        (by rw [C.ph_set]; trivial) hh hE hop.waiters hop.woken hop.threads hop.clock hnq
        (fun i e h => by rw [C.ph_set] at h; cases h) (fun h => by rw [C.ph_set] at h; cases h)
        (fun h => absurd (C.ph_set _ _) h) (fun _ _ h => by rw [C.ph_set] at h; cases h) hk hkL)
  · have hp : afterSRead sh c b = .sl sh c := by simp [afterSRead, hb]
    rw [hp, ← hg, set_of rfl]
    have hI' := hI.stay hh hE hk hkL (by rw [hop.waiters])
      (fun w hw _ => by rw [hop.waiters] at hw; exact hw)
      (fun u _ hw => by rw [hop.woken]; exact hw) (by rw [hop.threads]; exact Nat.le_refl _) hop.clock
    have := hC.backC (p := C.ph g) (.inl rfl) hg₁ (live_of hg) (CPh.Next.refl _)
      (SigStep.refl _ _ _) hU hwL hY hms (.inl hE) hL
      (by rw [set_of rfl, ← hg₁, upd_same]; exact hI')
    rwa [set_of rfl] at this

/-- The signaller's relaxed load of the state at `sl h c` (`atomicLoadC`, `Thread.Condition`). -/
theorem wp_sload (hC : L.Fits (C.prim L) P U ok) {sh : Array Word.Entry} {c : VClock}
    (hg : C.ph g = .sl sh c) (hi : P.inv (upd G t g) m)
    {Q : BitVec 32 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' b, m'.current = t → SOk b →
      (b.toNat % 65536 ≤ b.toNat / 65536 → ∀ all, C.SigPost sh c all m') →
      P.inv (upd G₁ t (C.set g (afterSRead sh c b))) m' → Q (b, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicLoadC (n := 32) .relaxed 4 C.S.ptr : CM Tgt σ (BitVec 32)).run s) Q G m n :=
  FLock.wp_wordLoad hC (hC.wRest (.inl rfl)) (hC.wAp (.inl rfl)) hi (hlv := live_of hg)
    fun k hk G₁ rY m₁ m' b j hg₁ hc₁ hU hiL hY hj hv hfl _ hh _ hw₀ hct hrun hA _hS _hR hL => by
      have hwL := hiL.w
      have hop := hA (fun _ => none) (fun _ _ _ => rfl)
      obtain ⟨h1, h2, h3⟩ := hC.afterReadSl hg₁ hg hU hwL hY (mstep_op hc₁ hw₀ (hg₁ ▸ live_of hg) hct
        (by rcases hrun with ⟨c₀, hr⟩; exact .load hr) hwL.csize (.inl hh)) hA hL hj hv hfl hh
      exact h k hk G₁ m' b (hop.current.trans hc₁) h1 h2 h3

/-- The signaller's relaxed load of the state with a decode (`atomicLoadAsC`, `Io.Condition`). -/
theorem wp_sloadAs {α : Type} [Packed α 32] (hC : L.Fits (C.prim L) P U ok)
    (hdec : ∀ b : BitVec 32, SOk b → ∃ r, (Packed.ofBits? (α := α) b).run = some (.ok r))
    {sh : Array Word.Entry} {c : VClock}
    (hg : C.ph g = .sl sh c) (hi : P.inv (upd G t g) m)
    {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' b r, m'.current = t →
      (Packed.ofBits? (α := α) b).run = some (.ok r) → SOk b →
      (b.toNat % 65536 ≤ b.toNat / 65536 → ∀ all, C.SigPost sh c all m') →
      P.inv (upd G₁ t (C.set g (afterSRead sh c b))) m' → Q (r, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicLoadAsC α .relaxed 4 C.S.ptr : CM Tgt σ α).run s) Q G m n :=
  FLock.wp_wordLoadAs hC (hC.wRest (.inl rfl)) (hC.wAp (.inl rfl)) hi
    (fun _ _ _ _ _ hU => dec_of hdec (hC.wInv _ _ _ hU)) (hlv := live_of hg)
    fun k hk G₁ rY m₁ m' b r j hg₁ hc₁ hU hiL hY hd hj hv hfl _ hh _ hw₀ hct hrun hA _hS _hR hL => by
      have hwL := hiL.w
      have hop := hA (fun _ => none) (fun _ _ _ => rfl)
      obtain ⟨h1, h2, h3⟩ := hC.afterReadSl hg₁ hg hU hwL hY (mstep_op hc₁ hw₀ (hg₁ ▸ live_of hg) hct
        (by rcases hrun with ⟨c₀, hr⟩; exact .load hr) hwL.csize (.inl hh)) hA hL hj hv hfl hh
      exact h k hk G₁ m' b r (hop.current.trans hc₁) hd h1 h2 h3

/-- A post's values (`signal`: one more signal; `broadcast`: as many as waiters): `waiters`
kept, `signals` raised, at most `waiters`. -/
def PostOk (exp new : BitVec 32) : Prop :=
  new.toNat % 65536 = exp.toNat % 65536 ∧ exp.toNat / 65536 < new.toNat / 65536 ∧
    new.toNat / 65536 ≤ new.toNat % 65536

/-- **The signaller's post**: its successful `cmpxchg(exp → new)` at `sl h c` on the newest state
(`PostOk`): it is at `inc q n h'` with `q` the new write, `n` the signals it added and `h'` the
writes after it, and the history post holds (the new write is a post at or after the call's
writes; served when `new` is). -/
theorem _root_.Zig.FLock.Fits.afterPost (hC : L.Fits (C.prim L) P U ok)
    {G₁ : ThreadId → γ} {rY : Res} {m₁ m' : Mem} {sh : Array Word.Entry} {c : VClock}
    {ord : AtomicOrder} {exp new : BitVec 32} (hg₁ : G₁ t = g) (hg : C.ph g = .sl sh c)
    (hU : U G₁ (rsum (C.S.cellsR m₁) rY) m₁) (hwL : L.WInv (L.pl G₁) m₁)
    (hY : ∀ l, C.S.In l → rY.heap l = none)
    (hms : C.MStep C.S t m₁ m')
    (hA : ∀ hF, (∀ x, C.S.o ≤ x → x < C.S.o + 4 → hF (C.S.b, x) = none) →
      FStepIn hF m₁ m')
    (hL : L.Inv G₁ (rsum (C.S.cellsR m') rY) m') (hpk : PostOk exp new)
    (hv : (C.lastS m₁).Val exp)
    (hh : C.S.hist m' = (C.S.hist m₁).push (Word.rmwEnt m' t ord (C.lastS m₁) new)) :
    (∀ all, (all = true → new.toNat % 65536 ≤ new.toNat / 65536) → C.SigPost sh c all m') ∧
      P.inv (upd G₁ t (C.set g (.inc (C.S.hist m₁).size
        (new.toNat / 65536 - exp.toNat / 65536) (C.S.hist m')))) m' := by
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  have hI := hC.wInv _ _ _ hU
  have hE := hC.keepE hU hms
  have hk := hC.keyE hU hms.addrs
  have hkL := hwL.blk.key_of_addrs hms.addrs
  have hgt : C.ph (G₁ t) = .sl sh c := by rw [hg₁]; exact hg
  have hpre : C.S.Prefix sh m₁ := hI.snap t sh (by rw [hgt]; rfl)
  have hlp := hI.lp t (by rw [hgt]; rfl)
  have hsx := hI.sx t (by rw [hgt]; rfl)
  obtain ⟨hpw, hps, hpsw⟩ := hpk
  have hxv : (Word.rmwEnt m' t ord (C.lastS m₁) new).Val new := FEvent.rmwEnt_val
  have hxval := val_of hxv
  have hold := val_of hv
  have hpos := hI.spos
  have hsz : (C.S.hist m').size = (C.S.hist m₁).size + 1 := by rw [hh]; simp
  have hnew : (C.S.hist m')[(C.S.hist m₁).size]! = Word.rmwEnt m' t ord (C.lastS m₁) new := by
    rw [hh]; exact Word.get_push_eq
  have hprev : (C.S.hist m')[(C.S.hist m₁).size - 1]! = C.lastS m₁ := by
    rw [hh]; exact Word.get_push_lt (by omega)
  refine ⟨fun all hall => ⟨hpre.extend (.of_push hh), (C.S.hist m₁).size, by omega,
    fun k hk _ => by have := Word.Prefix.size_le hpre; omega, ?_⟩, ?_⟩
  · rw [hnew]
    cases all
    · refine .inr ⟨rfl, hpos, ?_⟩
      rw [hprev]; unfold sOf; rw [hxval, hold]; exact hps
    · exact .inl (by unfold Served wOf sOf; rw [hxval]; exact hall rfl)
  · refine hC.backC (.inl rfl) hg₁ (live_of hg) (by rw [hg]; exact True.intro)
      (by rw [hg]; exact ⟨rfl, _, hh⟩)
      hU hwL hY hms (.inl hE) hL ?_
    exact hI.post hgt (by rw [C.ph_set]) (by rw [hC.lph, ← hg₁]; exact hlp)
      (by rw [C.sx_set, ← hg₁]; exact hsx) hh (by rw [hxval]; exact hxv)
      (by unfold wOf; rw [hxval, hold]; exact hpw) (by unfold sOf; rw [hxval, hold]; exact hps)
      (by unfold sOf wOf; rw [hxval]; exact hpsw) (by unfold sOf; rw [hxval, hold]; omega)
      (VClock.le_refl _) hE hop.waiters hop.woken hop.threads
      (hI.ex t (by rw [hgt]; exact nofun)) hk hkL hop.clock

/-- The signaller's weak `cmpxchg(exp → new)` at `sl h c` (`PostOk`), on bits
(`Thread.Condition`): on success it posted (`Fits.afterPost`); on failure it read a value of the
state, as `wp_sload`. -/
theorem wp_post (hC : L.Fits (C.prim L) P U ok) {succ fail : AtomicOrder}
    {exp new : BitVec 32} (hpk : PostOk exp new) {sh : Array Word.Entry} {c : VClock}
    (hg : C.ph g = .sl sh c) (hi : P.inv (upd G t g) m)
    {Q : Option (BitVec 32) × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = t →
      (∀ q, ((∀ all, (all = true → new.toNat % 65536 ≤ new.toNat / 65536) →
          C.SigPost sh c all m') →
        P.inv (upd G₁ t (C.set g (.inc q (new.toNat / 65536 - exp.toNat / 65536)
          (C.S.hist m')))) m' → Q (none, s) G₁ m' k)) ∧
      (∀ b, SOk b → (b.toNat % 65536 ≤ b.toNat / 65536 → ∀ all, C.SigPost sh c all m') →
        P.inv (upd G₁ t (C.set g (afterSRead sh c b))) m' → Q (some b, s) G₁ m' k))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((cmpxchgWeakC (n := 32) succ fail 4 C.S.ptr exp new : CM Tgt σ _).run s) Q G m n :=
  FLock.wp_wordWeakCas hC (hC.wRest (.inl rfl)) (hC.wAp (.inl rfl)) hi (hlv := live_of hg)
    fun k hk G₁ rY m₁ m' hg₁ hc₁ hU hiL hY _ hw₀ hct hrun hA _hS hL =>
      have hwL := hiL.w
      let hop := hA (fun _ => none) (fun _ _ _ => rfl)
      let hms := mstep_op (C := C) hc₁ hw₀ (hg₁ ▸ live_of hg) hct
        (by rcases hrun with ⟨c₀, r, hr⟩; exact .weakCas hr)
        hwL.csize
      ⟨fun hv _ hh _ _hR =>
        let r := hC.afterPost hg₁ hg hU hwL hY (hms (.inr ⟨_, _, hh⟩)) hA hL hpk hv hh
        (h k hk G₁ m' (hop.current.trans hc₁)).1 _ r.1 r.2,
       fun j b hj hv hfl _ hh _hR =>
        let r := hC.afterReadSl hg₁ hg hU hwL hY (hms (.inl hh)) hA hL hj hv hfl hh
        (h k hk G₁ m' (hop.current.trans hc₁)).2 b r.1 r.2.1 r.2.2⟩

/-- The signaller's weak `cmpxchg` with a decode (`cmpxchgWeakAsC`, `Io.Condition`). -/
theorem wp_postAs {α : Type} [Packed α 32] (hC : L.Fits (C.prim L) P U ok)
    (hdec : ∀ b : BitVec 32, SOk b → ∃ r, (Packed.ofBits? (α := α) b).run = some (.ok r))
    {succ fail : AtomicOrder} {exp new : α}
    (hpk : PostOk (Packed.toBits exp) (Packed.toBits new)) {sh : Array Word.Entry} {c : VClock}
    (hg : C.ph g = .sl sh c) (hi : P.inv (upd G t g) m)
    {Q : Option α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = t →
      (∀ q, ((∀ all, (all = true →
          (Packed.toBits new).toNat % 65536 ≤ (Packed.toBits new).toNat / 65536) →
          C.SigPost sh c all m') →
        P.inv (upd G₁ t (C.set g (.inc q ((Packed.toBits new).toNat / 65536 -
          (Packed.toBits exp).toNat / 65536) (C.S.hist m')))) m' → Q (none, s) G₁ m' k)) ∧
      (∀ b r, (Packed.ofBits? (α := α) b).run = some (.ok r) → SOk b →
        (b.toNat % 65536 ≤ b.toNat / 65536 → ∀ all, C.SigPost sh c all m') →
        P.inv (upd G₁ t (C.set g (afterSRead sh c b))) m' → Q (some r, s) G₁ m' k))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((cmpxchgWeakAsC succ fail 4 C.S.ptr exp new : CM Tgt σ (Option α)).run s) Q G m n :=
  FLock.wp_wordWeakCasAs hC (hC.wRest (.inl rfl)) (hC.wAp (.inl rfl)) hi
    (fun _ _ _ _ _ hU => dec_of hdec (hC.wInv _ _ _ hU)) (hlv := live_of hg)
    fun k hk G₁ rY m₁ m' hg₁ hc₁ hU hiL hY _ hw₀ hct hrun hA _hS hL =>
      have hwL := hiL.w
      let hop := hA (fun _ => none) (fun _ _ _ => rfl)
      let hms := mstep_op (C := C) hc₁ hw₀ (hg₁ ▸ live_of hg) hct
        (by rcases hrun with ⟨c₀, r, hr⟩; exact .weakCas hr)
        hwL.csize
      ⟨fun hv _ hh _ _hR =>
        let r := hC.afterPost hg₁ hg hU hwL hY (hms (.inr ⟨_, _, hh⟩)) hA hL hpk hv hh
        (h k hk G₁ m' (hop.current.trans hc₁)).1 _ r.1 r.2,
       fun j b r hd hj hv hfl _ hh _hR =>
        let r' := hC.afterReadSl hg₁ hg hU hwL hY (hms (.inl hh)) hA hL hj hv hfl hh
        (h k hk G₁ m' (hop.current.trans hc₁)).2 b r hd r'.1 r'.2.1 r'.2.2⟩

/-- The signaller's `epoch += 1` (release) at `inc q nw h`: it is at `wk nw q h`. -/
theorem wp_bump (hC : L.Fits (C.prim L) P U ok) {q nw : Nat} {sh : Array Word.Entry}
    (hg : C.ph g = .inc q nw sh)
    (hi : P.inv (upd G t g) m) {Q : BitVec 32 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' o, m'.current = t →
      P.inv (upd G₁ t (C.set g (.wk nw q sh))) m' → Q (o, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicRmwC .add false .release 4 C.Ep.ptr (1 : BitVec 32) : CM Tgt σ (BitVec 32)).run s)
      Q G m n :=
  FLock.wp_wordRmw hC (hC.wRest (.inr rfl)) (hC.wAp (.inr rfl)) hi (hlv := live_of hg)
    fun k hk G₁ rY m₁ m' old hg₁ hc₁ hU hiL hY hv _ hh _ _ hw₀ hct hrun hA _hS _hR hL => by
      have hwL := hiL.w
      have hop := hA (fun _ => none) (fun _ _ _ => rfl)
      have hms : C.MStep C.Ep t m₁ m' := mstep_op hc₁ hw₀ (hg₁ ▸ live_of hg) hct
        (by rcases hrun with ⟨c₀, hr⟩; exact .rmw hr) hwL.csize
        (.inr ⟨_, _, hh⟩)
      have hI := hC.wInv _ _ _ hU
      exact h k hk G₁ m' old (hop.current.trans hc₁) (hC.backC (.inr rfl) hg₁ (live_of hg)
        (by rw [hg]; exact ⟨rfl, rfl, rfl⟩) (by rw [hg]; exact True.intro) hU hwL hY hms (.inr ⟨_, _, _, hg, rfl⟩) hL
        (hI.bump (by rw [hg₁]; exact hg) (by rw [C.ph_set]) (by rw [hC.lph, hg₁])
          (fun h' => by rw [C.sx_set, ← hg₁]; exact h') rfl hv hh (hC.keepS hU hms) hop.waiters
          hop.woken hop.threads (hC.keyE hU hms.addrs) (hwL.blk.key_of_addrs hms.addrs) hop.clock))

/-- The signaller's wake of `c` waiters at the epoch, at `wk nw q h`, with `min nw k ≤ c` for the
`k` threads queued at the epoch (`Inv.wake`): it is out, and its snapshot is a prefix of the
state's writes. -/
theorem _root_.Zig.FLock.Fits.afterWakeEp (hC : L.Fits (C.prim L) P U ok)
    {G₁ : ThreadId → γ} {rX : Res} {m₁ m' : Mem} {c q nw : Nat} {sh : Array Word.Entry}
    {cs : List Nat} (hg₁ : G₁ t = g) (hg : C.ph g = .wk nw q sh)
    (hc : Min.min nw (Thread.waitersAt m₁.waiters (C.Ep.key m₁)) ≤ c) (hU : U G₁ rX m₁)
    (hwL : L.WInv (L.pl G₁) m₁)
    (hw : ((Thread.futexWake (C.Ep.key m₁) c cs).run { m₁ with current := t }).run =
      some (.ok ((), m'))) (hL : L.Inv G₁ rX m') :
    m'.current = t ∧ C.S.Prefix sh m' ∧ P.inv (upd G₁ t (C.set g .out)) m' := by
  have hm' := Proto.modify_ok hw
  obtain ⟨-, rY, rfl, hY⟩ := (hC.wRest (.inr rfl)) _ _ _ hU
  have hI := hC.wInv _ _ _ hU
  have hcl : C.Ep.cellsR m' = C.Ep.cellsR m₁ := Word.cellsR_congr (by rw [hm'])
  have hEh : C.Ep.hist m' = C.Ep.hist m₁ := by rw [hm']; rfl
  have hSh : C.S.hist m' = C.S.hist m₁ := by rw [hm']; rfl
  exact ⟨by rw [hm'], (hI.snap t sh (by rw [hg₁, hg]; rfl)).extend (.of_eq hSh),
    hC.backC (.inr rfl) hg₁ (live_of hg) (by rw [hg]; exact True.intro)
      (by rw [hg]; exact True.intro) hU hwL hY
      (.wake c cs hw)
      (.inl hEh) (by rw [hcl]; exact hL)
      (hI.wake (by rw [hg₁]; exact hg) (C.ph_set _ _) hc hw)⟩

/-- The signaller's wake of `c ≥ nw` waiters at the epoch (`std.Io`'s `futexWake`, at least one
waiter, `IoFutexImpl.wakeWord_wp`: at least `min c k` of the `k` queued, for `nw` below the clamp of
the request to `maxInt(i32)`) at `wk nw q h`, by a signaller that has not left the lock and whose
part pays the wake. The operations `O` are `F`'s in every memory of the protocol. -/
theorem wp_wakeEp {ι : Type} {O : IoFutexOps Tgt ι} {F : IoFutexImpl Tgt} {io : ι}
    (hO : ∀ ⦃G m⦄, P.inv G m → O.AgreesAt F io m) (hC : L.Fits (C.prim L) P U ok)
    {c : BitVec 32} {q nw : Nat} {sh : Array Word.Entry} (hc : nw ≤ c.toNat) (h1 : 1 ≤ c.toNat)
    (hnw : nw < 2 ^ 31) (hng : L.ph g ≠ .gone) (hpre : F.wakePre t (L.part g))
    (hg : C.ph g = .wk nw q sh) (hcur : m.current = t) (hi : P.inv (upd G t g) m)
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → C.S.Prefix sh m' →
      P.inv (upd G₁ t (C.set g .out)) m' → Q ((), s) G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((O.wakeC io C.Ep.ptr c : CM Tgt σ Unit).run s) Q G m n :=
  (hO hi).wp_wakeC (WP.callC (F.wakeWord_wp ⟨⟩ hC (hC.wRest (.inr rfl)) (hC.wAp (.inr rfl)) hcost
    h1 hpre (fun h => absurd h hng) hcur hi fun d hd G₁ _ _ _ _ m' hg₁ hU hwL hj hw hL =>
      let ⟨h1, h2, h3⟩ := hC.afterWakeEp hg₁ hg (by omega) hU hwL hw hL
      h d hd G₁ m' h1 h2 h3)) h1

/-- **The signaller's OS futex wake at the epoch** (`Os.futexWake`, OSF-02; std's translated
`Thread.Futex.wake`) of up to `w` waiters (or all), at `wk nw q h` with `nw` within the request
(`signal`'s one wake, `broadcast`'s `waiters - signals`): the OS wakes `min w k` of the `k` queued
waiters, at least `min nw k` (`Inv.wake`). After a wake of `j` waiters, within the request
(`j ≤ c` for `w = some c`), it is out; after a spurious `EINTR` (macOS; nobody woken) it is still
at `wk` (std wakes again). -/
theorem wp_osWakeEp (hC : L.Fits (C.prim L) P U ok) {w : Option Nat}
    {spurious : Bool} {q nw : Nat} {sh : Array Word.Entry}
    (hnw : ∀ k, w = some k → nw ≤ k) (hg : C.ph g = .wk nw q sh) (hi : P.inv (upd G t g) m)
    {Q : Option Nat → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ r G₁ m', m'.current = t →
      ((∃ j, r = some j ∧ ∀ c, w = some c → j ≤ c) ∧ C.S.Prefix sh m' ∧
        P.inv (upd G₁ t (C.set g .out)) m' ∨
       spurious = true ∧ r = none ∧ P.inv (upd G₁ t g) m') → Q r G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (Os.futexWake C.Ep.ptr false w spurious : ConcM Tgt (Option Nat)) Q G m n :=
  FLock.wp_wordOsWake hC (hC.wRest (.inr rfl)) (hC.wAp (.inr rfl)) hi
    fun k hk G₁ rX m₁ hg₁ hU hwL =>
    ⟨fun cs m' hr hL => by
      obtain ⟨h1, h2, h3⟩ := hC.afterWakeEp hg₁ hg
        (by rw [← Os.length_waitersAt]; exact Os.min_le_wakeSize hnw) hU hwL hr hL
      exact h k hk _ G₁ m' h1 (.inl ⟨⟨_, rfl, fun _ hc => Os.wakeSize_le_some hc _⟩, h2, h3⟩),
     fun hs hic => h k hk none G₁ _ rfl (.inr ⟨hs, rfl, hic⟩)⟩

/-- **`signal`'s history post at its return after a post**: the post's (`wp_post`, `all =
false`) at the post state `m`, carried to the return by the wake's prefix of the writes right
after the post (`wp_wakeEp`, `wp_osWakeEp`). -/
theorem SigPost.ofPost {h : Array Word.Entry} {c : VClock} {X : Prop} {m m' : Mem}
    (hp : ∀ all, (all = true → X) → C.SigPost h c all m) (hx : C.S.Prefix (C.S.hist m) m') :
    C.SigPost h c false m' :=
  (hp false (fun h => Bool.noConfusion h)).extend hx

/-- **`broadcast`'s history post at its return after a post** that served every waiter (`X`:
the new state's `waiters ≤ signals`): the post's with `all = true`, carried to the return as in
`SigPost.ofPost`. -/
theorem SigPost.ofPostAll {h : Array Word.Entry} {c : VClock} {X : Prop} {m m' : Mem}
    (hp : ∀ all, (all = true → X) → C.SigPost h c all m) (hX : X)
    (hx : C.S.Prefix (C.S.hist m) m') : C.SigPost h c true m' :=
  (hp true (fun _ => hX)).extend hx

/-! ## The waiter's futex wait at the epoch -/

/-- A thread not in the futex queue is not queued at the epoch. -/
theorem qd_false {m : Mem} (h : m.waiters.any (·.1 == t) = false) : C.qd m t = false := by
  unfold qd
  apply Bool.eq_false_iff.mpr
  intro h'
  obtain ⟨w, hw, he⟩ := Array.any_eq_true'.mp h'
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  exact FLock.notQ_mem h w hw he.1

/-- **No deadlock with a pending signal** (`Inv.noDeadlock`): with a signal pending or a thread
between a signaller's call and its wake (`sig`: `sl`, `inc`, `wk`), a sleeper is not in a
deadlock. -/
theorem _root_.Zig.FLock.Fits.liveC (hC : L.Fits (C.prim L) P U ok) {G : ThreadId → γ}
    {m : Mem} (hi : P.inv G m) (h : 0 < sOf (C.lastS m) ∨ ∃ v, (C.ph (G v)).sig) :
    P.Live t G m := by
  intro _ hall
  obtain ⟨rX, hL, hU⟩ := (hC.inv _ _).mp hi
  have hnw := hC.noWaits hL hU hall
  exact (hC.wInv _ _ _ hU).noDeadlock (fin := P.fin) (joins := P.joins) hC.kfin hC.kjoins
    (fun w hw he => hnw (Array.any_eq_true'.mpr ⟨w, hw, by simp [he]⟩))
    (fun u hu => hL.w.notQ (t := u)
      (show L.ph (G u) ≠ .wait by rcases hu with hu | hu <;> rw [hu] <;> decide)
      (show L.ph (G u) ≠ .away by rcases hu with hu | hu <;> rw [hu] <;> decide)
      (show L.ph (G u) ≠ .holdsAway by rcases hu with hu | hu <;> rw [hu] <;> decide)) hall h

/-- A read at a word of the condition by `t` (`g`), which stays where it is. -/
theorem _root_.Zig.FLock.Fits.afterReadC (hC : L.Fits (C.prim L) P U ok)
    {G₁ : ThreadId → γ} {rY : Res} {m₁ m' : Mem} {W : Word 32 4} (hW : W = C.S ∨ W = C.Ep)
    (hg₁ : G₁ t = g) (hgo : C.Live L g)
    (hU : U G₁ (rsum (W.cellsR m₁) rY) m₁) (hwL : L.WInv (L.pl G₁) m₁)
    (hY : ∀ l, W.In l → rY.heap l = none) (hms : C.MStep W t m₁ m')
    (hA : ∀ hF, (∀ x, W.o ≤ x → x < W.o + 4 → hF (W.b, x) = none) → FStepIn hF m₁ m')
    (hL : L.Inv G₁ (rsum (W.cellsR m') rY) m') (hh : W.hist m' = W.hist m₁) :
    P.inv (upd G₁ t g) m' := by
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  have hS : C.S.hist m' = C.S.hist m₁ := by
    rcases hW with rfl | rfl
    · exact hh
    · exact hC.keepS hU hms
  have hE : C.Ep.hist m' = C.Ep.hist m₁ := by
    rcases hW with rfl | rfl
    · exact hC.keepE hU hms
    · exact hh
  have := hC.backC hW hg₁ hgo (CPh.Next.refl _) (SigStep.refl _ _ _) hU hwL hY hms (.inl hE) hL (by
    rw [C.set_self, ← hg₁, upd_same]
    exact (hC.wInv _ _ _ hU).stay hS hE (hC.keyE hU hms.addrs) (hwL.blk.key_of_addrs hms.addrs)
      (by rw [hop.waiters])
      (fun w hw _ => by rw [hop.waiters] at hw; exact hw) (fun u _ hw => by rw [hop.woken]; exact hw)
      (by rw [hop.threads]; exact Nat.le_refl _) hop.clock)
  rwa [C.set_self] at this

/-- The waiter's place after its futex wait at the epoch returned: it reads the state before it
waits again (`sn`). -/
abbrev afterWait (i jr : Nat) (e : BitVec 32) : CPh := .reg i jr true e

/-- **The waiter's return to `afterWait`** without a sleep (the kernel's compare differed), at
`reg i jr false e` out of the lock's code: `Inv.ret` with the same memory. -/
theorem _root_.Zig.FLock.Fits.retEp (hC : L.Fits (C.prim L) P U ok) {i jr : Nat}
    {e : BitVec 32} (hg : C.ph g = .reg i jr false e) (hgo : L.ph g = .out) {G₁ : ThreadId → γ}
    {m₁ : Mem} (hg₁ : G₁ t = g) (hi₁ : P.inv G₁ m₁) :
    P.inv (upd G₁ t (C.set g (afterWait i jr e))) m₁ := by
  obtain ⟨rX, hL, hU⟩ := (hC.inv _ _).mp hi₁
  obtain ⟨-, rY, rfl, hY⟩ := (hC.wRest (.inr rfl)) _ _ _ hU
  have hnq : C.qd m₁ t = false := qd_false (hL.w.notQ (t := t)
    (show L.ph (G₁ t) ≠ .wait by rw [hg₁, hgo]; decide)
    (show L.ph (G₁ t) ≠ .away by rw [hg₁, hgo]; decide)
    (show L.ph (G₁ t) ≠ .holdsAway by rw [hg₁, hgo]; decide))
  exact hC.backC (.inr rfl) hg₁ (live_of hg) (by rw [hg]; exact ⟨rfl, Nat.le_refl _⟩)
    (by rw [hg]; exact True.intro)
    hU hL.w hY .same (.inl rfl) hL
    ((hC.wInv _ _ _ hU).ret (by rw [hg₁, hg]) (C.ph_set _ _) rfl rfl rfl rfl rfl rfl
      (fun _ _ => rfl) hnq
      (fun _ => VClock.le_refl _))

/-- **The waiter's futex wait at the epoch** with its value `e`, at `reg i jr false e` out of the
lock's code: its facts for `IoFutexImpl.waitWord_wp` and `wp_wordOsWaitTo` (`hUa`, `hlive`, `hUs`,
`hUo`). It returns at `afterWait` (`Inv.ret`); its sleep is `Inv.sleep`, with the window
(`Fits.win`). A sleeper is not in a deadlock with a signal pending or a thread at `sig`
(`Fits.liveC`); otherwise the client shows it (`hlive`), where the wait needs it (`live`). -/
theorem waitEpFacts (hC : C.Fits L P U ok) {live : Prop} {i jr : Nat} {e : BitVec 32}
    (hg : C.ph g = .reg i jr false e) (hgo : L.ph g = .out) (hheld : L.held g = rnil)
    (hlive : live → ∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) → L.ph (G₁ t) = .away →
      P.inv G₁ m₁ → sOf (C.lastS m₁) = 0 → (∀ v, (C.ph (G₁ v)).sig = false) →
      P.Live t G₁ m₁) :
    (∀ G rX m, U (upd G t g) rX m → L.WInv (L.pl (upd G t g)) m →
      U (upd G t (L.set g .away rnil)) rX m) ∧
    (live → ∀ G₁ m₁, G₁ t = L.set g .away rnil → P.inv G₁ m₁ → P.Live t G₁ m₁) ∧
    (∀ G₁ rY m₁ M, G₁ t = L.set g .away rnil → U G₁ (rsum (C.Ep.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, C.Ep.In l → rY.heap l = none) → m₁.woken.contains t = false →
      m₁.waiters.any (·.1 == t) = false →
      C.Ep.Ok { m₁ with current := t } (fun u => C.Live L (G₁ u)) → t < m₁.clocks.size →
      M = ({ m₁ with current := t } : Mem).futexCompare C.Ep.b C.Ep.o →
      (M.atomics = m₁.atomics ∧ M.seen = m₁.seen ∧ M.nextMsg = m₁.nextMsg) →
      C.Ep.hist M = C.Ep.hist m₁ → C.Ep.Ok M (fun u => C.Live L (G₁ u)) → M.blocks = m₁.blocks →
      C.Ep.Holds m₁ e →
      U G₁ (rsum (C.Ep.cellsR m₁) rY) { M with waiters := M.waiters.push (t, C.Ep.key m₁) }) ∧
    (∀ G₁ rY m₁ M, G₁ t = L.set g .away rnil → U G₁ (rsum (C.Ep.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, C.Ep.In l → rY.heap l = none) →
      m₁.waiters.any (·.1 == t) = false →
      (M.atomics = m₁.atomics ∧ M.seen = m₁.seen ∧ M.nextMsg = m₁.nextMsg) →
      (M = { m₁ with current := t, woken := m₁.woken.erase t } ∨ M = { m₁ with current := t } ∨
        (C.Ep.Ok { m₁ with current := t } (fun u => C.Live L (G₁ u)) ∧ t < m₁.clocks.size ∧
        M = ({ m₁ with current := t } : Mem).futexCompare C.Ep.b C.Ep.o ∧
        C.Ep.hist M = C.Ep.hist m₁ ∧ C.Ep.Ok M (fun u => C.Live L (G₁ u)) ∧
        M.blocks = m₁.blocks)) →
      U (upd G₁ t (C.set g (afterWait i jr e))) (rsum (C.Ep.cellsR m₁) rY) M) := by
  have hF := hC.toFits
  have hga : C.ph (L.set g .away rnil) = C.ph g := hF.ph_l _ _ _
  have hw : (C.ph g).waits := by rw [hg]; rfl
  have ht : ∀ {G₁ : ThreadId → γ}, G₁ t = L.set g .away rnil → C.ph (G₁ t) = .reg i jr false e :=
    fun hg₁ => by rw [hg₁, hga, hg]
  refine ⟨fun G rX m hU hwL => ?_, fun hlv G₁ m₁ hg₁ hi₁ => ?_,
    fun G₁ rY m₁ M hg₁ hU hwL hY hwk hnq hw₀ hct hrecord hf hh _ hbl hU32 => ?_,
    fun G₁ rY m₁ M hg₁ hU hwL hY hnq hf hM => ?_⟩
  · -- `t` goes away
    obtain ⟨-, rY, rfl, hY⟩ := (hF.wRest (.inr rfl)) _ _ _ hU
    have hI' : C.Inv L (upd (upd G t g) t (L.set g .away rnil)) m :=
      (hF.wInv _ _ _ hU).other (t := t) (g' := L.set g .away rnil) (by rw [upd_self, hga])
        (fun h => by rw [upd_self, hg] at h; simp [CPh.busy, CPh.crit, CPh.sig] at h)
        (fun _ h => by rw [upd_self, hgo] at h; cases h)
        (fun h => by rw [upd_self] at h; exact (hF.role_l true g .away rnil).mpr h)
        rfl rfl rfl rfl rfl (fun w hw _ => .inl hw) (fun _ _ _ h => h) (Nat.le_refl _)
        (fun _ => VClock.le_refl _)
    have := hF.wStep (G := upd G t g) (rY := rY) (m := m) (m' := m) (t := t) (p := C.ph g)
      (q := .away) (h := rnil) (.inr rfl) ⟨.inl (by rw [upd_self]; exact CPh.Next.refl _),
        .inr ⟨.inl (by rw [upd_self]; exact hgo), .inr ⟨rfl, hw⟩, rfl⟩, .same, .inl rfl,
        by rw [upd_self]; exact SigStep.refl _ _ _, fun h => by rw [upd_self, hg] at h; cases h⟩
      hU hwL hY (by rw [upd_self, C.set_self]; exact hI')
    rwa [upd_self, C.set_self, upd_upd] at this
  · -- no deadlock
    by_cases hp : 0 < sOf (C.lastS m₁) ∨ ∃ v, (C.ph (G₁ v)).sig
    · exact hF.liveC hi₁ hp
    · exact hlive hlv G₁ m₁ ⟨i, jr, e, ht hg₁⟩ (by rw [hg₁, L.ph_set]) hi₁
        (Nat.eq_zero_of_not_pos fun h => hp (.inl h))
        (fun v => Bool.eq_false_iff.mpr fun h => hp (.inr ⟨v, h⟩))
  · -- `t` sleeps: the epoch held its value
    have hI := hF.wInv _ _ _ hU
    have hop : FStepIn (fun _ => none) { m₁ with current := t } M := by
      rw [hrecord]
      exact Word.compare_fstep hw₀ hct (fun _ _ _ => rfl)
    have hS : C.S.hist M = C.S.hist m₁ := Word.hist_congr hf.1 hbl
    have hk : C.Ep.key M = C.Ep.key m₁ := Mem.wordKey_of_blocks hbl _ _ _
    have hI₁ : C.Inv L G₁ M := hI.stay hS hh hk (Mem.wordKey_of_blocks hbl _ _ _)
      (by rw [hop.waiters])
      (fun w hw _ => by rw [hop.waiters] at hw; exact hw)
      (fun u _ hw => by rw [hop.woken]; exact hw) (by rw [hop.threads]; exact Nat.le_refl _)
      hop.clock
    have hv : (C.lastE M).Val e := by
      unfold FCond.lastE; rw [hh]; exact ((hF.wRest (.inr rfl)) _ _ _ hU).1.holds_last.mp hU32
    have hwin : (C.Ep.hist M).size ≤ i + 4294967296 := by
      rw [hh]; exact hC.win G₁ _ m₁ hU t i jr e (ht hg₁) (qd_false hnq) hwk
    have hst := hF.wStep (G := G₁) (rY := rY) (m := m₁) (t := t) (p := C.ph (G₁ t))
      (q := L.ph (G₁ t)) (h := L.held (G₁ t)) (.inr rfl)
      ⟨.inl (CPh.Next.refl _), .inl ⟨rfl, rfl⟩,
        .sleep (hw₀.single (live_of (ht hg₁))) hct hrecord hh hwL.csize, .inl hh,
        SigStep.refl _ _ _, fun h => by rw [ht hg₁] at h; cases h⟩ hU hwL hY (by
        rw [C.set_self, L.set_self, upd_same, ← hk]
        exact hI₁.sleep (ht hg₁) hv (by rw [hop.woken]; exact hwk)
          (qd_false (by rw [hop.waiters]; exact hnq)) (by rw [hg₁, L.ph_set]) hwin)
    rw [C.set_self, L.set_self, upd_same, Word.cellsR_congr (W := C.Ep) (show
      ({ M with waiters := M.waiters.push (t, C.Ep.key m₁) } : Mem).blocks = m₁.blocks from hbl)] at hst
    exact hst
  · -- `t` is back, out of the lock's code, at `afterWait`
    have hI := hF.wInv _ _ _ hU
    have hgq : L.set (C.set (G₁ t) (afterWait i jr e)) .out rnil = C.set g (afterWait i jr e) := by
      rw [hg₁, hF.set_l, L.set_set]
      have := L.set_self (C.set g (afterWait i jr e))
      rwa [hF.lph, hF.lheld, hgo, hheld] at this
    have hbl : M.blocks = m₁.blocks := by
      rcases hM with rfl | rfl | ⟨-, -, -, -, -, hb⟩
      · rfl
      · rfl
      · exact hb
    have hEh : C.Ep.hist M = C.Ep.hist m₁ := Word.hist_congr hf.1 hbl
    have hSh : C.S.hist M = C.S.hist m₁ := Word.hist_congr hf.1 hbl
    have hms : C.MStep C.Ep t m₁ M := by
      rcases hM with rfl | rfl | ⟨hw₀, hct, hr, hh, -, _⟩
      · exact .woken
      · exact .resume
      · exact .op (hw₀.single (live_of (ht hg₁))) hct (.compare hr) hwL.csize
          (.inl hh)
    have hwait : M.waiters = m₁.waiters := by
      rcases hM with rfl | rfl | ⟨_, _, hr, _, _, _⟩
      · rfl
      · rfl
      · rw [hr]; rfl
    have hwk : ∀ u, u ≠ t → M.woken.contains u = m₁.woken.contains u := by
      rcases hM with rfl | rfl | ⟨_, _, hr, _, _, _⟩
      · exact fun u hu => FLock.woken_erase hu
      · exact fun _ _ => rfl
      · exact fun _ _ => by rw [hr]; rfl
    have hst := hF.wStep (G := G₁) (rY := rY) (m := m₁) (m' := M) (t := t)
      (p := afterWait i jr e) (q := .out) (h := rnil) (.inr rfl)
      ⟨.inl (by rw [ht hg₁]; exact ⟨rfl, Nat.le_refl _⟩),
        .inr ⟨.inr ⟨by rw [hg₁, L.ph_set], by rw [ht hg₁]; rfl⟩, .inl rfl, rfl⟩, hms, .inl hEh,
        by rw [ht hg₁]; trivial, fun h => by rw [ht hg₁] at h; cases h⟩ hU hwL hY (by
        rw [hgq]
        have := hI.ret (t := t) (g' := C.set g (afterWait i jr e)) (ht hg₁) (C.ph_set _ _) hSh hEh
          hwait hms.threads (Mem.wordKey_of_blocks hbl _ _ _) (Mem.wordKey_of_blocks hbl _ _ _) hwk
          (qd_false hnq) hms.clocks
        exact this)
    rw [hgq, Word.cellsR_congr (W := C.Ep) hbl] at hst
    exact hst

/-- The delivery of an interrupt or of a cancelation request to the current waiter `t` out of the
lock's code, at `g` or at the primitive's place `p`, keeps the protocol's invariant
(`Fits.wRequest`). -/
theorem waitEpRequest (hC : C.Fits L P U ok) (hgo : L.ph g = .out) (p : CPh) (G₁ : ThreadId → γ)
    (m₁ : Mem) (b : Bool) (o : OsState) (cs : Array ThreadId)
    (hg₁ : G₁ t = g ∨ G₁ t = (C.prim L).pl.set g p)
    (hc₁ : m₁.current = t) (hi₁ : P.inv G₁ m₁) (hclock : o.clockReads = m₁.os.clockReads) :
    P.inv G₁ { m₁.leaveSc b with os := o, cancels := cs } := by
  have hF := hC.toFits
  have hl : L.ph (G₁ t) = .out := by
    rcases hg₁ with h' | h'
    · rw [h', hgo]
    · rw [h']; exact (hF.lph _ _).trans hgo
  exact hF.wRequest (.inr rfl) (.inl hl) hc₁ hi₁ b o cs hclock
    fun hI => hI.stay rfl rfl rfl rfl rfl (fun _ h' _ => h') (fun _ _ h' => h')
      (Nat.le_refl _) (fun _ => VClock.le_refl _)

/-- An interrupt's delivery (`Os.takeInterrupt`) alone (`waitEpRequest`). -/
theorem waitEpOs (hC : C.Fits L P U ok) (hgo : L.ph g = .out) (p : CPh) (G₁ : ThreadId → γ)
    (m₁ : Mem) (b : Bool) (o : OsState) (hg₁ : G₁ t = g ∨ G₁ t = (C.prim L).pl.set g p)
    (hc₁ : m₁.current = t) (hi₁ : P.inv G₁ m₁) (hclock : o.clockReads = m₁.os.clockReads) :
    P.inv G₁ { m₁.leaveSc b with os := o } :=
  waitEpRequest hC hgo p G₁ m₁ b o m₁.cancels hg₁ hc₁ hi₁ hclock

/-- The waiter's kernel compare at the epoch (`Os.futexWord`, an atomic read) at
`reg i jr false e`, out of the lock's code: it stays at `g` (`Fits.afterReadC`). -/
theorem waitEpRead (hC : C.Fits L P U ok) {i jr : Nat} {e : BitVec 32}
    (hg : C.ph g = .reg i jr false e) (G₁ : ThreadId → γ) (rY : Res) (m₁ m' : Mem)
    (hg₁ : G₁ t = g) (hc₁ : m₁.current = t) (hU : U G₁ (rsum (C.Ep.cellsR m₁) rY) m₁)
    (hwL : L.WInv (L.pl G₁) m₁) (hY : ∀ l, C.Ep.In l → rY.heap l = none)
    (hh : C.Ep.hist m' = C.Ep.hist m₁) (_hw' : C.Ep.Ok m' (fun u => C.Live L (G₁ u)))
    (hw₀ : C.Ep.Ok m₁ (fun u => C.Live L (G₁ u))) (hct : t < m₁.clocks.size)
    (hrun : C.Ep.Run m₁ m')
    (hA : ∀ hF, (∀ x, C.Ep.o ≤ x → x < C.Ep.o + 4 → hF (C.Ep.b, x) = none) → FStepIn hF m₁ m')
    (_hS : C.Ep.Fresh m₁ → C.Ep.Fresh m' ∧ ∀ u, C.Ep.ownPos m₁ u ≤ C.Ep.ownPos m' u)
    (hL : L.Inv G₁ (rsum (C.Ep.cellsR m') rY) m') : P.inv G₁ m' := by
  have := hC.toFits.afterReadC (.inr rfl) hg₁ (live_of hg)
    hU hwL hY (mstep_op hc₁ hw₀ (hg₁ ▸ live_of hg) hct
    hrun hwL.csize (.inl hh)) hA hL hh
  rwa [← hg₁, upd_same] at this

/-- **The waiter's futex wait at the epoch** with its value `e` (`std.Io`'s
`futexWaitUncancelable`, `IoFutexImpl.waitWord_wp`), at `reg i jr false e` out of the lock's
code, the current thread: it goes on at `afterWait` (`sn`); a return without a sleep is
`Fits.retEp`. A sleeper is not in a deadlock with a signal pending or a thread at `sig`
(`Fits.liveC`); otherwise the client shows it (`hlive`). The operations `O` are `F`'s in every
memory of the protocol. -/
theorem wp_waitEp {ι : Type} {O : IoFutexOps Tgt ι} {F : IoFutexImpl Tgt} {io : ι}
    (hO : ∀ ⦃G m⦄, P.inv G m → O.AgreesAt F io m) (hC : C.Fits L P U ok) {ε : Type} {w : Nat}
    [Packed ε w] {e' : ε} {i jr : Nat} {e : BitVec 32}
    (he : (Packed.toBits e').setWidth 32 = e) (hg : C.ph g = .reg i jr false e)
    (hgo : L.ph g = .out) (hc : m.current = t) (hpre : F.waitPre t (L.part g))
    (hi : P.inv (upd G t g) m)
    (hlive : ∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) → L.ph (G₁ t) = .away →
      P.inv G₁ m₁ → sOf (C.lastS m₁) = 0 → (∀ v, (C.ph (G₁ v)).sig = false) →
      P.Live t G₁ m₁)
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t →
      P.inv (upd G₁ t (C.set g (afterWait i jr e))) m' → Q ((), s) G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((O.waitC io C.Ep.ptr e' : CM Tgt σ Unit).run s) Q G m n := by
  have hF := hC.toFits
  -- the facts hold at every part of the thread, where it stands at the same places
  have hgr : ∀ r, C.ph (L.setPart g r) = .reg i jr false e := fun r => (hF.ph_part _ _).trans hg
  have hgor : ∀ r, L.ph (L.setPart g r) = .out := fun r => (L.ph_setPart _ _).trans hgo
  have hfa := fun r => waitEpFacts hC (live := True) (hgr r) (hgor r)
    ((L.held_setPart _ _).trans (hF.heldOut hgo hi)) fun _ => hlive
  subst he
  exact (hO hi).wp_waitC (WP.callC (F.waitWord_wp ⟨⟩ (afterWait i jr _) hF (hF.wRest (.inr rfl))
    (hF.wAp (.inr rfl)) hcost hgo hc hpre hi (fun r => waitEpOs hC (hgor r) _)
    (fun r G₁ m₁ hg₁ _ hi₁ => hF.retEp (hgr r) (hgor r) hg₁ hi₁) (fun r => waitEpRead hC (hgr r))
    (fun r => (hfa r).1) (fun r => (hfa r).2.1 trivial) (fun r => (hfa r).2.2.1)
    (fun r => (hfa r).2.2.2) (fun r => live_of (hgr r))
    (fun r => live_of ((hF.ph_l _ _ _).trans (hgr r))) h))

/-- **On its way to its futex wait a waiter is within the window**, whatever wake it has: a wake left
over from an earlier futex wait says nothing of this one. `Fits.win` at the memory where `t` took
such wakes (`MStep.woken`), which has the same epoch writes. -/
theorem win_out (hC : C.Fits L P U ok) {G₁ : ThreadId → γ} {rY : Res} {i jr : Nat} {e : BitVec 32}
    (ht : C.ph (G₁ t) = .reg i jr false e) (ho : L.ph (G₁ t) = .out)
    (hY : ∀ l, C.Ep.In l → rY.heap l = none) (n : Nat) (m₁ : Mem) (hn : m₁.woken.count t = n)
    (hU : U G₁ (rsum (C.Ep.cellsR m₁) rY) m₁) (hwL : L.WInv (L.pl G₁) m₁)
    (hnq : C.qd m₁ t = false) : (C.Ep.hist m₁).size ≤ i + 4294967296 := by
  induction n generalizing m₁ with
  | zero =>
    exact hC.win G₁ _ m₁ hU t i jr e ht hnq (Bool.eq_false_iff.mpr fun h =>
      Array.count_eq_zero.mp hn (Array.contains_iff_mem.mp h))
  | succ n ih =>
    have hF := hC.toFits
    have hI : C.Inv L G₁ { m₁ with current := t, woken := m₁.woken.erase t } := by
      have := (hF.wInv _ _ _ hU).other (t := t) (g' := G₁ t)
        (m' := { m₁ with current := t, woken := m₁.woken.erase t }) rfl (fun _ => rfl) (fun _ h => h)
        (fun h => h) rfl rfl rfl rfl rfl (fun w hw _ => .inl hw)
        (fun u _ hu h => by
          have hut : u ≠ t := fun h' => by rw [hu h'] at ho; cases ho
          show (m₁.woken.erase t).contains u = true
          rw [FLock.woken_erase hut]; exact h)
        (Nat.le_refl _) (fun _ => VClock.le_refl _)
      rwa [upd_same] at this
    have hU' := hF.wStep (G := G₁) (rY := rY) (m := m₁) (t := t) (p := C.ph (G₁ t))
      (q := L.ph (G₁ t)) (h := L.held (G₁ t)) (.inr rfl)
      ⟨.inl (CPh.Next.refl _), .inl ⟨rfl, rfl⟩, .woken, .inl rfl, SigStep.refl _ _ _,
        fun h => by rw [ht] at h; cases h⟩ hU hwL hY (by
        rw [C.set_self, L.set_self, upd_same]; exact hI)
    rw [C.set_self, L.set_self, upd_same] at hU'
    exact ih { m₁ with current := t, woken := m₁.woken.erase t }
      (by show (m₁.woken.erase t).count t = n; rw [Array.count_erase_self]; omega) hU'
      (hwL.requeue hwL.fq hwL.wit) hnq

/-- **The waiter's futex wait at the epoch that can end by itself**: the two further facts of
`IoFutexImpl.CancelWaitAt`. Its sleep in the turn of its own compare is `Inv.sleepTo`, from `out`,
where a leftover wake is no claim. Its end is `Inv.expire`: it takes the claim of a wake that it takes
with it, so no other waiter loses one. -/
theorem waitEpTimedFacts (hC : C.Fits L P U ok) {i jr : Nat} {e : BitVec 32}
    (hg : C.ph g = .reg i jr false e) (hgo : L.ph g = .out) (hheld : L.held g = rnil) :
    (∀ G₁ rY m₁, G₁ t = g → m₁.current = t → U G₁ (rsum (C.Ep.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, C.Ep.In l → rY.heap l = none) →
      m₁.waiters.any (·.1 == t) = false → C.Ep.Ok m₁ (fun u => C.Live L (G₁ u)) →
      C.Ep.Holds m₁ e →
      U (upd G₁ t (L.set g .away rnil)) (rsum (C.Ep.cellsR m₁) rY)
        { m₁ with waiters := m₁.waiters.push (t, C.Ep.key m₁) }) ∧
    (∀ G₁ rY m₁, G₁ t = L.set g .away rnil → U G₁ (rsum (C.Ep.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, C.Ep.In l → rY.heap l = none) →
      U (upd G₁ t (C.set g (afterWait i jr e))) (rsum (C.Ep.cellsR m₁) rY)
        { m₁ with
          current := t, waiters := m₁.waiters.filter (·.1 != t), woken := m₁.woken.erase t }) := by
  have hF := hC.toFits
  have hga : C.ph (L.set g .away rnil) = C.ph g := hF.ph_l _ _ _
  refine ⟨fun G₁ rY m₁ hg₁ hc₁ hU hwL hY hnq hw hv => ?_, fun G₁ rY m₁ hg₁ hU hwL hY => ?_⟩
  · have hI := hF.wInv _ _ _ hU
    have ht : C.ph (G₁ t) = .reg i jr false e := by rw [hg₁, hg]
    have ho : L.ph (G₁ t) = .out := by rw [hg₁, hgo]
    have hqd : C.qd m₁ t = false := qd_false hnq
    have hI' : C.Inv L (upd G₁ t (L.set g .away rnil)) m₁ :=
      hI.other (by rw [hga, hg₁]) (fun h => by rw [ht] at h; simp [CPh.busy, CPh.crit, CPh.sig] at h)
        (fun _ h => by rw [ho] at h; cases h)
        (fun h => by rw [hg₁] at h; exact (hF.role_l true g .away rnil).mpr h)
        rfl rfl rfl rfl rfl (fun w hw _ => .inl hw) (fun _ _ _ h => h) (Nat.le_refl _)
        (fun _ => VClock.le_refl _)
    have hS := hI.sleepTo hI' ht (by rw [hga, hg]) (hw.holds_last.mp hv) (by rw [ho]; rfl) hqd
      (L.ph_set _ _ _) (win_out hC ht ho hY _ m₁ rfl hU hwL hqd)
    have hcur : ({ m₁ with current := t, waiters := m₁.waiters.push (t, C.Ep.key m₁) } : Mem) =
        { m₁ with waiters := m₁.waiters.push (t, C.Ep.key m₁) } := by rw [← hc₁]
    have := hF.wStep (G := G₁) (rY := rY) (m := m₁) (t := t) (p := C.ph g) (q := .away) (h := rnil)
      (.inr rfl) ⟨.inl (by rw [hg₁]; exact CPh.Next.refl _),
        .inr ⟨.inl ho, .inr ⟨rfl, by rw [hg]; rfl⟩, rfl⟩, .queue hnq, .inl rfl,
        by rw [hg₁]; exact SigStep.refl _ _ _, fun h => by rw [ht] at h; cases h⟩ hU hwL hY (by
        rw [hg₁, C.set_self, hcur]; exact hS)
    rw [hg₁, C.set_self, hcur] at this
    exact this
  · have hI := hF.wInv _ _ _ hU
    have ht : C.ph (G₁ t) = .reg i jr false e := by rw [hg₁, hga, hg]
    have ha : L.ph (G₁ t) = .away := by rw [hg₁, L.ph_set]
    have hgq : L.set (C.set (G₁ t) (afterWait i jr e)) .out rnil = C.set g (afterWait i jr e) := by
      rw [hg₁, hF.set_l, L.set_set]
      have := L.set_self (C.set g (afterWait i jr e))
      rwa [hF.lph, hF.lheld, hgo, hheld] at this
    -- `t` is queued only at the epoch: at the mutex a queued thread is at `wait`
    have hkey : ∀ w ∈ m₁.waiters, w.1 = t → w.2 = C.Ep.key m₁ := fun w hw hwt =>
      (hI.qw w hw (by rw [hwt, ht]; rfl)).resolve_right fun hk => by
        have hp : L.ph (G₁ w.1) = .wait := by
          rcases hwL.fq w hw with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
          · exact h
          · exact absurd hk h
          · exact absurd hk h
        rw [hwt, ha] at hp; cases hp
    have := hF.wStep (G := G₁) (rY := rY) (m := m₁) (t := t) (p := afterWait i jr e) (q := .out)
      (h := rnil) (.inr rfl)
      ⟨.inl (by rw [ht]; exact ⟨rfl, Nat.le_refl _⟩),
        .inr ⟨.inr ⟨ha, by rw [ht]; rfl⟩, .inl rfl, rfl⟩, .expire hkey, .inl rfl,
        by rw [ht]; trivial, fun h => by rw [ht] at h; cases h⟩ hU hwL hY (by
        rw [hgq]
        exact hI.expire ht (C.ph_set _ _) rfl rfl rfl rfl rfl rfl (fun u hu => FLock.woken_erase hu)
          fun _ => VClock.le_refl _)
    rw [hgq] at this
    exact this

/-- **The waiter's cancelable futex wait at the epoch** with its value `e` (`std.Io`'s `futexWait`,
`IoFutexImpl.CancelWaitAt`), as `wp_waitEp`: it goes on at `afterWait` with `ok`, or with
`error.Canceled` when a cancelation request of `t` was pending while it was registered. Where the
wait can end by itself (`expires`: a timeout), `ok` does not say why it ended, and the client owes no
liveness. The wait uses the piece `R` of the thread's part and gives it back changed. The thread's part
with every such piece is ready for the wait (`F.waitPre`, `F.Ready`). The operation `cw` is `w` in
every memory of the protocol. -/
theorem wp_waitCancelEp {F : IoFutexImpl Tgt} {expires : Prop} {R : FAssn}
    {w : Io → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)} (hF' : F.CancelWaitAt expires w R)
    {cw : ConcM Tgt (Except ErrName Unit)} (hC : C.Fits L P U ok) {i jr : Nat} {e : BitVec 32}
    (hO : ∀ ⦃G m⦄, P.inv G m → ∀ n, cw n m = w ⟨⟩ C.Ep.ptr e n m)
    (hg : C.ph g = .reg i jr false e)
    (hgo : L.ph g = .out) (hc : m.current = t) {rR rF : Res} (hR : R rR)
    (hdis : FHeap.Disjoint rR.heap rF.heap) (hpart : L.part g = rsum rR rF)
    (hpre : ∀ r, R r → FHeap.Disjoint r.heap rF.heap → F.waitPre t (rsum r rF))
    (hrdy : ∀ r G₁ m₁, R r → FHeap.Disjoint r.heap rF.heap → G₁ t = L.setPart g (rsum r rF) →
      m₁.current = t → P.inv G₁ m₁ → F.Ready t (rsum r rF) m₁) (hi : P.inv (upd G t g) m)
    (hlive : ¬ expires → ∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) →
      L.ph (G₁ t) = .away → P.inv G₁ m₁ → sOf (C.lastS m₁) = 0 →
      (∀ v, (C.ph (G₁ v)).sig = false) → P.Live t G₁ m₁)
    {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d ≤ n → ∀ r r' G₁ m', R r' → FHeap.Disjoint r'.heap rF.heap → m'.current = t →
      P.inv (upd G₁ t (C.set (L.setPart g (rsum r' rF)) (afterWait i jr e))) m' →
      (r = .ok () ∨ r = .error "Canceled" ∧ ∃ G₀ m₀, P.inv G₀ m₀ ∧ (C.ph (G₀ t)).isReg = true ∧
        F.Pending t m₀) → Q r G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t cw Q G m n := by
  have hF := hC.toFits
  have hgr : ∀ r, C.ph (L.setPart g r) = .reg i jr false e := fun r => (hF.ph_part _ _).trans hg
  have hgor : ∀ r, L.ph (L.setPart g r) = .out := fun r => (L.ph_setPart _ _).trans hgo
  have hh : ∀ r, L.held (L.setPart g r) = rnil := fun r =>
    (L.held_setPart _ _).trans (hF.heldOut hgo hi)
  have hfa := fun r => waitEpFacts hC (hgr r) (hgor r) (hh r) hlive
  have hft := fun r => waitEpTimedFacts (t := t) hC (hgr r) (hgor r) (hh r)
  have := hF'.wait_wp ⟨⟩ (afterWait i jr e) hF (hF.wRest (.inr rfl))
    (hF.wAp (.inr rfl)) hcost hgo hc hR hdis hpart hpre hrdy hi
    (fun r => waitEpRequest hC (hgor r) _)
    (fun r G₁ m₁ hg₁ _ hi₁ => hF.retEp (hgr r) (hgor r) hg₁ hi₁) (fun r => waitEpRead hC (hgr r))
    (fun r => (hfa r).1) (fun hx r => (hfa r).2.1 hx) (fun r => (hfa r).2.2.1)
    (fun r => (hfa r).2.2.2) (fun _ r => (hft r).1) (fun _ r => (hft r).2)
    (fun r => live_of (hgr r)) (fun r => live_of ((hF.ph_l _ _ _).trans (hgr r))) (Q := Q) (n := n)
    fun d hd r r' G₁ m' hR' hd' hc' hi' hr => h d hd r r' G₁ m' hR' hd' hc' hi' <| hr.imp And.left
      fun ⟨he, r₀, g₀, G₀, m₀, hg₀, hi₀, hp⟩ => ⟨he, _, m₀, hi₀, by
        rw [upd_self]
        rcases hg₀ with rfl | rfl
        · rw [hgr]; rfl
        · exact congrArg CPh.isReg (C.ph_set _ _), hp⟩
  unfold Proto.WP at this ⊢
  rwa [hO hi]

/-- **The waiter's untimed OS futex wait at the epoch** (`Os.futexWait`, OSF-01; std's translated
`Thread.Futex.wait`) with its value `e`, at `reg i jr false e` out of the lock's code, the current
thread: it goes on at `afterWait` (`sn`) with a result other than `timedOut`; a return without a
sleep is `Fits.retEp`. -/
theorem wp_osWaitEp (hC : C.Fits L P U ok) {i jr : Nat} {e : BitVec 32}
    (hg : C.ph g = .reg i jr false e) (hgo : L.ph g = .out) (hc : m.current = t)
    (hi : P.inv (upd G t g) m)
    (hlive : ∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) → L.ph (G₁ t) = .away →
      P.inv G₁ m₁ → sOf (C.lastS m₁) = 0 → (∀ v, (C.ph (G₁ v)).sig = false) →
      P.Live t G₁ m₁)
    {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ r G₁ m', m'.current = t → r ≠ .timedOut →
      P.inv (upd G₁ t (C.set g (afterWait i jr e))) m' → Q r G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (Os.futexWait C.Ep.ptr e false : ConcM Tgt Os.WaitResult) Q G m n :=
  let hF := hC.toFits
  let ⟨ha, hl, hs, hb⟩ := waitEpFacts hC (live := True) hg hgo (hF.heldOut hgo hi) fun _ => hlive
  FLock.wp_wordOsWaitTo hF (hF.wRest (.inr rfl)) (hF.wAp (.inr rfl)) (afterWait i jr e) hgo hc hi
    (waitEpOs hC hgo _) (fun G₁ m₁ hg₁ _ hi₁ => hF.retEp hg hgo hg₁ hi₁) (waitEpRead hC hg)
    ha (hl trivial) hs hb h (hlv := live_of hg) (hlva := live_of ((hF.ph_l _ _ _).trans hg))

/-- **The waiter's acquire reload of the epoch** at `afterWait` (`reg i jr true e`, out of the
lock's code): it reads a write `i'` its view allows, at or after its saved one (`Inv.ep_floor`),
and saves it (`Inv.reload`). -/
theorem wp_loadEp (hC : L.Fits (C.prim L) P U ok) {i jr : Nat} {e : BitVec 32}
    (hg : C.ph g = .reg i jr true e) (hi : P.inv (upd G t g) m)
    {Q : BitVec 32 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' b i', m'.current = t →
      P.inv (upd G₁ t (C.set g (.reg i' jr true b))) m' → Q (b, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicLoadC (n := 32) .acquire 4 C.Ep.ptr : CM Tgt σ (BitVec 32)).run s) Q G m n :=
  FLock.wp_wordLoad hC (hC.wRest (.inr rfl)) (hC.wAp (.inr rfl)) hi (hlv := live_of hg)
    fun k hk G₁ rY m₁ m' b j hg₁ hc₁ hU hiL hY hj hv hfl hacq hh _ hw₀ hct hrun hA _hS _hR hL => by
      have hwL := hiL.w
      have hop := hA (fun _ => none) (fun _ _ _ => rfl)
      have hms : C.MStep C.Ep t m₁ m' := mstep_op hc₁ hw₀ (hg₁ ▸ live_of hg) hct
        (by rcases hrun with ⟨c, hr⟩; exact .load hr) hwL.csize (.inl hh)
      have hI := hC.wInv _ _ _ hU
      have ht : C.ph (G₁ t) = .reg i jr true e := by rw [hg₁, hg]
      exact h k hk G₁ m' b j (hop.current.trans hc₁) (hC.backC (.inr rfl) hg₁ (live_of hg)
        (by rw [hg]; exact ⟨rfl, hI.ep_floor ht hfl⟩) (by rw [hg]; exact True.intro) hU hwL hY hms (.inl hh) hL
        (hI.reload ht (C.ph_set _ _) hj hv (hacq rfl) (hC.keepS hU hms) hh hop.waiters
          (fun u _ hw => by rw [hop.woken]; exact hw) hop.threads (hC.keyE hU hms.addrs)
          (hwL.blk.key_of_addrs hms.addrs) hop.clock))

/-! ## The canceled waiter

A wait that is canceled takes its registration back (`Io.Condition.deregister` of 0.17.1): from
`reg i jr true e`, back from its futex wait, a relaxed load of the state (`wp_loadLAs`) and a weak
`cmpxchg((w, s) → (w - 1, min s (w - 1)))` (`wp_leaveAs`). A wake-up can have been meant for it. With
every waiter signalled (`s = w`) it takes a signal, as a consume does. With none (`s = 0`) there is
none to pass on. Otherwise another waiter can be asleep with the signal still there, so it goes to
`inc q 1` and raises the epoch and wakes one waiter, as a signaller does after its post
(`wp_bump`, `wp_wakeEp`). Only the threads at `cx` may leave (`prim`), and one that can owe a wake,
because it is not the only waiter, acts as a signaller (`sx`, `Inv.sx`). -/

/-- The canceled waiter's new state: one waiter fewer, and at most one signal for each left. -/
def LeaveOk (exp new : BitVec 32) : Prop :=
  new.toNat % 65536 + 1 = exp.toNat % 65536 ∧
    new.toNat / 65536 = Min.min (exp.toNat / 65536) (exp.toNat % 65536 - 1)

/-- The canceled waiter owes a wake: a signal is pending, and not every waiter has one. -/
def Owes (b : BitVec 32) : Prop := 0 < b.toNat / 65536 ∧ b.toNat / 65536 < b.toNat % 65536

/-- The canceled waiter's relaxed load of the state (`atomicLoadAsC`) at `reg i jr true e`: it
stays, and the state counts it. -/
theorem wp_loadLAs {α : Type} [Packed α 32] (hC : L.Fits (C.prim L) P U ok)
    (hdec : ∀ b : BitVec 32, SOk b → ∃ r, (Packed.ofBits? (α := α) b).run = some (.ok r))
    {i jr : Nat} {e : BitVec 32} (hg : C.ph g = .reg i jr true e)
    (hi : P.inv (upd G t g) m) {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' b r, m'.current = t →
      (Packed.ofBits? (α := α) b).run = some (.ok r) → LOk b →
      P.inv (upd G₁ t g) m' → Q (r, s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicLoadAsC α .relaxed 4 C.S.ptr : CM Tgt σ α).run s) Q G m n :=
  FLock.wp_wordLoadAs hC (hC.wRest (.inl rfl)) (hC.wAp (.inl rfl)) hi
    (fun _ _ _ _ _ hU => dec_of hdec (hC.wInv _ _ _ hU)) (hlv := live_of hg)
    fun k hk G₁ rY m₁ m' b r j hg₁ hc₁ hU hiL hY hd hj hv hfl _ hh _ hw₀ hct hrun hA _hS _hR hL =>
      have hop := hA (fun _ => none) (fun _ _ _ => rfl)
      h k hk G₁ m' b r (hop.current.trans hc₁) hd
        ((hC.wInv _ _ _ hU).lok (by rw [hg₁]; exact hg) hj hv hfl)
        (hC.afterReadC (.inl rfl) hg₁ (live_of hg) hU hiL.w hY (mstep_op hc₁ hw₀ (hg₁ ▸ live_of hg)
          hct (by rcases hrun with ⟨c, hr⟩; exact .load hr) hiL.w.csize (.inl hh)) hA hL hh)

/-- **The canceled waiter's deregistration**: its successful `cmpxchg` (`LeaveOk`) at
`reg i jr true e`, out of the lock's code. It is out, or, if it owes a wake (`Owes`), at `inc q 1`
with `q` the new write. -/
theorem _root_.Zig.FLock.Fits.afterLeave (hC : L.Fits (C.prim L) P U ok)
    {G₁ : ThreadId → γ} {rY : Res} {m₁ m' : Mem} {i jr : Nat} {e exp new : BitVec 32}
    {ord : AtomicOrder} (hcx : C.cx g) (hsx : Owes exp → C.sx g) (hgo : L.ph g = .out)
    (hg₁ : G₁ t = g) (hg : C.ph g = .reg i jr true e)
    (hU : U G₁ (rsum (C.S.cellsR m₁) rY) m₁) (hwL : L.WInv (L.pl G₁) m₁)
    (hY : ∀ l, C.S.In l → rY.heap l = none)
    (hms : C.MStep C.S t m₁ m')
    (hA : ∀ hF, (∀ x, C.S.o ≤ x → x < C.S.o + 4 → hF (C.S.b, x) = none) →
      FStepIn hF m₁ m')
    (hL : L.Inv G₁ (rsum (C.S.cellsR m') rY) m')
    (hn : LeaveOk exp new) (hv : (C.lastS m₁).Val exp)
    (hh : C.S.hist m' = (C.S.hist m₁).push (Word.rmwEnt m' t ord (C.lastS m₁) new)) :
    (¬ Owes exp → P.inv (upd G₁ t (C.set g .out)) m') ∧
      (Owes exp → P.inv (upd G₁ t (C.set g (.inc (C.S.hist m₁).size 1 (C.S.hist m')))) m') := by
  have hop := hA (fun _ => none) (fun _ _ _ => rfl)
  have hI := hC.wInv _ _ _ hU
  have hE := hC.keepE hU hms
  have hgt : C.ph (G₁ t) = .reg i jr true e := by rw [hg₁]; exact hg
  obtain ⟨hw1, hs1⟩ := hn
  have hxv : (Word.rmwEnt m' t ord (C.lastS m₁) new).Val new := FEvent.rmwEnt_val
  have hsw := hI.s_le_w
  have hw : wOf (Word.rmwEnt m' t ord (C.lastS m₁) new) = new.toNat % 65536 := by
    unfold wOf; rw [val_of hxv]
  have hs : sOf (Word.rmwEnt m' t ord (C.lastS m₁) new) = new.toNat / 65536 := by
    unfold sOf; rw [val_of hxv]
  have hw0 : wOf (C.lastS m₁) = exp.toNat % 65536 := by unfold wOf; rw [val_of hv]
  have hs0 : sOf (C.lastS m₁) = exp.toNat / 65536 := by unfold sOf; rw [val_of hv]
  -- the state's step: a consume, or the deregistration that keeps the signals
  have hst : C.SStep (C.lastS m₁) (Word.rmwEnt m' t ord (C.lastS m₁) new) := by
    unfold SStep
    rw [hw, hs, hw0, hs0]; rw [hw0, hs0] at hsw
    by_cases h : exp.toNat / 65536 = exp.toNat % 65536
    · exact .inr (.inr (.inl ⟨by omega, by omega⟩))
    · exact .inr (.inr (.inr ⟨⟨g, hcx⟩, by omega, by omega, by omega⟩))
  have key : ∀ p, (p = .out ∧ ¬ Owes exp) ∨
      (p = .inc (C.S.hist m₁).size 1 (C.S.hist m') ∧ Owes exp) →
      C.Inv L (upd G₁ t (C.set g p)) m' := fun p hp => by
    refine hI.unreg hgt ?_ hh (by rw [val_of hxv]; exact hxv) hst (by omega) (by omega) (by omega)
      hE hop.waiters hop.woken hop.threads (hC.keyE hU hms.addrs)
      (hwL.blk.key_of_addrs hms.addrs) hop.clock
    rw [C.ph_set]
    rcases hp with ⟨rfl, ho⟩ | ⟨rfl, ho⟩
    · unfold Owes at ho; exact .inl ⟨rfl, by omega⟩
    · exact .inr ⟨rfl, .inl (by rw [hC.lph]; exact hgo), (C.sx_set _ _).mpr (hsx ho),
        VClock.le_refl _⟩
  refine ⟨fun ho => ?_, fun ho => ?_⟩
  · exact hC.backC (.inl rfl) hg₁ (live_of hg) (by rw [hg]; exact True.intro)
      (by rw [hg]; exact True.intro) hU hwL hY hms (.inl hE) hL (key _ (.inl ⟨rfl, ho⟩))
  · subst hg₁
    exact hC.back (.inl rfl) rfl ⟨.inr ⟨hcx, by rw [hg]; rfl⟩, .inl ⟨rfl, rfl⟩, hms, .inl hE,
      by rw [hg]; exact ⟨rfl, _, hh, by rw [hs]; unfold Owes at ho; omega⟩, live_of hg⟩
      hU hwL hY hL (key _ (.inr ⟨rfl, ho⟩))

/-- The canceled waiter's weak `cmpxchg((w, s) → (w - 1, min s (w - 1)))` with a decode
(`cmpxchgWeakAsC`, `Io.Condition.deregister`) at `reg i jr true e`, out of the lock's code: on
success it left (`Fits.afterLeave`); on failure it read a state that counts it, and stays. It may
signal, or it is the only waiter (`hsx`) and so owes no wake. -/
theorem wp_leaveAs {α : Type} [Packed α 32] (hC : L.Fits (C.prim L) P U ok)
    (hdec : ∀ b : BitVec 32, SOk b → ∃ r, (Packed.ofBits? (α := α) b).run = some (.ok r))
    {succ fail : AtomicOrder} {exp new : α} {i jr : Nat} {e : BitVec 32}
    (hcx : C.cx g) (hsx : C.sx g ∨ ∀ G₁ rX m₁, U G₁ rX m₁ → (C.ph (G₁ t)).isReg = true →
      wOf (C.lastS m₁) ≤ 1) (hgo : L.ph g = .out)
    (hn : LeaveOk (Packed.toBits exp) (Packed.toBits new))
    (hg : C.ph g = .reg i jr true e) (hi : P.inv (upd G t g) m)
    {Q : Option α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = t →
      (¬ Owes (Packed.toBits exp) → P.inv (upd G₁ t (C.set g .out)) m' → Q (none, s) G₁ m' k) ∧
      (Owes (Packed.toBits exp) → ∀ q sh, P.inv (upd G₁ t (C.set g (.inc q 1 sh))) m' →
        Q (none, s) G₁ m' k) ∧
      (∀ b r, (Packed.ofBits? (α := α) b).run = some (.ok r) → LOk b →
        P.inv (upd G₁ t g) m' → Q (some r, s) G₁ m' k))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((cmpxchgWeakAsC succ fail 4 C.S.ptr exp new : CM Tgt σ (Option α)).run s) Q G m n :=
  FLock.wp_wordWeakCasAs hC (hC.wRest (.inl rfl)) (hC.wAp (.inl rfl)) hi
    (fun _ _ _ _ _ hU => dec_of hdec (hC.wInv _ _ _ hU)) (hlv := live_of hg)
    fun k hk G₁ rY m₁ m' hg₁ hc₁ hU hiL hY _ hw₀ hct hrun hA _hS hL =>
      have hwL := hiL.w
      let hop := hA (fun _ => none) (fun _ _ _ => rfl)
      let hms := mstep_op (C := C) hc₁ hw₀ (hg₁ ▸ live_of hg) hct
        (by rcases hrun with ⟨c₀, r, hr⟩; exact .weakCas hr)
        hwL.csize
      have hq := h k hk G₁ m' (hop.current.trans hc₁)
      ⟨fun hv _ hh _ _hR => by
        have hsx' : Owes (Packed.toBits exp) → C.sx g := fun ho => hsx.resolve_right fun h1 => by
          have hw := h1 _ _ _ hU (by rw [hg₁, hg]; rfl)
          unfold wOf at hw; rw [val_of hv] at hw
          unfold Owes at ho; omega
        obtain ⟨h1, h2⟩ := hC.afterLeave hcx hsx' hgo hg₁ hg hU hwL hY (hms (.inr ⟨_, _, hh⟩)) hA
          hL hn hv hh
        by_cases ho : Owes (Packed.toBits exp)
        · exact hq.2.1 ho _ _ (h2 ho)
        · exact hq.1 ho (h1 ho),
       fun j b r hd hj hv hfl _ hh _hR =>
        hq.2.2 b r hd ((hC.wInv _ _ _ hU).lok (by rw [hg₁]; exact hg) hj hv hfl)
          (hC.afterReadC (.inl rfl) hg₁ (live_of hg) hU hwL hY (hms (.inl hh)) hA hL hh)⟩

/-- **A waiter that leaves with no signal in the state** (`Thread.Condition`'s wait after a timeout):
its weak `cmpxchg((w, 0) → (w - 1, 0))` on bits at `reg i jr true e`, out of the lock's code. On
success it is out and owes no wake; on failure it read a state that counts it, and stays. -/
theorem wp_leave (hC : L.Fits (C.prim L) P U ok) {succ fail : AtomicOrder}
    {exp new : BitVec 32} {i jr : Nat} {e : BitVec 32} (hcx : C.cx g) (hgo : L.ph g = .out)
    (hs : exp.toNat / 65536 = 0) (hw : LOk exp) (hnew : new = exp - 1)
    (hg : C.ph g = .reg i jr true e) (hi : P.inv (upd G t g) m)
    {Q : Option (BitVec 32) × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = t →
      (P.inv (upd G₁ t (C.set g .out)) m' → Q (none, s) G₁ m' k) ∧
      (∀ b, LOk b → P.inv (upd G₁ t g) m' → Q (some b, s) G₁ m' k))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((cmpxchgWeakC (n := 32) succ fail 4 C.S.ptr exp new : CM Tgt σ _).run s) Q G m n :=
  FLock.wp_wordWeakCas hC (hC.wRest (.inl rfl)) (hC.wAp (.inl rfl)) hi (hlv := live_of hg)
    fun k hk G₁ rY m₁ m' hg₁ hc₁ hU hiL hY _ hw₀ hct hrun hA _hS hL =>
      have hwL := hiL.w
      let hop := hA (fun _ => none) (fun _ _ _ => rfl)
      let hms := mstep_op (C := C) hc₁ hw₀ (hg₁ ▸ live_of hg) hct
        (by rcases hrun with ⟨c, r, hr⟩; exact .weakCas hr)
        hwL.csize
      have ho : ¬ Owes exp := fun ho => by unfold Owes at ho; omega
      have hn : LeaveOk exp new := by
        have := hw.2
        unfold LeaveOk
        rw [hnew, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
        simp; omega
      ⟨fun hv _ hh _ _hR => (h k hk G₁ m' (hop.current.trans hc₁)).1
          ((hC.afterLeave hcx (fun h => absurd h ho) hgo hg₁ hg hU hwL hY (hms (.inr ⟨_, _, hh⟩)) hA
            hL hn hv hh).1 ho),
       fun j b hj hv hfl _ hh _hR => (h k hk G₁ m' (hop.current.trans hc₁)).2 b
          ((hC.wInv _ _ _ hU).lok (by rw [hg₁]; exact hg) hj hv hfl)
          (hC.afterReadC (.inl rfl) hg₁ (live_of hg) hU hwL hY (hms (.inl hh)) hA hL hh)⟩

/-! ## The steps of a thread on its own part -/

/-- The invariant reconstruction shared by ordinary and cur-aware caller-part steps (`g` out
of the lock's code or holding it): both words keep their writes (`Inv.other`: the places stay),
and the rest is the producer's actual framed resource. -/
private theorem liftPartPost (hC : L.Fits (C.prim L) P U ok) {rY r' : Res} {m' : Mem}
    (hgo : L.ph g = .out ∨ L.ph g = .holds) (hc : m.current = t)
    (hU : U (upd G t g) (rsum (C.S.cellsR m) rY) m)
    (hL : L.Inv (upd G t g) (rsum (C.S.cellsR m) rY) m)
    (hY : ∀ l, C.S.In l → rY.heap l = none)
    (hs : FStepIn (rsum (L.wordR m) (rsum (C.S.cellsR m) rY)).owned m m'
      ((rsum (L.wordR m) (rsum (C.S.cellsR m) rY)).shared.inter
        (rsum (L.part g) (L.held g)).shared))
    (hcW : ∀ l, C.S.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm)
    (hw' : C.S.Ok m' (fun u => C.Live L (upd G t g u))) (hhS : C.S.hist m' = C.S.hist m)
    (hL' : L.Inv (upd G t (L.setPart g r')) (rsum (C.S.cellsR m') rY) m') :
    C.Ep.hist m' = C.Ep.hist m ∧ P.inv (upd G t (L.setPart g r')) m' := by
  -- the epoch's cells are in `rY`; they stay
  obtain ⟨hwE, rY', hrX, hY'⟩ := (hC.wRest (.inr rfl)) _ _ _ hU
  have hcE : ∀ l, C.Ep.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm := by
    intro l hl
    have hS0 : ∀ m₀ : Mem, (C.S.cellsR m₀).heap l = none := fun _ => cellsAt_none (ep_notS hl)
    cases e : m.heap l with
    | none => exact absurd e (hwE.cellIn hl)
    | some c =>
      have hYl : rY.heap l = some ⟨c, none⟩ := by
        have := congrArg (fun r : Res => r.heap l) hrX
        simpa [FHeap.union_apply, hS0, Word.cellsR, cellsAt_of hl, e, hY' l hl] using this
      rw [hL'.restCell (fc := ⟨c, none⟩) (by simp [FHeap.union_apply, hS0, hYl])]; rfl
  have hwF : ∀ l, C.Ep.In l →
      (rsum (L.wordR m) (rsum (C.S.cellsR m) rY)).heap.erase l ≠ none := fun l hl => by
    have := cellsAt_some hl (hwE.cellIn hl) (m := m)
    rw [hrX]
    simp only [FHeap.erase, FHeap.union_apply, ne_eq, Option.map_eq_none_iff,
      Option.or_eq_none_iff, not_and]
    intro _ h; exact absurd h this
  have hhE := Word.hist_fstep hwE hs.cells hwF hcE
  have hI' : C.Inv L (upd G t (L.setPart g r')) m' := by
    have := (hC.wInv _ _ _ hU).other (t := t) (g' := L.setPart g r')
      (by rw [upd_self, hC.ph_part]) (fun _ => by rw [upd_self, L.ph_setPart])
      (fun _ h => by rw [L.ph_setPart]; rwa [upd_self] at h)
      (fun h => by rw [upd_self] at h; exact (hC.role_part true _ _).mpr h) hhS hhE
      (hwE.key_of_addrs hs.addrs) (hL.w.blk.key_of_addrs hs.addrs)
      (by rw [hs.waiters]) (fun w hw _ => .inl (by rw [hs.waiters] at hw; exact hw))
      (fun _ _ _ hw => by rw [hs.woken]; exact hw) (by rw [hs.threads]; exact Nat.le_refl _)
      hs.clock
    rwa [upd_upd] at this
  have hU' := hC.wOwn (G := upd G t g) (t := t) (r := r') (.inl rfl)
    (by rw [upd_self]; exact hgo) hU hL hY hc (by rw [upd_self]; exact hs) hcW hw' hhS
    (by rw [upd_self, upd_upd]; exact hL') (by rw [upd_self, upd_upd]; exact hI')
  rw [upd_self, upd_upd] at hU'
  exact ⟨hhE, (hC.inv _ _).mpr ⟨_, hL', hU'⟩⟩

/-- **A step of a thread on its own part** in the condition's code (`g`, out of the lock's code
or holding the lock; a stack block: `allocStack`, its stores and loads, `free`), with a thread
triple: its part becomes the triple's post (`FLock.setPart`; `Fits.wOwn`), and both words keep
their writes (`Inv.other`: its places stay). -/
theorem wp_liftPart (hC : L.Fits (C.prim L) P U ok) {α : Type} {x : MemM α}
    {Pa : FAssn} {Qa : α → FAssn} {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (hgo : L.ph g = .out ∨ L.ph g = .holds) (hi : P.inv (upd G t g) m) (hc : m.current = t)
    (htt : FTTriple Pa x Qa) (hp : Pa (L.part g))
    (h : ∀ a m' r', (x.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      C.S.hist m' = C.S.hist m → C.Ep.hist m' = C.Ep.hist m →
      P.inv (upd G t (L.setPart g r')) m' → Q a G m' n)
    (hret : P.Partial ∨ FTTReturns Pa x := by
      first
        | exact .inl (.inl rfl)
        | exact .inl (.inr rfl)
        | assumption
        | exact .inl (by assumption)
        | exact .inl (.inr (by assumption))
        | exact .inl (.inl (by assumption))) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n :=
  FLock.wp_liftPartW hC (hC.wRest (.inl rfl)) hgo hi hc htt hp
    (fun a m' r' rY hr hq hc' hU hL hY hs hcW hw' hhS hL' => by
      obtain ⟨hhE, hi'⟩ := liftPartPost hC hgo hc hU hL hY hs hcW hw' hhS hL'
      exact h a m' r' hr hq hc' hhS hhE hi') hret

/-- A caller-part step that temporarily receives `cur t`, through the shared actual-rest
word lift and the same condition invariant reconstruction. The complete held/rest frame stays. -/
theorem wp_liftPartCur (hC : L.Fits (C.prim L) P U ok) {α : Type} {x : MemM α}
    {Pa : FAssn} {Qa : α → FAssn} {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (hgo : L.ph g = .out ∨ L.ph g = .holds) (hi : P.inv (upd G t g) m) (hc : m.current = t)
    (htt : FTTriple (Pa ⋆ cur t) x (fun a => Qa a ⋆ cur t)) (hp : Pa (L.part g))
    (h : ∀ a m' r', (x.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      C.S.hist m' = C.S.hist m → C.Ep.hist m' = C.Ep.hist m →
      P.inv (upd G t (L.setPart g r')) m' → Q a G m' n)
    (hret : P.Partial ∨ FTTReturns (Pa ⋆ cur t) x := by
      first
        | exact .inl (.inl rfl)
        | exact .inl (.inr rfl)
        | assumption
        | exact .inl (by assumption)
        | exact .inl (.inr (by assumption))
        | exact .inl (.inl (by assumption))) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n :=
  FLock.wp_liftPartWCur hC (hC.wRest (.inl rfl)) hgo hi hc htt hp
    (fun a m' r' rY hr hq hc' hU hL hY hs hcW hw' hhS hL' => by
      obtain ⟨hhE, hi'⟩ := liftPartPost hC hgo hc hU hL hY hs hcW hw' hhS hL'
      exact h a m' r' hr hq hc' hhS hhE hi') hret

/-- `wp_liftPart` for a step of generated code (`liftM`). -/
theorem wp_liftPartM (hC : L.Fits (C.prim L) P U ok) {α : Type} {x : MemM α}
    {Pa : FAssn} {Qa : α → FAssn} {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hgo : L.ph g = .out ∨ L.ph g = .holds) (hi : P.inv (upd G t g) m) (hc : m.current = t)
    (htt : FTTriple Pa x Qa) (hp : Pa (L.part g))
    (h : ∀ a m' r', (x.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      C.S.hist m' = C.S.hist m → C.Ep.hist m' = C.Ep.hist m →
      P.inv (upd G t (L.setPart g r')) m' → Q (a, s) G m' n)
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
  exact WP.bind (wp_liftPart hC hgo hi hc htt hp (fun a m' r' hr hq hc' hS hE hi' =>
    WP.pure' (h a m' r' hr hq hc' hS hE hi')) hret)

/-- The cur-aware caller-part rule for generated `liftM`, with cur removed before its post. -/
theorem wp_liftPartCurM (hC : L.Fits (C.prim L) P U ok) {α : Type} {x : MemM α}
    {Pa : FAssn} {Qa : α → FAssn} {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hgo : L.ph g = .out ∨ L.ph g = .holds) (hi : P.inv (upd G t g) m) (hc : m.current = t)
    (htt : FTTriple (Pa ⋆ cur t) x (fun a => Qa a ⋆ cur t)) (hp : Pa (L.part g))
    (h : ∀ a m' r', (x.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      C.S.hist m' = C.S.hist m → C.Ep.hist m' = C.Ep.hist m →
      P.inv (upd G t (L.setPart g r')) m' → Q (a, s) G m' n)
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
  exact WP.bind (wp_liftPartCur hC hgo hi hc htt hp (fun a m' r' hr hq hc' hS hE hi' =>
    WP.pure' (h a m' r' hr hq hc' hS hE hi')) hret)

end FCond

/-- **A condition implementation** in generated code: `wait(cond, io, mutex)`,
`signal(cond, io)` and `broadcast(cond, io)` with the rules that a client uses, for every protocol
that keeps the condition next to its mutex (`C.Fits L P U ok`, with the window; the mutex's
contended value `c`) and counts no turns. Any number of threads may wait, signal and broadcast.

- `wait_wp`: the mutex's holder, out of the condition's code, that waits returns holding the
  mutex again (after it took a signal). Fewer than `65535` waiters are registered at its entry
  (`hroom`, as `Fits.enterEn`: the state's `u16` count), the client's rest allows its entry
  (`hent`), and the client shows that its sleep is not a deadlock when no signal is pending and
  no signaller is in its signal code (`sl`, `inc`, `wk`; `hlive`); otherwise the library shows it from the count
  (`Inv.noDeadlock`). The waiter is the running thread (`m.current = t`), the same premise and
  reason as `MutexImpl.unlock_wp`: the waiter holds the mutex, which only the running thread can
  (Zig's `Thread.mutexOwnerCheck`), and every client has the fact from its previous step (the
  lock's post). `Thread.Condition.wait` (0.15.2) needs it: it allocates its deadline block, a
  memory step with no stop before it, first. The implementation proves its actual
  caller-resource admission (`wait_pre`/`wait_post`): deadline blocks may use owned stack
  budgets and room, or a concrete Plain specialization (`wait_plain_pre`/`wait_plain_post`,
  `docs/sep-full-state.md` §Plain mode). Unmetered tick resources alone do not supply stack
  room.
- `signal_wp`: a thread out of the condition's code, outside or holding the mutex, that may
  signal, returns with its exact caller part (`signal_pre`/`signal_post`) and held resource,
  and the history post `FCond.SigPost` of the call's writes and clock: the call's state writes
  are a prefix of the return's, and a write `k` at or after every state write that happened
  before the call has no registered waiter without a signal (`waiters ≤ signals`), or is a post
  (`signals` rose). A client with one waiter reads "the waiter is signalled" from it and its own
  history fact (`FCond.SigPost.one`, maintainer decision 6625654179). The proof carries the
  call's writes and clock in the signaller's place (decision B', PR #599 comment 6633467470).
  Its caller part needs a positive unmetered fragment (each implementation's wake loop ticks);
  every implementation admits such a part and returns it exactly (`signal_unmetered_pre`,
  `signal_unmetered_post`). The operations frame the complete held resource; no profile is
  assumed closed under adding or removing resources.
- `broadcast_wp`: as `signal_wp` (same callers, caller parts and unmetered fragment), with the
  history post `all = true`: the write `k` at or after the call's floor is served (`waiters ≤
  signals`), never only a post. Every registered waiter whose registration happened before the
  call has its signal: a client with any number of waiters none of which registers after a write
  the call saw reads `signals = waiters` at the return from it (`FCond.SigPost.sated`; for a
  `signal`, at most the waiters at that write less one are without a signal,
  `FCond.SigPost.unserved`). std's broadcast posts `waiters - signals` and wakes as many
  (`PostOk`, `Inv.wake`); `Io.Condition.broadcast` (0.16.0, 0.17.1), `Thread.Condition.broadcast`
  (`FutexImpl.wake(.all)`, 0.15.2).

The primary fields (`wait_wp_resource`, `signal_wp_resource`, `broadcast_wp_resource`) state
caller parts the same way as the mutex and event (`LockRules`, "Caller parts of composite
operations"); `CondImpl.wait_wp` (a Plain caller), `CondImpl.signal_wp` and
`CondImpl.broadcast_wp` (a positive unmetered fragment) are derived. Actual
code proves payment at each reachable tick/retry and its native/stack obligations through the
existing Full rules. -/
structure CondImpl (Tgt : Type) (ι : Type := Io) where
  wait : Ptr → ι → Ptr → ConcM Tgt Unit
  signal : Ptr → ι → ConcM Tgt Unit
  broadcast : Ptr → ι → ConcM Tgt Unit
  /-- The contended value of the mutex that `wait` unlocks and locks. -/
  c : Nat
  /-- What the memory must hold for this code to run with an `Io` value, the mutex's environment
  included (`LockRules`, "The environment of an implementation"). -/
  env : ι → FAssn := fun _ => FAssn.emp
  env_persistent : ∀ io, Persistent (env io) := by intro _; exact Persistent.emp
  wait_pre : ThreadId → FAssn
  wait_post : ThreadId → Res → FAssn
  wait_plain_pre : ∀ (t : ThreadId) (r : Res), r.Plain → wait_pre t r
  wait_plain_post : ∀ (t : ThreadId) (r r' : Res), r.Plain → wait_post t r r' → r' = r
  signal_pre : ThreadId → FAssn
  signal_post : ThreadId → Res → FAssn
  /-- A caller part with a positive unmetered fragment admits `signal` (the minimal resource
  of an emitted wake loop that ticks). -/
  signal_unmetered_pre : ∀ (t : ThreadId) (r : Res), 0 < r.gh.ac.frag .unmetered →
    signal_pre t r
  /-- `signal` returns such a caller part exactly. -/
  signal_unmetered_post : ∀ (t : ThreadId) (r r' : Res), 0 < r.gh.ac.frag .unmetered →
    signal_post t r r' → r' = r
  broadcast_pre : ThreadId → FAssn
  broadcast_post : ThreadId → Res → FAssn
  /-- A caller part with a positive unmetered fragment admits `broadcast` (as `signal`). -/
  broadcast_unmetered_pre : ∀ (t : ThreadId) (r : Res), 0 < r.gh.ac.frag .unmetered →
    broadcast_pre t r
  /-- `broadcast` returns such a caller part exactly. -/
  broadcast_unmetered_post : ∀ (t : ThreadId) (r r' : Res), 0 < r.gh.ac.frag .unmetered →
    broadcast_post t r r' → r' = r
  wait_wp_resource : ∀ {γ : Type} {L : FLock γ} {C : FCond γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}, C.Fits L P U ok →
    P.cost = none → ∀ {p q : Ptr}, p = C.S.ptr → q = L.ptr → L.c = c →
    ∀ (t : ThreadId) (g : γ), C.ph g = .out → L.ph g = .holds → ok g →
    ∀ (io : ι), P.Gives (env io) → ∀ (G : ThreadId → γ) (m : Mem) (d : Nat),
    (∀ T, (∀ u, T ≤ u → C.ph (upd G t g u) = .out) → C.nreg (upd G t g) T < 65535) →
    (∀ rX, U (upd G t g) rX m → C.Inv L (upd G t (C.set g .en)) m →
      U (upd G t (C.set g .en)) rX m) →
    (∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) → L.ph (G₁ t) = .away →
      P.inv G₁ m₁ → FCond.sOf (C.lastS m₁) = 0 → (∀ v, (C.ph (G₁ v)).sig = false) →
      P.Live t G₁ m₁) →
    wait_pre t (L.part g) → P.inv (upd G t g) m → m.current = t →
    P.WP t (wait p io q) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ r' rL, wait_post t (L.part g) r' ∧
        P.inv (upd G' t (L.set (L.setPart g r') .holds rL)) m') G m d
  signal_wp_resource : ∀ {γ : Type} {L : FLock γ} {C : FCond γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}, C.Fits L P U ok →
    P.cost = none → ∀ {p : Ptr}, p = C.S.ptr → ∀ (t : ThreadId) (g : γ), C.ph g = .out →
    (L.ph g = .out ∨ L.ph g = .holds) → C.sx g →
    ∀ (io : ι), P.Gives (env io) → ∀ (G : ThreadId → γ) (m : Mem) (d : Nat),
    signal_pre t (L.part g) → P.inv (upd G t g) m →
    P.WP t (signal p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ r', signal_post t (L.part g) r' ∧ P.inv (upd G' t (L.setPart g r')) m' ∧
        C.SigPost (C.S.hist m) (m.clocks[t]!) false m') G m d
  broadcast_wp_resource : ∀ {γ : Type} {L : FLock γ} {C : FCond γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}, C.Fits L P U ok →
    P.cost = none → ∀ {p : Ptr}, p = C.S.ptr → ∀ (t : ThreadId) (g : γ), C.ph g = .out →
    (L.ph g = .out ∨ L.ph g = .holds) → C.sx g →
    ∀ (io : ι), P.Gives (env io) → ∀ (G : ThreadId → γ) (m : Mem) (d : Nat),
    broadcast_pre t (L.part g) → P.inv (upd G t g) m →
    P.WP t (broadcast p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ r', broadcast_post t (L.part g) r' ∧ P.inv (upd G' t (L.setPart g r')) m' ∧
        C.SigPost (C.S.hist m) (m.clocks[t]!) true m') G m d

namespace CondImpl

/-- The exact-part wait rule for a concrete Plain caller. Stackful intermediate parts remain
genuine; only the proved endpoint compatibility is used here. -/
theorem wait_wp (I : CondImpl Tgt ι) {γ : Type} {L : FLock γ} {C : FCond γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}
    (hC : C.Fits L P U ok) (hcost : P.cost = none) {p q : Ptr}
    (hp : p = C.S.ptr) (hq : q = L.ptr) (hmc : L.c = I.c)
    (t : ThreadId) (g : γ) (hg : C.ph g = .out) (hgo : L.ph g = .holds) (hok : ok g)
    (io : ι) (hgv : P.Gives (I.env io)) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hroom : ∀ T, (∀ u, T ≤ u → C.ph (upd G t g u) = .out) → C.nreg (upd G t g) T < 65535)
    (hent : ∀ rX, U (upd G t g) rX m → C.Inv L (upd G t (C.set g .en)) m →
      U (upd G t (C.set g .en)) rX m)
    (hlive : ∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) → L.ph (G₁ t) = .away →
      P.inv G₁ m₁ → FCond.sOf (C.lastS m₁) = 0 → (∀ v, (C.ph (G₁ v)).sig = false) →
      P.Live t G₁ m₁)
    (hplain : (L.part g).Plain) (hi : P.inv (upd G t g) m) (hc : m.current = t) :
    P.WP t (I.wait p io q) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d := by
  refine WP.mono ?_ (I.wait_wp_resource hC hcost hp hq hmc t g hg hgo hok io hgv G m d
    hroom hent hlive (I.wait_plain_pre t (L.part g) hplain) hi hc)
  rintro _ G' m' d' ⟨hd, hc', r', rL, hr, hi'⟩
  have he := I.wait_plain_post t (L.part g) r' hplain hr
  subst r'
  exact ⟨hd, hc', rL, by simpa only [L.setPart_self] using hi'⟩

/-- The exact-part signal rule for a caller part with a positive unmetered fragment: the
implementation returns that part exactly (`signal_unmetered_post`). -/
theorem signal_wp (I : CondImpl Tgt ι) {γ : Type} {L : FLock γ} {C : FCond γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}
    (hC : C.Fits L P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = C.S.ptr)
    (t : ThreadId) (g : γ) (hg : C.ph g = .out) (hgo : L.ph g = .out ∨ L.ph g = .holds)
    (hsx : C.sx g) (io : ι) (hgv : P.Gives (I.env io)) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hu : 0 < (L.part g).gh.ac.frag .unmetered) (hi : P.inv (upd G t g) m) :
    P.WP t (I.signal p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧ P.inv (upd G' t g) m' ∧
      C.SigPost (C.S.hist m) (m.clocks[t]!) false m') G m d := by
  refine WP.mono ?_ (I.signal_wp_resource hC hcost hp t g hg hgo hsx io hgv G m d
    (I.signal_unmetered_pre t (L.part g) hu) hi)
  rintro _ G' m' d' ⟨hd, hc, r', hr, hi', hsig⟩
  have he := I.signal_unmetered_post t (L.part g) r' hu hr
  subst r'
  exact ⟨hd, hc, by simpa only [L.setPart_self] using hi', hsig⟩

/-- The exact-part broadcast rule for a caller part with a positive unmetered fragment: the
implementation returns that part exactly (`broadcast_unmetered_post`), with the history post
`all = true` (every write at or after the call's floor is served; `SigPost.mono` gives the
`signal` one). -/
theorem broadcast_wp (I : CondImpl Tgt ι) {γ : Type} {L : FLock γ} {C : FCond γ}
    {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}
    (hC : C.Fits L P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = C.S.ptr)
    (t : ThreadId) (g : γ) (hg : C.ph g = .out) (hgo : L.ph g = .out ∨ L.ph g = .holds)
    (hsx : C.sx g) (io : ι) (hgv : P.Gives (I.env io)) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hu : 0 < (L.part g).gh.ac.frag .unmetered) (hi : P.inv (upd G t g) m) :
    P.WP t (I.broadcast p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      P.inv (upd G' t g) m' ∧ C.SigPost (C.S.hist m) (m.clocks[t]!) true m') G m d := by
  refine WP.mono ?_ (I.broadcast_wp_resource hC hcost hp t g hg hgo hsx io hgv G m d
    (I.broadcast_unmetered_pre t (L.part g) hu) hi)
  rintro _ G' m' d' ⟨hd, hc, r', hr, hi', hsig⟩
  have he := I.broadcast_unmetered_post t (L.part g) r' hu hr
  subst r'
  exact ⟨hd, hc, by simpa only [L.setPart_self] using hi', hsig⟩

end CondImpl

/-- **A condition whose wait can be canceled** (`CondImpl` with one operation more; std's
`Io.Condition` of 0.17.1). A condition without it is one whose wait no request ends
(`CondImpl.uncanceled`): `Thread.Condition`. 0.16.0's cancelable wait does not keep the condition's
invariant (register C14).

`wait_cancelable` is as `wait` for its caller (`CondImpl`, `wait_wp`; the same premises and caller
parts), whose wait may be canceled (`FCond.cx`). It returns with the mutex held again and the waiter
out of the condition's code in both cases:
- `ok`: as after `wait`;
- `error.Canceled`: only when a cancelation request of the waiter was pending while it was
  registered (`Pending`). It took its registration back. A signal that it may have been woken for
  goes on to another waiter: the waiter signals for it, so it may signal (`sx`), or it is the only
  waiter in every state that the client's rest allows.

It says nothing about when a request is delivered.

The implementation may read state of its own to find the requests. The client shows that this state is
as the wait needs it (`Ready`, as `IoFutexImpl.Ready`) while the waiter is registered with the part
that it called with. -/
structure CondCancelImpl (Tgt : Type) (ι : Type := Io) extends CondImpl Tgt ι where
  waitCancelable : Ptr → ι → Ptr → ConcM Tgt (Except ErrName Unit)
  /-- What the memory must hold for `waitCancelable` to run with an `Io` value. -/
  cancelEnv : ι → FAssn := fun _ => FAssn.emp
  cancelEnv_persistent : ∀ io, Persistent (cancelEnv io) := by intro _; exact Persistent.emp
  /-- Thread `t` has a pending cancelation request in `m`. -/
  Pending : ThreadId → Mem → Prop
  /-- The implementation's state for a cancelable futex wait of thread `t` with the part `r` is as the
  wait needs it. -/
  Ready : ThreadId → Res → Mem → Prop
  wait_cancelable_wp_resource : ∀ {γ : Type} {L : FLock γ} {C : FCond γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}, C.Fits L P U ok →
    P.cost = none → ∀ {p q : Ptr}, p = C.S.ptr → q = L.ptr → L.c = c →
    ∀ (t : ThreadId) (g : γ), C.ph g = .out → L.ph g = .holds → ok g → C.cx g →
    (C.sx g ∨ ∀ G₁ rX m₁, U G₁ rX m₁ → (C.ph (G₁ t)).isReg = true →
      FCond.wOf (C.lastS m₁) ≤ 1) →
    ∀ (io : ι), P.Gives (cancelEnv io) → ∀ (G : ThreadId → γ) (m : Mem) (d : Nat),
    (∀ T, (∀ u, T ≤ u → C.ph (upd G t g u) = .out) → C.nreg (upd G t g) T < 65535) →
    (∀ rX, U (upd G t g) rX m → C.Inv L (upd G t (C.set g .en)) m →
      U (upd G t (C.set g .en)) rX m) →
    (∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) → L.ph (G₁ t) = .away →
      P.inv G₁ m₁ → FCond.sOf (C.lastS m₁) = 0 → (∀ v, (C.ph (G₁ v)).sig = false) →
      P.Live t G₁ m₁) →
    (∀ G₁ m₁, (C.ph (G₁ t)).isReg = true → L.part (G₁ t) = L.part g → m₁.current = t →
      P.inv G₁ m₁ → Ready t (L.part g) m₁) →
    wait_pre t (L.part g) → P.inv (upd G t g) m → m.current = t →
    P.WP t (waitCancelable p io q) (fun r G' m' d' => d' < d ∧ m'.current = t ∧
      (r = .ok () ∨ r = .error "Canceled" ∧ ∃ G₀ m₀, P.inv G₀ m₀ ∧
        (C.ph (G₀ t)).isReg = true ∧ Pending t m₀) ∧
      ∃ r' rL, wait_post t (L.part g) r' ∧
        P.inv (upd G' t (L.set (L.setPart g r') .holds rL)) m') G m d

/-- The exact-part rule of the cancelable wait for a concrete Plain caller (as
`CondImpl.wait_wp`). -/
theorem CondCancelImpl.wait_cancelable_wp (I : CondCancelImpl Tgt ι) {γ : Type} {L : FLock γ}
    {C : FCond γ} {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}
    (hC : C.Fits L P U ok) (hcost : P.cost = none) {p q : Ptr}
    (hp : p = C.S.ptr) (hq : q = L.ptr) (hmc : L.c = I.c)
    (t : ThreadId) (g : γ) (hg : C.ph g = .out) (hgo : L.ph g = .holds) (hok : ok g) (hcx : C.cx g)
    (hsx : C.sx g ∨ ∀ G₁ rX m₁, U G₁ rX m₁ → (C.ph (G₁ t)).isReg = true →
      FCond.wOf (C.lastS m₁) ≤ 1)
    (io : ι) (hgv : P.Gives (I.cancelEnv io)) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hroom : ∀ T, (∀ u, T ≤ u → C.ph (upd G t g u) = .out) → C.nreg (upd G t g) T < 65535)
    (hent : ∀ rX, U (upd G t g) rX m → C.Inv L (upd G t (C.set g .en)) m →
      U (upd G t (C.set g .en)) rX m)
    (hlive : ∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) → L.ph (G₁ t) = .away →
      P.inv G₁ m₁ → FCond.sOf (C.lastS m₁) = 0 → (∀ v, (C.ph (G₁ v)).sig = false) →
      P.Live t G₁ m₁)
    (hrdy : ∀ G₁ m₁, (C.ph (G₁ t)).isReg = true → L.part (G₁ t) = L.part g → m₁.current = t →
      P.inv G₁ m₁ → I.Ready t (L.part g) m₁)
    (hplain : (L.part g).Plain) (hi : P.inv (upd G t g) m) (hc : m.current = t) :
    P.WP t (I.waitCancelable p io q) (fun r G' m' d' => d' < d ∧ m'.current = t ∧
      (r = .ok () ∨ r = .error "Canceled" ∧ ∃ G₀ m₀, P.inv G₀ m₀ ∧
        (C.ph (G₀ t)).isReg = true ∧ I.Pending t m₀) ∧
      ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d := by
  refine WP.mono ?_ (I.wait_cancelable_wp_resource hC hcost hp hq hmc t g hg hgo hok hcx hsx io hgv
    G m d hroom hent hlive hrdy (I.wait_plain_pre t (L.part g) hplain) hi hc)
  rintro r G' m' d' ⟨hd, hc', hr, r', rL, hr', hi'⟩
  have he := I.wait_plain_post t (L.part g) r' hplain hr'
  subst r'
  exact ⟨hd, hc', hr, rL, by simpa only [L.setPart_self] using hi'⟩

/-- **A condition whose wait cannot be canceled**, as a `CondCancelImpl`: no request is ever pending
(`Pending`), and the cancelable wait is `wait`, which returns `ok`. So `Thread.Condition` can have a
wait with a timeout (`CondTimedImpl`) too. -/
def CondImpl.uncanceled (I : CondImpl Tgt ι) : CondCancelImpl Tgt ι where
  toCondImpl := I
  waitCancelable p io q := do I.wait p io q; pure (.ok ())
  cancelEnv := I.env
  cancelEnv_persistent := I.env_persistent
  Pending _ _ := False
  Ready _ _ _ := True
  wait_cancelable_wp_resource hC hcost _ _ hp hq hc t g hgx hgh hok _ _ io hgv G m d hroom hent hlive
      _ hpre hi hcur :=
    Proto.WP.bind (Proto.WP.mono (fun _ _ _ _ ⟨hd, hc', hr⟩ => Proto.WP.pure' ⟨hd, hc', .inl rfl, hr⟩)
      (I.wait_wp_resource hC hcost hp hq hc t g hgx hgh hok io hgv G m d hroom hent hlive hpre hi hcur))

/-- **A condition with a wait that can time out** (`CondCancelImpl` with one operation more; std's
`Io.Condition` of 0.17.1 and `Thread.Condition` of 0.14.1 and 0.15.2). `T` is the type of the timeouts.
`Ok to` says that the wait's arithmetic with `to` does not overflow, and `Expired to` what the clock's
own contract says when the wait reports a timeout; both are parameters, so a client's statement names
them.

`waitTimeout` is as `waitCancelable` for its caller, with a third outcome. In every outcome the
mutex is held again and the waiter is out of the condition's code:
- `ok`: as after `wait`. The caller rechecks its predicate, as after every wait;
- `error.Canceled`: as for `waitCancelable`;
- `error.Timeout`: `Expired to`. The waiter took its registration back and owes no signal: one that
  it may have been woken for went on to another waiter. It may also have absorbed a signal that no
  other waiter needed, so the caller rechecks its predicate here too: a timeout does not say that
  nobody signaled.

A caller must not read more into the outcomes: nothing says when, or whether, a timeout comes.

- The wait reads a clock while the caller holds the mutex and while it is registered. The clock's
  own state (`clock io`) is a piece of the caller's part, next to a rest `rF` with the plain mode;
  the wait returns that piece, changed. So only the thread that has the clock's state can wait with
  a timeout, unless that state is empty or shared knowledge.
- A clock read may stop, and other threads run before the waiter registers. So the caller shows
  that there is room (`FCond.Inv`: the state's `u16` count) and that its rest allows the entry in
  every later memory of its invariant in which it stands at its place, not only at the call.
- The sleep is no deadlock when the timeout can end it, so the client owes the liveness argument
  only for a timeout that never expires (`¬ Expired to`). -/
structure CondTimedImpl (Tgt : Type) (ι : Type := Io) {T : Type} (Ok Expired : T → Prop)
    extends CondCancelImpl Tgt ι where
  waitTimeout : Ptr → ι → Ptr → T → ConcM Tgt (Except ErrName Unit)
  /-- What the memory must hold for `waitTimeout` to run with an `Io` value. -/
  timedEnv : ι → FAssn := fun _ => FAssn.emp
  timedEnv_persistent : ∀ io, Persistent (timedEnv io) := by intro _; exact Persistent.emp
  /-- The state of the clock that the wait reads. -/
  clock : ι → FAssn
  wait_timeout_wp_resource : ∀ {γ : Type} {L : FLock γ} {C : FCond γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}, C.Fits L P U ok →
    P.cost = none → ∀ {p q : Ptr}, p = C.S.ptr → q = L.ptr → L.c = c →
    ∀ (t : ThreadId) (g : γ), C.ph g = .out → L.ph g = .holds → ok g → C.cx g →
    (C.sx g ∨ ∀ G₁ rX m₁, U G₁ rX m₁ → (C.ph (G₁ t)).isReg = true →
      FCond.wOf (C.lastS m₁) ≤ 1) →
    ∀ (io : ι), P.Gives (timedEnv io) → ∀ (to : T), Ok to →
    ∀ (G : ThreadId → γ) (m : Mem) (d : Nat) (rR rF : Res),
    clock io rR → rF.Plain → FHeap.Disjoint rR.heap rF.heap → L.part g = rsum rR rF →
    (∀ G₁ m₁ rR', clock io rR' → FHeap.Disjoint rR'.heap rF.heap →
      P.inv (upd G₁ t (L.setPart g (rsum rR' rF))) m₁ →
      ∀ T, (∀ u, T ≤ u → C.ph (upd G₁ t (L.setPart g (rsum rR' rF)) u) = .out) →
        C.nreg (upd G₁ t (L.setPart g (rsum rR' rF))) T < 65535) →
    (∀ G₁ m₁ rR', clock io rR' → FHeap.Disjoint rR'.heap rF.heap →
      P.inv (upd G₁ t (L.setPart g (rsum rR' rF))) m₁ →
      ∀ rX, U (upd G₁ t (L.setPart g (rsum rR' rF))) rX m₁ →
      C.Inv L (upd G₁ t (C.set (L.setPart g (rsum rR' rF)) .en)) m₁ →
      U (upd G₁ t (C.set (L.setPart g (rsum rR' rF)) .en)) rX m₁) →
    (¬ Expired to → ∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) →
      L.ph (G₁ t) = .away → P.inv G₁ m₁ → FCond.sOf (C.lastS m₁) = 0 →
      (∀ v, (C.ph (G₁ v)).sig = false) → P.Live t G₁ m₁) →
    (∀ G₁ m₁ rR', clock io rR' → FHeap.Disjoint rR'.heap rF.heap →
      (C.ph (G₁ t)).isReg = true → L.part (G₁ t) = rsum rR' rF → m₁.current = t →
      P.inv G₁ m₁ → Ready t (rsum rR' rF) m₁) →
    P.inv (upd G t g) m → m.current = t →
    P.WP t (waitTimeout p io q to) (fun r G' m' d' => d' < d ∧ m'.current = t ∧
      (r = .ok () ∨ (r = .error "Canceled" ∧ ∃ G₀ m₀, P.inv G₀ m₀ ∧
        (C.ph (G₀ t)).isReg = true ∧ Pending t m₀) ∨ r = .error "Timeout" ∧ Expired to) ∧
      ∃ rR' rL, clock io rR' ∧ FHeap.Disjoint rR'.heap rF.heap ∧
        P.inv (upd G' t (L.set (L.setPart g (rsum rR' rF)) .holds rL)) m') G m d

end Zig
