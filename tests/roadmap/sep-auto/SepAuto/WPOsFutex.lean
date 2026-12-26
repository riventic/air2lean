import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Sync.LockRules
import ZigLean.Sep.Sync.Event

/-!
# `fsym` on the OS futex rows at a lock's word (premises OSF-01, OSF-02)

The calls of std's `Thread.Futex.wait`/`wake` (0.14.1, 0.15.2) into the OS rows, as the translated
code makes them (`ZigLean/Sep/Os/OsFutex.lean`): `futex_4arg(WAIT | PRIVATE, c, null)` and
`futex_3arg(WAKE | PRIVATE, n)` on Linux, `__ulock_wait2(COMPARE_AND_WAIT | NO_ERRNO, c, 0, 0)` and
`__ulock_wake(COMPARE_AND_WAIT | NO_ERRNO | WAKE_ALL, 0)` on macOS, at the word of a lock, for
every protocol that has the lock (`FLock.Fits`), and at an event's word (`FEvent`, a word
protocol). The rows are the library's `@[fsym]` rules; the caller passes the lock's or the
event's rules at the OS wait and wake (`wp_osWait`, `wp_osWake`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FLock Zig.Os

namespace SepAuto.WPOsFutex

/-- Interrupt delivery keeps the clock cursor even when it consumes a pending signal. -/
example (m m' : Mem) (b : Bool) (h : (takeInterrupt.run m).run = some (.ok (b, m'))) :
    m.Aux m' := by
  obtain ⟨b, o, rfl, hc⟩ := takeInterrupt_os h
  exact Mem.Aux.osState (m := m.leaveSc b) hc

/-- Replacing the OS state by one that consumes a clock read is not a lock step. -/
example (m : Mem) : ¬ m.Aux { m with os := { m.os with clockReads := m.os.clockReads + 1 } } := by
  intro h
  exact Nat.succ_ne_self _ (Mem.env_eq_iff.mp h.env).2.2.1

variable {Tgt γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- Linux: the OS wait for `c` at the word, by a thread at `spin`: it goes on at `spin`, with the
return code of a wake, a mismatch or a signal (never `ETIMEDOUT`). A futex word holds its
states as integers (`L.c ≠ 1`; `c = 1` is `os_unfair_lock`'s opaque word, OSL-01). -/
theorem linux_wait (hP : L.Fits K P U ok) (hc1 : L.c ≠ 1) (hcost : P.cost = none) (t : ThreadId) (g : γ)
    (hg : L.ph g = .spin) (hok : ok g) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hi : P.inv (upd G t g) m) :
    P.WP t (Linux.futex_4arg L.ptr 0x80 (BitVec.ofNat 32 L.c) none)
      (fun r G' m' d' => (∃ w : WaitResult, w ≠ .timedOut ∧ r = Linux.waitCode w) ∧ d' < d ∧
        m'.current = t ∧ P.inv (upd G' t g) m') G m d := by
  -- (the rows' `hword` guard: the word fact, a closed Boolean fact of the list, is a hypothesis
  -- of the walk; so here and below)
  have := hP.hasWord hi (by rw [hg]; rfl)
  fsym [hP.wordAt hi, wp_osWait hP hc1 rfl hg hok hi]

set_option linter.unusedVariables false in
/-- Rejected: a closed Boolean fact about another word (`q`) is a hypothesis too, but not the
guard of the wait at the lock's word. -/
example (hP : L.Fits K P U ok) (hc1 : L.c ≠ 1) (hcost : P.cost = none) (t : ThreadId) (g : γ)
    (hg : L.ph g = .spin) (hok : ok g) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hi : P.inv (upd G t g) m) (q : Ptr) (hq : ∀ m : Mem, m.wordAt q = true) : True := by
  fail_if_success
    have : P.WP t (Linux.futex_4arg L.ptr 0x80 (BitVec.ofNat 32 L.c) none)
        (fun r G' m' d' => (∃ w : WaitResult, w ≠ .timedOut ∧ r = Linux.waitCode w) ∧ d' < d ∧
          m'.current = t ∧ P.inv (upd G' t g) m') G m d := by
      fsym [hq m, wp_osWait hP hc1 rfl hg hok hi]
      done
  trivial

/-- Linux: `unlock`'s wake of one waiter at the word (`futex_3arg(WAKE | PRIVATE, 1)`), by the
thread at `wake`: it goes on at `out`. -/
theorem linux_wake (hP : L.Fits K P U ok) (hcost : P.cost = none) (t : ThreadId) (g : γ)
    (hg : L.ph g = .wake) (hok : ok g) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hi : P.inv (upd G t g) m) :
    P.WP t (Linux.futex_3arg L.ptr 0x81 1)
      (fun _ G' m' d' => d' < d ∧ m'.current = t ∧ P.inv (upd G' t (L.set g .out rnil)) m')
      G m d := by
  have := hP.hasWord hi (by rw [hg]; rfl)
  fsym [hP.wordAt hi, wp_osWake hP (w := some (Linux.wakeLimit 1))
      (fun k hk => by cases hk; exact Linux.wakeLimit_pos 1) hg hok hi]

/-- macOS: the OS wait for `c` at the word, by a thread at `spin`: it goes on at `spin`. -/
theorem darwin_wait (hP : L.Fits K P U ok) (hc1 : L.c ≠ 1) (hcost : P.cost = none) (t : ThreadId)
    (g : γ) (hg : L.ph g = .spin) (hok : ok g) (hc : L.c < 2 ^ 32) (G : ThreadId → γ) (m : Mem)
    (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (Darwin.__ulock_wait2 0x01000001 (some L.ptr) (BitVec.ofNat 64 L.c) 0 0)
      (fun _ G' m' d' => d' < d ∧ m'.current = t ∧ P.inv (upd G' t g) m') G m d := by
  have he : (BitVec.ofNat 64 L.c).setWidth 32 = BitVec.ofNat 32 L.c := by
    apply BitVec.eq_of_toNat_eq; simp
  have := hP.hasWord hi (by rw [hg]; rfl)
  fsym [hP.wordAt hi, wp_osWait hP hc1 he hg hok hi, wp_ulockResult hP]

/-- macOS: `wake(p, n)` with `n > 1` sets `WAKE_ALL` (`__ulock_wake(… | WAKE_ALL, 0)`): by the
thread at `wake`, after the oracle's stop for the code's `live` (`wp_pick`), it goes on at `out`,
or after a spurious `EINTR` at `wake`. -/
theorem darwin_wakeAll (hP : L.Fits K P U ok) (hcost : P.cost = none) (t : ThreadId) (g : γ)
    (hg : L.ph g = .wake) (hok : ok g) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hi : P.inv (upd G t g) m) :
    P.WP t (Darwin.__ulock_wake 0x01000101 (some L.ptr) 0)
      (fun r G' m' d' => d' < d ∧ m'.current = t ∧
        (P.inv (upd G' t (L.set g .out rnil)) m' ∨
         r = negErrno32 Darwin.E.INTR ∧ P.inv (upd G' t g) m')) G m d := by
  have := hP.hasWord hi (by rw [hg]; rfl)
  fsym [hP.wordAt hi, wp_pick hP hi, wp_osWake hP (w := none) (fun k hk => by cases hk) hg hok,
    Darwin.wakeCode_none]

/-- Linux: an event's waiter at `w1` waits for `waiting` (1) at the event's word, by the word
protocol's OS wait (`FEvent.wp_osWait`, over `wp_wordOsWait`): it goes on at `w1`. -/
theorem event_wait (E : FEvent γ) (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    (t : ThreadId) (g : γ) (hg : E.ph g = .w1) (hgo : L.ph g = .out) (G : ThreadId → γ)
    (m : Mem) (hc : m.current = t) (d : Nat) (hi : P.inv (upd G t g) m)
    (hlive : E.SleepLive L P t g) :
    P.WP t (Linux.futex_4arg E.W.ptr 0x80 1 none)
      (fun _ G' m' d' => d' < d ∧ m'.current = t ∧ P.inv (upd G' t g) m') G m d := by
  -- the rule's term takes `hc`, which the walk substitutes away (ledger #current-thread-subst)
  fsym [hE.wordWordAt (hE.wRest rfl) hi, FEvent.wp_osWait hE rfl hg hgo hc hi hlive]

/-- macOS: an event's setter at `sw` wakes every waiter (`__ulock_wake(… | WAKE_ALL, 0)`,
`FEvent.wp_osWake`, over `wp_wordOsWake`), after the oracle's stop for the code's `live`
(`wp_pick`): the event is set and it is done (`sd`), or after a spurious `EINTR` it is still at
`sw`. -/
theorem event_wakeAll (E : FEvent γ) (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    (t : ThreadId) (g : γ) (hg : E.ph g = .sw) (hgo : L.ph g = .out) (G : ThreadId → γ)
    (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (Darwin.__ulock_wake 0x01000101 (some E.W.ptr) 0)
      (fun r G' m' d' => d' < d ∧ m'.current = t ∧
        ((E.OneShot → E.IsSet m') ∧ P.inv (upd G' t (E.set g .sd)) m' ∨
         r = negErrno32 Darwin.E.INTR ∧ P.inv (upd G' t g) m')) G m d := by
  fsym [hE.wordWordAt (hE.wRest rfl) hi, wp_pick hE hi, FEvent.wp_osWake hE (w := none) (fun k hk => by cases hk) hg (.inl hgo),
    Darwin.wakeCode_none]

/-- A retained address run (`ha`, `hal`) must not make the walker commit to the unaligned case
before checking the aligned rule's guard, the live word `hw`. The address and protocol are
arbitrary. -/
theorem aligned_wake_selection (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ)
    (m : Mem) (d : Nat) (p : Ptr) (a : Int)
    (ha : (Zig.ptrAddr p).run m = pure (a, m)) (hal : a % 4 = 0) (hw : m.wordAt p = true)
    (Q : BitVec 64 → (ThreadId → γ) → Mem → Nat → Prop)
    (h : P.WP t (Os.futexWake p false (some (Linux.wakeLimit 1)) false : ConcM Tgt (Option Nat))
      (fun r => Q (BitVec.ofNat 64 (r.getD 0))) G m d) :
    P.WP t (Linux.futex_3arg p 0x81 1) Q G m d := by
  fsym [h]

/-- The raw row's returned EINVAL keeps the complete state and costs no scheduling turn,
even at depth zero. This exercises the existing registered branch rule through fsym. -/
theorem unaligned_wake (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ) (m : Mem) (d : Nat) :
    P.WP t (Linux.futex_3arg ⟨none, 4097⟩ 0x81 1)
      (fun r G' m' d' => r = negErrno Linux.E.INVAL ∧ G' = G ∧ m' = m ∧ d' = d)
      G m d := by
  fsym

/-- The same returned-error branch for WAIT; all depths include zero without a vacuous
scheduled-success branch, and the complete state stays unchanged. -/
theorem unaligned_wait (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ) (m : Mem) (d : Nat) :
    P.WP t (Linux.futex_4arg ⟨none, 4097⟩ 0x80 7 none)
      (fun r G' m' d' => r = negErrno Linux.E.INVAL ∧ G' = G ∧ m' = m ∧ d' = d)
      G m d := by
  fsym

/-! A finite count covering this key’s queue suffices for broadcast. -/

example {c n : Nat} {p : FutexKey} {m m' : Mem} {j : Nat}
    (hr : ((Os.wakeAt c p (some n)).run m).run = some (.ok (some j, m')))
    (hn : (m.waitersAt p).length ≤ n) : m'.waitersAt p = [] :=
  (Os.wakeAt_all_of_le hr hn).2

private def boundKey : FutexKey := ⟨false, 4096⟩
private def otherKey : FutexKey := ⟨false, 8192⟩
private def boundQueue : Mem := {
  waiters := #[(1, boundKey), (2, boundKey), (3, otherKey)]
  woken := #[9]
}

private def boundWake (n c : Nat) (m : Mem) :=
  (((Os.wakeAt c boundKey (some n)).run m).run).map
    (·.map fun (j, m') => (j, m'.waiters, m'.woken))

/-- Exact and larger bounds clear only the selected key, preserving prior wake bookkeeping. -/
example : boundWake 2 0 boundQueue = some (.ok (some 2, #[(3, otherKey)], #[9, 1, 2])) ∧
    boundWake 3 0 boundQueue = boundWake 2 0 boundQueue := by
  constructor <;> rfl

/-- A smaller count leaves a waiter, for either valid oracle selection. -/
example : boundWake 1 0 boundQueue = some (.ok (some 1, #[(2, boundKey), (3, otherKey)], #[9, 1])) ∧
    boundWake 1 1 boundQueue = some (.ok (some 1, #[(1, boundKey), (3, otherKey)], #[9, 2])) := by
  constructor <;> rfl

/-- Zero covers an empty queue at this key, even when another key still has a waiter. -/
example : boundWake 0 0 { waiters := #[(3, otherKey)], woken := #[9] } =
    some (.ok (some 0, #[(3, otherKey)], #[9])) := by
  decide +kernel

end SepAuto.WPOsFutex
