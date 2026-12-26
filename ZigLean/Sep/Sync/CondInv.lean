import ZigLean.Sep.Sync.Event
import ZigLean.Sep.Inv.TSum

/-!
# The futex-epoch condition with any number of waiters: places, invariant, counting

The multi-waiter `FCond.Inv` of `ZigLean/Sep/Sync/Cond.lean` (which imports this module), step
3 of the design on PR #575 (comments 6619561994 and 6625654179); it replaces the singleton places
and invariant.

The condition (`Io.Condition` of 0.16.0 and 0.17.1, `Thread.Condition.FutexImpl` of 0.15.2):
a state word `S` (`waiters` in the low 16 bits, `signals` in the high 16) and an epoch word
`Ep` after it. A waiter, holding the mutex, loads the epoch (acquire), does `waiters += 1`,
unlocks the mutex and loops: a futex wait at the epoch with the saved value, an acquire reload
of the epoch (the new saved value), a relaxed load of the state and, while `signals > 0`, a weak
acquire `cmpxchg` that takes one signal; with `signals = 0` it loops back. `signal` posts one
signal while `waiters > signals` (release `cmpxchg`), then `epoch += 1` (release) and wakes one
waiter; `broadcast` posts `waiters - signals` and wakes as many.

**Places** (`CPh`). `en` a waiter before its epoch load; `ld i e` it loaded epoch write `i`
(any write its view allows, not only the newest) with the value `e`; `reg i jr sn e` it
registered at state write `jr` and saved epoch write `i` (value `e`), and `sn` says it returned
from a futex wait and will read the state before it waits again; `sl h c` a signaller before
its post, with the state's writes `h` and its clock `c` at its call (the call snapshot, below);
`inc q n h` after its post (state write `q`, `n` signals; `h` the state's writes right after the
post); `wk n q h` after its `epoch += 1`, to wake `n`. A waiter's loop resaves: `CPh.Next`'s
`reg` case is `jr' = jr ∧ i ≤ i'`.

**The signaller's snapshot** (PR #599, decision B', comment 6633467470). `Proto.WP` resumes a
thread at a stop in every state its invariant allows, so the only link between a signaller's call
and its later stops is its own ghost value. Its places carry a snapshot of the state's writes, and
the invariant (`snap`, `snapC`) keeps it a prefix of the writes (`Word.Prefix`, kept by every step:
`Prefix.extend`) and the call's clock below the signaller's. So `signal` can relate the write it
reads, or its post, to the writes that happened before its call.

**The invariant** (`FCond.Inv`) has the history fields of the design next to the count:

- (H1, `sv`) every state write is a pair `(w, s)` with `s ≤ w`;
- (H3, `ep`) each epoch write is the one before plus one, and the release clocks of the epoch's
  writes grow (all of them after the first are release RMWs, one release sequence);
- (H2, `pub`) a write that raised `signals` (a post) is its signaller's, still at `inc`, or some
  epoch write's release clock covers it (it is published);
- (C, `cnt`) the newest `waiters` is the number of registered threads, and the newest `signals`
  is at most the claims (`claims`): the signals of the signallers at `inc`, the waiters that
  will read the state (`sn`, or not queued at the epoch and their saved write is not the newest
  (stale), or woken inside their futex wait at the epoch: lock place `away`; elsewhere the lock's
  own futex wait may consume the wake), and of the signallers at `wk` as many as are queued at the
  epoch. A thread queued at the epoch is at lock place `away` (`q`).

The window (`< 2^32` epoch writes after a registered waiter's save, PR397 ruling 6264821278)
is not a field of the invariant: the protocol's rest supplies it (the window field of `C.Fits`:
every registered waiter on its way to its futex wait, `reg i jr false e`, neither queued at the
epoch nor woken, has `(C.Ep.hist m).size ≤ i + 2^32`), and the one step that needs it, the
sleep, takes it (`hwin` of `Inv.stale_ne`, `Inv.fresh_of_val`, `Inv.sleep`).
It cannot be an inductive field: a waiter's epoch load may read an old write (any its view
allows), so its window at the load, and so at its registration, is the protocol's fact, not the
condition's. With it and (H3), a saved value that is not the newest write's differs from the
epoch's value, so a stale waiter does not sleep.

**Why the count is inductive** (design comment 6619561994, completed here):
- a post adds `n` signals and a claim `n`; a consume takes one signal and its taker's claim;
- `epoch += 1` makes every waiter that is not queued stale: either the queued waiters are at
  least the pending wakes (and the claim moves from `inc` to `wk`), or every registered waiter
  is a claim (queued: through `wk`; not queued: stale), and `signals ≤ waiters` (`nreg_le_claims`);
- a wake of `n` wakes `min n q` of the `q` queued waiters; they become claims (`woken`);
- a waiter's loop-back (it read `signals = 0` at write `k`) with the newest saved write: every
  post after `k` is still its signaller's (a published one is covered by the release clock of
  an epoch write at or before the saved one, which the waiter acquired, so its read is at least
  that post), so the newest `signals` is at most the claims at `inc` (`loopBack_bound`).
-/

namespace Zig

open Conc Proto

/-- Where a thread is in a condition's code (module doc). -/
inductive CPh where
  | out
  | en
  | ld (i : Nat) (e : BitVec 32)
  | reg (i jr : Nat) (sn : Bool) (e : BitVec 32)
  | sl (h : Array Word.Entry) (c : VClock)
  | inc (q n : Nat) (h : Array Word.Entry)
  | wk (n q : Nat) (h : Array Word.Entry)

namespace CPh

/-- A waiter's place. -/
def waits : CPh → Bool
  | .en | .ld _ _ | .reg _ _ _ _ => true
  | _ => false

/-- The critical code: the waiter holds the mutex. -/
def crit : CPh → Bool
  | .en | .ld _ _ => true
  | _ => false

/-- A signaller in its code: before its post (`sl`), or between its post and its wake. -/
def sig : CPh → Bool
  | .sl _ _ | .inc _ _ _ | .wk _ _ _ => true
  | _ => false

/-- A place where the thread runs no lock code. -/
def busy (p : CPh) : Bool := p.crit || p.sig

/-- A registered waiter. -/
def isReg : CPh → Bool
  | .reg _ _ _ _ => true
  | _ => false

/-- The signals a signaller at `inc` posted. -/
def incN : CPh → Nat
  | .inc _ n _ => n
  | _ => 0

/-- The post of a signaller at `inc` (its state write). -/
def incQ : CPh → Option Nat
  | .inc q _ _ => some q
  | _ => none

/-- The wakes a signaller at `wk` still owes. -/
def wkN : CPh → Nat
  | .wk n _ _ => n
  | _ => 0

/-- A signaller's snapshot of the state's writes (module doc). -/
def snap : CPh → Option (Array Word.Entry)
  | .sl h _ | .inc _ _ h | .wk _ _ h => some h
  | _ => none

/-- The transitions of the condition's code, without the entry `out → en` (module doc). A
waiter keeps its registration and resaves a later epoch write; a signaller posts at most the
signals it then wakes. -/
def Next : CPh → CPh → Prop
  | .en, .ld _ _ => True
  | .ld i e, .reg i' _ sn e' => i' = i ∧ sn = false ∧ e' = e
  | .reg i jr _ _, .reg i' jr' _ _ => jr' = jr ∧ i ≤ i'
  | .reg _ _ _ _, .out => True
  | .out, .sl _ _ => True
  | .sl _ _, .inc _ _ _ => True
  | .sl _ _, .out => True
  | .inc q n h, .wk n' q' h' => n' = n ∧ q' = q ∧ h' = h
  | .wk _ _ _, .out => True
  | a, b => a = b

/-- **The transition of a canceled waiter that owes a wake** (`Io.Condition.deregister` of 0.17.1):
it takes its registration back and leaves the signals, one of which it may have been woken for, so
it wakes one waiter as a signaller does after its post. A canceled waiter that owes none leaves
like one that took a signal (`Next`, `reg → out`). -/
def Leave : CPh → CPh → Prop
  | .reg _ _ _ _, .inc _ n _ => n = 1
  | _, _ => False

theorem Leave.to_inc {a b : CPh} (h : Leave a b) : ∃ q sh, a.isReg = true ∧ b = .inc q 1 sh := by
  cases a <;> cases b <;> simp_all [Leave, isReg]

theorem isReg_eq {p : CPh} (h : p.isReg = true) : ∃ i jr sn e, p = .reg i jr sn e := by
  cases p with
  | reg i jr sn e => exact ⟨i, jr, sn, e, rfl⟩
  | _ => simp [isReg] at h

theorem Leave.waits {a b : CPh} (h : Leave a b) : a.waits = true := by
  obtain ⟨_, _, ha, -⟩ := h.to_inc
  cases a <;> simp_all [isReg, CPh.waits]

theorem Next.refl (a : CPh) : Next a a := by
  cases a <;> simp [Next]

/-- A step of the code into a waiter's place comes from one. -/
theorem Next.waits {a b : CPh} (h : Next a b) (hb : b.waits = true) : a.waits = true := by
  cases a <;> cases b <;> first | rfl | exact hb | (simp [Next] at h; done) | (simp [CPh.waits] at hb; done)

/-- A step of the code into the critical code comes from it. -/
theorem Next.crit {a b : CPh} (h : Next a b) (hb : b.crit = true) : a.crit = true := by
  cases a <;> cases b <;> first | rfl | exact hb | (simp [Next] at h; done) | (simp [CPh.crit] at hb; done)

/-- A place with a snapshot is a signaller's. -/
theorem snap_sig {p : CPh} {h : Array Word.Entry} (hp : p.snap = some h) : p.sig = true := by
  cases p <;> simp_all [snap, sig]

/-- A step of the code out of `out` stays there or enters a signaller's place. -/
theorem Next.of_out {p : CPh} (h : Next .out p) : p = .out ∨ p.sig = true := by
  cases p <;> simp_all [Next, sig]

/-- A step of the code into a post comes from the signaller's entry or stays at the post. -/
theorem Next.to_inc {a : CPh} {q n : Nat} {h : Array Word.Entry} (hn : Next a (.inc q n h)) :
    (∃ sh c, a = .sl sh c) ∨ a = .inc q n h := by
  cases a <;> simp_all [Next]

/-- A step of the code into a registration from elsewhere starts in the critical code. -/
theorem Next.crit_of_reg {a b : CPh} (h : Next a b) (hb : b.isReg = true) (ha : a.isReg = false) :
    a.crit = true := by
  cases a <;> cases b <;> simp_all [Next, CPh.isReg, CPh.crit]

/-- A signaller's place is not a waiter's. -/
theorem sig_waits {p : CPh} (h : p.sig = true) : p.waits = false := by
  cases p <;> simp_all [sig, waits]

/-- A registered waiter's place is a waiter's. -/
theorem isReg_waits {c : CPh} (h : c.isReg = true) : c.waits = true := by
  cases c <;> simp_all [isReg, waits]

/-- A waiter's place out of the critical code is a registration. -/
theorem isReg_of_waits {c : CPh} (hw : c.waits = true) (hc : c.crit = false) : c.isReg = true := by
  cases c <;> simp_all [waits, crit, isReg]

/-- A step of the code out of a registration that is not one goes out of the condition. -/
theorem Next.out_of_reg {a b : CPh} (h : Next a b) (ha : a.isReg = true) (hb : b.isReg = false) :
    b = .out := by
  cases a <;> simp [isReg] at ha
  cases b <;> simp_all [Next, isReg]

/-- A step of the code into `out` comes from `out`, a registration or the signal code. -/
theorem Next.to_out {a : CPh} (h : Next a .out) : a = .out ∨ a.isReg = true ∨ a.sig = true := by
  cases a <;> simp_all [Next, isReg, sig]

end CPh

/-- A futex-epoch condition (module doc): its state and epoch words, and a thread's place in
its code. -/
structure FCond (γ : Type) extends FPlace γ CPh where
  S : Word 32 4
  Ep : Word 32 4
  ep_b : Ep.b = S.b
  ep_o : Ep.o = S.o + 4
  /-- The ghost values of the threads that may signal (the protocol's roles). -/
  sx : γ → Prop
  sx_set : ∀ g p, sx (set g p) ↔ sx g
  /-- The ghost values of the threads whose wait may be canceled. A protocol without a cancelable
  wait keeps the default, nobody, and its steps and state writes are those of the uncancelable wait
  (`FCond.prim`, `FCond.SStep`). -/
  cx : γ → Prop := fun _ => False
  cx_set : ∀ g p, cx (set g p) ↔ cx g := by exact fun _ _ => Iff.rfl

namespace FCond

/-! ## The values of the writes -/

/-- The value of a write (`0` if its bytes are not a `u32`). -/
def val (x : Word.Entry) : BitVec 32 :=
  match (intOfBytes 32 x.bytes).run with
  | some (.ok v) => v
  | _ => 0

theorem val_of {x : Word.Entry} {v : BitVec 32} (h : x.Val v) : val x = v := by
  unfold val; unfold Word.Entry.Val at h; rw [h]

/-- `waiters` of a state write. -/
def wOf (x : Word.Entry) : Nat := (val x).toNat % 65536

/-- `signals` of a state write. -/
def sOf (x : Word.Entry) : Nat := (val x).toNat / 65536

variable {γ : Type} (C : FCond γ)

/-- The newest write of the state. -/
abbrev lastS (m : Mem) : Word.Entry := (C.S.hist m)[(C.S.hist m).size - 1]!

/-- The newest write of the epoch. -/
abbrev lastE (m : Mem) : Word.Entry := (C.Ep.hist m)[(C.Ep.hist m).size - 1]!

/-! ## Counting the threads -/

/-- Thread `u` is in the futex queue at the epoch. -/
def qd (m : Mem) (u : ThreadId) : Bool := m.waiters.any fun w => w.1 == u && w.2 == C.Ep.key m

/-- A registered waiter's claim (module doc): it will read the state. A pending wake counts only
for a waiter inside its futex wait at the epoch (`aw`: its lock place is `away`); elsewhere the
lock's own futex wait may consume it. -/
def regCl (m : Mem) (u : ThreadId) (aw : Bool) : CPh → Nat
  | .reg i _ sn _ =>
    if sn || (!C.qd m u && (decide (i + 1 < (C.Ep.hist m).size) || (aw && m.woken.contains u)))
    then 1 else 0
  | _ => 0

/-- A thread's own claim: its posted signals at `inc`, or its registered claim. -/
def cl (L : FLock γ) (G : ThreadId → γ) (m : Mem) (u : ThreadId) : Nat :=
  (C.ph (G u)).incN + C.regCl m u (L.ph (G u) == .away) (C.ph (G u))

/-- The registered threads below `T`. -/
def nreg (G : ThreadId → γ) (T : Nat) : Nat := tsum T fun u => if (C.ph (G u)).isReg then 1 else 0

/-- The registered threads below `T` in the futex queue at the epoch. -/
def nq (G : ThreadId → γ) (m : Mem) (T : Nat) : Nat :=
  tsum T fun u => if (C.ph (G u)).isReg && C.qd m u then 1 else 0

/-- The claims of the threads below `T` (module doc): their own claims, and of the wakes owed
at `wk` as many as there are queued waiters. -/
def claims (L : FLock γ) (G : ThreadId → γ) (m : Mem) (T : Nat) : Nat :=
  tsum T (C.cl L G m) + Min.min (tsum T fun u => (C.ph (G u)).wkN) (C.nq G m T)

/-- The kinds of consecutive state writes (H1): a registration `(w + 1, s)`, a post or broadcast
`(w, s')` with `s < s' ≤ w`, or a consume `(w - 1, s - 1)`; where a wait may be canceled (`cx`)
also a deregistration that keeps the signals, `(w - 1, s)` with `s ≤ w - 1`. -/
def SStep (a b : Word.Entry) : Prop :=
  (wOf b = wOf a + 1 ∧ sOf b = sOf a) ∨ (wOf b = wOf a ∧ sOf a < sOf b ∧ sOf b ≤ wOf a) ∨
    (wOf b + 1 = wOf a ∧ sOf b + 1 = sOf a) ∨
    ((∃ g, C.cx g) ∧ wOf b + 1 = wOf a ∧ sOf b = sOf a ∧ sOf b ≤ wOf b)

/-- State write `p` of the writes `h` keeps `waiters` and does not lower `signals` (a post, or a
write that changes neither). A client that counts the state's writes (the semaphore) reads runs
of them (`SUp.chain`). -/
def SUp (h : Array Word.Entry) (p : Nat) : Prop :=
  wOf h[p]! = wOf h[p - 1]! ∧ sOf h[p - 1]! ≤ sOf h[p]!

/-- **A run of such writes** after write `k`: the same `waiters`, and `signals` not lower. -/
theorem SUp.chain {h : Array Word.Entry} {k : Nat} : ∀ n, k < n →
    (∀ p, k < p → p < n → SUp h p) → wOf h[n - 1]! = wOf h[k]! ∧ sOf h[k]! ≤ sOf h[n - 1]!
  | 0, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, hk, hs => by
    rw [Nat.add_sub_cancel]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · obtain ⟨hw, hsl⟩ := SUp.chain n hk (fun p h1 h2 => hs p h1 (by omega))
      obtain ⟨hw', hs'⟩ := hs n hk (by omega)
      exact ⟨hw'.trans hw, Nat.le_trans hsl hs'⟩
    · exact ⟨rfl, Nat.le_refl _⟩

/-- `SUp` of an old write after a push. -/
theorem SUp.push {h : Array Word.Entry} {x : Word.Entry} {p : Nat} (hp : p < h.size) :
    SUp (h.push x) p ↔ SUp h p := by
  unfold SUp; rw [Word.get_push_lt hp, Word.get_push_lt (by omega : p - 1 < h.size)]

/-- `SUp` of a write of a prefix. -/
theorem SUp.prefix {W : Word 32 4} {h : Array Word.Entry} {m : Mem} {p : Nat}
    (hp : W.Prefix h m) (hph : p < h.size) (hs : SUp h p) : SUp (W.hist m) p := by
  unfold SUp at hs ⊢
  rw [Word.Prefix.get hp hph, Word.Prefix.get hp (by omega : p - 1 < h.size)]; exact hs

/-- The newest state write has `signals = waiters`: every registered waiter has its signal, and
no post can follow it (`SStep`). -/
def Sated (m : Mem) : Prop := sOf (C.lastS m) = wOf (C.lastS m)

/-- State write `j` registers the first waiter: `waiters` goes from 0 to 1. -/
def RegW (m : Mem) (j : Nat) : Prop :=
  0 < j ∧ j < (C.S.hist m).size ∧ wOf (C.S.hist m)[j - 1]! = 0 ∧ wOf (C.S.hist m)[j]! = 1

/-! ## The invariant -/

/-- The condition's invariant, with the lock's places (module doc). -/
structure Inv (L : FLock γ) (G : ThreadId → γ) (m : Mem) : Prop where
  spos : 0 < (C.S.hist m).size
  /-- (H1) Every state write is a `u32` pair `(w, s)` with `s ≤ w`. -/
  sv : ∀ k < (C.S.hist m).size, (C.S.hist m)[k]!.Val (val (C.S.hist m)[k]!) ∧
    sOf (C.S.hist m)[k]! ≤ wOf (C.S.hist m)[k]!
  /-- (H1) Consecutive state writes differ by a registration, a post (`signals` up to at most
  `waiters`) or a consume. The count does not need it (`le_add_tsum_up`); the derived
  singleton lemmas read the newest state from it. -/
  steps : ∀ k, k + 1 < (C.S.hist m).size → C.SStep (C.S.hist m)[k]! (C.S.hist m)[k + 1]!
  /-- Every epoch write is a `u32`. -/
  e32 : ∀ k < (C.Ep.hist m).size, (C.Ep.hist m)[k]!.Val (val (C.Ep.hist m)[k]!)
  /-- (H3) Each epoch write is the one before plus one, and its release clock covers the one
  before (one release sequence) and its own clock (a release RMW: a waiter that acquired it has
  its write in its floor, `Inv.ep_floor`). -/
  ep : ∀ k, k + 1 < (C.Ep.hist m).size →
    val (C.Ep.hist m)[k + 1]! = val (C.Ep.hist m)[k]! + 1 ∧
    VClock.le (C.Ep.hist m)[k]!.relClock (C.Ep.hist m)[k + 1]!.relClock = true ∧
    VClock.le (C.Ep.hist m)[k + 1]!.clock (C.Ep.hist m)[k + 1]!.relClock = true
  /-- (H2) A post is its signaller's, or an epoch write's release clock covers it. -/
  pub : ∀ q, 0 < q → q < (C.S.hist m).size →
    sOf (C.S.hist m)[q - 1]! < sOf (C.S.hist m)[q]! →
    (∃ v n h, C.ph (G v) = .inc q n h ∧ sOf (C.S.hist m)[q]! - sOf (C.S.hist m)[q - 1]! ≤ n) ∨
    ∃ b < (C.Ep.hist m).size,
      VClock.le (C.S.hist m)[q]!.clock (C.Ep.hist m)[b]!.relClock = true
  /-- A signaller at `inc` made its post, which happened before it. -/
  inc : ∀ v q n h, C.ph (G v) = .inc q n h → 0 < q ∧ q < (C.S.hist m).size ∧
    VClock.le (C.S.hist m)[q]!.clock (m.clocks[v]!) = true
  /-- The waiter at `ld i e` acquired epoch write `i`. -/
  ld : ∀ u i e, C.ph (G u) = .ld i e → i < (C.Ep.hist m).size ∧ (C.Ep.hist m)[i]!.Val e ∧
    VClock.le (C.Ep.hist m)[i]!.relClock (m.clocks[u]!) = true
  /-- A registered waiter acquired its saved epoch write `i`, and its registration happened
  before it. -/
  reg : ∀ u i jr sn e, C.ph (G u) = .reg i jr sn e → i < (C.Ep.hist m).size ∧
    (C.Ep.hist m)[i]!.Val e ∧ VClock.le (C.Ep.hist m)[i]!.relClock (m.clocks[u]!) = true ∧
    jr < (C.S.hist m).size ∧ VClock.le (C.S.hist m)[jr]!.clock (m.clocks[u]!) = true
  /-- A thread in the futex queue at the epoch is a registered waiter about to read nothing,
  inside its futex wait (lock place `away`). -/
  q : ∀ w ∈ m.waiters, w.2 = C.Ep.key m →
    ∃ i jr e, C.ph (G w.1) = .reg i jr false e ∧ L.ph (G w.1) = .away
  /-- A waiter in the futex queue is at the epoch or at the mutex. -/
  qw : ∀ w ∈ m.waiters, (C.ph (G w.1)).waits → w.2 = C.Ep.key m ∨ w.2 = L.key m
  /-- (C) The count (module doc), for a bound past which every thread is out. -/
  cnt : ∃ T, (∀ u, T ≤ u → C.ph (G u) = .out) ∧ wOf (C.lastS m) = C.nreg G T ∧
    sOf (C.lastS m) ≤ C.claims L G m T
  /-- A thread in the condition's code exists. -/
  ex : ∀ u, C.ph (G u) ≠ .out → u < m.threads.size
  /-- Room for one more waiter while one is in the critical code (`waiters < 65535`). -/
  room : ∀ u, (C.ph (G u)).crit → wOf (C.lastS m) < 65535
  /-- One thread in the critical code (it holds the mutex). -/
  crit1 : ∀ u v, (C.ph (G u)).crit → (C.ph (G v)).crit → u = v
  crit : ∀ u, (C.ph (G u)).crit → L.ph (G u) = .holds
  lp : ∀ u, (C.ph (G u)).sig → L.ph (G u) = .out ∨ L.ph (G u) = .holds
  sx : ∀ u, (C.ph (G u)).sig → C.sx (G u)
  /-- The futex queue at the epoch holds each thread once (a sleeper was not queued: the sleep's
  `hnq`); a wake of `n` then wakes `min n q` of the `q` queued waiters (`cnt_wake`'s `hmin`). -/
  qnd : ((m.waiters.filter (·.2 == C.Ep.key m)).toList.map (·.1)).Nodup
  /-- A signaller's snapshot is a prefix of the state's writes (module doc). -/
  snap : ∀ u h, (C.ph (G u)).snap = some h → C.S.Prefix h m
  /-- A signaller's clock at its call is below its clock. -/
  snapC : ∀ u h c, C.ph (G u) = .sl h c → VClock.le c (m.clocks[u]!) = true
  /-- From a waiter's registration on, every state write counts it: `waiters` is positive. A
  canceled waiter computes `waiters - 1` from the state it reads, not only from the newest. -/
  regw : ∀ u i jr sn e, C.ph (G u) = .reg i jr sn e → ∀ k, jr ≤ k → k < (C.S.hist m).size →
    0 < wOf (C.S.hist m)[k]!

variable {C}

/-- **The condition at its start**: every thread out of its code, no thread in the futex queue at
the epoch, the state has its first write `(0, 0)` and the epoch its first write (any value `e0`).
Other threads may wait at other futexes (`hq`; as for a lock, `FLock.Inv.make`), and earlier
threads may have been joined: the words are then valid for the live threads (`FCond.Live`, the
rest of `FCond.prim`). The invariant starts at a fresh condition (`.{}`, its initialising stores):
`Inv.ep` relates each later epoch write to the one before it, so a start after earlier epoch
writes is not admitted. -/
theorem Inv.start {L : FLock γ} {G : ThreadId → γ} {m : Mem} (hS : (C.S.hist m).size = 1)
    (hS0 : (C.S.hist m)[0]!.Val (0 : BitVec 32)) (hE : (C.Ep.hist m).size = 1)
    {e0 : BitVec 32} (hE0 : (C.Ep.hist m)[0]!.Val e0) (hout : ∀ u, C.ph (G u) = .out)
    (hq : ∀ w ∈ m.waiters, w.2 ≠ C.Ep.key m) : C.Inv L G m where
  spos := by omega
  sv k hk := by
    obtain rfl : k = 0 := by omega
    rw [val_of hS0]; exact ⟨hS0, by simp [sOf, wOf, val_of hS0]⟩
  steps k hk := by omega
  e32 k hk := by
    obtain rfl : k = 0 := by omega
    rw [val_of hE0]; exact hE0
  ep k hk := by omega
  pub q h0 hq' _ := by omega
  inc v _ _ _ h := by rw [hout v] at h; cases h
  ld u _ _ h := by rw [hout u] at h; cases h
  reg u _ _ _ _ h := by rw [hout u] at h; cases h
  q w hw h := absurd h (hq w hw)
  qw w _ h := by rw [hout w.1] at h; exact absurd h (by decide)
  cnt := ⟨0, fun u _ => hout u, by
    show wOf (C.S.hist m)[(C.S.hist m).size - 1]! = tsum 0 _
    rw [hS]; simp [wOf, val_of hS0], by
    show sOf (C.S.hist m)[(C.S.hist m).size - 1]! ≤ _
    rw [hS]; simp [sOf, val_of hS0]⟩
  ex u h := absurd (hout u) h
  room u h := by rw [hout u] at h; exact absurd h (by decide)
  crit1 u _ h := by rw [hout u] at h; exact absurd h (by decide)
  crit u h := by rw [hout u] at h; exact absurd h (by decide)
  lp u h := by rw [hout u] at h; exact absurd h (by decide)
  sx u h := by rw [hout u] at h; exact absurd h (by decide)
  qnd := by
    rw [Array.filter_eq_empty_iff.mpr fun w hw => by simpa using hq w hw]; exact List.nodup_nil
  snap u _ h := by rw [hout u] at h; cases h
  snapC u _ _ h := by rw [hout u] at h; cases h
  regw u _ _ _ _ h := by rw [hout u] at h; cases h

/-! ## Counting lemmas -/

variable {L : FLock γ}

/-- The newest `waiters` counts a registered thread. -/
theorem wOf_pos {G : ThreadId → γ} {m : Mem} {t : ThreadId}
    (hcnt : ∃ T, (∀ u, T ≤ u → C.ph (G u) = .out) ∧ wOf (C.lastS m) = C.nreg G T ∧
      sOf (C.lastS m) ≤ C.claims L G m T)
    (ht : (C.ph (G t)).isReg = true) : 0 < wOf (C.lastS m) := by
  obtain ⟨T, hT, hw, -⟩ := hcnt
  have htT : t < T := Nat.lt_of_not_le fun h => by rw [hT t h] at ht; cases ht
  have h1 := le_tsum (fun u => if (C.ph (G u)).isReg then 1 else 0) htT
  simp only [ht, ↓reduceIte] at h1
  rw [hw]; exact h1

/-- **`Inv.regw` after a step** by `t` to `g'`: a registered thread was registered before at the
same write, or registers at the newest one (`hjr`), the writes are the same or one more (`hS`),
and the newest counts the registered threads (`hcnt`, the count after the step). -/
theorem Inv.regw_step {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {g' : γ} (hI : C.Inv L G m)
    (hS : C.S.hist m' = C.S.hist m ∨ ∃ x, C.S.hist m' = (C.S.hist m).push x)
    (hjr : ∀ i jr sn e, C.ph g' = .reg i jr sn e →
      (∃ i₀ sn₀ e₀, C.ph (G t) = .reg i₀ jr sn₀ e₀) ∨ jr + 1 = (C.S.hist m').size)
    (hcnt : ∃ T, (∀ u, T ≤ u → C.ph (upd G t g' u) = .out) ∧
      wOf (C.lastS m') = C.nreg (upd G t g') T ∧ sOf (C.lastS m') ≤ C.claims L (upd G t g') m' T)
    (u : ThreadId) (i jr : Nat) (sn : Bool) (e : BitVec 32)
    (h : C.ph (upd G t g' u) = .reg i jr sn e) (k : Nat) (hk : jr ≤ k)
    (hk' : k < (C.S.hist m').size) : 0 < wOf (C.S.hist m')[k]! := by
  by_cases hl : k + 1 = (C.S.hist m').size
  · have := wOf_pos hcnt (t := u) (by rw [h]; rfl)
    unfold FCond.lastS at this
    rwa [show (C.S.hist m').size - 1 = k by omega] at this
  · have hold : k < (C.S.hist m).size ∧ (C.S.hist m')[k]! = (C.S.hist m)[k]! := by
      rcases hS with hS | ⟨x, hS⟩
      · rw [hS] at hk' ⊢; exact ⟨hk', rfl⟩
      · rw [hS, Array.size_push] at hk' hl
        rw [hS]; exact ⟨by omega, Word.get_push_lt (by omega)⟩
    rw [hold.2]
    by_cases hut : u = t
    · subst hut
      rw [upd_self] at h
      rcases hjr i jr sn e h with ⟨i₀, sn₀, e₀, h₀⟩ | h₀
      · exact hI.regw u i₀ jr sn₀ e₀ h₀ k hk hold.1
      · omega
    · rw [upd_ne _ _ hut] at h
      exact hI.regw u i jr sn e h k hk hold.1

/-- **A registered claim only grows** when who is queued at the epoch stays, the epoch only grows,
and a counted pending wake stays counted. -/
theorem regCl_le {m m' : Mem} {u : ThreadId} {aw aw' : Bool} {p : CPh}
    (hqd : C.qd m' u = C.qd m u) (hE : (C.Ep.hist m).size ≤ (C.Ep.hist m').size)
    (hwk : p.isReg → aw = true → m.woken.contains u = true →
      aw' = true ∧ m'.woken.contains u = true) :
    C.regCl m u aw p ≤ C.regCl m' u aw' p := by
  cases p with
  | reg i jr sn e =>
    have hw := hwk rfl
    simp only [regCl, hqd]
    split <;> rename_i h1 <;> split <;> rename_i h2
    all_goals first | exact Nat.le_refl _ | exact Nat.zero_le _ | skip
    exfalso; apply h2
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
    rcases h1 with h | ⟨hq, h | ⟨ha, hw'⟩⟩
    · exact .inl h
    · exact .inr ⟨hq, .inl (by omega)⟩
    · exact .inr ⟨hq, .inr (hw ha hw')⟩
  | _ => simp [regCl]

/-- Another thread's claim does not read `t`'s ghost value. -/
theorem cl_upd_ne {G : ThreadId → γ} {m : Mem} {t u : ThreadId} {g' : γ} (hu : u ≠ t) :
    C.cl L (upd G t g') m u = C.cl L G m u := by
  unfold cl; rw [upd_ne _ _ hu]

/-- A bound past which every thread is out bounds every count. -/
theorem nreg_ext {G : ThreadId → γ} {T T' : Nat} (hT : ∀ u, T ≤ u → C.ph (G u) = .out)
    (h : T ≤ T') : C.nreg G T' = C.nreg G T :=
  tsum_ext h fun u hu => by rw [hT u hu]; rfl

/-- The registered threads read only the places. -/
theorem nreg_congr {G G' : ThreadId → γ} (h : ∀ u, C.ph (G' u) = C.ph (G u)) (T : Nat) :
    C.nreg G' T = C.nreg G T :=
  tsum_congr fun u _ => by rw [h u]

/-- The two words of the condition apart or the same. -/
theorem words_apart {V W : Word 32 4} (hV : V = C.S ∨ V = C.Ep) (hW : W = C.S ∨ W = C.Ep) :
    V = W ∨ W.b ≠ V.b ∨ W.o + 4 ≤ V.o ∨ V.o + 4 ≤ W.o := by
  have hb := C.ep_b; have ho := C.ep_o
  rcases hV with rfl | rfl <;> rcases hW with rfl | rfl
  · exact .inl rfl
  · exact .inr (.inr (.inr (by omega)))
  · exact .inr (.inr (.inl (by omega)))
  · exact .inl rfl

/-- **A step that keeps the stepping thread's registration** (registered before iff after; the
others' ghost values the same) and pushes a state write: the write keeps `waiters` (the count)
and does not lower `signals` (the kinds of consecutive writes, `SStep`). -/
theorem Inv.push_sup {G G' : ThreadId → γ} {t : ThreadId} {m m' : Mem}
    {x : Word.Entry} (hI : C.Inv L G m) (hI' : C.Inv L G' m') (hG : ∀ u, u ≠ t → G' u = G u)
    (hr : (C.ph (G' t)).isReg = (C.ph (G t)).isReg) (hx : C.S.hist m' = (C.S.hist m).push x) :
    SUp (C.S.hist m') (C.S.hist m).size := by
  have hpos := hI.spos
  have hsz : (C.S.hist m').size = (C.S.hist m).size + 1 := by rw [hx]; simp
  have hprev : (C.S.hist m')[(C.S.hist m).size - 1]! = C.lastS m := by
    rw [hx]; exact Word.get_push_lt (by omega)
  have hlast : C.lastS m' = (C.S.hist m')[(C.S.hist m).size]! := by
    unfold FCond.lastS; rw [hsz, Nat.add_sub_cancel]
  have hnr : ∀ T, C.nreg G' T = C.nreg G T := fun T => tsum_congr fun u _ => by
    by_cases hu : u = t
    · subst hu; rw [hr]
    · rw [hG u hu]
  obtain ⟨T, hT, hw, -⟩ := hI.cnt
  obtain ⟨T', hT', hw', -⟩ := hI'.cnt
  have hww : wOf (C.S.hist m')[(C.S.hist m).size]! =
      wOf (C.S.hist m')[(C.S.hist m).size - 1]! := by
    rw [← hlast, hprev, hw, hw', ← nreg_ext hT (Nat.le_max_left T T'),
      ← nreg_ext hT' (Nat.le_max_right T T'), hnr]
  have hst := hI'.steps ((C.S.hist m).size - 1) (by omega)
  rw [show (C.S.hist m).size - 1 + 1 = (C.S.hist m).size by omega] at hst
  unfold SStep at hst
  exact ⟨hww, by omega⟩

theorem claims_ext {G : ThreadId → γ} {m : Mem} {T T' : Nat}
    (hT : ∀ u, T ≤ u → C.ph (G u) = .out) (h : T ≤ T') : C.claims L G m T' = C.claims L G m T := by
  unfold claims nq cl
  rw [tsum_ext h fun u hu => by rw [hT u hu]; rfl, tsum_ext h fun u hu => by rw [hT u hu]; rfl,
    tsum_ext h fun u hu => by rw [hT u hu]; rfl]

/-- **Every registered waiter is a claim or queued**: then the claims are at least the
registered waiters (the `epoch += 1` case of the module doc). -/
theorem nreg_le_claims {G : ThreadId → γ} {m : Mem} {T : Nat}
    (h : ∀ u, u < T → (C.ph (G u)).isReg → C.qd m u = false → C.cl L G m u ≥ 1)
    (hw : C.nq G m T ≤ tsum T fun u => (C.ph (G u)).wkN) : C.nreg G T ≤ C.claims L G m T := by
  unfold claims
  rw [Nat.min_eq_right hw]
  unfold nreg nq
  rw [← tsum_add]
  refine tsum_le fun u hu => ?_
  by_cases hr : (C.ph (G u)).isReg = true
  · by_cases hq : C.qd m u = true
    · rw [if_pos hr, if_pos (by rw [hr, hq]; rfl)]; omega
    · have := h u hu hr (by simpa using hq)
      rw [if_pos hr, if_neg (by rw [hr]; simpa using hq)]; omega
  · rw [if_neg hr]; exact Nat.zero_le _

/-- **The loop-back bound** (module doc): if every post after write `k` up to the newest is
still its signaller's, the newest `signals` is at most `signals` of write `k` plus the signals
of the signallers at `inc`. -/
theorem loopBack_bound {G : ThreadId → γ} {h : Array Word.Entry} {k T : Nat}
    (hk : k < h.size)
    (hT : ∀ u, T ≤ u → C.ph (G u) = .out)
    (hpub : ∀ q, k < q → q < h.size → sOf h[q - 1]! < sOf h[q]! →
      ∃ v n h', C.ph (G v) = .inc q n h' ∧ sOf h[q]! - sOf h[q - 1]! ≤ n) :
    sOf h[h.size - 1]! ≤ sOf h[k]! + tsum T fun v => (C.ph (G v)).incN := by
  have hle := le_add_tsum_up (fun q => sOf h[q]!) (k := k) (n := h.size - 1) (by omega)
  simp only [show h.size - 1 + 1 = h.size by omega] at hle
  refine Nat.le_trans hle (Nat.add_le_add_left (tsum_tag (fun v => (C.ph (G v)).incQ) ?_) _)
  intro q hq hpos
  by_cases hkq : k < q
  · simp only [hkq, if_true] at hpos ⊢
    obtain ⟨v, n, _, hv, hn⟩ := hpub q hkq hq (by omega)
    refine ⟨v, ?_, by rw [hv]; rfl, by rw [hv]; exact hn⟩
    by_cases hvT : v < T
    · exact hvT
    · have := hT v (Nat.le_of_not_lt hvT); rw [this] at hv; cases hv
  · simp [hkq] at hpos

/-! ## The epoch's values -/

theorem ofNat_succ (d : Nat) : BitVec.ofNat 32 (d + 1) = BitVec.ofNat 32 d + 1 :=
  BitVec.ofNat_add d 1

/-- (H3) iterated: epoch write `i + d` is write `i` plus `d`. -/
theorem Inv.ep_add {G : ThreadId → γ} {m : Mem} (hI : C.Inv L G m) {i : Nat} :
    ∀ d, i + d < (C.Ep.hist m).size →
      val (C.Ep.hist m)[i + d]! = val (C.Ep.hist m)[i]! + BitVec.ofNat 32 d
  | 0, _ => by simp
  | d + 1, h => by
    rw [← Nat.add_assoc, (hI.ep (i + d) (by omega)).1, hI.ep_add d (by omega), ofNat_succ,
      BitVec.add_assoc]

theorem add_ofNat_ne (e : BitVec 32) {d : Nat} (h0 : 0 < d) (h1 : d < 4294967296) :
    e + BitVec.ofNat 32 d ≠ e := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

/-- **A stale save is not the epoch's value** (H3 and the window): a registered waiter whose
saved write is not the newest finds another value at the futex, so it does not sleep. -/
theorem Inv.stale_ne {G : ThreadId → γ} {m : Mem} (hI : C.Inv L G m) {u : ThreadId}
    {i jr : Nat} {sn : Bool} {e : BitVec 32} (hu : C.ph (G u) = .reg i jr sn e)
    (hst : i + 1 < (C.Ep.hist m).size) (hw : (C.Ep.hist m).size ≤ i + 4294967296) :
    ¬ (C.lastE m).Val e := by
  obtain ⟨hi, he, -, -, -⟩ := hI.reg u i jr sn e hu
  intro hv
  have hval := hI.ep_add (i := i) ((C.Ep.hist m).size - 1 - i) (by omega)
  have hv' : val (C.Ep.hist m)[(C.Ep.hist m).size - 1]! = e := val_of hv
  rw [show i + ((C.Ep.hist m).size - 1 - i) = (C.Ep.hist m).size - 1 by omega, hv',
    val_of he] at hval
  exact add_ofNat_ne e (d := (C.Ep.hist m).size - 1 - i) (by omega) (by omega) hval.symm

/-- A registered waiter whose save is the epoch's value saved the newest write. -/
theorem Inv.fresh_of_val {G : ThreadId → γ} {m : Mem} (hI : C.Inv L G m) {u : ThreadId}
    {i jr : Nat} {sn : Bool} {e : BitVec 32} (hu : C.ph (G u) = .reg i jr sn e)
    (hv : (C.lastE m).Val e) (hwin : (C.Ep.hist m).size ≤ i + 4294967296) :
    (C.Ep.hist m).size = i + 1 := by
  have hi := (hI.reg u i jr sn e hu).1
  by_cases hst : i + 1 < (C.Ep.hist m).size
  · exact absurd hv (hI.stale_ne hu hst hwin)
  · omega

/-! ## The count after a step -/

/-- The support bound of the count, for a thread that is not out. -/
theorem Inv.lt_bound {G : ThreadId → γ} {T : Nat} (hT : ∀ u, T ≤ u → C.ph (G u) = .out)
    {t : ThreadId} (ht : C.ph (G t) ≠ .out) : t < T :=
  Nat.lt_of_not_le fun h => ht (hT t h)

/-- The newest `signals` is at most the newest `waiters` (H1). -/
theorem Inv.s_le_w {G : ThreadId → γ} {m : Mem} (hI : C.Inv L G m) :
    sOf (C.lastS m) ≤ wOf (C.lastS m) :=
  (hI.sv _ (by have := hI.spos; omega)).2

/-- **The count after `epoch += 1`** by the signaller `t` at `inc q n` (now `wk n`): the claim
moves from `inc` to the wakes owed, and every registered waiter out of the queue is stale (module
doc). -/
theorem Inv.cnt_bump {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {q n q' : Nat} {g' : γ}
    {sh sh' : Array Word.Entry}
    (hI : C.Inv L G m) (ht : C.ph (G t) = .inc q n sh) (hg' : C.ph g' = .wk n q' sh')
    (hS : C.S.hist m' = C.S.hist m) (hE : (C.Ep.hist m').size = (C.Ep.hist m).size + 1)
    (hq : ∀ u, C.qd m' u = C.qd m u) (hwk : m'.woken = m.woken) :
    ∃ T, (∀ u, T ≤ u → C.ph (upd G t g' u) = .out) ∧
      wOf (C.lastS m') = C.nreg (upd G t g') T ∧ sOf (C.lastS m') ≤ C.claims L (upd G t g') m' T := by
  obtain ⟨T, hT, hw, hs⟩ := hI.cnt
  have htT : t < T := Inv.lt_bound hT (by rw [ht]; exact nofun)
  have hph : ∀ u, u ≠ t → C.ph (upd G t g' u) = C.ph (G u) := fun u hu => by rw [upd_ne _ _ hu]
  have hlast : C.lastS m' = C.lastS m := by unfold FCond.lastS; rw [hS]
  have hreg : C.nreg (upd G t g') T = C.nreg G T := tsum_congr fun u _ => by
    by_cases hu : u = t
    · subst hu; rw [upd_self, hg', ht]; rfl
    · rw [hph u hu]
  have hnq : C.nq (upd G t g') m' T = C.nq G m T := tsum_congr fun u _ => by
    by_cases hu : u = t
    · subst hu; rw [upd_self, hg', ht]; rfl
    · rw [hph u hu, hq]
  have hwkS : (tsum T fun u => (C.ph (upd G t g' u)).wkN) =
      (tsum T fun u => (C.ph (G u)).wkN) + n := by
    have := tsum_upd (g := fun u => (C.ph (G u)).wkN) (g' := fun u => (C.ph (upd G t g' u)).wkN)
      htT (fun u hu => by rw [hph u hu])
    have e1 : (C.ph (upd G t g' t)).wkN = n := by rw [upd_self, hg']; rfl
    have e2 : (C.ph (G t)).wkN = 0 := by rw [ht]; rfl
    omega
  -- a claim of a registered waiter only grows (its save gets older)
  have hcl : ∀ u, u ≠ t → C.cl L G m u ≤ C.cl L (upd G t g') m' u := fun u hu => by
    rw [cl_upd_ne hu]; unfold cl
    exact Nat.add_le_add_left (regCl_le (hq u) (by omega) fun _ ha hw => ⟨ha, by rw [hwk]; exact hw⟩) _
  refine ⟨T, fun u hu => ?_, by rw [hlast, hreg]; exact hw, ?_⟩
  · by_cases e : u = t
    · subst e; simp only [ThreadId] at *; omega
    · rw [hph u e]; exact hT u hu
  rw [hlast]
  unfold claims
  rw [hwkS, hnq]
  have hclS : tsum T (C.cl L G m) ≤ tsum T (C.cl L (upd G t g') m') + n := by
    have := tsum_le_add_point (g := C.cl L G m) (h := C.cl L (upd G t g') m') htT
      (fun u _ hu => hcl u hu)
    have hct : C.cl L G m t = n := by unfold cl; rw [ht]; simp [CPh.incN, regCl]
    omega
  by_cases hcase : (tsum T fun u => (C.ph (G u)).wkN) + n ≤ C.nq G m T
  · -- the pending wakes move from `inc` to `wk`
    unfold claims at hs
    rw [Nat.min_eq_left hcase]
    rw [Nat.min_eq_left (by omega)] at hs
    omega
  · -- every registered waiter is a claim or queued
    have hall : C.nreg (upd G t g') T ≤ C.claims L (upd G t g') m' T := by
      refine nreg_le_claims (fun u hu hr hqd => ?_) (by rw [hwkS, hnq]; omega)
      have hut : u ≠ t := fun h => by subst h; rw [upd_self, hg'] at hr; cases hr
      rw [hph u hut] at hr
      obtain ⟨i, jr, sn, e, hpu⟩ := CPh.isReg_eq hr
      have hi : i + 1 < (C.Ep.hist m).size + 1 := by have := (hI.reg u i jr sn e hpu).1; omega
      rw [cl_upd_ne hut]; unfold cl; rw [hpu]
      simp [CPh.incN, regCl, hqd, hE, hi]
    have := hI.s_le_w
    unfold claims at hall
    rw [hwkS, hnq, hreg, ← hw] at hall
    omega

/-- (H3, clocks) iterated: an older epoch write's release clock is covered by a newer one's. -/
theorem Inv.rel_mono {G : ThreadId → γ} {m : Mem} (hI : C.Inv L G m) {b : Nat} :
    ∀ d, b + d < (C.Ep.hist m).size →
      VClock.le (C.Ep.hist m)[b]!.relClock (C.Ep.hist m)[b + d]!.relClock = true
  | 0, _ => VClock.le_refl _
  | d + 1, h => VClock.le_trans (hI.rel_mono d (by omega)) (hI.ep (b + d) (by omega)).2.1

/-- (H3, clocks) A registered waiter's saved epoch write is in its floor: a read of the epoch
whose floor is at the waiter's clock (`Word.Floor`) reads that write or a newer one. -/
theorem Inv.ep_floor {G : ThreadId → γ} {m : Mem} (hI : C.Inv L G m) {u : ThreadId}
    {i jr : Nat} {sn : Bool} {e : BitVec 32} (h : C.ph (G u) = .reg i jr sn e) {j : Nat}
    (hfl : Word.Floor (C.Ep.hist m) (m.clocks[u]!) j) : i ≤ j := by
  obtain ⟨hi, -, hrel, -⟩ := hI.reg u i jr sn e h
  match i, hi, hrel with
  | 0, _, _ => exact Nat.zero_le _
  | d + 1, hi, hrel => exact hfl (d + 1) hi (VClock.le_trans (hI.ep d hi).2.2 hrel)

/-- A thread queued at the epoch is a registered waiter about to wait. -/
theorem Inv.qd_reg {G : ThreadId → γ} {m : Mem} (hI : C.Inv L G m) {u : ThreadId}
    (h : C.qd m u = true) : ∃ i jr e, C.ph (G u) = .reg i jr false e := by
  unfold qd at h
  obtain ⟨w, hw, hwe⟩ := Array.any_eq_true'.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hwe
  obtain ⟨rfl, hp⟩ := hwe
  obtain ⟨i, jr, e, h, -⟩ := hI.q w hw hp
  exact ⟨i, jr, e, h⟩

/-- A thread queued at the epoch is inside its futex wait (lock place `away`). -/
theorem Inv.qd_away {G : ThreadId → γ} {m : Mem} (hI : C.Inv L G m) {u : ThreadId}
    (h : C.qd m u = true) : L.ph (G u) = .away := by
  unfold qd at h
  obtain ⟨w, hw, hwe⟩ := Array.any_eq_true'.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hwe
  obtain ⟨rfl, hp⟩ := hwe
  obtain ⟨-, -, -, -, h'⟩ := hI.q w hw hp
  exact h'

/-- **The count after a waiter's loop-back** (module doc): waiter `t` at `reg i jr true e`
read state write `k` (at least every write that happened before it) with `signals = 0`, and
goes back to its futex wait (`reg i jr false e`). -/
theorem Inv.cnt_loopBack {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {i jr k : Nat}
    {e : BitVec 32} {g' : γ} (hI : C.Inv L G m) (ht : C.ph (G t) = .reg i jr true e)
    (hg' : C.ph g' = .reg i jr false e)
    (hS : C.S.hist m' = C.S.hist m) (hE : C.Ep.hist m' = C.Ep.hist m)
    (hq : ∀ u, C.qd m' u = C.qd m u) (hwk : m'.woken = m.woken)
    (hk : k < (C.S.hist m).size) (hfl : Word.Floor (C.S.hist m) (m.clocks[t]!) k)
    (hs0 : sOf (C.S.hist m)[k]! = 0) :
    ∃ T, (∀ u, T ≤ u → C.ph (upd G t g' u) = .out) ∧
      wOf (C.lastS m') = C.nreg (upd G t g') T ∧ sOf (C.lastS m') ≤ C.claims L (upd G t g') m' T := by
  obtain ⟨T, hT, hw, hs⟩ := hI.cnt
  have htT : t < T := Inv.lt_bound hT (by rw [ht]; exact nofun)
  have hph : ∀ u, u ≠ t → C.ph (upd G t g' u) = C.ph (G u) := fun u hu => by rw [upd_ne _ _ hu]
  have hlast : C.lastS m' = C.lastS m := by unfold FCond.lastS; rw [hS]
  have htq : C.qd m t = false := by
    cases h : C.qd m t
    · rfl
    · obtain ⟨_, _, _, h'⟩ := hI.qd_reg h; rw [ht] at h'; cases h'
  have hT' : ∀ u, T ≤ u → C.ph (upd G t g' u) = .out := fun u hu => by
    by_cases e' : u = t
    · subst e'; simp only [ThreadId] at *; omega
    · rw [hph u e']; exact hT u hu
  have hreg : C.nreg (upd G t g') T = C.nreg G T := tsum_congr fun u _ => by
    by_cases hu : u = t
    · subst hu; rw [upd_self, hg', ht]; rfl
    · rw [hph u hu]
  have hnq : C.nq (upd G t g') m' T = C.nq G m T := tsum_congr fun u _ => by
    by_cases hu : u = t
    · subst hu; rw [upd_self, hg', ht, hq]; rfl
    · rw [hph u hu, hq]
  have hwkS : (tsum T fun u => (C.ph (upd G t g' u)).wkN) = tsum T fun u => (C.ph (G u)).wkN :=
    tsum_congr fun u _ => by
      by_cases hu : u = t
      · subst hu; rw [upd_self, hg', ht]; rfl
      · rw [hph u hu]
  have hcl : ∀ u, u ≠ t → C.cl L (upd G t g') m' u = C.cl L G m u := fun u hu => by
    rw [cl_upd_ne hu]; unfold cl regCl; rw [hq, hwk, hE]
  refine ⟨T, hT', by rw [hlast, hreg]; exact hw, ?_⟩
  rw [hlast]
  unfold claims; rw [hwkS, hnq]
  by_cases hkeep : i + 1 < (C.Ep.hist m).size
  · -- still a claim (stale): nothing changes
    have hct : C.cl L (upd G t g') m' t = C.cl L G m t := by
      unfold cl regCl; rw [upd_self, hg', ht, hq, hwk, hE, htq]
      simp [hkeep, CPh.incN]
    rw [tsum_congr fun u _ => show C.cl L (upd G t g') m' u = C.cl L G m u by
      by_cases hu : u = t
      · subst hu; exact hct
      · exact hcl u hu]
    exact hs
  · -- the newest save: every post after `k` is still its signaller's
    have hfresh : (C.Ep.hist m).size = i + 1 := by
      have := (hI.reg t i jr true e ht).1; omega
    have hb := loopBack_bound (C := C) (G := G) hk hT fun q hkq hq' hlt => by
      rcases hI.pub q (by omega) hq' hlt with h | ⟨b, hb, hc⟩
      · exact h
      · exfalso
        have h1 := hI.rel_mono (b := b) (i - b) (by omega)
        rw [show b + (i - b) = i by omega] at h1
        have h2 := (hI.reg t i jr true e ht).2.2.1
        have := hfl q hq' (VClock.le_trans hc (VClock.le_trans h1 h2))
        omega
    rw [hs0, Nat.zero_add] at hb
    refine Nat.le_trans hb (Nat.le_trans (tsum_le fun u _ => ?_) (Nat.le_add_right _ _))
    by_cases hu : u = t
    · subst hu; rw [ht]; exact Nat.zero_le _
    · rw [hcl u hu]; unfold cl; exact Nat.le_add_right _ _

/-- **The count after a wake** by the signaller `t` at `wk n` (now out): the waiters it took off
the epoch's queue are woken, so claims, and they are at least `min n` of the queued ones
(`hmin`; module doc). -/
theorem Inv.cnt_wake {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {n q : Nat} {g' : γ}
    {sh : Array Word.Entry}
    (hI : C.Inv L G m) (ht : C.ph (G t) = .wk n q sh) (hg' : C.ph g' = .out)
    (hS : C.S.hist m' = C.S.hist m) (hE : (C.Ep.hist m').size = (C.Ep.hist m).size)
    (hqd : ∀ u, C.qd m' u = true → C.qd m u = true)
    (hwk : ∀ u, C.qd m u = true → C.qd m' u = false → m'.woken.contains u = true)
    (hwk' : ∀ u, m.woken.contains u = true → m'.woken.contains u = true)
    (hmin : ∀ T, (∀ u, T ≤ u → C.ph (G u) = .out) →
      Min.min n (C.nq G m T) + C.nq G m' T ≤ C.nq G m T) :
    ∃ T, (∀ u, T ≤ u → C.ph (upd G t g' u) = .out) ∧
      wOf (C.lastS m') = C.nreg (upd G t g') T ∧ sOf (C.lastS m') ≤ C.claims L (upd G t g') m' T := by
  obtain ⟨T, hT, hw, hs⟩ := hI.cnt
  have htT : t < T := Inv.lt_bound hT (by rw [ht]; exact nofun)
  have hph : ∀ u, u ≠ t → C.ph (upd G t g' u) = C.ph (G u) := fun u hu => by rw [upd_ne _ _ hu]
  have hlast : C.lastS m' = C.lastS m := by unfold FCond.lastS; rw [hS]
  have hT' : ∀ u, T ≤ u → C.ph (upd G t g' u) = .out := fun u hu => by
    by_cases e' : u = t
    · subst e'; simp only [ThreadId] at *; omega
    · rw [hph u e']; exact hT u hu
  have hreg : C.nreg (upd G t g') T = C.nreg G T := tsum_congr fun u _ => by
    by_cases hu : u = t
    · subst hu; rw [upd_self, hg', ht]; rfl
    · rw [hph u hu]
  have hnq : C.nq (upd G t g') m' T = C.nq G m' T := tsum_congr fun u _ => by
    by_cases hu : u = t
    · subst hu; rw [upd_self, hg', ht]; rfl
    · rw [hph u hu]
  have hwkS : (tsum T fun u => (C.ph (upd G t g' u)).wkN) + n =
      tsum T fun u => (C.ph (G u)).wkN := by
    have := tsum_upd (g := fun u => (C.ph (G u)).wkN) (g' := fun u => (C.ph (upd G t g' u)).wkN)
      htT (fun u hu => by rw [hph u hu])
    have e1 : (C.ph (upd G t g' t)).wkN = 0 := by rw [upd_self, hg']; rfl
    have e2 : (C.ph (G t)).wkN = n := by rw [ht]; rfl
    omega
  -- a claim grows by one for each waiter taken off the queue
  have hcl : ∀ u, u < T → C.cl L G m u +
      ((if (C.ph (G u)).isReg && C.qd m u then 1 else 0) -
        (if (C.ph (G u)).isReg && C.qd m' u then 1 else 0)) ≤ C.cl L (upd G t g') m' u := by
    intro u _
    by_cases hu : u = t
    · subst hu; unfold cl; rw [upd_self, hg', ht]; simp [CPh.incN, regCl, CPh.isReg]
    rw [cl_upd_ne hu]
    have hmono : C.qd m' u = C.qd m u → C.cl L G m u ≤ C.cl L G m' u := fun h => by
      unfold cl
      exact Nat.add_le_add_left (regCl_le h (by omega) fun _ ha hw => ⟨ha, hwk' u hw⟩) _
    cases h1 : C.qd m u
    · have h2 : C.qd m' u = false := by cases h : C.qd m' u; rfl; exact absurd (hqd u h) (by simp [h1])
      simp only [h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.add_zero]
      exact hmono (by rw [h1, h2])
    · obtain ⟨i, jr, e, hp⟩ := hI.qd_reg h1
      have ha := hI.qd_away h1
      cases h2 : C.qd m' u
      · -- taken off the queue: woken, inside its futex wait
        have h3 := hwk u h1 h2
        unfold cl regCl; rw [hp, ha, h1, h2, hE]
        simp only [Array.contains_iff_mem] at h3
        simp [CPh.incN, CPh.isReg, h3]
      · simp only [Bool.and_true, Nat.sub_self, Nat.add_zero]
        exact hmono (by rw [h1, h2])
  have hsum := tsum_le hcl
  rw [tsum_add] at hsum
  have hflip : (tsum T fun u => (if (C.ph (G u)).isReg && C.qd m u then 1 else 0) -
      (if (C.ph (G u)).isReg && C.qd m' u then 1 else 0)) + C.nq G m' T = C.nq G m T := by
    unfold nq; rw [← tsum_add]
    refine tsum_congr fun u _ => ?_
    by_cases h : ((C.ph (G u)).isReg && C.qd m' u) = true
    · have : ((C.ph (G u)).isReg && C.qd m u) = true := by
        simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1, hqd u h.2⟩
      simp [h, this]
    · simp only [h]; split <;> rfl
  have hmn := hmin T hT
  have hn : n ≤ tsum T fun u => (C.ph (G u)).wkN := by
    have := le_tsum (fun u => (C.ph (G u)).wkN) htT
    have e2 : (C.ph (G t)).wkN = n := by rw [ht]; rfl
    omega
  refine ⟨T, hT', by rw [hlast, hreg]; exact hw, ?_⟩
  rw [hlast]
  unfold claims at hs ⊢
  rw [hnq]
  omega

/-- **Pending signals have a claim** (no lost wakeup): with a signal pending or a signaller in
its signal code (`sl`, `inc`, `wk`), some thread is such a signaller or a registered waiter that is
not queued at the epoch (it will read the state). -/
theorem Inv.claim_of {G : ThreadId → γ} {m : Mem} (hI : C.Inv L G m)
    (h : 0 < sOf (C.lastS m) ∨ ∃ v, (C.ph (G v)).sig) :
    ∃ u, (C.ph (G u)).sig ∨ ∃ i jr sn e, C.ph (G u) = .reg i jr sn e ∧ C.qd m u = false := by
  rcases h with h | ⟨v, hv⟩
  · obtain ⟨T, -, -, hs⟩ := hI.cnt
    unfold claims at hs
    by_cases hc : 0 < tsum T (C.cl L G m)
    · obtain ⟨u, -, hu⟩ := exists_of_tsum_pos hc
      refine ⟨u, ?_⟩
      unfold cl at hu
      rcases hp : C.ph (G u) with _ | _ | _ | ⟨i, jr, sn, e⟩ | ⟨h, c⟩ | ⟨q, n, h⟩ | ⟨n, q, h⟩ <;>
        rw [hp] at hu <;> simp [CPh.incN, regCl] at hu
      · right
        refine ⟨i, jr, sn, e, rfl, ?_⟩
        cases hq : C.qd m u
        · rfl
        · obtain ⟨_, _, _, h'⟩ := hI.qd_reg hq
          rw [hp] at h'; cases h'
          simp [hq] at hu
      · left; rfl
    · have hw : 0 < tsum T fun u => (C.ph (G u)).wkN := by omega
      obtain ⟨u, -, hu⟩ := exists_of_tsum_pos hw
      refine ⟨u, .inl ?_⟩
      revert hu; cases C.ph (G u) <;> simp [CPh.wkN, CPh.sig]
  · exact ⟨v, .inl hv⟩

/-- **No deadlock with a pending signal** (no lost wakeup, the memory's part of `P.Live`): with a
signal pending or a signaller in its signal code (`sl`, `inc`, `wk`), not every thread has
ended, sleeps at a futex or waits at a join. `hfin`, `hjoins`: such a thread is out of the condition's code;
`hL`: nobody waits at the mutex (all blocked); `hnq`: a thread outside or holding the mutex is
not in the futex queue (the lock's invariant). -/
theorem Inv.noDeadlock {G : ThreadId → γ} {m : Mem} (hI : C.Inv L G m) {fin joins : γ → Prop}
    (hfin : ∀ g, fin g → C.ph g = .out) (hjoins : ∀ g, joins g → C.ph g = .out)
    (hL : ∀ w ∈ m.waiters, w.2 ≠ L.key m)
    (hnq : ∀ u, (L.ph (G u) = .out ∨ L.ph (G u) = .holds) → m.waiters.any (·.1 == u) = false)
    (hall : ∀ u < m.threads.size, fin (G u) ∨ m.waiters.any (·.1 == u) = true ∨ joins (G u))
    (h : 0 < sOf (C.lastS m) ∨ ∃ v, (C.ph (G v)).sig) : False := by
  obtain ⟨u, hu⟩ := hI.claim_of h
  have hne : C.ph (G u) ≠ .out := by
    rcases hu with hu | ⟨i, jr, sn, e, hp, -⟩
    · intro h'; rw [h'] at hu; cases hu
    · rw [hp]; exact nofun
  have hnotq : m.waiters.any (·.1 == u) = false := by
    rcases hu with hu | ⟨i, jr, sn, e, hp, hq⟩
    · exact hnq u (hI.lp u hu)
    · cases hany : m.waiters.any (·.1 == u)
      · rfl
      · obtain ⟨w, hw, hwe⟩ := Array.any_eq_true'.mp hany
        have e' : w.1 = u := by simpa using hwe
        rcases hI.qw w hw (by rw [e', hp]; rfl) with h1 | h1
        · have : C.qd m u = true := by
            unfold qd; exact Array.any_eq_true'.mpr ⟨w, hw, by simp [e', h1]⟩
          rw [hq] at this; cases this
        · exact absurd h1 (hL w hw)
  rcases hall u (hI.ex u hne) with h1 | h1 | h1
  · exact hne (hfin _ h1)
  · rw [hnotq] at h1; cases h1
  · exact hne (hjoins _ h1)

/-- **The count after a post** by `t` (at `sl`, now at `inc q n`): the newest `signals` grows by at
most `n`, the claim of `t`. -/
theorem Inv.cnt_post {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {q n : Nat} {g' : γ}
    {sh sh' : Array Word.Entry} {c : VClock}
    (hI : C.Inv L G m) (ht : C.ph (G t) = .sl sh c) (hg' : C.ph g' = .inc q n sh')
    (hw : wOf (C.lastS m') = wOf (C.lastS m)) (hs : sOf (C.lastS m') ≤ sOf (C.lastS m) + n)
    (hE : (C.Ep.hist m').size = (C.Ep.hist m).size)
    (hq : ∀ u, C.qd m' u = C.qd m u) (hwk : m'.woken = m.woken) :
    ∃ T, (∀ u, T ≤ u → C.ph (upd G t g' u) = .out) ∧
      wOf (C.lastS m') = C.nreg (upd G t g') T ∧ sOf (C.lastS m') ≤ C.claims L (upd G t g') m' T := by
  obtain ⟨T₀, hT₀, hw₀, hs₀⟩ := hI.cnt
  have hT : ∀ u, Max.max T₀ (t + 1) ≤ u → C.ph (G u) = .out := fun u hu => hT₀ u (by simp only [ThreadId] at *; omega)
  have hph : ∀ u, u ≠ t → C.ph (upd G t g' u) = C.ph (G u) := fun u hu => by rw [upd_ne _ _ hu]
  refine ⟨Max.max T₀ (t + 1), fun u hu => ?_, ?_, ?_⟩
  · by_cases e' : u = t
    · subst e'; simp only [ThreadId] at *; omega
    · rw [hph u e']; exact hT u hu
  · rw [hw, hw₀, ← nreg_ext hT₀ (Nat.le_max_left T₀ (t + 1))]
    refine tsum_congr fun u _ => ?_
    by_cases hu : u = t
    · subst hu; rw [upd_self, hg', ht]; rfl
    · rw [hph u hu]
  · rw [← claims_ext hT₀ (Nat.le_max_left T₀ (t + 1))] at hs₀
    have htT : t < Max.max T₀ (t + 1) := by simp only [ThreadId] at *; omega
    unfold claims at hs₀ ⊢
    have hwkS : (tsum (Max.max T₀ (t + 1)) fun u => (C.ph (upd G t g' u)).wkN) =
        tsum (Max.max T₀ (t + 1)) fun u => (C.ph (G u)).wkN := tsum_congr fun u _ => by
      by_cases hu : u = t
      · subst hu; rw [upd_self, hg', ht]; rfl
      · rw [hph u hu]
    have hnq : C.nq (upd G t g') m' (Max.max T₀ (t + 1)) = C.nq G m (Max.max T₀ (t + 1)) :=
      tsum_congr fun u _ => by
        by_cases hu : u = t
        · subst hu; rw [upd_self, hg', ht]; rfl
        · rw [hph u hu, hq]
    have hcl := tsum_upd (g := C.cl L G m) (g' := C.cl L (upd G t g') m') htT fun u hu => by
      rw [cl_upd_ne hu]; unfold cl regCl; rw [hq, hwk, hE]
    have hct : C.cl L G m t = 0 := by unfold cl; rw [ht]; rfl
    have hct' : C.cl L (upd G t g') m' t = n := by unfold cl; rw [upd_self, hg']; simp [CPh.incN, regCl]
    rw [hwkS, hnq]
    omega

/-- **The count after a registered waiter `t` leaves**: one waiter fewer, and the claim of `t` (it
read the state) goes. No signal is left, or `t` took one with it, or `t` keeps the claim as a
signaller at `inc` (`incN`). -/
theorem Inv.cnt_unreg {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {i jr : Nat}
    {e : BitVec 32} {g' : γ} (hI : C.Inv L G m) (ht : C.ph (G t) = .reg i jr true e)
    (hg' : C.ph g' = .out ∨ ∃ q sh, C.ph g' = .inc q 1 sh)
    (hw : wOf (C.lastS m') + 1 = wOf (C.lastS m))
    (hs : sOf (C.lastS m') = 0 ∨ sOf (C.lastS m') + 1 ≤ sOf (C.lastS m) + (C.ph g').incN)
    (hE : (C.Ep.hist m').size = (C.Ep.hist m).size)
    (hq : ∀ u, C.qd m' u = C.qd m u) (hwk : m'.woken = m.woken) :
    ∃ T, (∀ u, T ≤ u → C.ph (upd G t g' u) = .out) ∧
      wOf (C.lastS m') = C.nreg (upd G t g') T ∧ sOf (C.lastS m') ≤ C.claims L (upd G t g') m' T := by
  obtain ⟨T, hT, hw₀, hs₀⟩ := hI.cnt
  have htT : t < T := Inv.lt_bound hT (by rw [ht]; exact nofun)
  have hph : ∀ u, u ≠ t → C.ph (upd G t g' u) = C.ph (G u) := fun u hu => by rw [upd_ne _ _ hu]
  have htq : C.qd m t = false := by
    cases h : C.qd m t
    · rfl
    · obtain ⟨_, _, _, h'⟩ := hI.qd_reg h; rw [ht] at h'; cases h'
  have hr' : (C.ph g').isReg = false := by rcases hg' with h | ⟨_, _, h⟩ <;> rw [h] <;> rfl
  have hwk' : (C.ph g').wkN = 0 := by rcases hg' with h | ⟨_, _, h⟩ <;> rw [h] <;> rfl
  refine ⟨T, fun u hu => ?_, ?_, ?_⟩
  · by_cases e' : u = t
    · subst e'; simp only [ThreadId] at *; omega
    · rw [hph u e']; exact hT u hu
  · have := tsum_upd (g := fun u => if (C.ph (G u)).isReg then 1 else 0)
      (g' := fun u => if (C.ph (upd G t g' u)).isReg then 1 else 0) htT fun u hu => by
        rw [hph u hu]
    have e1 : (if (C.ph (upd G t g' t)).isReg then 1 else 0) = 0 := by rw [upd_self, hr']; rfl
    have e2 : (if (C.ph (G t)).isReg then 1 else 0) = 1 := by rw [ht]; rfl
    unfold nreg at hw₀ ⊢; omega
  · unfold claims at hs₀ ⊢
    have hwkS : (tsum T fun u => (C.ph (upd G t g' u)).wkN) = tsum T fun u => (C.ph (G u)).wkN :=
      tsum_congr fun u _ => by
        by_cases hu : u = t
        · subst hu; rw [upd_self, hwk', ht]; rfl
        · rw [hph u hu]
    have hnq : C.nq (upd G t g') m' T = C.nq G m T := tsum_congr fun u _ => by
      by_cases hu : u = t
      · subst hu; rw [upd_self, hr', ht, htq]; rfl
      · rw [hph u hu, hq]
    have hcl := tsum_upd (g := C.cl L G m) (g' := C.cl L (upd G t g') m') htT fun u hu => by
      rw [cl_upd_ne hu]; unfold cl regCl; rw [hq, hwk, hE]
    have hct : C.cl L G m t = 1 := by unfold cl; rw [ht]; simp [CPh.incN, regCl]
    have hct' : C.cl L (upd G t g') m' t = (C.ph g').incN := by
      unfold cl; rw [upd_self]; rcases hg' with h | ⟨_, _, h⟩ <;> rw [h] <;> rfl
    rw [hwkS, hnq]
    omega

/-- **The claims only grow** when every own claim grows, the wakes owed stay and the queued
waiters do not shrink. -/
theorem claims_mono {G G' : ThreadId → γ} {m m' : Mem} {T : Nat}
    (hcl : ∀ u, u < T → C.cl L G m u ≤ C.cl L G' m' u)
    (hwk : (tsum T fun u => (C.ph (G' u)).wkN) = tsum T fun u => (C.ph (G u)).wkN)
    (hnq : C.nq G m T ≤ C.nq G' m' T) : C.claims L G m T ≤ C.claims L G' m' T := by
  unfold claims
  rw [hwk]
  have := tsum_le hcl
  have : Min.min (tsum T fun u => (C.ph (G u)).wkN) (C.nq G m T) ≤
      Min.min (tsum T fun u => (C.ph (G u)).wkN) (C.nq G' m' T) := by omega
  omega

/-- A thread pushed into the futex queue at the epoch. -/
theorem qd_push {M : Mem} {t u : ThreadId} :
    C.qd { M with waiters := M.waiters.push (t, C.Ep.key M) } u = (C.qd M u || t == u) := by
  unfold qd
  rw [show C.Ep.key { M with waiters := M.waiters.push (t, C.Ep.key M) } = C.Ep.key M from rfl]
  simp

/-- **The waiter joins the futex queue at the epoch** (`reg i jr false e` with its saved value `e`
the epoch's newest), as it goes to `g'` inside its futex wait (`haw`: lock place `away`): with the
invariant at `g'` before it joins (`hI'`, `Inv.other`). Before, it has no claim: it was not queued
(`hnq`), and a pending wake does not count for it (`hwk`: it has none, or it is not inside its futex
wait yet, where a wake is left over from an earlier one); `hwin`: the window (module doc). -/
theorem Inv.sleepTo {G : ThreadId → γ} {M : Mem} {t : ThreadId} {i jr : Nat} {e : BitVec 32} {g' : γ}
    (hI : C.Inv L G M) (hI' : C.Inv L (upd G t g') M) (ht : C.ph (G t) = .reg i jr false e)
    (hg' : C.ph g' = .reg i jr false e) (hv : (C.lastE M).Val e)
    (hwk : (L.ph (G t) == .away && M.woken.contains t) = false) (hnq : C.qd M t = false)
    (haw : L.ph g' = .away) (hwin : (C.Ep.hist M).size ≤ i + 4294967296) :
    C.Inv L (upd G t g') { M with waiters := M.waiters.push (t, C.Ep.key M) } := by
  have hfresh := hI.fresh_of_val ht hv hwin
  have hk : C.Ep.key { M with waiters := M.waiters.push (t, C.Ep.key M) } = C.Ep.key M := rfl
  have hkL : L.key { M with waiters := M.waiters.push (t, C.Ep.key M) } = L.key M := rfl
  have hph : ∀ u, C.ph (upd G t g' u) = C.ph (G u) := fun u => by
    by_cases hu : u = t
    · subst hu; rw [upd_self, hg', ht]
    · rw [upd_ne _ _ hu]
  refine { hI' with
    q := fun w hw hp => ?_, qw := fun w hw hp => ?_, cnt := ?_, qnd := ?_ }
  · rw [hk] at hp
    rcases Array.mem_push.mp hw with hw | rfl
    · exact hI'.q w hw hp
    · exact ⟨i, jr, e, by rw [upd_self]; exact hg', by rw [upd_self]; exact haw⟩
  · rw [hk, hkL]
    rcases Array.mem_push.mp hw with hw | rfl
    · exact hI'.qw w hw hp
    · exact .inl rfl
  · obtain ⟨T, hT, hw, hs⟩ := hI.cnt
    refine ⟨T, fun u hu => by rw [hph]; exact hT u hu,
      hw.trans (tsum_congr fun u _ => by rw [hph]),
      Nat.le_trans hs (claims_mono (fun u _ => ?_) (tsum_congr fun u _ => by rw [hph]) ?_)⟩
    · by_cases hu : u = t
      · subst hu
        have : C.cl L G M u = 0 := by
          unfold cl regCl; rw [ht]; simp only [hwk, hfresh]; simp [CPh.incN]
        omega
      · unfold cl regCl
        rw [qd_push, show (t == u) = false from beq_false_of_ne (Ne.symm hu), Bool.or_false,
          upd_ne _ _ hu]
        exact Nat.le_refl _
    · unfold nq
      refine tsum_le fun u _ => ?_
      rw [qd_push, hph]
      cases (C.ph (G u)).isReg <;> cases C.qd M u <;> cases (t == u) <;> simp
  · rw [hk]
    have hnot : t ∉ (M.waiters.filter (·.2 == C.Ep.key M)).toList.map (·.1) := by
      intro hm
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
      have hw' := Array.mem_toList_iff.mp hw
      obtain ⟨hw1, hw2⟩ := Array.mem_filter.mp hw'
      have : C.qd M w.1 = true := by
        unfold qd; exact Array.any_eq_true'.mpr ⟨w, hw1, by simpa using hw2⟩
      rw [hnq] at this; cases this
    rw [Array.filter_push]
    simp only [beq_self_eq_true, if_true, Array.toList_push, List.map_append, List.map_cons,
      List.map_nil]
    have hnot' : (t, C.Ep.key M) ∉ M.waiters := by simpa using hnot
    exact List.nodup_append.mpr ⟨hI.qnd, by simp, by
      simp only [List.mem_singleton]
      intro a ha b hb hab
      subst hb hab
      obtain ⟨w, hw, hwa⟩ := List.mem_map.mp ha
      obtain ⟨hw1, hw2⟩ := Array.mem_filter.mp (Array.mem_toList_iff.mp hw)
      exact hnot' (by rw [← hwa]; have : w.2 = C.Ep.key M := by simpa using hw2
                      rw [← this]; exact hw1)⟩

/-- **The waiter's sleep at the epoch** (`reg i jr false e`, the futex compare read its saved
value `e`): it joins the queue. `hwk`: it had no pending wake (`Proto.futexWait_ok`: it sleeps
only then, `FLock.wp_wordOsWaitTo`'s `hUs`); `hnq`: it was not queued; `haw`: it is inside its futex
wait (`hUs`: lock place `away`); `hwin`: the window (the protocol's, module doc). -/
theorem Inv.sleep {G : ThreadId → γ} {M : Mem} {t : ThreadId} {i jr : Nat} {e : BitVec 32}
    (hI : C.Inv L G M) (ht : C.ph (G t) = .reg i jr false e) (hv : (C.lastE M).Val e)
    (hwk : M.woken.contains t = false) (hnq : C.qd M t = false) (haw : L.ph (G t) = .away)
    (hwin : (C.Ep.hist M).size ≤ i + 4294967296) :
    C.Inv L G { M with waiters := M.waiters.push (t, C.Ep.key M) } := by
  have := hI.sleepTo (g' := G t) (by rw [upd_same]; exact hI) ht ht hv
    (by rw [hwk, Bool.and_false]) hnq haw hwin
  rwa [upd_same] at this

/-- A place that the count does not see (`out`, `en`, `ld`, `sl`). -/
def quiet : CPh → Prop
  | .out | .en | .ld _ _ | .sl _ _ => True
  | _ => False

theorem quiet_cl {p : CPh} (h : quiet p) (m : Mem) (u : ThreadId) (aw : Bool) :
    p.incN = 0 ∧ p.wkN = 0 ∧ C.regCl m u aw p = 0 := by
  cases p <;> simp_all [quiet, CPh.incN, CPh.wkN, regCl]

theorem quiet_reg {p : CPh} (h : quiet p) : p.isReg = false := by
  cases p <;> simp_all [quiet, CPh.isReg]

theorem quiet_inc {p : CPh} (h : quiet p) {q n : Nat} {sh : Array Word.Entry} :
    p ≠ .inc q n sh := by
  rintro rfl; exact h

/-- A quiet signaller's place is `sl`. -/
theorem quiet_sl {p : CPh} (h : quiet p) (hs : p.sig = true) : ∃ sh c, p = .sl sh c := by
  cases p <;> simp_all [quiet, CPh.sig]

/-- **A step of `t` among the places the count does not see** (the wait's entry `out → en`, its
epoch load `en → ld i e`), with no write and the same futex queue: `hld`, the new `ld`'s acquired
write; `hcr`, a new critical place holds the mutex, has room and is the only one (the mutex);
`htn`, a thread in the code exists. -/
theorem Inv.quiet {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {g' : γ} (hI : C.Inv L G m)
    (ht : quiet (C.ph (G t))) (hg' : quiet (C.ph g'))
    (hS : C.S.hist m' = C.S.hist m) (hE : C.Ep.hist m' = C.Ep.hist m)
    (hwt : m'.waiters = m.waiters) (hwk : m'.woken = m.woken) (hth : m'.threads = m.threads)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (htq : ∀ w ∈ m.waiters, w.1 ≠ t)
    (hld : ∀ i e, C.ph g' = .ld i e → i < (C.Ep.hist m).size ∧ (C.Ep.hist m)[i]!.Val e ∧
      VClock.le (C.Ep.hist m)[i]!.relClock (m'.clocks[t]!) = true)
    (hcr : (C.ph g').crit → L.ph g' = .holds ∧ wOf (C.lastS m) < 65535 ∧
      ∀ u, u ≠ t → (C.ph (G u)).crit = false)
    (htn : C.ph g' ≠ .out → t < m.threads.size)
    (hsl : ∀ sh c, C.ph g' = .sl sh c → (L.ph g' = .out ∨ L.ph g' = .holds) ∧ C.sx g' ∧
      C.S.Prefix sh m' ∧ VClock.le c (m'.clocks[t]!) = true)
    (hk : C.Ep.key m' = C.Ep.key m) (hkL : L.key m' = L.key m) :
    C.Inv L (upd G t g') m' := by
  have hph : ∀ u, u ≠ t → C.ph (upd G t g' u) = C.ph (G u) := fun u hu => by rw [upd_ne _ _ hu]
  have hqd : ∀ u, C.qd m' u = C.qd m u := fun u => by unfold qd; rw [hwt, hk]
  have hlast : C.lastS m' = C.lastS m := by unfold FCond.lastS; rw [hS]
  have hnreg : ∀ u p, C.ph (upd G t g' u) = p → p.isReg = true → u ≠ t := fun u p h hp hu => by
    subst hu; rw [upd_self] at h; rw [← h, quiet_reg hg'] at hp; cases hp
  have hninc : ∀ u q n sh, C.ph (upd G t g' u) = .inc q n sh → u ≠ t := fun u q n sh h hu => by
    subst hu; rw [upd_self] at h; exact quiet_inc hg' h
  have hninc₀ : ∀ v q n sh, C.ph (G v) = .inc q n sh → v ≠ t := fun v q n sh h hv => by
    subst hv; exact quiet_inc ht h
  refine ⟨by rw [hS]; exact hI.spos, by rw [hS]; exact hI.sv, by rw [hS]; exact hI.steps,
    by rw [hE]; exact hI.e32, by rw [hE]; exact hI.ep, fun q h0 hq hlt => ?_,
    fun v q n sh h => ?_, fun u i e h => ?_, fun u i jr sn e h => ?_, fun w hw hp => ?_,
    fun w hw hp => ?_, ?_, fun u h => ?_, fun u h => ?_, fun u v hu hv => ?_,
    fun u h => ?_, fun u h => ?_, fun u h => ?_, by rw [hwt, hk]; exact hI.qnd,
    fun u sh h => ?_, fun u sh c h => ?_, fun u i jr sn e h => by
      rw [hph u (hnreg u _ h rfl)] at h; rw [hS]; exact hI.regw u i jr sn e h⟩
  · rw [hS] at hq hlt ⊢; rw [hE]
    rcases hI.pub q h0 hq hlt with ⟨v, n, sh, hv, hn⟩ | h
    · refine .inl ⟨v, n, sh, ?_, hn⟩
      rw [hph v (hninc₀ v _ _ _ hv)]; exact hv
    · exact .inr h
  · have hvt := hninc v q n sh h
    rw [hph v hvt] at h
    obtain ⟨h1, h2, h3⟩ := hI.inc v q n sh h
    rw [hS]; exact ⟨h1, h2, VClock.le_trans h3 (hclk v)⟩
  · rw [hE]
    by_cases hut : u = t
    · subst hut; rw [upd_self] at h; exact hld i e h
    · rw [hph u hut] at h
      obtain ⟨h1, h2, h3⟩ := hI.ld u i e h
      exact ⟨h1, h2, VClock.le_trans h3 (hclk u)⟩
  · have hut := hnreg u _ h rfl
    rw [hph u hut] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ :=hI.reg u i jr sn e h
    rw [hS, hE]
    exact ⟨h1, h2, VClock.le_trans h3 (hclk u), h4, VClock.le_trans h5 (hclk u)⟩
  · rw [hwt] at hw; rw [hk] at hp
    rw [upd_ne _ _ (htq w hw)]; exact hI.q w hw hp
  · rw [hwt] at hw; rw [hk, hkL]
    rw [hph _ (htq w hw)] at hp; exact hI.qw w hw hp
  · obtain ⟨T₀, hT₀, hw₀, hs₀⟩ := hI.cnt
    have hT : ∀ u, Max.max T₀ (t + 1) ≤ u → C.ph (G u) = .out := fun u hu =>
      hT₀ u (by simp only [ThreadId] at *; omega)
    have htT : t < Max.max T₀ (t + 1) := by simp only [ThreadId] at *; omega
    refine ⟨Max.max T₀ (t + 1), fun u hu => ?_, ?_, ?_⟩
    · by_cases e' : u = t
      · subst e'; simp only [ThreadId] at *; omega
      · rw [hph u e']; exact hT u hu
    · rw [hlast, hw₀, ← nreg_ext hT₀ (Nat.le_max_left T₀ (t + 1))]
      refine tsum_congr fun u _ => ?_
      by_cases hu : u = t
      · subst hu; rw [upd_self, quiet_reg hg', quiet_reg ht]
      · rw [hph u hu]
    · rw [hlast]
      have hs := hs₀
      rw [← claims_ext hT₀ (Nat.le_max_left T₀ (t + 1))] at hs
      refine Nat.le_trans hs (claims_mono (fun u _ => ?_) (tsum_congr fun u _ => ?_) ?_)
      · by_cases hu : u = t
        · subst hu
          obtain ⟨a1, -, a3⟩ := quiet_cl (C := C) ht m u (L.ph (G u) == .away)
          have : C.cl L G m u = 0 := by unfold cl; rw [a1, a3]
          omega
        · rw [cl_upd_ne hu]; unfold cl regCl; rw [hqd, hwk, hE]; exact Nat.le_refl _
      · by_cases hu : u = t
        · subst hu
          rw [upd_self, (quiet_cl (C := C) hg' m u false).2.1, (quiet_cl (C := C) ht m u false).2.1]
        · rw [hph u hu]
      · unfold nq
        refine tsum_le fun u _ => ?_
        by_cases hu : u = t
        · subst hu; rw [upd_self, quiet_reg hg', quiet_reg ht]; exact Nat.le_refl _
        · rw [hph u hu, hqd]; exact Nat.le_refl _
  · rw [hth]
    by_cases hu : u = t
    · subst hu; rw [upd_self] at h; exact htn h
    · rw [hph u hu] at h; exact hI.ex u h
  · rw [hlast]
    by_cases hu : u = t
    · subst hu; rw [upd_self] at h; exact (hcr h).2.1
    · rw [hph u hu] at h; exact hI.room u h
  · by_cases hut : u = t
    · by_cases hvt : v = t
      · rw [hut, hvt]
      · subst hut; rw [hph v hvt] at hv; rw [upd_self] at hu
        rw [(hcr hu).2.2 v hvt] at hv; cases hv
    · by_cases hvt : v = t
      · subst hvt; rw [hph u hut] at hu; rw [upd_self] at hv
        rw [(hcr hv).2.2 u hut] at hu; cases hu
      · rw [hph u hut] at hu; rw [hph v hvt] at hv; exact hI.crit1 u v hu hv
  · by_cases hut : u = t
    · subst hut; rw [upd_self] at h ⊢; exact (hcr h).1
    · rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.crit u h
  · by_cases hut : u = t
    · subst hut; rw [upd_self] at h ⊢
      obtain ⟨sh, c, hp⟩ := quiet_sl hg' h
      exact (hsl sh c hp).1
    · rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.lp u h
  · by_cases hut : u = t
    · subst hut; rw [upd_self] at h ⊢
      obtain ⟨sh, c, hp⟩ := quiet_sl hg' h
      exact (hsl sh c hp).2.1
    · rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.sx u h
  · by_cases hut : u = t
    · subst hut; rw [upd_self] at h
      obtain ⟨sh', c, hp⟩ := quiet_sl hg' (CPh.snap_sig h)
      rw [hp] at h; cases h; exact (hsl _ c hp).2.2.1
    · rw [hph u hut] at h; exact (hI.snap u sh h).extend (.of_eq hS)
  · by_cases hut : u = t
    · subst hut; rw [upd_self] at h; exact (hsl sh c h).2.2.2
    · rw [hph u hut] at h; exact VClock.le_trans (hI.snapC u sh c h) (hclk u)

/-! ## Steps without a write -/

/-- Who is queued at the epoch is read off the epoch's part of the futex queue. -/
theorem qd_filter {m m' : Mem} (hk : C.Ep.key m' = C.Ep.key m)
    (h : m'.waiters.filter (·.2 == C.Ep.key m) = m.waiters.filter (·.2 == C.Ep.key m))
    (u : ThreadId) : C.qd m' u = C.qd m u := by
  have key : ∀ M : Mem, C.qd M u = (M.waiters.filter (·.2 == C.Ep.key M)).any (·.1 == u) := by
    intro M
    unfold qd
    rw [Bool.eq_iff_iff, Array.any_eq_true', Array.any_eq_true']
    constructor
    · rintro ⟨w, hw, hwe⟩
      rw [Bool.and_eq_true] at hwe
      exact ⟨w, Array.mem_filter.mpr ⟨hw, hwe.2⟩, hwe.1⟩
    · rintro ⟨w, hw, hwe⟩
      obtain ⟨hw1, hw2⟩ := Array.mem_filter.mp hw
      exact ⟨w, hw1, by rw [Bool.and_eq_true]; exact ⟨hwe, hw2⟩⟩
  rw [key, key, hk, h]

/-- A registered claim only grows when who is queued at the epoch and the epoch's size stay and a
registered waiter keeps its pending wake. -/
theorem regCl_mono {m m' : Mem} {u : ThreadId} {aw : Bool} {p : CPh}
    (hqd : C.qd m' u = C.qd m u) (hE : (C.Ep.hist m').size = (C.Ep.hist m).size)
    (hwk : p.isReg → m.woken.contains u = true → m'.woken.contains u = true) :
    C.regCl m u aw p ≤ C.regCl m' u aw p :=
  regCl_le hqd (Nat.le_of_eq hE.symm) fun hr ha hw => ⟨ha, hwk hr hw⟩

/-- A waiter that will read the state is not queued at the epoch. -/
theorem Inv.qd_sn {G : ThreadId → γ} {m : Mem} (hI : C.Inv L G m) {u : ThreadId} {i jr : Nat}
    {e : BitVec 32} (h : C.ph (G u) = .reg i jr true e) : C.qd m u = false := by
  cases hq : C.qd m u
  · rfl
  · obtain ⟨_, _, _, h'⟩ := hI.qd_reg hq; rw [h] at h'; cases h'

/-- **The count after a step without a write** that keeps who is queued at the epoch and the
pending wakes of the other registered waiters: `t` keeps whether it is registered and its wakes
owed, and its own claim does not drop (`hcl`). -/
theorem Inv.cnt_frame {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {g' : γ} (hI : C.Inv L G m)
    (hS : C.S.hist m' = C.S.hist m) (hE : (C.Ep.hist m').size = (C.Ep.hist m).size)
    (hqd : ∀ u, C.qd m' u = C.qd m u)
    (hwk : ∀ u, u ≠ t → (C.ph (G u)).isReg → m.woken.contains u = true →
      m'.woken.contains u = true)
    (hreg : (C.ph g').isReg = (C.ph (G t)).isReg) (hwkN : (C.ph g').wkN = (C.ph (G t)).wkN)
    (hcl : C.cl L G m t ≤ C.cl L (upd G t g') m' t) :
    ∃ T, (∀ u, T ≤ u → C.ph (upd G t g' u) = .out) ∧
      wOf (C.lastS m') = C.nreg (upd G t g') T ∧ sOf (C.lastS m') ≤ C.claims L (upd G t g') m' T := by
  have hph : ∀ u, u ≠ t → C.ph (upd G t g' u) = C.ph (G u) := fun u hu => by rw [upd_ne _ _ hu]
  have hlast : C.lastS m' = C.lastS m := by unfold FCond.lastS; rw [hS]
  obtain ⟨T₀, hT₀, hw₀, hs₀⟩ := hI.cnt
  have hT : ∀ u, Max.max T₀ (t + 1) ≤ u → C.ph (G u) = .out := fun u hu =>
    hT₀ u (by simp only [ThreadId] at *; omega)
  refine ⟨Max.max T₀ (t + 1), fun u hu => ?_, ?_, ?_⟩
  · by_cases e' : u = t
    · subst e'; simp only [ThreadId] at *; omega
    · rw [hph u e']; exact hT u hu
  · rw [hlast, hw₀, ← nreg_ext hT₀ (Nat.le_max_left T₀ (t + 1))]
    refine tsum_congr fun u _ => ?_
    by_cases hu : u = t
    · subst hu; rw [upd_self, hreg]
    · rw [hph u hu]
  · rw [hlast]
    have hs := hs₀
    rw [← claims_ext hT₀ (Nat.le_max_left T₀ (t + 1))] at hs
    refine Nat.le_trans hs (claims_mono (fun u _ => ?_) (tsum_congr fun u _ => ?_) ?_)
    · by_cases hu : u = t
      · subst hu; exact hcl
      · rw [cl_upd_ne hu]; unfold cl
        exact Nat.add_le_add_left (regCl_mono (hqd u) hE (hwk u hu)) _
    · by_cases hu : u = t
      · subst hu; rw [upd_self, hwkN]
      · rw [hph u hu]
    · unfold nq
      refine tsum_le fun u _ => ?_
      by_cases hu : u = t
      · subst hu; rw [upd_self, hreg, hqd]; exact Nat.le_refl _
      · rw [hph u hu, hqd]; exact Nat.le_refl _

/-- **A step without a write**: both words' writes stay, no thread joins the epoch's part of the
futex queue (`hwq`), another thread's new queue entry is at the mutex (`hwt`), the threads and the
clocks only grow, and `t` goes to `g'`. The premises on `g'` are the invariant's fields for `t` at
its new place: a signaller's place stays (`hsig`); the acquired writes of a waiter's place (`hld`,
`hreg`: it keeps its registration); queued at the epoch it is about to sleep (`hq`); its own queue
entries as a waiter (`hqw`); in the critical code it holds the mutex, alone, with room (`hcr`); it exists (`htn`); and
the count (`hcnt`, from `Inv.cnt_frame` or a step's own count lemma). -/
theorem Inv.frameSub {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {g' : γ} (hI : C.Inv L G m)
    (hS : C.S.hist m' = C.S.hist m) (hE : C.Ep.hist m' = C.Ep.hist m)
    (hk : C.Ep.key m' = C.Ep.key m) (hkL : L.key m' = L.key m)
    (hwq : (m'.waiters.filter (·.2 == C.Ep.key m)).toList.Sublist
      (m.waiters.filter (·.2 == C.Ep.key m)).toList)
    (hwt : ∀ w ∈ m'.waiters, w.1 ≠ t → w.2 ≠ L.key m → w ∈ m.waiters)
    (hth : m.threads.size ≤ m'.threads.size)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hsig : (C.ph g').sig ∨ (C.ph (G t)).sig →
      C.ph g' = C.ph (G t) ∧ L.ph g' = L.ph (G t) ∧ (C.sx (G t) → C.sx g'))
    (hld : ∀ i e, C.ph g' = .ld i e → i < (C.Ep.hist m).size ∧ (C.Ep.hist m)[i]!.Val e ∧
      VClock.le (C.Ep.hist m)[i]!.relClock (m'.clocks[t]!) = true)
    (hreg : ∀ i jr sn e, C.ph g' = .reg i jr sn e → i < (C.Ep.hist m).size ∧
      (C.Ep.hist m)[i]!.Val e ∧ VClock.le (C.Ep.hist m)[i]!.relClock (m'.clocks[t]!) = true ∧
      jr < (C.S.hist m).size ∧ VClock.le (C.S.hist m)[jr]!.clock (m'.clocks[t]!) = true ∧
      ∃ i₀ sn₀ e₀, C.ph (G t) = .reg i₀ jr sn₀ e₀)
    (hq : C.qd m' t = true → ∃ i jr e, C.ph g' = .reg i jr false e ∧ L.ph g' = .away)
    (hqw : (C.ph g').waits → ∀ w ∈ m'.waiters, w.1 = t → w.2 = C.Ep.key m ∨ w.2 = L.key m)
    (hcr : (C.ph g').crit → L.ph g' = .holds ∧ wOf (C.lastS m) < 65535 ∧
      ∀ u, u ≠ t → (C.ph (G u)).crit = false)
    (htn : C.ph g' ≠ .out → t < m'.threads.size)
    (hcnt : ∃ T, (∀ u, T ≤ u → C.ph (upd G t g' u) = .out) ∧
      wOf (C.lastS m') = C.nreg (upd G t g') T ∧ sOf (C.lastS m') ≤ C.claims L (upd G t g') m' T) :
    C.Inv L (upd G t g') m' := by
  have hph : ∀ u, u ≠ t → C.ph (upd G t g' u) = C.ph (G u) := fun u hu => by rw [upd_ne _ _ hu]
  have hlast : C.lastS m' = C.lastS m := by unfold FCond.lastS; rw [hS]
  have hsg : ∀ v, (C.ph (G v)).sig → C.ph (upd G t g' v) = C.ph (G v) := fun v hv => by
    by_cases hvt : v = t
    · subst hvt; rw [upd_self]; exact (hsig (.inr hv)).1
    · exact hph v hvt
  have hsg' : ∀ v, (C.ph (upd G t g' v)).sig → C.ph (upd G t g' v) = C.ph (G v) := fun v hv => by
    by_cases hvt : v = t
    · subst hvt; rw [upd_self] at hv ⊢; exact (hsig (.inl hv)).1
    · exact hph v hvt
  have hmem : ∀ w ∈ m'.waiters, w.2 = C.Ep.key m → w ∈ m.waiters := fun w hw hp => by
    have : w ∈ m'.waiters.filter (·.2 == C.Ep.key m) := Array.mem_filter.mpr ⟨hw, by simp [hp]⟩
    exact (Array.mem_filter.mp
      (Array.mem_toList_iff.mp (hwq.subset (Array.mem_toList_iff.mpr this)))).1
  refine ⟨by rw [hS]; exact hI.spos, by rw [hS]; exact hI.sv, by rw [hS]; exact hI.steps,
    by rw [hE]; exact hI.e32, by rw [hE]; exact hI.ep, fun q h0 hq' hlt => ?_,
    fun v q n sh h => ?_, fun u i e h => ?_, fun u i jr sn e h => ?_, fun w hw hp => ?_,
    fun w hw hp => ?_, hcnt, fun u h => ?_, fun u h => ?_, fun u v hu hv => ?_,
    fun u h => ?_, fun u h => ?_, fun u h => ?_,
    by rw [hk]; exact List.Nodup.sublist (hwq.map _) hI.qnd,
    fun u sh h => ?_, fun u sh c h => ?_,
    hI.regw_step (.inl hS) (fun i jr sn e h => .inl (hreg i jr sn e h).2.2.2.2.2) hcnt⟩
  · rw [hS] at hq' hlt ⊢; rw [hE]
    rcases hI.pub q h0 hq' hlt with ⟨v, n, sh, hv, hn⟩ | h
    · exact .inl ⟨v, n, sh, by rw [hsg v (by rw [hv]; rfl)]; exact hv, hn⟩
    · exact .inr h
  · rw [hsg' v (by rw [h]; rfl)] at h
    obtain ⟨h1, h2, h3⟩ := hI.inc v q n sh h
    rw [hS]; exact ⟨h1, h2, VClock.le_trans h3 (hclk v)⟩
  · rw [hE]
    by_cases hut : u = t
    · subst hut; rw [upd_self] at h; exact hld i e h
    · rw [hph u hut] at h
      obtain ⟨h1, h2, h3⟩ := hI.ld u i e h
      exact ⟨h1, h2, VClock.le_trans h3 (hclk u)⟩
  · rw [hS, hE]
    by_cases hut : u = t
    · subst hut; rw [upd_self] at h
      obtain ⟨h1, h2, h3, h4, h5, -⟩ := hreg i jr sn e h
      exact ⟨h1, h2, h3, h4, h5⟩
    · rw [hph u hut] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := hI.reg u i jr sn e h
      exact ⟨h1, h2, VClock.le_trans h3 (hclk u), h4, VClock.le_trans h5 (hclk u)⟩
  · rw [hk] at hp
    have hw' := hmem w hw hp
    by_cases hwt' : w.1 = t
    · rw [hwt', upd_self]
      exact hq (by unfold qd; exact Array.any_eq_true'.mpr ⟨w, hw, by simp [hwt', hp, hk]⟩)
    · rw [upd_ne _ _ hwt']; exact hI.q w hw' hp
  · rw [hk, hkL]
    by_cases hwt' : w.1 = t
    · rw [hwt', upd_self] at hp; exact hqw hp w hw hwt'
    · rw [hph _ hwt'] at hp
      by_cases hl : w.2 = L.key m
      · exact .inr hl
      · exact hI.qw w (hwt w hw hwt' hl) hp
  · by_cases hu : u = t
    · subst hu; rw [upd_self] at h; exact htn h
    · rw [hph u hu] at h; exact Nat.lt_of_lt_of_le (hI.ex u h) hth
  · rw [hlast]
    by_cases hu : u = t
    · subst hu; rw [upd_self] at h; exact (hcr h).2.1
    · rw [hph u hu] at h; exact hI.room u h
  · by_cases hut : u = t
    · by_cases hvt : v = t
      · rw [hut, hvt]
      · subst hut; rw [hph v hvt] at hv; rw [upd_self] at hu
        rw [(hcr hu).2.2 v hvt] at hv; cases hv
    · by_cases hvt : v = t
      · subst hvt; rw [hph u hut] at hu; rw [upd_self] at hv
        rw [(hcr hv).2.2 u hut] at hu; cases hu
      · rw [hph u hut] at hu; rw [hph v hvt] at hv; exact hI.crit1 u v hu hv
  · by_cases hut : u = t
    · subst hut; rw [upd_self] at h ⊢; exact (hcr h).1
    · rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.crit u h
  · by_cases hut : u = t
    · subst hut; rw [upd_self] at h ⊢
      obtain ⟨e1, e2, -⟩ := hsig (.inl h)
      rw [e1] at h; rw [e2]; exact hI.lp u h
    · rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.lp u h
  · by_cases hut : u = t
    · subst hut; rw [upd_self] at h ⊢
      obtain ⟨e1, -, e3⟩ := hsig (.inl h)
      rw [e1] at h; exact e3 (hI.sx u h)
    · rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.sx u h
  · rw [hsg' u (CPh.snap_sig h)] at h; exact (hI.snap u sh h).extend (.of_eq hS)
  · rw [hsg' u (by rw [h]; rfl)] at h; exact VClock.le_trans (hI.snapC u sh c h) (hclk u)

/-- **A step without a write that keeps the epoch's part of the futex queue** (`Inv.frameSub`). -/
theorem Inv.frame {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {g' : γ} (hI : C.Inv L G m)
    (hS : C.S.hist m' = C.S.hist m) (hE : C.Ep.hist m' = C.Ep.hist m)
    (hk : C.Ep.key m' = C.Ep.key m) (hkL : L.key m' = L.key m)
    (hwq : m'.waiters.filter (·.2 == C.Ep.key m) = m.waiters.filter (·.2 == C.Ep.key m))
    (hwt : ∀ w ∈ m'.waiters, w.1 ≠ t → w.2 ≠ L.key m → w ∈ m.waiters)
    (hth : m.threads.size ≤ m'.threads.size)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hsig : (C.ph g').sig ∨ (C.ph (G t)).sig →
      C.ph g' = C.ph (G t) ∧ L.ph g' = L.ph (G t) ∧ (C.sx (G t) → C.sx g'))
    (hld : ∀ i e, C.ph g' = .ld i e → i < (C.Ep.hist m).size ∧ (C.Ep.hist m)[i]!.Val e ∧
      VClock.le (C.Ep.hist m)[i]!.relClock (m'.clocks[t]!) = true)
    (hreg : ∀ i jr sn e, C.ph g' = .reg i jr sn e → i < (C.Ep.hist m).size ∧
      (C.Ep.hist m)[i]!.Val e ∧ VClock.le (C.Ep.hist m)[i]!.relClock (m'.clocks[t]!) = true ∧
      jr < (C.S.hist m).size ∧ VClock.le (C.S.hist m)[jr]!.clock (m'.clocks[t]!) = true ∧
      ∃ i₀ sn₀ e₀, C.ph (G t) = .reg i₀ jr sn₀ e₀)
    (hq : C.qd m t = true → ∃ i jr e, C.ph g' = .reg i jr false e ∧ L.ph g' = .away)
    (hqw : (C.ph g').waits → ∀ w ∈ m'.waiters, w.1 = t → w.2 = C.Ep.key m ∨ w.2 = L.key m)
    (hcr : (C.ph g').crit → L.ph g' = .holds ∧ wOf (C.lastS m) < 65535 ∧
      ∀ u, u ≠ t → (C.ph (G u)).crit = false)
    (htn : C.ph g' ≠ .out → t < m'.threads.size)
    (hcnt : ∃ T, (∀ u, T ≤ u → C.ph (upd G t g' u) = .out) ∧
      wOf (C.lastS m') = C.nreg (upd G t g') T ∧ sOf (C.lastS m') ≤ C.claims L (upd G t g') m' T) :
    C.Inv L (upd G t g') m' :=
  hI.frameSub hS hE hk hkL (by rw [hwq]; exact List.Sublist.refl _) hwt hth hclk hsig hld hreg
    (fun h => hq (by rwa [qd_filter hk hwq] at h)) hqw hcr htn hcnt

/-- **A registered waiter's step without a write** (`reg i jr sn e` to `reg i jr sn' e`): the
writes, the futex queue and the threads stay, `t` is not queued at the epoch, the clocks only
grow; the count after the step is the step's own (`hcnt`: `Inv.cnt_ret`, `Inv.cnt_loopBack`). -/
theorem Inv.resn {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {i jr : Nat} {sn sn' : Bool}
    {e : BitVec 32} {g' : γ} (hI : C.Inv L G m) (ht : C.ph (G t) = .reg i jr sn e)
    (hg' : C.ph g' = .reg i jr sn' e) (hS : C.S.hist m' = C.S.hist m)
    (hE : C.Ep.hist m' = C.Ep.hist m) (hwt : m'.waiters = m.waiters) (hth : m'.threads = m.threads)
    (hk : C.Ep.key m' = C.Ep.key m) (hkL : L.key m' = L.key m)
    (hnq : C.qd m t = false)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hcnt : ∃ T, (∀ u, T ≤ u → C.ph (upd G t g' u) = .out) ∧
      wOf (C.lastS m') = C.nreg (upd G t g') T ∧ sOf (C.lastS m') ≤ C.claims L (upd G t g') m' T) :
    C.Inv L (upd G t g') m' :=
  hI.frame hS hE hk hkL (by rw [hwt]) (fun w hw _ _ => by rwa [hwt] at hw) (Nat.le_of_eq (by rw [hth]))
    hclk (fun h => by rw [hg', ht] at h; rcases h with h | h <;> cases h)
    (fun _ _ h => by rw [hg'] at h; cases h)
    (fun _ _ _ _ h => by
      rw [hg'] at h; cases h
      obtain ⟨h1, h2, h3, h4, h5⟩ := hI.reg t i jr sn e ht
      exact ⟨h1, h2, VClock.le_trans h3 (hclk t), h4, VClock.le_trans h5 (hclk t), i, sn, e, ht⟩)
    (fun h => by rw [hnq] at h; cases h)
    (fun _ w hw hwt' => by rw [hwt] at hw; exact hI.qw w hw (by rw [hwt', ht]; rfl))
    (fun h => by rw [hg'] at h; cases h)
    (fun _ => Nat.lt_of_lt_of_le (hI.ex t (by rw [ht]; exact nofun)) (Nat.le_of_eq (by rw [hth])))
    hcnt

/-- **The count after the waiter's return from its futex wait** (`reg i jr false e` to
`reg i jr true e`): its claim becomes `1`; nothing else changes. -/
theorem Inv.cnt_ret {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {i jr : Nat} {e : BitVec 32}
    {g' : γ} (hI : C.Inv L G m) (ht : C.ph (G t) = .reg i jr false e)
    (hg' : C.ph g' = .reg i jr true e) (hS : C.S.hist m' = C.S.hist m)
    (hE : C.Ep.hist m' = C.Ep.hist m) (hqd : ∀ u, C.qd m' u = C.qd m u)
    (hwk : ∀ u, u ≠ t → m'.woken.contains u = m.woken.contains u) :
    ∃ T, (∀ u, T ≤ u → C.ph (upd G t g' u) = .out) ∧
      wOf (C.lastS m') = C.nreg (upd G t g') T ∧ sOf (C.lastS m') ≤ C.claims L (upd G t g') m' T := by
  refine hI.cnt_frame hS (by rw [hE]) hqd (fun u hu _ h => by rw [hwk u hu]; exact h)
    (by rw [hg', ht]; rfl) (by rw [hg', ht]; rfl) ?_
  have h1 : ∀ aw, C.regCl m t aw (.reg i jr false e) ≤ 1 := fun aw => by
    simp only [regCl]; split <;> omega
  have h2 : ∀ aw, C.regCl m' t aw (.reg i jr true e) = 1 := fun aw => by simp [regCl]
  have := h1 (L.ph (G t) == .away)
  unfold cl; rw [upd_self, hg', ht, h2]; simp only [CPh.incN]; omega

/-- **The waiter's return from its futex wait** (`reg i jr false e` to `reg i jr true e`): after a
pending wake (`woken` loses `t`), a spurious return, or the kernel's read without sleeping. `hnq`:
it is not queued (library prerequisite 3); `hwk`: only `t`'s wake goes; `hE`, `hS`: the writes
stay; `hcl`: the clocks only grow. -/
theorem Inv.ret {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {i jr : Nat} {e : BitVec 32}
    {g' : γ} (hI : C.Inv L G m) (ht : C.ph (G t) = .reg i jr false e)
    (hg' : C.ph g' = .reg i jr true e) (hS : C.S.hist m' = C.S.hist m) (hE : C.Ep.hist m' = C.Ep.hist m)
    (hwt : m'.waiters = m.waiters) (hth : m'.threads = m.threads)
    (hk : C.Ep.key m' = C.Ep.key m) (hkL : L.key m' = L.key m)
    (hwk : ∀ u, u ≠ t → m'.woken.contains u = m.woken.contains u)
    (hnq : C.qd m t = false)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) :
    C.Inv L (upd G t g') m' :=
  hI.resn ht hg' hS hE hwt hth hk hkL hnq hclk
    (hI.cnt_ret ht hg' hS hE (fun u => by unfold qd; rw [hwt, hk]) hwk)

/-- **The count when the waiter leaves its futex wait by itself** (a timeout): its claim becomes `1`.
If it was queued it had none, and one waiter less can take a wake that is owed; if it was woken it had
the claim of that wake, which it takes with it. So no other waiter loses a wake. -/
theorem Inv.cnt_expire {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {i jr : Nat} {e : BitVec 32}
    {g' : γ} (hI : C.Inv L G m) (ht : C.ph (G t) = .reg i jr false e)
    (hg' : C.ph g' = .reg i jr true e) (hS : C.S.hist m' = C.S.hist m)
    (hE : C.Ep.hist m' = C.Ep.hist m) (hqd : ∀ u, u ≠ t → C.qd m' u = C.qd m u)
    (hwk : ∀ u, u ≠ t → m'.woken.contains u = m.woken.contains u) :
    ∃ T, (∀ u, T ≤ u → C.ph (upd G t g' u) = .out) ∧
      wOf (C.lastS m') = C.nreg (upd G t g') T ∧ sOf (C.lastS m') ≤ C.claims L (upd G t g') m' T := by
  have hph : ∀ u, u ≠ t → C.ph (upd G t g' u) = C.ph (G u) := fun u hu => by rw [upd_ne _ _ hu]
  have hlast : C.lastS m' = C.lastS m := by unfold FCond.lastS; rw [hS]
  obtain ⟨T₀, hT₀, hw₀, hs₀⟩ := hI.cnt
  obtain ⟨T, hT⟩ : ∃ T, T = Max.max T₀ (t + 1) := ⟨_, rfl⟩
  have hTT : T₀ ≤ T := hT ▸ Nat.le_max_left _ _
  have htT : t < T := hT ▸ Nat.le_max_right T₀ (t + 1)
  refine ⟨T, fun u hu => ?_, ?_, ?_⟩
  · have e' : u ≠ t := fun h => by subst h; exact absurd htT (Nat.not_lt.mpr hu)
    rw [hph u e']; exact hT₀ u (Nat.le_trans hTT hu)
  · rw [hlast, hw₀, ← nreg_ext hT₀ hTT]
    refine tsum_congr fun u _ => ?_
    by_cases hu : u = t
    · subst hu; rw [upd_self, hg', ht]; rfl
    · rw [hph u hu]
  · rw [hlast]
    have hs := hs₀
    rw [← claims_ext hT₀ hTT] at hs
    refine Nat.le_trans hs ?_
    unfold claims nq
    have hcl := tsum_upd (g := C.cl L G m) (g' := C.cl L (upd G t g') m') htT fun u hu => by
      unfold cl
      rw [upd_ne _ _ hu]
      unfold regCl
      rw [hqd u hu, hwk u hu, hE]
    have hnq := tsum_upd (g := fun u => if (C.ph (G u)).isReg && C.qd m u then 1 else 0)
      (g' := fun u => if (C.ph (upd G t g' u)).isReg && C.qd m' u then 1 else 0) htT fun u hu => by
        simp only [hph u hu, hqd u hu]
    have hwkN : tsum T (fun u => (C.ph (upd G t g' u)).wkN) = tsum T fun u => (C.ph (G u)).wkN :=
      tsum_congr fun u _ => by
        by_cases hu : u = t
        · subst hu; rw [upd_self, hg', ht]; rfl
        · rw [hph u hu]
    have hone : C.cl L (upd G t g') m' t = 1 := by
      unfold cl; rw [upd_self, hg']; simp [regCl, CPh.incN]
    have hold : C.cl L G m t + (if (C.ph (G t)).isReg && C.qd m t then 1 else 0) ≤ 1 := by
      unfold cl; rw [ht]
      cases hq : C.qd m t <;> simp only [regCl, CPh.incN, CPh.isReg, hq] <;> simp <;> split <;> omega
    rw [hwkN]
    omega

/-- **The waiter leaves its futex wait by itself** (a timeout; `reg i jr false e` to
`reg i jr true e`): it goes off the futex queue if it is still there, and takes its pending wake if
it has one. The other waiters' queue entries and wakes stay, as do the writes. -/
theorem Inv.expire {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {i jr : Nat} {e : BitVec 32}
    {g' : γ} (hI : C.Inv L G m) (ht : C.ph (G t) = .reg i jr false e)
    (hg' : C.ph g' = .reg i jr true e) (hS : C.S.hist m' = C.S.hist m)
    (hE : C.Ep.hist m' = C.Ep.hist m) (hwt : m'.waiters = m.waiters.filter (·.1 != t))
    (hth : m'.threads = m.threads)
    (hk : C.Ep.key m' = C.Ep.key m) (hkL : L.key m' = L.key m)
    (hwk : ∀ u, u ≠ t → m'.woken.contains u = m.woken.contains u)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) :
    C.Inv L (upd G t g') m' := by
  have hmem : ∀ w, w ∈ m'.waiters ↔ w ∈ m.waiters ∧ w.1 ≠ t := fun w => by
    rw [hwt, Array.mem_filter]; simp
  have hqd : ∀ u, u ≠ t → C.qd m' u = C.qd m u := fun u hu => by
    unfold qd
    rw [hk, Bool.eq_iff_iff, Array.any_eq_true', Array.any_eq_true']
    constructor
    · rintro ⟨w, hw, h⟩; exact ⟨w, ((hmem w).mp hw).1, h⟩
    · rintro ⟨w, hw, h⟩
      refine ⟨w, (hmem w).mpr ⟨hw, fun e => hu ?_⟩, h⟩
      rw [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.symm.trans e
  refine hI.frameSub hS hE hk hkL ?_ (fun w hw _ _ => ((hmem w).mp hw).1)
    (Nat.le_of_eq (by rw [hth])) hclk (fun h => by rw [hg', ht] at h; rcases h with h | h <;> cases h)
    (fun _ _ h => by rw [hg'] at h; cases h)
    (fun _ _ _ _ h => ?_) (fun h => ?_) (fun _ w hw hwt' => absurd hwt' ((hmem w).mp hw).2)
    (fun h => by rw [hg'] at h; cases h)
    (fun _ => Nat.lt_of_lt_of_le (hI.ex t (by rw [ht]; exact nofun)) (Nat.le_of_eq (by rw [hth])))
    (hI.cnt_expire ht hg' hS hE hqd hwk)
  · rw [hwt, Array.toList_filter, Array.toList_filter, Array.toList_filter]
    exact List.Sublist.filter _ List.filter_sublist
  · rw [hg'] at h; cases h
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI.reg t i jr false e ht
    exact ⟨h1, h2, VClock.le_trans h3 (hclk t), h4, VClock.le_trans h5 (hclk t), i, false, e, ht⟩
  · unfold qd at h
    obtain ⟨w, hw, h'⟩ := Array.any_eq_true'.mp h
    rw [Bool.and_eq_true, beq_iff_eq] at h'
    exact absurd h'.1 ((hmem w).mp hw).2

/-- **The waiter's loop-back** (`reg i jr true e` to `reg i jr false e`): it read state write `k`
(at least every write that happened before it, `hfl`) with `signals = 0`; no write, the futex
queue and the pending wakes stay, the clocks only grow. -/
theorem Inv.loopBack {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {i jr k : Nat}
    {e : BitVec 32} {g' : γ} (hI : C.Inv L G m) (ht : C.ph (G t) = .reg i jr true e)
    (hg' : C.ph g' = .reg i jr false e) (hS : C.S.hist m' = C.S.hist m)
    (hE : C.Ep.hist m' = C.Ep.hist m) (hwt : m'.waiters = m.waiters) (hwk : m'.woken = m.woken)
    (hth : m'.threads = m.threads)
    (hkE : C.Ep.key m' = C.Ep.key m) (hkL : L.key m' = L.key m)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hk : k < (C.S.hist m).size) (hfl : Word.Floor (C.S.hist m) (m.clocks[t]!) k)
    (hs0 : sOf (C.S.hist m)[k]! = 0) :
    C.Inv L (upd G t g') m' :=
  hI.resn ht hg' hS hE hwt hth hkE hkL (hI.qd_sn ht) hclk
    (hI.cnt_loopBack ht hg' hS hE (fun u => by unfold qd; rw [hwt, hkE]) hwk hk hfl hs0)

/-- **The waiter's acquire reload of the epoch** (`reg i jr true e` to `reg i' jr true e'`): it
read epoch write `i'` with the value `e'` and acquired its release clock (`hrel`); no write, the
futex queue stays, the other registered waiters keep their pending wakes, the clocks only
grow. -/
theorem Inv.reload {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {i jr i' : Nat}
    {e e' : BitVec 32} {g' : γ} (hI : C.Inv L G m) (ht : C.ph (G t) = .reg i jr true e)
    (hg' : C.ph g' = .reg i' jr true e') (hi' : i' < (C.Ep.hist m).size)
    (hv : (C.Ep.hist m)[i']!.Val e')
    (hrel : VClock.le (C.Ep.hist m)[i']!.relClock (m'.clocks[t]!) = true)
    (hS : C.S.hist m' = C.S.hist m) (hE : C.Ep.hist m' = C.Ep.hist m)
    (hwt : m'.waiters = m.waiters)
    (hwk : ∀ u, u ≠ t → m.woken.contains u = true → m'.woken.contains u = true)
    (hth : m'.threads = m.threads)
    (hk : C.Ep.key m' = C.Ep.key m) (hkL : L.key m' = L.key m)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) :
    C.Inv L (upd G t g') m' := by
  have hqd : ∀ u, C.qd m' u = C.qd m u := fun u => by unfold qd; rw [hwt, hk]
  refine hI.frame hS hE hk hkL (by rw [hwt]) (fun w hw _ _ => by rwa [hwt] at hw)
    (Nat.le_of_eq (by rw [hth])) hclk (fun h => by rw [hg', ht] at h; rcases h with h | h <;> cases h)
    (fun _ _ h => by rw [hg'] at h; cases h)
    (fun _ _ _ _ h => by
      rw [hg'] at h; cases h
      obtain ⟨-, -, -, h4, h5⟩ := hI.reg t i jr true e ht
      exact ⟨hi', hv, hrel, h4, VClock.le_trans h5 (hclk t), i, true, e, ht⟩)
    (fun h => by rw [hI.qd_sn ht] at h; cases h)
    (fun _ w hw hwt' => by rw [hwt] at hw; exact hI.qw w hw (by rw [hwt', ht]; rfl))
    (fun h => by rw [hg'] at h; cases h)
    (fun _ => Nat.lt_of_lt_of_le (hI.ex t (by rw [ht]; exact nofun)) (Nat.le_of_eq (by rw [hth])))
    (hI.cnt_frame hS (by rw [hE]) hqd (fun u hu _ => hwk u hu) (by rw [hg', ht]; rfl)
      (by rw [hg', ht]; rfl) ?_)
  unfold cl regCl; rw [upd_self, hg', ht]; simp [CPh.incN]

/-- **A step that keeps every thread's place** (anyone's memory step outside the condition's
words): both words' writes and the epoch's part of the futex queue stay, a new queue entry is at
the mutex, the registered waiters keep their pending wakes, the threads and clocks only grow. -/
theorem Inv.stay {G : ThreadId → γ} {m m' : Mem} (hI : C.Inv L G m)
    (hS : C.S.hist m' = C.S.hist m) (hE : C.Ep.hist m' = C.Ep.hist m)
    (hk : C.Ep.key m' = C.Ep.key m) (hkL : L.key m' = L.key m)
    (hwq : m'.waiters.filter (·.2 == C.Ep.key m) = m.waiters.filter (·.2 == C.Ep.key m))
    (hwt : ∀ w ∈ m'.waiters, w.2 ≠ L.key m → w ∈ m.waiters)
    (hwk : ∀ u, (C.ph (G u)).isReg → m.woken.contains u = true → m'.woken.contains u = true)
    (hth : m.threads.size ≤ m'.threads.size)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) : C.Inv L G m' := by
  have := hI.frame (t := 0) (g' := G 0) hS hE hk hkL hwq (fun w hw _ hl => hwt w hw hl) hth hclk
    (fun _ => ⟨rfl, rfl, id⟩)
    (fun i e h => let ⟨h1, h2, h3⟩ := hI.ld 0 i e h; ⟨h1, h2, VClock.le_trans h3 (hclk 0)⟩)
    (fun i jr sn e h => let ⟨h1, h2, h3, h4, h5⟩ := hI.reg 0 i jr sn e h
      ⟨h1, h2, VClock.le_trans h3 (hclk 0), h4, VClock.le_trans h5 (hclk 0), i, sn, e, h⟩)
    (fun h => let ⟨i, jr, e, h1⟩ := hI.qd_reg h; ⟨i, jr, e, h1, hI.qd_away h⟩)
    (fun hw w hm h0 => by
      by_cases hl : w.2 = L.key m
      · exact .inr hl
      · exact hI.qw w (hwt w hm hl) (by rw [h0]; exact hw))
    (fun h => ⟨hI.crit 0 h, hI.room 0 h, fun u hu => by
      cases hc : (C.ph (G u)).crit
      · rfl
      · exact absurd (hI.crit1 u 0 hc h) hu⟩)
    (fun h => Nat.lt_of_lt_of_le (hI.ex 0 h) hth)
    (hI.cnt_frame hS (by rw [hE]) (qd_filter hk hwq) (fun u _ => hwk u) rfl rfl (by
      rw [upd_same]; unfold cl
      exact Nat.add_le_add_left (regCl_mono (qd_filter hk hwq 0) (by rw [hE]) (hwk 0)) _))
  rwa [upd_same] at this

/-- **A thread out of the condition's code takes another ghost value out of it**, at the same
memory (a client's change of its program place or part): no write, no queue entry, and `t`'s
place and claim stay those of `out` (`Inv.frame`). -/
theorem Inv.out_upd {G : ThreadId → γ} {m : Mem} {t : ThreadId} {g : γ} (hI : C.Inv L G m)
    (h₀ : C.ph (G t) = .out) (h₁ : C.ph g = .out) : C.Inv L (upd G t g) m :=
  hI.frame rfl rfl rfl rfl rfl (fun w hw _ _ => hw) (Nat.le_refl _)
    (fun _ => VClock.le_refl _)
    (fun h => by rw [h₁, h₀] at h; rcases h with h | h <;> cases h)
    (fun _ _ h => by rw [h₁] at h; cases h) (fun _ _ _ _ h => by rw [h₁] at h; cases h)
    (fun h => by obtain ⟨_, _, _, h'⟩ := hI.qd_reg h; rw [h₀] at h'; cases h')
    (fun h => by rw [h₁] at h; cases h) (fun h => by rw [h₁] at h; cases h)
    (fun h => absurd h₁ h)
    (hI.cnt_frame rfl rfl (fun _ => rfl) (fun _ _ _ h => h) (by rw [h₁, h₀]) (by rw [h₁, h₀])
      (by simp [cl, h₁, h₀, regCl, CPh.incN]))

/-- **A step of `t` outside the condition's code** (another component's code, e.g. an event's):
`t` keeps its place in the condition, its lock place in the condition's busy code, and as a
registered waiter stays in a futex wait it is in (`hlaw`: lock place `away`); both words' writes
and the epoch's part of the futex queue stay; a new queue entry off the mutex is `t`'s, out of the
waiter's places; the registered waiters keep their pending wakes (`t` only while it is `away`:
elsewhere its claim does not rest on one); the threads and clocks only grow. -/
theorem Inv.other {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {g' : γ} (hI : C.Inv L G m)
    (hph : C.ph g' = C.ph (G t)) (hlph : (C.ph (G t)).busy = true → L.ph g' = L.ph (G t))
    (hlaw : (C.ph (G t)).isReg → L.ph (G t) = .away → L.ph g' = .away)
    (hsxt : C.sx (G t) → C.sx g')
    (hS : C.S.hist m' = C.S.hist m) (hE : C.Ep.hist m' = C.Ep.hist m)
    (hk : C.Ep.key m' = C.Ep.key m) (hkL : L.key m' = L.key m)
    (hwq : m'.waiters.filter (·.2 == C.Ep.key m) = m.waiters.filter (·.2 == C.Ep.key m))
    (hwt : ∀ w ∈ m'.waiters, w.2 ≠ L.key m →
      w ∈ m.waiters ∨ (w.1 = t ∧ (C.ph (G t)).waits = false))
    (hwk : ∀ u, (C.ph (G u)).isReg → (u = t → L.ph (G t) = .away) →
      m.woken.contains u = true → m'.woken.contains u = true)
    (hth : m.threads.size ≤ m'.threads.size)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) :
    C.Inv L (upd G t g') m' := by
  refine hI.frame hS hE hk hkL hwq (fun w hw hne hl => (hwt w hw hl).resolve_right fun h => hne h.1)
    hth
    hclk (fun h => ⟨hph, hlph ?_, hsxt⟩)
    (fun i e h => by
      rw [hph] at h
      obtain ⟨h1, h2, h3⟩ := hI.ld t i e h
      exact ⟨h1, h2, VClock.le_trans h3 (hclk t)⟩)
    (fun i jr sn e h => by
      rw [hph] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := hI.reg t i jr sn e h
      exact ⟨h1, h2, VClock.le_trans h3 (hclk t), h4, VClock.le_trans h5 (hclk t), i, sn, e, h⟩)
    (fun h => by
      obtain ⟨i, jr, e, h1⟩ := hI.qd_reg h
      exact ⟨i, jr, e, by rw [hph]; exact h1, hlaw (by rw [h1]; rfl) (hI.qd_away h)⟩)
    (fun hw w hm h0 => by
      by_cases hl : w.2 = L.key m
      · exact .inr hl
      · rcases hwt w hm hl with h | ⟨-, hn⟩
        · exact hI.qw w h (by rw [h0, ← hph]; exact hw)
        · rw [← hph, hw] at hn; cases hn)
    (fun h => by
      rw [hph] at h
      refine ⟨by rw [hlph (by unfold CPh.busy; rw [h]; rfl)]; exact hI.crit t h, hI.room t h,
        fun u hu => ?_⟩
      cases hc : (C.ph (G u)).crit
      · rfl
      · exact absurd (hI.crit1 u t hc h) hu)
    (fun h => Nat.lt_of_lt_of_le (hI.ex t (by rwa [hph] at h)) hth)
    (hI.cnt_frame hS (by rw [hE]) (qd_filter hk hwq) (fun u hu hr => hwk u hr fun e => absurd e hu)
      (by rw [hph]) (by rw [hph])
      (by
        unfold cl; rw [upd_self, hph]
        exact Nat.add_le_add_left (regCl_le (qd_filter hk hwq t) (Nat.le_of_eq (by rw [hE]))
          fun hr ha hw => by
            rw [beq_iff_eq] at ha
            exact ⟨by rw [beq_iff_eq]; exact hlaw hr ha, hwk t hr (fun _ => ha) hw⟩) _))
  have hs : (C.ph (G t)).sig := by
    rcases h with h | h
    · rwa [hph] at h
    · exact h
  unfold CPh.busy; rw [hs, Bool.or_true]

/-- **A lock step** by `t` out of the condition's busy code and out of a futex wait (`ha`; for
the client's `FLock.Fits.stable`, whose `ok` excludes busy threads): the lock's step keeps both
words (`Word.Ok.lockStep`), the epoch's part of the futex queue (`LockWord.Step.waiters`) and the
other threads' pending wakes; `t`'s claim does not rest on a pending wake (it is not `away`), so
it does not drop. -/
theorem Inv.lstep {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {p : LPh} {h : Res}
    {A : ThreadId → Prop} (hI : C.Inv L G m) (hwS : C.S.Ok m A) (hwE : C.Ep.Ok m A)
    (hapS : C.S.ApartL L.toLockWord) (hapE : C.Ep.ApartL L.toLockWord) (hkne : C.Ep.key m ≠ L.key m)
    (hb : (C.ph (G t)).busy = false) (ha : L.ph (G t) ≠ .away)
    (hph : ∀ g q h, C.ph (L.set g q h) = C.ph g) (hs : L.Step t m m') :
    C.Inv L (upd G t (L.set (G t) p h)) m' := by
  have hpt : C.ph (L.set (G t) p h) = C.ph (G t) := hph _ _ _
  have hnc : (C.ph (G t)).crit = false := by
    unfold CPh.busy at hb; revert hb; cases (C.ph (G t)).crit <;> simp
  have hns : (C.ph (G t)).sig = false := by
    unfold CPh.busy at hb; revert hb; cases (C.ph (G t)).sig <;> simp
  have hS : C.S.hist m' = C.S.hist m := (hwS.lockStep hs hapS).2
  have hE : C.Ep.hist m' = C.Ep.hist m := (hwE.lockStep hs hapE).2
  have hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true := fun u => by
    by_cases e : u = t
    · subst e; exact hs.mine
    · rw [hs.others u e]; exact VClock.le_refl _
  -- the epoch's part of the queue is in the part off the mutex, which the step keeps
  have hwq := hs.waitersAt hkne
  have hk : C.Ep.key m' = C.Ep.key m := hwE.key_of_addrs hs.addrs
  have hqd := qd_filter (C := C) hk hwq
  have hnq : C.qd m t = false := by
    cases hq : C.qd m t
    · rfl
    · exact absurd (hI.qd_away hq) ha
  refine hI.frame hS hE hk hs.key hwq (fun w hw _ hl => (hs.waiters_mem w hl).mp hw)
    (Nat.le_of_eq (by rw [hs.threads])) hclk
    (fun h' => by rw [hpt] at h'; rcases h' with h' | h' <;> rw [hns] at h' <;> cases h')
    (fun i e h' => by rw [hpt] at h'; rw [h'] at hnc; cases hnc)
    (fun i jr sn e h' => by
      rw [hpt] at h'
      obtain ⟨h1, h2, h3, h4, h5⟩ := hI.reg t i jr sn e h'
      exact ⟨h1, h2, VClock.le_trans h3 (hclk t), h4, VClock.le_trans h5 (hclk t), i, sn, e, h'⟩)
    (fun h' => by rw [hnq] at h'; cases h')
    (fun hw w hm hwt => by
      by_cases hl : w.2 = L.key m
      · exact .inr hl
      · exact hI.qw w ((hs.waiters_mem w hl).mp hm) (by rw [hwt]; rwa [hpt] at hw))
    (fun h' => by rw [hpt, hnc] at h'; cases h')
    (fun h' => by rw [hs.threads]; exact hI.ex t (by rwa [hpt] at h'))
    (hI.cnt_frame hS (by rw [hE]) hqd (fun u hu _ h' => hs.woken u hu h') (by rw [hpt])
      (by rw [hpt]) ?_)
  -- `t`'s claim: before the step it does not count a pending wake
  unfold cl; rw [upd_self, hpt]
  refine Nat.add_le_add_left (regCl_le (hqd t) (Nat.le_of_eq (by rw [hE])) fun _ haw _ => ?_) _
  exact absurd (beq_iff_eq.mp haw) ha

/-- The newest write of a word with a write pushed. -/
theorem last_push {h : Array Word.Entry} {x : Word.Entry} :
    (h.push x)[(h.push x).size - 1]! = x := by
  simp only [Array.size_push, Nat.add_sub_cancel]; exact Word.get_push_eq

/-! ## The state's writes, for a client's history facts -/

/-- The newest state write with the same writes. -/
theorem lastS_congr {m m' : Mem} (h : C.S.hist m' = C.S.hist m) : C.lastS m' = C.lastS m := by
  unfold lastS; rw [h]

/-- The newest state write after a new write `x` is `x`. -/
theorem lastS_push {m m' : Mem} {x : Word.Entry} (h : C.S.hist m' = (C.S.hist m).push x) :
    C.lastS m' = x := by
  unfold lastS; rw [h]; exact last_push

theorem Sated.congr {m m' : Mem} (h : C.S.hist m' = C.S.hist m) : C.Sated m' ↔ C.Sated m := by
  unfold Sated; rw [lastS_congr h]

theorem RegW.congr {m m' : Mem} (h : C.S.hist m' = C.S.hist m) {j : Nat} :
    C.RegW m' j ↔ C.RegW m j := by
  unfold RegW; rw [h]

/-- A first registration after a new state write `x`: one before it, or the new write itself. -/
theorem RegW.push {m m' : Mem} {x : Word.Entry} (h : C.S.hist m' = (C.S.hist m).push x)
    {j : Nat} (hj : C.RegW m' j) :
    C.RegW m j ∨ (j = (C.S.hist m).size ∧ wOf (C.lastS m) = 0 ∧ wOf x = 1) := by
  obtain ⟨h0, hjs, hw0, hw1⟩ := hj
  rw [h, Array.size_push] at hjs
  rw [h] at hw0 hw1
  by_cases e : j < (C.S.hist m).size
  · rw [Word.get_push_lt e] at hw1
    rw [Word.get_push_lt (by omega)] at hw0
    exact .inl ⟨h0, e, hw0, hw1⟩
  · obtain rfl : j = (C.S.hist m).size := by omega
    rw [Word.get_push_eq] at hw1
    rw [Word.get_push_lt (by omega)] at hw0
    exact .inr ⟨rfl, hw0, hw1⟩

/-- A new state write is one of the kinds of `SStep` from the newest one before it. -/
theorem Inv.step_push {G : ThreadId → γ} {m m' : Mem} {x : Word.Entry} (hI : C.Inv L G m')
    (hpos : 0 < (C.S.hist m).size) (h : C.S.hist m' = (C.S.hist m).push x) :
    C.SStep (C.lastS m) x := by
  have hst := hI.steps ((C.S.hist m).size - 1) (by rw [h, Array.size_push]; omega)
  rwa [h, Word.get_push_lt (by omega),
    show (C.S.hist m).size - 1 + 1 = (C.S.hist m).size by omega, Word.get_push_eq] at hst

/-- After a new state write that registers no thread (`waiters` does not rise), `Sated` stays:
no post follows a sated write. -/
theorem Inv.sated_push {G : ThreadId → γ} {m m' : Mem} {x : Word.Entry} (hI : C.Inv L G m')
    (hpos : 0 < (C.S.hist m).size) (h : C.S.hist m' = (C.S.hist m).push x) (hs : C.Sated m)
    (hw : wOf x ≤ wOf (C.lastS m)) : C.Sated m' := by
  have hst := hI.step_push hpos h
  unfold Sated at hs ⊢
  rw [lastS_push h]
  unfold SStep at hst
  omega

/-- **Only a registration raises the waiters without a signal** (`waiters - signals`): from
state write `k` to a later write `k + d` with no registration between them (`waiters` does not
rise from a write to the next), `waiters` is not higher, and `waiters - signals` is not either
(`steps`: a post lowers it, a consume keeps it). `Inv.sated_push` is one such write after a sated
one. -/
theorem Inv.unserved_le {G : ThreadId → γ} {m : Mem} (hI : C.Inv L G m) {k : Nat} :
    ∀ d, k + d < (C.S.hist m).size →
    (∀ p, k ≤ p → p < k + d → wOf (C.S.hist m)[p + 1]! ≤ wOf (C.S.hist m)[p]!) →
    wOf (C.S.hist m)[k + d]! ≤ wOf (C.S.hist m)[k]! ∧
      wOf (C.S.hist m)[k + d]! + sOf (C.S.hist m)[k]! ≤
        wOf (C.S.hist m)[k]! + sOf (C.S.hist m)[k + d]! := by
  intro d
  induction d with
  | zero => intro _ _; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ d ih =>
    intro hd hnr
    have hst := hI.steps (k + d) (by omega)
    have hn := hnr (k + d) (by omega) (by omega)
    obtain ⟨h1, h2⟩ := ih (by omega) fun p hp hp' => hnr p hp (by omega)
    unfold SStep at hst
    rw [show k + (d + 1) = k + d + 1 by omega]
    omega

/-- **A post** (`signal`'s or `broadcast`'s release `cmpxchg`) by `t`, out of the condition's
code, outside or holding the mutex, that may signal: the state's new write `x` keeps `waiters`
and raises `signals` by at most `n` up to `waiters`; `t` goes to `inc q n` with `q` the new
write, which happened before it (`hxc`). -/
theorem Inv.post {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {n : Nat} {g' : γ}
    {x : Word.Entry} {sh : Array Word.Entry} {c : VClock} (hI : C.Inv L G m)
    (ht : C.ph (G t) = .sl sh c)
    (hg' : C.ph g' = .inc (C.S.hist m).size n (C.S.hist m'))
    (hlg : L.ph g' = .out ∨ L.ph g' = .holds)
    (hsx : C.sx g') (hS : C.S.hist m' = (C.S.hist m).push x) (hx : x.Val (val x))
    (hxw : wOf x = wOf (C.lastS m)) (hxs : sOf (C.lastS m) < sOf x) (hxsw : sOf x ≤ wOf x)
    (hxn : sOf x ≤ sOf (C.lastS m) + n) (hxc : VClock.le x.clock (m'.clocks[t]!) = true)
    (hE : C.Ep.hist m' = C.Ep.hist m) (hwt : m'.waiters = m.waiters) (hwk : m'.woken = m.woken)
    (hth : m'.threads = m.threads) (htn : t < m.threads.size)
    (hk : C.Ep.key m' = C.Ep.key m) (hkL : L.key m' = L.key m)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) :
    C.Inv L (upd G t g') m' := by
  have hph : ∀ u, u ≠ t → C.ph (upd G t g' u) = C.ph (G u) := fun u hu => by rw [upd_ne _ _ hu]
  have hqd : ∀ u, C.qd m' u = C.qd m u := fun u => by unfold qd; rw [hwt, hk]
  have hpos := hI.spos
  have hlast : C.lastS m' = x := by unfold FCond.lastS; rw [hS]; exact last_push
  have hlt : ∀ k, k < (C.S.hist m).size → (C.S.hist m')[k]! = (C.S.hist m)[k]! := fun k hk => by
    rw [hS]; exact Word.get_push_lt hk
  have hnew : (C.S.hist m')[(C.S.hist m).size]! = x := by rw [hS]; exact Word.get_push_eq
  have hsz : (C.S.hist m').size = (C.S.hist m).size + 1 := by rw [hS]; simp
  have hold : C.lastS m = (C.S.hist m)[(C.S.hist m).size - 1]! := rfl
  have hnr : ∀ u p, C.ph (upd G t g' u) = p → p.isReg = true → u ≠ t := fun u p h hp hu => by
    subst hu; rw [upd_self, hg'] at h; rw [← h] at hp; cases hp
  have hncr : ∀ u, (C.ph (upd G t g' u)).crit → u ≠ t := fun u h hu => by
    subst hu; rw [upd_self, hg'] at h; cases h
  have hninc₀ : ∀ v q n sh, C.ph (G v) = .inc q n sh → v ≠ t := fun v q n sh h hv => by
    subst hv; rw [ht] at h; cases h
  have hcnt := hI.cnt_post ht hg' (by rw [hlast, hxw]) (by rw [hlast]; exact hxn) (by rw [hE]) hqd
    (by rw [hwk])
  refine ⟨by omega, fun k hk => ?_, fun k hk => ?_, by rw [hE]; exact hI.e32,
    by rw [hE]; exact hI.ep, fun q h0 hq hlt' => ?_, fun v q n' sh' h => ?_, fun u i e h => ?_,
    fun u i jr sn e h => ?_, fun w hw hp => ?_, fun w hw hp => ?_, hcnt, fun u h => ?_,
    fun u h => ?_, fun u v hu hv => ?_, fun u h => ?_, fun u h => ?_, fun u h => ?_,
    by rw [hwt, hk]; exact hI.qnd, fun u sh' h => ?_, fun u sh' c' h => ?_,
    hI.regw_step (.inr ⟨x, hS⟩) (fun _ _ _ _ h => by rw [hg'] at h; cases h) hcnt⟩
  · -- (H1) values
    by_cases hk' : k < (C.S.hist m).size
    · rw [hlt k hk']; exact hI.sv k hk'
    · obtain rfl : k = (C.S.hist m).size := by omega
      rw [hnew]; exact ⟨hx, hxsw⟩
  · -- (H1) steps
    by_cases hk' : k + 1 < (C.S.hist m).size
    · rw [hlt k (by omega), hlt (k + 1) hk']; exact hI.steps k hk'
    · obtain rfl : k = (C.S.hist m).size - 1 := by omega
      rw [hlt _ (by omega), show (C.S.hist m).size - 1 + 1 = (C.S.hist m).size by omega, hnew,
        ← hold]
      exact .inr (.inl ⟨hxw, hxs, by omega⟩)
  · -- (H2) the new write is `t`'s own post
    rw [hsz] at hq; rw [hE]
    by_cases hq' : q < (C.S.hist m).size
    · rw [hlt q hq', hlt (q - 1) (by omega)] at hlt' ⊢
      rcases hI.pub q h0 hq' hlt' with ⟨v, n'', sh', hv, hn⟩ | ⟨b, hb, hc⟩
      · refine .inl ⟨v, n'', sh', ?_, hn⟩
        rw [hph v (hninc₀ v _ _ _ hv)]; exact hv
      · exact .inr ⟨b, hb, hc⟩
    · obtain rfl : q = (C.S.hist m).size := by omega
      rw [hnew, hlt _ (by omega), ← hold]
      exact .inl ⟨t, n, _, by rw [upd_self, hg'], by omega⟩
  · by_cases hvt : v = t
    · subst hvt; rw [upd_self, hg'] at h; cases h
      rw [hsz, hnew]; exact ⟨hpos, by omega, hxc⟩
    · rw [hph v hvt] at h
      obtain ⟨h1, h2, h3⟩ := hI.inc v q n' sh' h
      rw [hsz, hlt q h2]; exact ⟨h1, by omega, VClock.le_trans h3 (hclk v)⟩
  · have hut : u ≠ t := fun hu => by subst hu; rw [upd_self, hg'] at h; cases h
    rw [hph u hut] at h
    obtain ⟨h1, h2, h3⟩ := hI.ld u i e h
    rw [hE]; exact ⟨h1, h2, VClock.le_trans h3 (hclk u)⟩
  · have hut := hnr u _ h rfl
    rw [hph u hut] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ :=hI.reg u i jr sn e h
    rw [hE, hsz, hlt jr h4]
    exact ⟨h1, h2, VClock.le_trans h3 (hclk u), by omega, VClock.le_trans h5 (hclk u)⟩
  · rw [hwt] at hw; rw [hk] at hp
    obtain ⟨i, jr, e, h, ha⟩ := hI.q w hw hp
    have hwt' : w.1 ≠ t := fun e' => by rw [e', ht] at h; cases h
    rw [upd_ne _ _ hwt']; exact ⟨i, jr, e, h, ha⟩
  · rw [hwt] at hw; rw [hk, hkL]
    have hwt' : w.1 ≠ t := fun e' => by rw [e', upd_self, hg'] at hp; cases hp
    rw [hph _ hwt'] at hp; exact hI.qw w hw hp
  · rw [hth]
    by_cases hu : u = t
    · subst hu; exact htn
    · rw [hph u hu] at h; exact hI.ex u h
  · have hut := hncr u h; rw [hph u hut] at h; rw [hlast, hxw]; exact hI.room u h
  · rw [hph u (hncr u hu)] at hu; rw [hph v (hncr v hv)] at hv; exact hI.crit1 u v hu hv
  · have hut := hncr u h; rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.crit u h
  · by_cases hut : u = t
    · subst hut; rw [upd_self]; exact hlg
    · rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.lp u h
  · by_cases hut : u = t
    · subst hut; rw [upd_self]; exact hsx
    · rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.sx u h
  · by_cases hut : u = t
    · subst hut; rw [upd_self, hg'] at h; cases h; exact Word.Prefix.self m'
    · rw [hph u hut] at h; exact (hI.snap u sh' h).extend (.of_push hS)
  · by_cases hut : u = t
    · subst hut; rw [upd_self, hg'] at h; cases h
    · rw [hph u hut] at h; exact VClock.le_trans (hI.snapC u sh' c' h) (hclk u)

/-- **A registered waiter leaves** (its `cmpxchg` of the state) by `t` at `reg i jr true e`: the
state's new write `x` has one waiter fewer and no more signals (`hxs`), and is one of the kinds of
`SStep` (`hst`). Its claim goes with a signal: `t` takes one, or none is left, or `t` owes the wake
itself (`hp`: it goes to `inc q 1` with `q` the new write, which happened before it). -/
theorem Inv.unreg {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {i jr : Nat} {e : BitVec 32}
    {g' : γ} {x : Word.Entry} (hI : C.Inv L G m) (ht : C.ph (G t) = .reg i jr true e)
    (hp : (C.ph g' = .out ∧ (sOf x = 0 ∨ sOf x + 1 = sOf (C.lastS m))) ∨
      (C.ph g' = .inc (C.S.hist m).size 1 (C.S.hist m') ∧ (L.ph g' = .out ∨ L.ph g' = .holds) ∧
        C.sx g' ∧ VClock.le x.clock (m'.clocks[t]!) = true))
    (hS : C.S.hist m' = (C.S.hist m).push x) (hx : x.Val (val x))
    (hst : C.SStep (C.lastS m) x) (hxw : wOf x + 1 = wOf (C.lastS m))
    (hxs : sOf x ≤ sOf (C.lastS m)) (hxsw : sOf x ≤ wOf x)
    (hE : C.Ep.hist m' = C.Ep.hist m) (hwt : m'.waiters = m.waiters) (hwk : m'.woken = m.woken)
    (hth : m'.threads = m.threads) (hk : C.Ep.key m' = C.Ep.key m) (hkL : L.key m' = L.key m)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) :
    C.Inv L (upd G t g') m' := by
  have hph : ∀ u, u ≠ t → C.ph (upd G t g' u) = C.ph (G u) := fun u hu => by rw [upd_ne _ _ hu]
  -- `t` is no waiter after the step
  have hwt₀ : (C.ph g').waits = false ∧ (C.ph g').crit = false := by
    rcases hp with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> exact ⟨rfl, rfl⟩
  have hout : ∀ u, (C.ph (upd G t g' u)).waits = true → u ≠ t := fun u h hu => by
    subst hu; rw [upd_self, hwt₀.1] at h; cases h
  have hncr : ∀ u, (C.ph (upd G t g' u)).crit = true → u ≠ t := fun u h hu => by
    subst hu; rw [upd_self, hwt₀.2] at h; cases h
  have hqd : ∀ u, C.qd m' u = C.qd m u := fun u => by unfold qd; rw [hwt, hk]
  have hpos := hI.spos
  have hlast : C.lastS m' = x := by unfold FCond.lastS; rw [hS]; exact last_push
  have hlt : ∀ k, k < (C.S.hist m).size → (C.S.hist m')[k]! = (C.S.hist m)[k]! := fun k hk => by
    rw [hS]; exact Word.get_push_lt hk
  have hnew : (C.S.hist m')[(C.S.hist m).size]! = x := by rw [hS]; exact Word.get_push_eq
  have hsz : (C.S.hist m').size = (C.S.hist m).size + 1 := by rw [hS]; simp
  have hold : C.lastS m = (C.S.hist m)[(C.S.hist m).size - 1]! := rfl
  have hcnt := hI.cnt_unreg (g' := g') (m' := m') ht
    (hp.imp And.left fun h => ⟨_, _, h.1⟩) (by rw [hlast]; exact hxw)
    (by
      rw [hlast]
      rcases hp with ⟨h, h0 | h0⟩ | ⟨h, -⟩ <;> rw [h] <;> simp only [CPh.incN] <;> omega)
    (by rw [hE]) hqd (by rw [hwk])
  refine ⟨by omega, fun k hk => ?_, fun k hk => ?_, by rw [hE]; exact hI.e32,
    by rw [hE]; exact hI.ep, fun q h0 hq hlt' => ?_, fun v q n' sh h => ?_, fun u i' e' h => ?_,
    fun u i' jr' sn' e' h => ?_, fun w hw hp => ?_, fun w hw hp => ?_, hcnt, fun u h => ?_,
    fun u h => ?_, fun u v hu hv => ?_, fun u h => ?_, fun u h => ?_, fun u h => ?_,
    by rw [hwt, hk]; exact hI.qnd, fun u sh h => ?_, fun u sh c h => ?_,
    hI.regw_step (.inr ⟨x, hS⟩) (fun _ _ _ _ h => by rw [h] at hwt₀; cases hwt₀.1) hcnt⟩
  · by_cases hk' : k < (C.S.hist m).size
    · rw [hlt k hk']; exact hI.sv k hk'
    · obtain rfl : k = (C.S.hist m).size := by omega
      rw [hnew]; exact ⟨hx, hxsw⟩
  · by_cases hk' : k + 1 < (C.S.hist m).size
    · rw [hlt k (by omega), hlt (k + 1) hk']; exact hI.steps k hk'
    · obtain rfl : k = (C.S.hist m).size - 1 := by omega
      rw [hlt _ (by omega), show (C.S.hist m).size - 1 + 1 = (C.S.hist m).size by omega, hnew,
        ← hold]
      exact hst
  · rw [hsz] at hq; rw [hE]
    by_cases hq' : q < (C.S.hist m).size
    · rw [hlt q hq', hlt (q - 1) (by omega)] at hlt' ⊢
      rcases hI.pub q h0 hq' hlt' with ⟨v, n'', sh, hv, hn⟩ | ⟨b, hb, hc⟩
      · refine .inl ⟨v, n'', sh, ?_, hn⟩
        have hvt : v ≠ t := fun e' => by rw [e', ht] at hv; cases hv
        rw [hph v hvt]; exact hv
      · exact .inr ⟨b, hb, hc⟩
    · obtain rfl : q = (C.S.hist m).size := by omega
      rw [hnew, hlt _ (by omega), ← hold] at hlt'
      omega
  · by_cases hvt : v = t
    · subst hvt; rw [upd_self] at h
      rcases hp with ⟨h', -⟩ | ⟨h', -, -, hc⟩ <;> rw [h'] at h <;> cases h
      rw [hsz, hnew]; exact ⟨hpos, by omega, hc⟩
    · rw [hph v hvt] at h
      obtain ⟨h1, h2, h3⟩ := hI.inc v q n' sh h
      rw [hsz, hlt q h2]; exact ⟨h1, by omega, VClock.le_trans h3 (hclk v)⟩
  · have hut := hout u (by rw [h]; rfl)
    rw [hph u hut] at h
    obtain ⟨h1, h2, h3⟩ := hI.ld u i' e' h
    rw [hE]; exact ⟨h1, h2, VClock.le_trans h3 (hclk u)⟩
  · have hut := hout u (by rw [h]; rfl)
    rw [hph u hut] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ :=hI.reg u i' jr' sn' e' h
    rw [hE, hsz, hlt jr' h4]
    exact ⟨h1, h2, VClock.le_trans h3 (hclk u), by omega, VClock.le_trans h5 (hclk u)⟩
  · rw [hwt] at hw; rw [hk] at hp
    obtain ⟨i', jr', e', h, ha⟩ := hI.q w hw hp
    have hwt' : w.1 ≠ t := fun e'' => by rw [e'', ht] at h; cases h
    rw [upd_ne _ _ hwt']; exact ⟨i', jr', e', h, ha⟩
  · rw [hwt] at hw; rw [hk, hkL]
    have hwt' := hout w.1 hp
    rw [hph _ hwt'] at hp; exact hI.qw w hw hp
  · rw [hth]
    by_cases hut : u = t
    · rw [hut]; exact hI.ex t (by rw [ht]; exact nofun)
    · rw [hph u hut] at h; exact hI.ex u h
  · rw [hph u (hncr u h)] at h; have := hI.room u h; rw [hlast]; omega
  · rw [hph u (hncr u hu)] at hu; rw [hph v (hncr v hv)] at hv; exact hI.crit1 u v hu hv
  · have hut := hncr u h
    rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.crit u h
  · by_cases hut : u = t
    · subst hut; rw [upd_self] at h ⊢
      rcases hp with ⟨h', -⟩ | ⟨-, hl, -⟩
      · rw [h'] at h; cases h
      · exact hl
    · rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.lp u h
  · by_cases hut : u = t
    · subst hut; rw [upd_self] at h ⊢
      rcases hp with ⟨h', -⟩ | ⟨-, -, hsx, -⟩
      · rw [h'] at h; cases h
      · exact hsx
    · rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.sx u h
  · by_cases hut : u = t
    · subst hut; rw [upd_self] at h
      rcases hp with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] at h <;> cases h
      exact Word.Prefix.self m'
    · rw [hph u hut] at h; exact (hI.snap u sh h).extend (.of_push hS)
  · by_cases hut : u = t
    · subst hut; rw [upd_self] at h
      rcases hp with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] at h <;> cases h
    · rw [hph u hut] at h; exact VClock.le_trans (hI.snapC u sh c h) (hclk u)

/-- **A consume** (the waiter's acquire `cmpxchg` `(w, s) → (w - 1, s - 1)`) by `t` at
`reg i jr true e`, which leaves the condition's code: the state's new write `x` (`Inv.unreg`). -/
theorem Inv.consume {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {i jr : Nat} {e : BitVec 32}
    {g' : γ} {x : Word.Entry} (hI : C.Inv L G m) (ht : C.ph (G t) = .reg i jr true e)
    (hg' : C.ph g' = .out) (hS : C.S.hist m' = (C.S.hist m).push x) (hx : x.Val (val x))
    (hxw : wOf x + 1 = wOf (C.lastS m)) (hxs : sOf x + 1 = sOf (C.lastS m))
    (hE : C.Ep.hist m' = C.Ep.hist m) (hwt : m'.waiters = m.waiters) (hwk : m'.woken = m.woken)
    (hth : m'.threads = m.threads) (hk : C.Ep.key m' = C.Ep.key m) (hkL : L.key m' = L.key m)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) :
    C.Inv L (upd G t g') m' :=
  have hsw := hI.s_le_w
  hI.unreg ht (.inl ⟨hg', .inr hxs⟩) hS hx (.inr (.inr (.inl ⟨hxw, hxs⟩))) hxw (by omega) (by omega)
    hE hwt hwk hth hk hkL hclk

/-- `waiters += 1` with room (`waiters < 65535`): one waiter more and the same signals. -/
theorem wOf_sOf_succ {x y : Word.Entry} (hy : val y = val x + 1) (h : wOf x < 65535) :
    wOf y = wOf x + 1 ∧ sOf y = sOf x := by
  unfold wOf sOf at *
  rw [hy, BitVec.toNat_add]
  have := (val x).isLt
  have h1 : (1 : BitVec 32).toNat = 1 := rfl
  rw [h1]
  omega

/-- **The waiter's registration** (`waiters += 1`, a relaxed RMW) by `t` at `ld i e`, now
`reg i jr false e` with `jr` the state's new write `x`: its value is the newest one plus one
(`hx`), and it happened before `t` (`hxc`). The room field gives `waiters < 65535`, so `x` is one
waiter more with the same signals; `t` leaves the critical code (it was its only thread). -/
theorem Inv.register {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {i : Nat} {e : BitVec 32}
    {g' : γ} {x : Word.Entry} (hI : C.Inv L G m) (ht : C.ph (G t) = .ld i e)
    (hg' : C.ph g' = .reg i (C.S.hist m).size false e) (hS : C.S.hist m' = (C.S.hist m).push x)
    (hx : x.Val (val (C.lastS m) + 1)) (hxc : VClock.le x.clock (m'.clocks[t]!) = true)
    (hE : C.Ep.hist m' = C.Ep.hist m) (hwt : m'.waiters = m.waiters) (hwk : m'.woken = m.woken)
    (hth : m'.threads = m.threads) (hk : C.Ep.key m' = C.Ep.key m) (hkL : L.key m' = L.key m)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) :
    C.Inv L (upd G t g') m' := by
  have hph : ∀ u, u ≠ t → C.ph (upd G t g' u) = C.ph (G u) := fun u hu => by rw [upd_ne _ _ hu]
  have hqd : ∀ u, C.qd m' u = C.qd m u := fun u => by unfold qd; rw [hwt, hk]
  have hpos := hI.spos
  have hsw := hI.s_le_w
  have hval : val x = val (C.lastS m) + 1 := val_of hx
  obtain ⟨hxw, hxs⟩ := wOf_sOf_succ hval (hI.room t (by rw [ht]; rfl))
  have hlast : C.lastS m' = x := by unfold FCond.lastS; rw [hS]; exact last_push
  have hlt : ∀ k, k < (C.S.hist m).size → (C.S.hist m')[k]! = (C.S.hist m)[k]! := fun k hk => by
    rw [hS]; exact Word.get_push_lt hk
  have hnew : (C.S.hist m')[(C.S.hist m).size]! = x := by rw [hS]; exact Word.get_push_eq
  have hsz : (C.S.hist m').size = (C.S.hist m).size + 1 := by rw [hS]; simp
  have hold : C.lastS m = (C.S.hist m)[(C.S.hist m).size - 1]! := rfl
  -- `t` was the only thread in the critical code, and leaves it
  have hncr : ∀ u, (C.ph (upd G t g' u)).crit = false := fun u => by
    by_cases hu : u = t
    · subst hu; rw [upd_self, hg']; rfl
    · rw [hph u hu]
      cases h : (C.ph (G u)).crit
      · rfl
      · exact absurd (hI.crit1 u t h (by rw [ht]; rfl)) hu
  have hnsig : ∀ u, (C.ph (upd G t g' u)).sig → u ≠ t := fun u h hu => by
    subst hu; rw [upd_self, hg'] at h; cases h
  have hnsig₀ : ∀ v, (C.ph (G v)).sig → v ≠ t := fun v h hv => by
    subst hv; rw [ht] at h; cases h
  -- (C) one registered waiter more; the claims only grow
  have hcnt : ∃ T, (∀ u, T ≤ u → C.ph (upd G t g' u) = .out) ∧
      wOf (C.lastS m') = C.nreg (upd G t g') T ∧
      sOf (C.lastS m') ≤ C.claims L (upd G t g') m' T := by
    obtain ⟨T, hT, hw₀, hs₀⟩ := hI.cnt
    have htT : t < T := Inv.lt_bound hT (by rw [ht]; exact nofun)
    have hT' : ∀ u, T ≤ u → C.ph (upd G t g' u) = .out := fun u hu => by
      by_cases e' : u = t
      · subst e'; simp only [ThreadId] at *; omega
      · rw [hph u e']; exact hT u hu
    refine ⟨T, hT', ?_, ?_⟩
    · have := tsum_upd (g := fun u => if (C.ph (G u)).isReg then 1 else 0)
        (g' := fun u => if (C.ph (upd G t g' u)).isReg then 1 else 0) htT fun u hu => by
          rw [hph u hu]
      have e1 : (if (C.ph (upd G t g' t)).isReg then 1 else 0) = 1 := by rw [upd_self, hg']; rfl
      have e2 : (if (C.ph (G t)).isReg then 1 else 0) = 0 := by rw [ht]; rfl
      rw [hlast]; unfold nreg at hw₀ ⊢; omega
    · rw [hlast, hxs]
      refine Nat.le_trans hs₀ (claims_mono (fun u _ => ?_) (tsum_congr fun u _ => ?_) ?_)
      · by_cases hu : u = t
        · have : C.cl L G m u = 0 := by unfold cl; rw [hu, ht]; rfl
          omega
        · rw [cl_upd_ne hu]; unfold cl regCl; rw [hqd, hwk, hE]; exact Nat.le_refl _
      · by_cases hu : u = t
        · rw [hu, upd_self, hg', ht]; rfl
        · rw [hph u hu]
      · unfold nq
        refine tsum_le fun u _ => ?_
        by_cases hu : u = t
        · rw [hu, ht]; exact Nat.zero_le _
        · rw [hph u hu, hqd]; exact Nat.le_refl _
  refine ⟨by omega, fun k hk => ?_, fun k hk => ?_, by rw [hE]; exact hI.e32,
    by rw [hE]; exact hI.ep, fun q h0 hq hlt' => ?_, fun v q n' sh h => ?_, fun u i' e' h => ?_,
    fun u i' jr' sn' e' h => ?_, fun w hw hp => ?_, fun w hw hp => ?_, hcnt, fun u h => ?_,
    fun u h => ?_, fun u v hu hv => ?_, fun u h => ?_, fun u h => ?_, fun u h => ?_,
    by rw [hwt, hk]; exact hI.qnd, fun u sh h => ?_, fun u sh c h => ?_,
    hI.regw_step (.inr ⟨x, hS⟩) (fun _ _ _ _ h => by rw [hg'] at h; cases h; exact .inr hsz.symm)
      hcnt⟩
  · -- (H1) values
    by_cases hk' : k < (C.S.hist m).size
    · rw [hlt k hk']; exact hI.sv k hk'
    · obtain rfl : k = (C.S.hist m).size := by omega
      rw [hnew]; exact ⟨by rw [hval]; exact hx, by omega⟩
  · -- (H1) steps: a registration
    by_cases hk' : k + 1 < (C.S.hist m).size
    · rw [hlt k (by omega), hlt (k + 1) hk']; exact hI.steps k hk'
    · obtain rfl : k = (C.S.hist m).size - 1 := by omega
      rw [hlt _ (by omega), show (C.S.hist m).size - 1 + 1 = (C.S.hist m).size by omega, hnew,
        ← hold]
      exact .inl ⟨hxw, hxs⟩
  · -- (H2) the new write raises no signal
    rw [hsz] at hq; rw [hE]
    by_cases hq' : q < (C.S.hist m).size
    · rw [hlt q hq', hlt (q - 1) (by omega)] at hlt' ⊢
      rcases hI.pub q h0 hq' hlt' with ⟨v, n'', sh, hv, hn⟩ | ⟨b, hb, hc⟩
      · refine .inl ⟨v, n'', sh, ?_, hn⟩
        rw [hph v (hnsig₀ v (by rw [hv]; rfl))]; exact hv
      · exact .inr ⟨b, hb, hc⟩
    · obtain rfl : q = (C.S.hist m).size := by omega
      rw [hnew, hlt _ (by omega), ← hold] at hlt'
      omega
  · have hvt := hnsig v (by rw [h]; rfl)
    rw [hph v hvt] at h
    obtain ⟨h1, h2, h3⟩ := hI.inc v q n' sh h
    rw [hsz, hlt q h2]; exact ⟨h1, by omega, VClock.le_trans h3 (hclk v)⟩
  · have hut : u ≠ t := fun hu => by subst hu; rw [upd_self, hg'] at h; cases h
    rw [hph u hut] at h
    obtain ⟨h1, h2, h3⟩ := hI.ld u i' e' h
    rw [hE]; exact ⟨h1, h2, VClock.le_trans h3 (hclk u)⟩
  · rw [hE, hsz]
    by_cases hut : u = t
    · rw [hut, upd_self, hg'] at h; cases h
      obtain ⟨h1, h2, h3⟩ := hI.ld _ _ _ ht
      rw [hut, hnew]; exact ⟨h1, h2, VClock.le_trans h3 (hclk t), by omega, hxc⟩
    · rw [hph u hut] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := hI.reg u i' jr' sn' e' h
      rw [hlt jr' h4]
      exact ⟨h1, h2, VClock.le_trans h3 (hclk u), by omega, VClock.le_trans h5 (hclk u)⟩
  · rw [hwt] at hw; rw [hk] at hp
    obtain ⟨i', jr', e', h, ha⟩ := hI.q w hw hp
    have hwt' : w.1 ≠ t := fun e'' => by rw [e'', ht] at h; cases h
    rw [upd_ne _ _ hwt']; exact ⟨i', jr', e', h, ha⟩
  · rw [hwt] at hw; rw [hk, hkL]
    by_cases hwt' : w.1 = t
    · exact hI.qw w hw (by rw [hwt', ht]; rfl)
    · rw [hph _ hwt'] at hp; exact hI.qw w hw hp
  · rw [hth]
    by_cases hu : u = t
    · rw [hu]; exact hI.ex t (by rw [ht]; exact nofun)
    · rw [hph u hu] at h; exact hI.ex u h
  · rw [hncr u] at h; cases h
  · rw [hncr u] at hu; cases hu
  · rw [hncr u] at h; cases h
  · have hut := hnsig u h; rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.lp u h
  · have hut := hnsig u h; rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.sx u h
  · have hut := hnsig u (CPh.snap_sig h); rw [hph u hut] at h
    exact (hI.snap u sh h).extend (.of_push hS)
  · have hut := hnsig u (by rw [h]; rfl); rw [hph u hut] at h
    exact VClock.le_trans (hI.snapC u sh c h) (hclk u)

/-- **The signaller's `epoch += 1`** (a release RMW, `hrel`) by `t` at `inc q n`, now `wk n`: the
epoch's new write is the newest plus one, in its release sequence, and its release clock covers
`t`'s clock, so `t`'s post is published (H2). `hlp`, `hsx`: `t` keeps its lock place and role. -/
theorem Inv.bump {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {q n : Nat} {g' : γ}
    {sh : Array Word.Entry}
    {ord : AtomicOrder} {o : BitVec 32} (hI : C.Inv L G m) (ht : C.ph (G t) = .inc q n sh)
    (hg' : C.ph g' = .wk n q sh) (hlp : L.ph g' = L.ph (G t)) (hsx : C.sx (G t) → C.sx g')
    (hrel : ord.isRel = true) (ho : (C.lastE m).Val o)
    (hE : C.Ep.hist m' = (C.Ep.hist m).push (Word.rmwEnt m' t ord (C.lastE m) (o + 1)))
    (hS : C.S.hist m' = C.S.hist m) (hwt : m'.waiters = m.waiters) (hwk : m'.woken = m.woken)
    (hth : m'.threads = m.threads) (hk : C.Ep.key m' = C.Ep.key m) (hkL : L.key m' = L.key m)
    (hclk : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) :
    C.Inv L (upd G t g') m' := by
  have hph : ∀ u, u ≠ t → C.ph (upd G t g' u) = C.ph (G u) := fun u hu => by rw [upd_ne _ _ hu]
  have hqd : ∀ u, C.qd m' u = C.qd m u := fun u => by unfold qd; rw [hwt, hk]
  have hlast : C.lastS m' = C.lastS m := by unfold FCond.lastS; rw [hS]
  have hsz : (C.Ep.hist m').size = (C.Ep.hist m).size + 1 := by rw [hE]; simp
  have hlt : ∀ k, k < (C.Ep.hist m).size → (C.Ep.hist m')[k]! = (C.Ep.hist m)[k]! :=
    fun k hk => by rw [hE]; exact Word.get_push_lt hk
  have hnew : (C.Ep.hist m')[(C.Ep.hist m).size]! = Word.rmwEnt m' t ord (C.lastE m) (o + 1) := by
    rw [hE]; exact Word.get_push_eq
  have hold : C.lastE m = (C.Ep.hist m)[(C.Ep.hist m).size - 1]! := rfl
  have hyv : (Word.rmwEnt m' t ord (C.lastE m) (o + 1)).Val (o + 1) := FEvent.rmwEnt_val
  have hyc : VClock.le (m.clocks[t]!) (Word.rmwEnt m' t ord (C.lastE m) (o + 1)).relClock = true :=
    VClock.le_trans (hclk t) (Word.rmwEnt_rel hrel)
  have hyl : VClock.le (C.lastE m).relClock
      (Word.rmwEnt m' t ord (C.lastE m) (o + 1)).relClock = true := Word.rmwEnt_relLe
  have hts : (C.ph (G t)).sig := by rw [ht]; rfl
  have hnt : ∀ u, C.ph (upd G t g' u) ≠ .wk n q sh → u ≠ t := fun u h hu => by
    rw [hu, upd_self] at h; exact h hg'
  refine ⟨by rw [hS]; exact hI.spos, by rw [hS]; exact hI.sv, by rw [hS]; exact hI.steps,
    fun k hk => ?_, fun k hk => ?_, fun q' h0 hq hlt' => ?_, fun v q' n' sh' h => ?_,
    fun u i e h => ?_, fun u i jr sn e h => ?_, fun w hw hp => ?_, fun w hw hp => ?_,
    hI.cnt_bump ht hg' hS hsz hqd hwk, fun u h => ?_, fun u h => ?_, fun u v hu hv => ?_,
    fun u h => ?_, fun u h => ?_, fun u h => ?_, by rw [hwt, hk]; exact hI.qnd,
    fun u sh' h => ?_, fun u sh' c h => ?_, fun u i jr sn e h => by
      rw [hph u (hnt u (by rw [h]; exact nofun))] at h; rw [hS]; exact hI.regw u i jr sn e h⟩
  · -- the epoch's values
    by_cases hk' : k < (C.Ep.hist m).size
    · rw [hlt k hk']; exact hI.e32 k hk'
    · obtain rfl : k = (C.Ep.hist m).size := by omega
      rw [hnew, val_of hyv]; exact hyv
  · -- (H3) the new write is the newest plus one, in its release sequence
    by_cases hk' : k + 1 < (C.Ep.hist m).size
    · rw [hlt k (by omega), hlt (k + 1) hk']; exact hI.ep k hk'
    · obtain rfl : k = (C.Ep.hist m).size - 1 := by omega
      rw [hlt ((C.Ep.hist m).size - 1) (by omega),
        show (C.Ep.hist m).size - 1 + 1 = (C.Ep.hist m).size by omega, hnew, ← hold, val_of hyv,
        val_of ho]
      exact ⟨rfl, hyl, Word.rmwEnt_rel hrel⟩
  · -- (H2) `t`'s post is published by the new write
    rw [hS] at hq hlt' ⊢; rw [hsz]
    rcases hI.pub q' h0 hq hlt' with ⟨v, n'', sh'', hv, hn⟩ | ⟨b, hb, hc⟩
    · by_cases hvt : v = t
      · rw [hvt, ht] at hv
        injection hv with hq1 hn1
        subst hq1
        refine .inr ⟨(C.Ep.hist m).size, by omega, ?_⟩
        rw [hnew]; exact VClock.le_trans (hI.inc t _ _ _ ht).2.2 hyc
      · exact .inl ⟨v, n'', sh'', by rw [hph v hvt]; exact hv, hn⟩
    · exact .inr ⟨b, by omega, by rw [hlt b hb]; exact hc⟩
  · have hvt : v ≠ t := hnt v (by rw [h]; exact nofun)
    rw [hph v hvt] at h
    obtain ⟨h1, h2, h3⟩ := hI.inc v q' n' sh' h
    rw [hS]; exact ⟨h1, h2, VClock.le_trans h3 (hclk v)⟩
  · have hut : u ≠ t := hnt u (by rw [h]; exact nofun)
    rw [hph u hut] at h
    obtain ⟨h1, h2, h3⟩ := hI.ld u i e h
    rw [hsz, hlt i h1]; exact ⟨by omega, h2, VClock.le_trans h3 (hclk u)⟩
  · have hut : u ≠ t := hnt u (by rw [h]; exact nofun)
    rw [hph u hut] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI.reg u i jr sn e h
    rw [hsz, hlt i h1, hS]
    exact ⟨by omega, h2, VClock.le_trans h3 (hclk u), h4, VClock.le_trans h5 (hclk u)⟩
  · rw [hwt] at hw; rw [hk] at hp
    obtain ⟨i, jr, e, h, ha⟩ := hI.q w hw hp
    have hwt' : w.1 ≠ t := fun e' => by rw [e', ht] at h; cases h
    rw [upd_ne _ _ hwt']; exact ⟨i, jr, e, h, ha⟩
  · rw [hwt] at hw; rw [hk, hkL]
    have hwt' : w.1 ≠ t := fun e' => by rw [e', upd_self, hg'] at hp; cases hp
    rw [hph _ hwt'] at hp; exact hI.qw w hw hp
  · rw [hth]
    by_cases hu : u = t
    · rw [hu]; exact hI.ex t (by rw [ht]; exact nofun)
    · rw [hph u hu] at h; exact hI.ex u h
  · have hut : u ≠ t := hnt u (fun e' => by rw [e'] at h; cases h)
    rw [hph u hut] at h; rw [hlast]; exact hI.room u h
  · have hut : u ≠ t := hnt u (fun e' => by rw [e'] at hu; cases hu)
    have hvt : v ≠ t := hnt v (fun e' => by rw [e'] at hv; cases hv)
    rw [hph u hut] at hu; rw [hph v hvt] at hv; exact hI.crit1 u v hu hv
  · have hut : u ≠ t := hnt u (fun e' => by rw [e'] at h; cases h)
    rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.crit u h
  · by_cases hut : u = t
    · rw [hut, upd_self, hlp]; exact hI.lp t hts
    · rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.lp u h
  · by_cases hut : u = t
    · rw [hut, upd_self]; exact hsx (hI.sx t hts)
    · rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.sx u h
  · by_cases hut : u = t
    · subst hut; rw [upd_self, hg'] at h; cases h
      exact (hI.snap u _ (by rw [ht]; rfl)).extend (.of_eq hS)
    · rw [hph u hut] at h; exact (hI.snap u sh' h).extend (.of_eq hS)
  · have hut : u ≠ t := hnt u (by rw [h]; exact nofun)
    rw [hph u hut] at h; exact VClock.le_trans (hI.snapC u sh' c h) (hclk u)

/-- **The signaller's wake at the epoch** by `t` at `wk n`, now out: a futex wake of up to `c`
waiters with `min n k ≤ c` for the `k` threads queued at the epoch (signal: `wake(1)` after one
signal; broadcast: `wake(w - s)` after `w - s`; an OS wake of `min (w - s) k`, `Os.futexWake`,
since `w - s` counts registered waiters that are not queued yet). The queue at the epoch holds
each thread once (`qnd`), so the wake takes `min c k ≥ min n k` of the queued waiters off it; they
are woken, so claims (`cnt_wake`). -/
theorem Inv.wake {G : ThreadId → γ} {m m' : Mem} {t : ThreadId} {n q c : Nat} {cs : List Nat}
    {sh : Array Word.Entry}
    {g' : γ} (hI : C.Inv L G m) (ht : C.ph (G t) = .wk n q sh) (hg' : C.ph g' = .out)
    (hn : Min.min n (Thread.waitersAt m.waiters (C.Ep.key m)) ≤ c)
    (h : ((Thread.futexWake (C.Ep.key m) c cs).run { m with current := t }).run = some (.ok ((), m'))) :
    C.Inv L (upd G t g') m' := by
  have hm' := Proto.modify_ok h
  have hwt : m'.waiters =
      m.waiters.filter (fun w => !(Thread.wakeSet m.waiters (C.Ep.key m) c cs).contains w.1) := by
    subst hm'; rfl
  have hwk : m'.woken = m.woken ++ Thread.wakeSet m.waiters (C.Ep.key m) c cs := by subst hm'; rfl
  have hS : C.S.hist m' = C.S.hist m := by subst hm'; rfl
  have hE : C.Ep.hist m' = C.Ep.hist m := by subst hm'; rfl
  have hth : m'.threads = m.threads := by subst hm'; rfl
  have hclk : m'.clocks = m.clocks := by subst hm'; rfl
  have hk : C.Ep.key m' = C.Ep.key m := by subst hm'; rfl
  have hkL : L.key m' = L.key m := by subst hm'; rfl
  have hph : ∀ u, u ≠ t → C.ph (upd G t g' u) = C.ph (G u) := fun u hu => by rw [upd_ne _ _ hu]
  have hlast : C.lastS m' = C.lastS m := by unfold FCond.lastS; rw [hS]
  have hout : ∀ u p, C.ph (upd G t g' u) = p → p ≠ .out → u ≠ t := fun u p h hp hu => by
    subst hu; rw [upd_self, hg'] at h; exact hp h.symm
  -- the queue at the epoch and the woken threads
  obtain ⟨l, hl⟩ : ∃ l, l = (m.waiters.filter (·.2 == C.Ep.key m)).toList.map (·.1) := ⟨_, rfl⟩
  obtain ⟨wl, hwl⟩ : ∃ wl, wl = Thread.wakePick c l cs := ⟨_, rfl⟩
  have hlnd : l.Nodup := by rw [hl]; exact hI.qnd
  have hlk : l.length = Thread.waitersAt m.waiters (C.Ep.key m) := by
    simp only [hl, List.length_map, Array.length_toList, Thread.waitersAt]
  have hwnd : wl.Nodup := by rw [hwl]; exact Thread.wakePick_nodup hlnd
  have hws : Thread.wakeSet m.waiters (C.Ep.key m) c cs = wl.toArray := by
    unfold Thread.wakeSet; rw [← hl, ← hwl]
  have hwc : ∀ u, (Thread.wakeSet m.waiters (C.Ep.key m) c cs).contains u = true ↔ u ∈ wl :=
    fun u => by rw [Array.contains_iff_mem, hws]; exact List.mem_toArray
  have hmemq : ∀ u, C.qd m u = true ↔ u ∈ l := fun u => by
    constructor
    · intro h
      unfold qd at h
      obtain ⟨w, hw, hwe⟩ := Array.any_eq_true'.mp h
      simp only [Bool.and_eq_true, beq_iff_eq] at hwe
      rw [hl]
      exact List.mem_map.mpr ⟨w, Array.mem_toList_iff.mpr (Array.mem_filter.mpr
        ⟨hw, by simp [hwe.2]⟩), hwe.1⟩
    · intro h
      rw [hl] at h
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      obtain ⟨hw1, hw2⟩ := Array.mem_filter.mp (Array.mem_toList_iff.mp hw)
      unfold qd; exact Array.any_eq_true'.mpr ⟨w, hw1, by simpa using hw2⟩
  have hqd' : ∀ u, C.qd m' u = true ↔ C.qd m u = true ∧ u ∉ wl := fun u => by
    constructor
    · intro h
      unfold qd at h; rw [hwt, hk] at h
      obtain ⟨w, hw, hwe⟩ := Array.any_eq_true'.mp h
      obtain ⟨hw1, hw2⟩ := Array.mem_filter.mp hw
      simp only [Bool.and_eq_true, beq_iff_eq] at hwe
      refine ⟨by unfold qd; exact Array.any_eq_true'.mpr ⟨w, hw1, by simp [hwe.1, hwe.2]⟩,
        fun hu => ?_⟩
      have := (hwc u).mpr hu
      rw [← hwe.1] at this
      simp at hw2
      exact hw2 (Array.contains_iff_mem.mp this)
    · rintro ⟨h, hu⟩
      unfold qd at h
      obtain ⟨w, hw, hwe⟩ := Array.any_eq_true'.mp h
      simp only [Bool.and_eq_true, beq_iff_eq] at hwe
      unfold qd; rw [hwt, hk]
      refine Array.any_eq_true'.mpr ⟨w, Array.mem_filter.mpr ⟨hw, ?_⟩, by simp [hwe.1, hwe.2]⟩
      have hc : (Thread.wakeSet m.waiters (C.Ep.key m) c cs).contains w.1 = false := by
        cases hc : (Thread.wakeSet m.waiters (C.Ep.key m) c cs).contains w.1
        · rfl
        · rw [hwe.1] at hc; exact absurd ((hwc u).mp hc) hu
      simpa using hc
  have hwkc : ∀ u, m.woken.contains u = true → m'.woken.contains u = true := fun u h => by
    rw [hwk, Array.contains_iff_mem]; rw [Array.contains_iff_mem] at h
    exact Array.mem_append.mpr (.inl h)
  have hcnt : ∃ T, (∀ u, T ≤ u → C.ph (upd G t g' u) = .out) ∧
      wOf (C.lastS m') = C.nreg (upd G t g') T ∧
      sOf (C.lastS m') ≤ C.claims L (upd G t g') m' T := by
    refine hI.cnt_wake ht hg' hS (by rw [hE]) (fun u h => ((hqd' u).mp h).1)
      (fun u h1 h2 => ?_) hwkc (fun T hT => ?_)
    · have hu : u ∈ wl := by
        by_cases hu : u ∈ wl
        · exact hu
        · have := (hqd' u).mpr ⟨h1, hu⟩; rw [h2] at this; cases this
      rw [hwk, Array.contains_iff_mem]
      exact Array.mem_append.mpr (.inr (Array.contains_iff_mem.mp ((hwc u).mpr hu)))
    · -- the woken are `min c` of the queued, distinct and registered
      have hlT : ∀ u ∈ l, u < T := fun u hu => by
        obtain ⟨i, jr, e, h⟩ := hI.qd_reg ((hmemq u).mpr hu)
        exact Inv.lt_bound hT (by rw [h]; exact nofun)
      have hwlT : ∀ u ∈ wl, u < T := fun u hu => hlT u (by rw [hwl] at hu; exact Thread.wakePick_mem hu)
      have hwlen : wl.length = Min.min c l.length := by rw [hwl]; exact Thread.wakePick_length c l cs
      have h1 : C.nq G m T = l.length := by
        rw [← tsum_mem hlnd hlT]; unfold nq
        refine tsum_congr fun u _ => ?_
        by_cases hq : C.qd m u = true
        · obtain ⟨i, jr, e, h⟩ := hI.qd_reg hq
          rw [hq, h, if_pos ((hmemq u).mp hq)]; rfl
        · rw [if_neg (fun hu => hq ((hmemq u).mpr hu))]; simp [hq]
      have h2 : C.nq G m' T + wl.length = l.length := by
        rw [← tsum_mem hlnd hlT, ← tsum_mem hwnd hwlT]; unfold nq; rw [← tsum_add]
        refine tsum_congr fun u _ => ?_
        show (if (C.ph (G u)).isReg && C.qd m' u then 1 else 0) + (if u ∈ wl then 1 else 0) =
          if u ∈ l then 1 else 0
        by_cases hu : u ∈ l
        · obtain ⟨i, jr, e, h⟩ := hI.qd_reg ((hmemq u).mpr hu)
          by_cases hw : u ∈ wl
          · have : C.qd m' u = false := by
              cases h' : C.qd m' u
              · rfl
              · exact absurd hw ((hqd' u).mp h').2
            rw [h, this, if_pos hu, if_pos hw]; rfl
          · rw [h, (hqd' u).mpr ⟨(hmemq u).mpr hu, hw⟩, if_pos hu, if_neg hw]; rfl
        · have hw : u ∉ wl := fun hw => hu (by rw [hwl] at hw; exact Thread.wakePick_mem hw)
          have : C.qd m' u = false := by
            cases h' : C.qd m' u
            · rfl
            · exact absurd ((hmemq u).mp ((hqd' u).mp h').1) hu
          rw [this, if_neg hu, if_neg hw]; simp
      omega
  refine ⟨by rw [hS]; exact hI.spos, by rw [hS]; exact hI.sv, by rw [hS]; exact hI.steps,
    by rw [hE]; exact hI.e32, by rw [hE]; exact hI.ep, fun q h0 hq hlt => ?_,
    fun v q n' sh' h => ?_, fun u i e h => ?_, fun u i jr sn e h => ?_, fun w hw hp => ?_,
    fun w hw hp => ?_, hcnt, fun u h => ?_, fun u h => ?_, fun u v hu hv => ?_,
    fun u h => ?_, fun u h => ?_, fun u h => ?_, ?_, fun u sh' h => ?_, fun u sh' c' h => ?_,
    fun u i jr sn e h => by
      rw [hph u (hout u _ h nofun)] at h; rw [hS]; exact hI.regw u i jr sn e h⟩
  · rw [hS] at hq hlt ⊢; rw [hE]
    rcases hI.pub q h0 hq hlt with ⟨v, n', sh', hv, hn'⟩ | h
    · have hvt : v ≠ t := fun e' => by rw [e', ht] at hv; cases hv
      exact .inl ⟨v, n', sh', by rw [hph v hvt]; exact hv, hn'⟩
    · exact .inr h
  · have hvt := hout v _ h nofun
    rw [hph v hvt] at h
    rw [hS, hclk]; exact hI.inc v q n' sh' h
  · have hut := hout u _ h nofun
    rw [hph u hut] at h
    rw [hE, hclk]; exact hI.ld u i e h
  · have hut := hout u _ h nofun
    rw [hph u hut] at h
    rw [hE, hS, hclk]; exact hI.reg u i jr sn e h
  · rw [hwt] at hw; rw [hk] at hp
    have hw1 := (Array.mem_filter.mp hw).1
    obtain ⟨i, jr, e, h, ha⟩ := hI.q w hw1 hp
    have hwt' : w.1 ≠ t := fun e' => by rw [e', ht] at h; cases h
    rw [upd_ne _ _ hwt']; exact ⟨i, jr, e, h, ha⟩
  · rw [hwt] at hw; rw [hk, hkL]
    have hw1 := (Array.mem_filter.mp hw).1
    have hwt' : w.1 ≠ t := fun e' => by rw [e', upd_self, hg'] at hp; cases hp
    rw [hph _ hwt'] at hp; exact hI.qw w hw1 hp
  · rw [hth]; have hut := hout u _ rfl h; rw [hph u hut] at h; exact hI.ex u h
  · have hut := hout u _ rfl (fun e' => by rw [e'] at h; cases h)
    rw [hph u hut] at h; rw [hlast]; exact hI.room u h
  · have hut := hout u _ rfl (fun e' => by rw [e'] at hu; cases hu)
    have hvt := hout v _ rfl (fun e' => by rw [e'] at hv; cases hv)
    rw [hph u hut] at hu; rw [hph v hvt] at hv; exact hI.crit1 u v hu hv
  · have hut := hout u _ rfl (fun e' => by rw [e'] at h; cases h)
    rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.crit u h
  · have hut := hout u _ rfl (fun e' => by rw [e'] at h; cases h)
    rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.lp u h
  · have hut := hout u _ rfl (fun e' => by rw [e'] at h; cases h)
    rw [hph u hut] at h; rw [upd_ne _ _ hut]; exact hI.sx u h
  · -- the queue at the epoch only loses entries
    rw [hwt, hk]
    have h0 := hI.qnd
    simp only [Array.toList_filter] at h0 ⊢
    exact h0.sublist (List.Sublist.map _ (List.Sublist.filter _ List.filter_sublist))
  · have hut := hout u _ rfl (fun e' => by rw [e'] at h; cases h)
    rw [hph u hut] at h; exact (hI.snap u sh' h).extend (.of_eq hS)
  · have hut := hout u _ h nofun
    rw [hph u hut] at h; rw [hclk]; exact hI.snapC u sh' c' h

/-- A join call (`Thread.claim`) keeps the condition's invariant. -/
theorem Inv.claim {G : ThreadId → γ} {m : Mem} {u : ThreadId} {rec : ThreadRec}
    (h : C.Inv L G m) : C.Inv L G (m.claimed u rec) :=
  { h with ex := by simpa using h.ex }

end FCond

end Zig
