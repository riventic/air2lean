import ZigLean.Sep.Std.ThreadFutex
import ZigLean.Sep.Sync.LockSteps
import ZigLean.Sep.Sync.WordRules
import ZigLean.Sep.Thread.StackPart

/-!
# std's futex wait and wake code at a lock's word, once for every program and OS

The code structures of `ZigLean/Sep/Std/ThreadFutex.lean` (`FutexWaitCode`, `LinuxWakeCode`,
`DarwinWakeCode`) at the word of a lock (`FLock.Fits`), for every protocol that has the lock:

* `FutexWaitCode.lock_wp`: the untimed wait by a thread at `spin`, which goes on at `spin`. Its
  caller part has room for the `timespec` block of the Linux code (`stackPre 24`); the block's
  push, store and `free` are steps of the thread on its own part (`FLock.PartStep`).
* `DarwinWaitCode.word_wp`: the macOS wait at a word next to the lock, from any rule of the OS
  wait there (`FLock.wp_wordOsWaitTo`): the code owns no stack block, so the client's facts at
  its ghost value are the OS wait's.
* `FutexWaitCode.word_wp`: the untimed wait at a word next to the lock, from the client's rule of
  the OS wait there (`FLock.wp_wordOsWaitTo`) at every part of the thread: the Linux code sleeps
  with its block on it.
* `LinuxWakeCode.lock_wp`, `DarwinWakeCode.lock_wp`: the wake by a thread at `wake`, which goes
  on at `out`. The macOS wake is a loop, so its caller part pays the ticks.
* `LinuxWakeCode.word_wp`, `DarwinWakeCode.word_wp`: the wake at a word next to the lock, with the
  number of threads it reaches: std's Linux code clamps the request to `maxInt(i32)`.

`Thread.Mutex` (0.14.1, 0.15.2; `ThreadMutex.lean`) and `Io.Threaded`'s futex slots (0.16.0,
0.17.1; `tests/roadmap/io-threaded`) are instances: both reach the kernel through this code.
-/

namespace Zig

open Conc Proto FLock

variable {Tgt γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}
  {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}

/-- **std's untimed futex wait for `c` at the lock's word**, on either OS, by thread `t` at `spin`
(`g`) whose part admits the `timespec` block (`stackPre 24`, `stackCharge 16 8 = 24`): it goes on
at `spin` with its part, at a smaller depth. -/
theorem FutexWaitCode.lock_wp (W : FutexWaitCode Tgt) (hP : L.Fits K P U ok)
    (hcost : P.cost = none) (hc1 : L.c ≠ 1) {e : BitVec 32} (he : e = BitVec.ofNat 32 L.c)
    (hg : L.ph g = .spin) (hok : ok g) (hpre : stackPre 24 t (L.part g)) (hcur : m.current = t)
    (hi : P.inv (upd G t g) m) {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t g) m' → Q () G₁ m' d) :
    P.WP t (W.wait L.ptr e) Q G m n := by
  obtain ⟨TR, -, halloc, hfree, -⟩ :=
    stackPre.elim (n := 16) (a := 8) (c := 24) (by decide) (by decide) (by decide) hpre
  have hng : L.ph g ≠ .gone := by rw [hg]; decide
  refine W.wait_wp
    (fun G' m' n' => n' = n ∧ m'.current = t ∧ P.inv (upd G' t g) m')
    (fun G' m' n' => n' < n ∧ m'.current = t ∧ P.inv (upd G' t g) m')
    (fun q G' m' n' => n' = n ∧ m'.current = t ∧ ∃ bs r, bs.size = 16 ∧
      SPart 16 8 TR q bs r ∧ P.inv (upd G' t (L.setPart g r)) m')
    (fun q G' m' n' => n' < n ∧ m'.current = t ∧ ∃ bs r, bs.size = 16 ∧
      SPart 16 8 TR q bs r ∧ P.inv (upd G' t (L.setPart g r)) m')
    (fun _ G' m' n' => n' < n ∧ m'.current = t ∧ P.inv (upd G' t g) m')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨rfl, hcur, hi⟩ fun G' m' n' ⟨hn, hc', hi'⟩ => h n' hn G' m' hc' hi'
  · -- the push of the `timespec` block (Linux)
    rintro G' m' n' Q' ⟨rfl, hc', hi'⟩ hk
    exact hP.wp_liftPartLiveCur hi' hc' hng halloc rfl
      fun q m'' r' _ hq hc'' hi'' => hk q G' m'' _ ⟨rfl, hc'', _, r', by simp, hq, hi''⟩
  · -- its undefined bytes
    rintro q G' m' n' Q' ⟨rfl, hc', bs, r, hbs, hq, hi'⟩ hk
    exact hP.wp_liftPartLive hi' hc' (by rw [L.ph_setPart]; exact hng)
      (SPart.storeBytes_all (bs' := Array.replicate 16 Byte.undef) (by decide) hbs (by simp)
        (Nat.dvd_refl 8)) (by rw [L.part_setPart]; exact hq)
      fun _ m'' r' _ hq' hc'' hi'' => hk G' m'' _
        ⟨rfl, hc'', _, r', by simp, hq', by rwa [L.setPart_setPart] at hi''⟩
  · rintro q G' m' n' ⟨_, _, _, _, _, _, hi'⟩
    exact hP.wordAt hi'
  · -- the OS wait at the lock's word (Linux)
    rintro q G' m' n' Q' ⟨rfl, hc', bs, r, hbs, hq, hi'⟩ hk
    exact wp_osWait hP hc1 he (by rw [L.ph_setPart, hg]) ((hP.ok_setPart _ _).mpr hok) hi'
      fun k hk' w G₁ m₁ hc₁ hto hi₁ => hk w G₁ m₁ k hto ⟨hk', hc₁, bs, r, hbs, hq, hi₁⟩
  · -- the `free` of the block: the part is the caller's again
    rintro q G' m' n' Q' ⟨hn, hc', bs, r, hbs, hq, hi'⟩ hk
    exact hP.wp_liftPartLiveCur hi' hc' (by rw [L.ph_setPart]; exact hng) (hfree q bs hbs)
      (by rw [L.part_setPart]; exact hq)
      fun _ m'' r' _ hq' hc'' hi'' => hk G' m'' _
        ⟨hn, hc'', by rwa [L.setPart_setPart, show r' = L.part g from hq', L.setPart_self] at hi''⟩
  · rintro G' m' n' ⟨_, _, hi'⟩
    exact hP.wordAt hi'
  · -- the OS wait at the lock's word (macOS)
    rintro G' m' n' Q' ⟨rfl, _, hi'⟩ hk
    exact wp_osWait hP hc1 he hg hok hi'
      fun k hk' w G₁ m₁ hc₁ hto hi₁ => hk w G₁ m₁ k hto ⟨hk', hc₁, hi₁⟩
  · -- its return code
    rintro w G' m' n' Q' ⟨hn, hc', hi'⟩ hk
    exact wp_ulockResult hP hc' hi' fun d hd s G₁ m₁ hs hc₁ hi₁ =>
      hk s G₁ m₁ d hs ⟨by omega, hc₁, hi₁⟩

/-- **std's untimed macOS futex wait at a word next to the lock**, by the current thread `t`: from a
rule of the OS wait at the word that goes on with the ghost value `g'` (`hwait`,
`FLock.wp_wordOsWaitTo`), the wait goes on with `g'`, at a smaller depth. The return code is one
more stop of the oracle, which keeps `g'` (`wp_ulockResult`). -/
theorem DarwinWaitCode.word_wp (C : DarwinWaitCode Tgt) (hP : L.Fits K P U ok)
    (hcost : P.cost = none) {W : Word 32 4} {A : γ → Prop} (hW : W.InRest U A) {e : BitVec 32}
    {g' : γ} (hi : P.inv (upd G t g) m)
    (hwait : ∀ {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop},
      (∀ d, d < n → ∀ r G₁ m', m'.current = t → r ≠ .timedOut → P.inv (upd G₁ t g') m' →
        Q r G₁ m' d) → P.WP t (Os.futexWait W.ptr e false : ConcM Tgt Os.WaitResult) Q G m n)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t g') m' → Q () G₁ m' d) :
    P.WP t (C.wait W.ptr e) Q G m n := by
  refine C.wait_wp (fun G' m' n' => G' = G ∧ m' = m ∧ n' = n)
    (fun G' m' n' => n' < n ∧ m'.current = t ∧ P.inv (upd G' t g') m')
    (fun _ G' m' n' => n' < n ∧ m'.current = t ∧ P.inv (upd G' t g') m')
    ?_ ?_ ?_ ⟨rfl, rfl, rfl⟩ fun G' m' n' ⟨hn, hc', hi'⟩ => h n' hn G' m' hc' hi'
  · rintro G' m' n' ⟨rfl, rfl, rfl⟩
    exact hP.wordWordAt hW hi
  · rintro G' m' n' Q' ⟨rfl, rfl, rfl⟩ hk
    exact hwait fun d hd r G₁ m₁ hc₁ hto hi₁ => hk r G₁ m₁ d hto ⟨hd, hc₁, hi₁⟩
  · rintro w G' m' n' Q' ⟨hn, hc', hi'⟩ hk
    exact wp_ulockResult hP hc' hi' fun d hd s G₁ m₁ hs hc₁ hi₁ =>
      hk s G₁ m₁ d hs ⟨by omega, hc₁, hi₁⟩

variable {A : γ → Prop} {W : Word 32 4}

/-- **std's untimed futex wait for `e` at a word next to the lock**, on either OS, by thread `t` out
of the lock's code (`g`) whose part admits the `timespec` block (`stackPre 24`): it goes on at `g`
with the primitive's place `p` and with its part, at a smaller depth. The Linux code sleeps while
its block is on `t`'s part, so the client gives its rule of the OS wait at the word (`hwait`,
`FLock.wp_wordOsWaitTo` from its facts) at every part. -/
theorem FutexWaitCode.word_wp (C : FutexWaitCode Tgt) (hP : L.Fits K P U ok)
    (hcost : P.cost = none) (hW : W.InRest U A) {e : BitVec 32}
    (p : K.Ph) (hg : L.ph g = .out) (hpre : stackPre 24 t (L.part g)) (hcur : m.current = t)
    (hi : P.inv (upd G t g) m)
    (hwait : ∀ (r : Res) {G m n} {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop},
      m.current = t → P.inv (upd G t (L.setPart g r)) m →
      (∀ d, d < n → ∀ w G₁ m', m'.current = t → w ≠ .timedOut →
        P.inv (upd G₁ t (K.pl.set (L.setPart g r) p)) m' → Q w G₁ m' d) →
      P.WP t (Os.futexWait W.ptr e false : ConcM Tgt Os.WaitResult) Q G m n)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (K.pl.set g p)) m' →
      Q () G₁ m' d) :
    P.WP t (C.wait W.ptr e) Q G m n := by
  obtain ⟨TR, -, halloc, hfree, -⟩ :=
    stackPre.elim (n := 16) (a := 8) (c := 24) (by decide) (by decide) (by decide) hpre
  have hng : L.ph g ≠ .gone := by rw [hg]; decide
  have hng' : ∀ r, L.ph (L.setPart (K.pl.set g p) r) ≠ .gone := fun r => by
    rw [L.ph_setPart, hP.lph]; exact hng
  refine C.wait_wp
    (fun G' m' n' => n' = n ∧ m'.current = t ∧ P.inv (upd G' t g) m')
    (fun G' m' n' => n' < n ∧ m'.current = t ∧ P.inv (upd G' t (K.pl.set g p)) m')
    (fun q G' m' n' => n' = n ∧ m'.current = t ∧ ∃ bs r, bs.size = 16 ∧
      SPart 16 8 TR q bs r ∧ P.inv (upd G' t (L.setPart g r)) m')
    (fun q G' m' n' => n' < n ∧ m'.current = t ∧ ∃ bs r, bs.size = 16 ∧
      SPart 16 8 TR q bs r ∧ P.inv (upd G' t (L.setPart (K.pl.set g p) r)) m')
    (fun _ G' m' n' => n' < n ∧ m'.current = t ∧ P.inv (upd G' t (K.pl.set g p)) m')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨rfl, hcur, hi⟩ fun G' m' n' ⟨hn, hc', hi'⟩ => h n' hn G' m' hc' hi'
  · -- the push of the `timespec` block (Linux)
    rintro G' m' n' Q' ⟨rfl, hc', hi'⟩ hk
    exact hP.wp_liftPartLiveCur hi' hc' hng halloc rfl
      fun q m'' r' _ hq hc'' hi'' => hk q G' m'' _ ⟨rfl, hc'', _, r', by simp, hq, hi''⟩
  · -- its undefined bytes
    rintro q G' m' n' Q' ⟨rfl, hc', bs, r, hbs, hq, hi'⟩ hk
    exact hP.wp_liftPartLive hi' hc' (by rw [L.ph_setPart]; exact hng)
      (SPart.storeBytes_all (bs' := Array.replicate 16 Byte.undef) (by decide) hbs (by simp)
        (Nat.dvd_refl 8)) (by rw [L.part_setPart]; exact hq)
      fun _ m'' r' _ hq' hc'' hi'' => hk G' m'' _
        ⟨rfl, hc'', _, r', by simp, hq', by rwa [L.setPart_setPart] at hi''⟩
  · rintro q G' m' n' ⟨_, _, _, _, _, _, hi'⟩
    exact hP.wordWordAt hW hi'
  · -- the OS wait at the word, with the block on `t`'s part (Linux)
    rintro q G' m' n' Q' ⟨rfl, hc', bs, r, hbs, hq, hi'⟩ hk
    exact hwait r hc' hi'
      fun d hd w G₁ m₁ hc₁ hto hi₁ => hk w G₁ m₁ d hto
        ⟨hd, hc₁, bs, r, hbs, hq, by rwa [hP.set_part] at hi₁⟩
  · -- the `free` of the block: the part is the caller's again
    rintro q G' m' n' Q' ⟨hn, hc', bs, r, hbs, hq, hi'⟩ hk
    exact hP.wp_liftPartLiveCur hi' hc' (hng' r) (hfree q bs hbs)
      (by rw [L.part_setPart]; exact hq)
      fun _ m'' r' _ hq' hc'' hi'' => hk G' m'' _
        ⟨hn, hc'', by rwa [L.setPart_setPart, show r' = L.part (K.pl.set g p) from
          (show r' = L.part g from hq').trans (hP.lpart g p).symm, L.setPart_self] at hi''⟩
  · rintro G' m' n' ⟨_, _, hi'⟩
    exact hP.wordWordAt hW hi'
  · -- the OS wait at the word (macOS)
    rintro G' m' n' Q' ⟨rfl, hc', hi'⟩ hk
    exact hwait (L.part g) hc' (by rwa [L.setPart_self])
      fun d hd w G₁ m₁ hc₁ hto hi₁ => hk w G₁ m₁ d hto ⟨hd, hc₁, by rwa [L.setPart_self] at hi₁⟩
  · -- its return code
    rintro w G' m' n' Q' ⟨hn, hc', hi'⟩ hk
    exact wp_ulockResult hP hc' hi' fun d hd s G₁ m₁ hs hc₁ hi₁ =>
      hk s G₁ m₁ d hs ⟨by omega, hc₁, hi₁⟩

/-- **std's Linux wake of `c ≥ 1` waiters at the lock's word** by thread `t` at `wake` (`g`): it
goes on at `out`, at a smaller depth. -/
theorem LinuxWakeCode.lock_wp (W : LinuxWakeCode Tgt) (hP : L.Fits K P U ok)
    (hcost : P.cost = none) {c : BitVec 32} (hc : 1 ≤ c.toNat) (hg : L.ph g = .wake) (hok : ok g)
    (hi : P.inv (upd G t g) m) {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (L.set g .out rnil)) m' →
      Q () G₁ m' d) :
    P.WP t (W.wake L.ptr c) Q G m n :=
  W.wake_wp hcost (by rintro rfl; simp at hc) (hP.wordAt hi) fun v _ =>
    wp_osWake hP (fun k hk => by cases hk; exact Os.Linux.wakeLimit_pos v) hg hok hi
      fun k hk r G₁ m' hcu hr => by
        rcases hr with ⟨⟨j, rfl, hj⟩, hi'⟩ | ⟨hs, -⟩
        · exact ⟨j, rfl, Nat.le_trans (hj _ rfl) (Os.Linux.wakeLimit_le v),
            h k (by omega) G₁ m' hcu hi'⟩
        · cases hs

/-- **std's Linux wake of `c ≥ 1` waiters at a word next to the lock** by thread `t` (`g`): a wake of
`j` of the `k` waiters at the word's key, at least `min c k` below std's clamp `maxInt(i32)`. -/
theorem LinuxWakeCode.word_wp (C : LinuxWakeCode Tgt) (hP : L.Fits K P U ok)
    (hcost : P.cost = none) (hW : W.InRest U A) (hap : W.ApartL L.toLockWord) {c : BitVec 32}
    (hc : 1 ≤ c.toNat) (hi : P.inv (upd G t g) m)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ rX m₁ (j : Nat) cs m', G₁ t = g → U G₁ rX m₁ → L.WInv (L.pl G₁) m₁ →
      Min.min (Min.min c.toNat (2 ^ 31 - 1)) (Thread.waitersAt m₁.waiters (W.key m₁)) ≤ j →
      ((Thread.futexWake (W.key m₁) j cs).run { m₁ with current := t }).run =
        some (.ok ((), m')) → L.Inv G₁ rX m' → Q () G₁ m' d) :
    P.WP t (C.wake W.ptr c) Q G m n :=
  C.wake_wp hcost (by rintro rfl; simp at hc) (hP.wordWordAt hW hi) fun v hv =>
    wp_wordOsWake hP hW hap hi fun k hk G₁ rX m₁ hg₁ hU hwL =>
      ⟨fun cs m' hr hL => ⟨_, rfl,
        Nat.le_trans (Os.wakeSize_le_some rfl _) (Os.Linux.wakeLimit_le v),
        h k (by omega) G₁ rX m₁ _ cs m' hg₁ hU hwL (by
          rw [← Os.length_waitersAt, ← hv]
          exact Os.min_le_wakeSize fun j hj => by
            cases hj; exact Os.Linux.le_wakeLimit (Nat.le_refl _) (by omega)) hr hL⟩,
      fun hs => nomatch hs⟩

/-- **std's macOS wake of `c ≥ 1` waiters at the lock's word** by thread `t` at `wake` (`g`): it
goes on at `out`, at a smaller depth. std's loop repeats a wake after a spurious `EINTR`, so the
caller's part pays its ticks (`payUnmetered`). -/
theorem DarwinWakeCode.lock_wp (W : DarwinWakeCode Tgt) (hP : L.Fits K P U ok)
    (hcost : P.cost = none) {c : BitVec 32} (hc : 1 ≤ c.toNat) (hg : L.ph g = .wake) (hok : ok g)
    (hu : payUnmetered t (L.part g)) (hcur : m.current = t) (hi : P.inv (upd G t g) m)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (L.set g .out rnil)) m' →
      Q () G₁ m' d) :
    P.WP t (W.wake L.ptr c) Q G m n :=
  W.wake_wp hcost (by rintro rfl; simp at hc)
    (I := fun G m => m.current = t ∧ P.inv (upd G t g) m)
    (D := fun G m => m.current = t ∧ P.inv (upd G t (L.set g .out rnil)) m)
    (fun _ _ hI => hP.wordAt hI.2)
    (fun hI hq => hP.wp_tick_unmetered hI.2 hI.1 (by rw [hg]; decide) hu
      fun m' hc' hi' => hq m' ⟨hc', hi'⟩)
    (fun hI hq => wp_pick hP hI.2 (fun k hk a G₁ m' hc hi' => hq k hk a G₁ m' ⟨hc, hi'⟩) hcost)
    (fun hI hq => wp_osWake hP (spurious := true)
      (fun k hk => by split at hk <;> cases hk; exact Nat.le_refl _) hg hok hI.2
      fun k hk r G₁ m' hcu hr => hq k hk r G₁ m' (by
        rcases hr with ⟨⟨j, rfl, -⟩, hi'⟩ | ⟨-, rfl, hi'⟩
        · exact .inl ⟨⟨j, rfl⟩, hcu, hi'⟩
        · exact .inr ⟨rfl, hcu, hi'⟩))
    ⟨hcur, hi⟩ fun G' m' d hd hD => h d hd G' m' hD.1 hD.2

/-- **std's macOS wake of `c ≥ 1` waiters at a word next to the lock** by thread `t` (`g`), as
`LinuxWakeCode.word_wp`. The caller's part pays the ticks of std's loop (`payUnmetered`), also at the
lock place `gone`: such a thread owns its part only while it exists and is not joined (`hlive`; the
thread of an event's set, `FEvent.GoneUnjoined`). -/
theorem DarwinWakeCode.word_wp (C : DarwinWakeCode Tgt) (hP : L.Fits K P U ok)
    (hcost : P.cost = none) (hW : W.InRest U A) (hap : W.ApartL L.toLockWord) {c : BitVec 32}
    (hc : 1 ≤ c.toNat) (hu : payUnmetered t (L.part g))
    (hlive : L.ph g = .gone → ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      t < m₁.threads.size ∧ joinedB m₁ t = false)
    (hcur : m.current = t) (hi : P.inv (upd G t g) m)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ rX m₁ (j : Nat) cs m', G₁ t = g → U G₁ rX m₁ → L.WInv (L.pl G₁) m₁ →
      Min.min (Min.min c.toNat (2 ^ 31 - 1)) (Thread.waitersAt m₁.waiters (W.key m₁)) ≤ j →
      ((Thread.futexWake (W.key m₁) j cs).run { m₁ with current := t }).run =
        some (.ok ((), m')) → L.Inv G₁ rX m' → Q () G₁ m' d) :
    P.WP t (C.wake W.ptr c) Q G m n :=
  C.wake_wp hcost (by rintro rfl; simp at hc)
    (I := fun G m => m.current = t ∧ P.inv (upd G t g) m)
    (D := fun G m => ∀ d, d < n → Q () G m d)
    (fun _ _ hI => hP.wordWordAt hW hI.2)
    (fun hI hq => by
      by_cases hg : L.ph g = .gone
      · obtain ⟨ht, hj⟩ := hlive hg _ _ (upd_self _ _ _) hI.2
        exact hP.wp_tick_unmetered_exactUnjoined hI.2 hI.1 ht hj hu
          fun hc' hi' => hq _ ⟨hc', hi'⟩
      · exact hP.wp_tick_unmetered hI.2 hI.1 hg hu fun m' hc' hi' => hq m' ⟨hc', hi'⟩)
    (fun hI hq => wp_pick hP hI.2 (fun k hk a G₁ m' hc hi' => hq k hk a G₁ m' ⟨hc, hi'⟩) hcost)
    (fun hI hq => wp_wordOsWake hP hW hap (spurious := true) hI.2
      fun k hk G₁ rX m₁ hg₁ hU hwL =>
        ⟨fun cs m' hr hL => hq k hk _ G₁ m' (.inl ⟨⟨_, rfl⟩, fun d hd =>
          h d hd G₁ rX m₁ _ cs m' hg₁ hU hwL (by
            rw [← Os.length_waitersAt]
            exact Os.min_le_wakeSize fun j hj => by
              split at hj
              · cases hj
              · rename_i h1
                cases hj
                have : ¬ 1 < c.toNat := by simpa [Zig.gt, Zig.lt, BitVec.ult] using h1
                omega) hr hL⟩),
          fun _ hi' => hq k hk none G₁ _ (.inr ⟨rfl, rfl, hi'⟩)⟩)
    ⟨hcur, hi⟩ fun G' m' d hd hD => hD d hd

end Zig
