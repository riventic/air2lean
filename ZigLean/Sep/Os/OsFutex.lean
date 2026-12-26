import ZigLean.Sep.Os.OsRules
import ZigLean.Conc.Logic
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Core.Triple

/-!
# The OS futex rows in a protocol (premises OSF-01, OSF-02)

The rules of the untimed OS futex wait (`Os.futexWait p e false`), of the OS futex wake
(`Os.futexWake`) and of the rows over them, `os.linux.futex_4arg` (WAIT) and `futex_3arg` (WAKE)
and libc `__ulock_wait2`/`__ulock_wake` (`ZigLean/Os/Futex.lean`), for every protocol
(`Proto.WP`). Std's translated `Thread.Futex` code reaches the kernel's queues only through these
rows once the hand models of `Thread.Futex.wait`/`wake` are deleted (STD-05). The rules of a
lock's, a word's, an event's and a condition's code at the OS wait and wake are next to their
other rules (`LockRules.lean`, `WordRules.lean`, `Event.lean`, `Cond.lean`).

* **Wake.** Every option of an OS wake wakes the same threads as a scheduler wake
  (`Thread.futexWake`, the part of the `wake` sync op) of `wakeSize n k` threads with some choices
  (`Os.wakeAt_futexWake`). So `WP.osFutexWake` asks for what the scheduler's wake asks, at the
  count the OS model wakes: Linux the kernel's `nr_wake` (`Linux.wakeLimit`, at most `2^31 − 1`:
  `Linux.wakeLimit_le`), macOS one waiter, or every waiter with `WAKE_ALL` (`wakeAt_all`).
* **Wait.** `WP.osFutexWait`: a pending interrupt is delivered, the thread stops at the oracle's
  pick, and in the same turn the kernel compares the word (an atomic relaxed read of its newest
  message): `mismatch`, `EINTR`, or the scheduler's `wait`, after which a pending interrupt is
  delivered again.
* **Rows** (`@[fsym]`): `WP.futex_4arg`, `WP.futex_3arg`, `WP.ulock_wait2`, `WP.ulock_wake` reduce
  a row with std's arguments to the generic op, with the row's return code of each result
  (`Linux.waitCode`, `Darwin.wakeCode`; macOS's wait result is one more oracle stop,
  `WP.ulockResult`, and a macOS wake stops once before it for its code's `live`,
  `WP.pick_stay`), after the row's address validation (`WP.futexKey`; the specializations take
  the guard `m.wordAt p = true`). The Linux WAIT rules hold at every target ABI
  (`Linux.Abi`): the OS wait is for the word's message `abi.order.swapBits e` (`e` itself at the
  default little-endian ABI), and `ETIMEDOUT` is the ABI's number (`Linux.waitCode r abi`).

**The wake count** (audit soundness-2026-10-14 §S5). The scheduler's `wake p n` of the hand
models wakes `min n k` of `k` waiters. Natively std's `wake(p, n)` on macOS sets `WAKE_ALL` for
`n > 1` and wakes all `k` (`wakeAt_all`), and on Linux it clamps `n` to `maxInt(i32)`
(`Linux.wakeLimit_le`). `Thread.wakePick_length` states the hand model's count.
-/

namespace Zig

namespace Thread

/-- A wake of up to `n` of the waiters `l` wakes `min n l.length` of them. -/
theorem wakePick_length : ∀ (n : Nat) (l : List ThreadId) (cs : List Nat),
    (wakePick n l cs).length = Nat.min n l.length
  | 0, _, _ => by simp [wakePick]
  | _ + 1, [], _ => by simp [wakePick]
  | n + 1, w :: ws, cs => by
    simp only [wakePick, List.length_cons]
    rw [wakePick_length, List.length_eraseIdx_of_lt (by simpa using Nat.mod_lt _ (Nat.succ_pos _))]
    simp only [List.length_cons, Nat.add_sub_cancel, Nat.min_def]
    split <;> split <;> omega

/-- A wake picks each waiter at most once: from a queue without duplicates, the picked threads
have none either. -/
theorem wakePick_nodup : ∀ {n : Nat} {l : List ThreadId} {cs : List Nat},
    l.Nodup → (wakePick n l cs).Nodup
  | 0, _, _, _ => by simp [wakePick]
  | _ + 1, [], _, _ => by simp [wakePick]
  | n + 1, w :: ws, cs, h => by
    let i := cs.headD 0 % (ws.length + 1)
    have hi : i < (w :: ws).length := Nat.mod_lt _ (Nat.succ_pos _)
    change ((w :: ws)[i] :: wakePick n ((w :: ws).eraseIdx i) cs.tail).Nodup
    refine List.nodup_cons.mpr ⟨fun hm => ?_, wakePick_nodup (h.sublist (List.eraseIdx_sublist _ _))⟩
    obtain ⟨j, hj, hji, hje⟩ := List.mem_eraseIdx_iff_getElem.mp (wakePick_mem hm)
    exact hji ((h.getElem_inj (hi := hj) (hj := hi)).mp hje)

/-- A wake at `p` with nobody queued there wakes nobody, whatever its count. -/
theorem futexWake_none {p : FutexKey} {m : Mem} (h0 : m.waitersAt p = []) (n n' : Nat)
    (cs : List Nat) : (futexWake p n cs).run m = (futexWake p n' cs).run m := by
  have : ∀ k, wakeSet m.waiters p k cs = #[] := fun k => by
    unfold wakeSet
    have hl : (m.waiters.filter (·.2 == p)).toList.map (·.1) = [] := by
      unfold Mem.waitersAt at h0; rw [Array.toList_filter]; exact h0
    rw [hl]; cases k <;> rfl
  simp only [futexWake, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    StateT.run, this]

end Thread

namespace Os

/-- Every sublist of `l` is the result of a wake's picks (`Thread.wakePick`) with some choices. -/
theorem exists_wakePick : ∀ {ys l : List ThreadId}, ys.Sublist l →
    ∃ cs, Thread.wakePick ys.length l cs = ys
  | [], l, _ => ⟨[], by cases l <;> rfl⟩
  | y :: ys, l, h => by
    obtain ⟨r₁, r₂, rfl, hy, hs⟩ := List.cons_sublist_iff.mp h
    obtain ⟨i, hi, hiy⟩ := List.getElem_of_mem hy
    have hs' : ys.Sublist ((r₁ ++ r₂).eraseIdx i) := by
      rw [List.eraseIdx_append_of_lt_length hi]
      exact hs.trans (List.sublist_append_right _ _)
    obtain ⟨cs, hcs⟩ := exists_wakePick hs'
    refine ⟨i :: cs, ?_⟩
    have hil : i < (r₁ ++ r₂).length := by simp; omega
    match hl : r₁ ++ r₂, hil with
    | w :: ws, hil =>
      rw [hl] at hcs
      have hget : (w :: ws)[i] = y := by
        rw [← hiy]; simp only [← hl]; exact List.getElem_append_left hi
      have hm : i % (ws.length + 1) = i := Nat.mod_eq_of_lt (by simpa using hil)
      simp only [List.length_cons, Thread.wakePick, List.headD_cons, List.tail_cons, hm, hcs,
        hget]

/-- **Every option of an OS wake is a scheduler wake** (`Thread.futexWake`, the `wake` sync op's
part) of `wakeSize n k` threads with some choices `cs`: the OS model wakes the same threads, in
the same order, as the scheduler can. -/
theorem wakeAt_futexWake {c : Nat} {p : FutexKey} {n : Option Nat} {m m' : Mem} {j : Nat}
    (h : ((wakeAt c p n).run m).run = some (.ok (some j, m'))) :
    ∃ cs, ((Thread.futexWake p (wakeSize n (m.waitersAt p).length) cs).run m).run =
      some (.ok ((), m')) := by
  unfold wakeAt at h
  cases hs : (wakeSets m p n)[c]? with
  | none => simp [zig_unfold, ExceptT.run, hs] at h
  | some ts =>
    simp [wakeThreads, zig_unfold, ExceptT.run, hs] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨hsub, hlen⟩ := wakeSets_mem (List.mem_of_getElem? hs)
    obtain ⟨cs, hcs⟩ := exists_wakePick hsub
    refine ⟨cs, ?_⟩
    rw [← hlen]
    simp only [Mem.waitersAt] at hcs
    simp [Thread.futexWake, Thread.wakeSet, zig_unfold, ExceptT.run, hcs]

/-- A wake option past the last set (`EINTR` of `__ulock_wake`) wakes nobody. -/
theorem wakeAt_none {c : Nat} {p : FutexKey} {n : Option Nat} {m m' : Mem}
    (h : ((wakeAt c p n).run m).run = some (.ok (none, m'))) : m' = m := by
  unfold wakeAt at h
  cases hs : (wakeSets m p n)[c]? with
  | none => simp [zig_unfold, ExceptT.run, hs] at h; exact h.symm
  | some ts => simp [wakeThreads, zig_unfold, ExceptT.run, hs] at h

/-- `wakeAt` never throws. -/
theorem wakeAt_run (c : Nat) (p : FutexKey) (n : Option Nat) (m : Mem) :
    ∃ r m', ((wakeAt c p n).run m).run = some (.ok (r, m')) := by
  unfold wakeAt
  cases hs : (wakeSets m p n)[c]? with
  | none => exact ⟨none, m, by simp [zig_unfold, ExceptT.run, hs]⟩
  | some ts => exact ⟨some ts.length, _, by simp [wakeThreads, zig_unfold, ExceptT.run, hs]; rfl⟩

/-- With `p`'s key `k` in the domain `sh`, the waking step of `futexWake` is `wakeAt` at `k`. -/
theorem wakeAt_keyOf {c : Nat} {p : Ptr} {sh : Bool} {k : FutexKey} {w : Option Nat} {m : Mem}
    (h : m.keyAt p sh = some k) :
    (do wakeAt c (← futexKeyOf p sh) w : MemM (Option Nat)).run m = (wakeAt c k w).run m := by
  simp only [StateT.run_bind, futexKeyOf_run h, pure_bind]

/-- The option of a wake that woke `j` threads woke `wakeSize n k` of the `k` queued ones. -/
theorem wakeAt_some {c : Nat} {p : FutexKey} {n : Option Nat} {m m' : Mem} {j : Nat}
    (h : ((wakeAt c p n).run m).run = some (.ok (some j, m'))) :
    j = wakeSize n (m.waitersAt p).length := by
  unfold wakeAt at h
  cases hs : (wakeSets m p n)[c]? with
  | none => simp [zig_unfold, ExceptT.run, hs] at h
  | some ts =>
    simp [wakeThreads, zig_unfold, ExceptT.run, hs] at h
    rw [← h.1]; exact (wakeSets_mem (List.mem_of_getElem? hs)).2

/-- **A wake of every waiter** (`none`: macOS `WAKE_ALL`) that woke `j` threads woke all `k` of
them: nobody is left in the queue at `p`. -/
theorem wakeAt_all {c : Nat} {p : FutexKey} {m m' : Mem} {j : Nat}
    (h : ((wakeAt c p none).run m).run = some (.ok (some j, m'))) :
    j = (m.waitersAt p).length ∧ m'.waitersAt p = [] := by
  refine ⟨by rw [wakeAt_some h]; rfl, ?_⟩
  unfold wakeAt at h
  cases hs : (wakeSets m p none)[c]? with
  | none => simp [zig_unfold, ExceptT.run, hs] at h
  | some ts =>
    simp [wakeThreads, zig_unfold, ExceptT.run, hs] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨hsub, hlen⟩ := wakeSets_mem (List.mem_of_getElem? hs)
    have heq : ts = m.waitersAt p :=
      hsub.eq_of_length (by rw [hlen]; rfl)
    unfold Mem.waitersAt
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro w hw hp
    simp only [Array.toList_filter, List.mem_filter, Array.mem_toList_iff] at hw
    have hmem : w.1 ∈ ts := by
      rw [heq]; unfold Mem.waitersAt
      refine List.mem_map.mpr ⟨w, ?_, rfl⟩
      simp only [List.mem_filter, Array.mem_toList_iff]
      exact ⟨hw.1, hp⟩
    have hc := hw.2
    simp [hmem] at hc

/-- A finite wake count covering the queue wakes every waiter at `p`. This counts queue
entries; relating their number to a native-thread bound is a separate validity obligation. -/
theorem wakeAt_all_of_le {c n : Nat} {p : FutexKey} {m m' : Mem} {j : Nat}
    (h : ((wakeAt c p (some n)).run m).run = some (.ok (some j, m')))
    (hn : (m.waitersAt p).length ≤ n) :
    j = (m.waitersAt p).length ∧ m'.waitersAt p = [] := by
  have hs : wakeSets m p (some n) = wakeSets m p none := by
    simp [wakeSets, Nat.min_eq_right hn]
  apply wakeAt_all
  simpa only [wakeAt, zig_unfold, ExceptT.run, hs] using h

/-- An OS wake of up to `c` waiters wakes at most `c`: the count a row returns is within its
request (Linux: `wakeLimit val ≤ 2^31 − 1`, so the result is never an errno). -/
theorem wakeSize_le_some {n : Option Nat} {c : Nat} (h : n = some c) (k : Nat) :
    wakeSize n k ≤ c := by
  subst h
  simp only [wakeSize, Option.map_some, Option.getD_some]
  exact Nat.min_le_left _ _

/-- An OS wake of up to `w` waiters (or all, `none`) of the `k` queued ones wakes at least
`min nw k` of them when `nw` is within the request. -/
theorem min_le_wakeSize {nw k : Nat} {w : Option Nat} (h : ∀ j, w = some j → nw ≤ j) :
    Min.min nw k ≤ wakeSize w k := by
  cases w with
  | none => show Min.min nw k ≤ k; omega
  | some j => show Min.min nw k ≤ Min.min j k; have := h j rfl; omega

/-- The threads queued at a key, as a list (`Mem.waitersAt`) and as a count
(`Thread.waitersAt`). -/
theorem length_waitersAt (m : Mem) (k : FutexKey) :
    (m.waitersAt k).length = Thread.waitersAt m.waiters k := by
  unfold Mem.waitersAt Thread.waitersAt
  rw [List.length_map, ← Array.toList_filter, Array.length_toList]

/-- An OS wake of up to `n ≥ 1` (or all) waiters takes the run of a scheduler wake of at least
one (`WInv.wake`, `FEvent.Inv.wake`, …): with nobody queued, every count wakes nobody. -/
theorem futexWake_pos {p : FutexKey} {n : Option Nat} (hn : ∀ k, n = some k → 1 ≤ k) {m m' : Mem}
    {cs : List Nat}
    (h : ((Thread.futexWake p (wakeSize n (m.waitersAt p).length) cs).run m).run =
      some (.ok ((), m'))) :
    ∃ c, 1 ≤ c ∧ ((Thread.futexWake p c cs).run m).run = some (.ok ((), m')) := by
  by_cases h0 : m.waitersAt p = []
  · exact ⟨1, Nat.le_refl _, by rw [← Thread.futexWake_none h0 (wakeSize n _) 1]; exact h⟩
  · refine ⟨_, ?_, h⟩
    have hk : 1 ≤ (m.waitersAt p).length := List.length_pos_iff.mpr h0
    cases n with
    | none => exact hk
    | some k =>
      have := hn k rfl
      simp only [wakeSize, Option.map_some, Option.getD_some, Nat.min_def]
      split <;> omega

/-- `takeInterrupt` delivers the current thread's pending interrupt, if there is one. -/
theorem takeInterrupt_run (m : Mem) :
    ((takeInterrupt.run m).run = some (.ok (m.os.interrupts.contains m.current,
      if m.os.interrupts.contains m.current then
        { m.leaveSc true with
          os := { m.os with interrupts := m.os.interrupts.erase m.current } }
      else m))) := by
  unfold takeInterrupt
  by_cases h : m.current ∈ m.os.interrupts <;>
    simp [h, Mem.leaveSc, zig_unfold, ExceptT.run, set, StateT.set, MonadStateOf.set]

/-- `takeInterrupt` changes at most the OS state and whether the thread is on the SC order; it
never consumes a clock read. -/
theorem takeInterrupt_os {m m' : Mem} {b : Bool}
    (h : (takeInterrupt.run m).run = some (.ok (b, m'))) :
    ∃ b o, m' = { m.leaveSc b with os := o } ∧ o.clockReads = m.os.clockReads := by
  rw [takeInterrupt_run] at h; cases h
  split
  · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨false, m.os, rfl, rfl⟩

/-- `timedResume` takes a pending interrupt, then a pending wake, and leaves the futex queue. -/
theorem timedResume_run (m : Mem) :
    ((timedResume.run m).run = some (.ok
      (if m.os.interrupts.contains m.current then .interrupted
        else if m.woken.contains m.current then .woken else .timedOut,
      { (if m.os.interrupts.contains m.current then
          { m.leaveSc true with
            os := { m.os with interrupts := m.os.interrupts.erase m.current } }
        else m) with
          woken := m.woken.erase m.current, waiters := m.waiters.filter (·.1 != m.current) }))) := by
  unfold timedResume
  rw [StateT.run_bind, ExceptT.run_bind, takeInterrupt_run]
  by_cases h : m.current ∈ m.os.interrupts <;>
    simp [h, Mem.leaveSc, zig_unfold, ExceptT.run, set, StateT.set, MonadStateOf.set]

/-- **A timed sleeper's return**: it is off the futex queue, with its pending wake taken, and at most
the OS state and whether it is on the SC order changed besides (a delivered interrupt); it never
consumes a clock read. -/
theorem timedResume_ok {m m' : Mem} {r : WaitResult}
    (h : (timedResume.run m).run = some (.ok (r, m'))) :
    ∃ b o, m' = { ({ m with
        waiters := m.waiters.filter (·.1 != m.current), woken := m.woken.erase m.current } :
          Mem).leaveSc b with os := o } ∧ o.clockReads = m.os.clockReads := by
  rw [timedResume_run] at h; cases h
  split
  · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨false, m.os, rfl, rfl⟩

/-- **The kernel's compare** (`Os.futexWord`): an atomic read of the word (to the memory `M`),
then the compare of the word's bytes (`Mem.kernelCompare`). -/
theorem futexWord_ok {p : Ptr} {m m' : Mem} {v : BitVec 32}
    (h : ((futexWord p).run m).run = some (.ok (v, m'))) :
    ∃ M b blk o, ((atomicLoadAt 0 .relaxed 4 p).run m).run = some (.ok (v, M)) ∧
      M.access p 4 4 = pure (b, blk, o) ∧ m' = M.kernelCompare b o := by
  unfold futexWord at h
  obtain ⟨v₀, M, hr, h⟩ := Conc.Proto.MemM.bind_ok h
  obtain ⟨M', M₁, hg, h⟩ := Conc.Proto.MemM.bind_ok h
  have hg : some (Except.ok (M, M)) = some (Except.ok (M', M₁)) := hg
  cases hg
  obtain ⟨⟨b, blk, o⟩, M₂, ha, h₂⟩ := Conc.Proto.MemM.bind_ok h
  dsimp only at h₂
  obtain ⟨ha, rfl⟩ := Conc.Proto.MemM.lift_ok ha
  obtain ⟨_, _, hm, h₃⟩ := Conc.Proto.MemM.bind_ok h₂
  obtain rfl := Conc.Proto.modify_ok hm
  obtain ⟨rfl, rfl⟩ := Conc.Proto.MemM.pure_ok h₃
  exact ⟨_, _, _, _, hr, ha, rfl⟩

/-- The kernel's compare does not throw if its read does not and the word stays accessible. -/
theorem futexWord_noErr {p : Ptr} {m : Mem}
    (hr : ∀ e, ((atomicLoadAt (n := 32) 0 .relaxed 4 p).run m).run ≠ some (.error e))
    (ha : ∀ v M, ((atomicLoadAt (n := 32) 0 .relaxed 4 p).run m).run = some (.ok (v, M)) →
      ∃ x, M.access p 4 4 = pure x) (e : Error) :
    ((futexWord p).run m).run ≠ some (.error e) := by
  intro h
  unfold futexWord at h
  rcases Conc.Proto.MemM.bind_err h with h | ⟨v, M, hv, h⟩
  · exact hr _ h
  obtain ⟨⟨b, blk, o⟩, hx⟩ := ha v M hv
  simp [zig_unfold, ExceptT.run, hx] at h

/-! ## The return codes of the rows -/

namespace Linux

/-- `futex_4arg`'s result for a wait's result at the target's `abi` (`Linux.futex_4arg`'s
match). -/
def waitCode (r : WaitResult) (abi : Abi := {}) : BitVec 64 :=
  match r with
  | .woken => 0
  | .mismatch => negErrno E.AGAIN
  | .interrupted => negErrno E.INTR
  | .timedOut => negErrno abi.TIMEDOUT

/-- **The Linux wake count is at most `2^31 − 1`** (`nr_wake` is an `int`): every `val`, also
`0xffffffff`, which the kernel reads as `-1` and so wakes one. Std clamps `max_waiters` to
`maxInt(i32)` before the call, so it wakes up to `min(max_waiters, 2^31 − 1)` threads. -/
theorem wakeLimit_le (v : BitVec 32) : wakeLimit v ≤ 2 ^ 31 - 1 := by
  unfold wakeLimit
  split
  · omega
  · rename_i h
    have h1 := BitVec.toInt_eq_toNat_cond v
    have hlt := v.isLt
    split at h1 <;> omega

theorem wakeLimit_pos (v : BitVec 32) : 1 ≤ wakeLimit v := by
  unfold wakeLimit; split
  · exact Nat.le_refl _
  · rename_i h
    have h1 := BitVec.toInt_eq_toNat_cond v
    split at h1 <;> omega

/-- Below `2^31` (a positive `int`), the kernel wakes up to `val` itself: every `k ≤ val` is
within the wake. -/
theorem le_wakeLimit {v : BitVec 32} {k : Nat} (hk : k ≤ v.toNat) (hv : v.toNat < 2 ^ 31) :
    k ≤ wakeLimit v := by
  unfold wakeLimit
  have h1 := BitVec.toInt_eq_toNat_cond v
  split <;> split at h1 <;> omega

/-- `maxInt(i32)`, std's clamp, is the kernel's count. -/
theorem wakeLimit_maxInt : wakeLimit (BitVec.ofNat 32 (2 ^ 31 - 1)) = 2 ^ 31 - 1 := by decide

end Linux

namespace Darwin

/-- `__ulock_wake`'s waiters: one, or all with `WAKE_ALL`. -/
def wakeMax (op : BitVec 32) : Option Nat :=
  if op = UL_COMPARE_AND_WAIT_NO_ERRNO then some 1 else none

/-- A spurious wake's code is `-EINTR`, whatever the oracle's `live`. -/
@[simp] theorem wakeCode_none (live : Nat) : wakeCode live none = negErrno32 E.INTR := rfl

/-- Each option of a wait's result pick is `-EFAULT` or a non-negative `c_int`: a return code of
a wake or a mismatch (`WaitCode`). -/
theorem ulockCode_waitCode {c : Nat} (h : c < ulockWaiters + 1) :
    ulockCode c = negErrno32 E.FAULT ∨ 0 ≤ (ulockCode c).toInt := by
  unfold ulockCode
  split
  · exact .inl rfl
  · unfold ulockWaiters at h
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega)]
    exact .inr (Int.natCast_nonneg _)

end Darwin

end Os

namespace Conc
namespace Proto

variable {Tgt γ : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}

open Os in
/-- **An OS futex wake** (`Os.futexWake`, OSF-02) at `p` in the domain `sh` by thread `t`: it
stops with the ghost value `g` at the oracle's pick; in the same turn it resolves `p`'s key `pk`
at the memory `m₁` of the pick (the block exists: `m₁.keyAt p sh = some pk`) and wakes
`wakeSize w k` of the `k` threads queued at `pk`, the same threads as a scheduler wake with some
choices `cs` (`wakeAt_futexWake`), or, with `spurious`, nobody (`EINTR`). At the pick `t` exists
(`t < m₁.threads.size`). -/
theorem WP.osFutexWake_charged {p : Ptr} {sh : Bool} {w : Option Nat} {spurious : Bool}
    {Q : Option Nat → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      P.Charged t (.pick fun m => wakeCountAt p sh w m + (if spurious then 1 else 0))
        m.threads.size G g ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      t < m₁.threads.size → ∃ pk, m₁.keyAt p sh = some pk ∧
      (∀ cs m', ((Thread.futexWake pk (wakeSize w (m₁.waitersAt pk).length) cs).run
          { m₁ with current := t }).run = some (.ok ((), m')) →
        Q (some (wakeSize w (m₁.waitersAt pk).length)) G₁ m' k) ∧
      (spurious = true → Q none G₁ { m₁ with current := t } k)) :
    P.WP t (Os.futexWake p sh w spurious : ConcM Tgt (Option Nat)) Q G m n := by
  unfold Os.futexWake Os.pick
  refine WP.bind (WP.syncC fun k hk => ?_)
  obtain ⟨g, hi, hch, hc⟩ := h k hk
  refine ⟨g, hi, hch, fun G₁ m₁ hg hi₁ ht c hcr => ?_⟩
  obtain ⟨pk, hpk, hw, hsp⟩ := hc G₁ m₁ hg hi₁ ht
  have hpk' : ({ m₁ with current := t } : Mem).keyAt p sh = some pk := hpk
  simp only [wakeCountAt, hpk'] at hcr
  refine WP.liftMem (fun e he => ?_) (fun r m' hr => ?_) fun hn => ?_
  · obtain ⟨r, m', hr⟩ := wakeAt_run c pk w { m₁ with current := t }
    rw [wakeAt_keyOf hpk', hr] at he; cases he
  · rw [wakeAt_keyOf hpk'] at hr
    cases r with
    | none =>
      have := wakeAt_none hr; subst this
      refine ⟨rfl, hsp ?_⟩
      cases spurious
      · -- without `spurious` every option wakes a set
        exfalso
        unfold wakeAt at hr
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcr
        rcases hcr with hc | ⟨hc0, -⟩
        · simp [zig_unfold, ExceptT.run, wakeThreads, List.getElem?_eq_getElem hc] at hr
        · exact absurd hc0 (Nat.ne_of_gt (wakeCount_pos pk w _))
      · rfl
    | some j =>
      have hj := wakeAt_some hr
      obtain ⟨cs, hcs⟩ := wakeAt_futexWake hr
      have hthr : m'.threads = m₁.threads := (wakeAt_frame hr).2.2.2.2
      subst hj
      exact ⟨by rw [hthr], hw cs m' hcs⟩
  · obtain ⟨r, m', hr⟩ := wakeAt_run c pk w { m₁ with current := t }
    rw [wakeAt_keyOf hpk', hr] at hn; cases hn

open Os in
/-- `WP.osFutexWake_charged` without a turn cost. -/
theorem WP.osFutexWake {p : Ptr} {sh : Bool} {w : Option Nat} {spurious : Bool}
    {Q : Option Nat → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      t < m₁.threads.size → ∃ pk, m₁.keyAt p sh = some pk ∧
      (∀ cs m', ((Thread.futexWake pk (wakeSize w (m₁.waitersAt pk).length) cs).run
          { m₁ with current := t }).run = some (.ok ((), m')) →
        Q (some (wakeSize w (m₁.waitersAt pk).length)) G₁ m' k) ∧
      (spurious = true → Q none G₁ { m₁ with current := t } k))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (Os.futexWake p sh w spurious : ConcM Tgt (Option Nat)) Q G m n :=
  WP.osFutexWake_charged (Charged.free hcost h)

open Os in
/-- The sleep of an OS futex wait (`Os.futexWait` past its compare). -/
private def osFutexSleep (p : Ptr) (e : BitVec 32) (timed sh : Bool) : ConcM Tgt WaitResult :=
  if timed then do
    ConcM.liftMem (enqueue p sh)
    ConcM.sync .yield
    ConcM.liftMem timedResume
  else do
    ConcM.sync (.wait p e sh)
    return (if ← ConcM.liftMem takeInterrupt then .interrupted else .woken)

open Os in
/-- An OS futex wait up to its sleep, timed or not (`WP.osFutexWait`, `WP.osFutexWaitTimed`). -/
private theorem WP.osFutexWaitCore {p : Ptr} {e : BitVec 32} {timed sh : Bool}
    {Q : WaitResult → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ b₀ m₀, (Os.takeInterrupt.run m).run = some (.ok (b₀, m₀)) →
      ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m₀ ∧
      P.Charged t (.pick (waitCount p e timed)) m₀.threads.size G g ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      t < m₁.threads.size →
      (∀ er, ((futexWord p).run { m₁ with current := t }).run = some (.error er) → P.ErrOk er) ∧
      (((futexWord p).run { m₁ with current := t }).run = none → P.Partial) ∧
      ∀ v m₂, ((futexWord p).run { m₁ with current := t }).run = some (.ok (v, m₂)) →
        m₂.threads.size = m₁.threads.size ∧
        (v ≠ e → Q .mismatch G₁ m₂ k) ∧
        (v = e → Q .interrupted G₁ m₂ k ∧ (timed = true → Q .timedOut G₁ m₂ k) ∧
          P.WP t (osFutexSleep p e timed sh) Q G₁ m₂ k)) :
    P.WP t (Os.futexWait p e timed sh : ConcM Tgt WaitResult) Q G m n := by
  unfold Os.futexWait Os.pick
  refine WP.bind (WP.liftMem (fun er he => by rw [takeInterrupt_run] at he; cases he)
    (fun b₀ m₀ h₀ => ⟨?_, ?_⟩) fun hn => by rw [takeInterrupt_run] at hn; cases hn)
  · rw [takeInterrupt_run] at h₀; cases h₀; split <;> rfl
  · refine WP.bind (WP.syncC fun k hk => ?_)
    obtain ⟨g, hi, hch, hc⟩ := h b₀ m₀ h₀ k hk
    refine ⟨g, hi, hch, fun G₁ m₁ hg hi₁ ht c hcr => ?_⟩
    obtain ⟨herr, hnone, hk'⟩ := hc G₁ m₁ hg hi₁ ht
    refine WP.bind (WP.liftMem herr (fun v m₂ hr => ?_) hnone)
    obtain ⟨hsz, hne, heq⟩ := hk' v m₂ hr
    refine ⟨hsz, ?_⟩
    by_cases hv : v = e
    · have hcnt := waitCount_eq (timed := timed) (hv ▸ hr)
      obtain ⟨hint, htm, hs⟩ := heq hv
      simp only [hv, ne_eq, not_true_eq_false, ↓reduceIte]
      match c, hcr with
      | 0, _ => exact hs
      | 1, _ => exact WP.pure' hint
      | c + 2, hcr =>
        refine WP.pure' (htm ?_)
        cases timed
        · simp only [hcnt, Bool.false_eq_true, ↓reduceIte] at hcr; omega
        · rfl
    · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte]
      exact WP.pure' (hne hv)

open Os in
/-- **An untimed OS futex wait** (`Os.futexWait p e false sh`, OSF-01) by thread `t` in the
domain `sh`. A pending interrupt is delivered first (the memory `m₀`); the thread stops with the
ghost value `g` at the oracle's pick; in the same turn the kernel reads the word (`futexWord`, an
atomic relaxed read of its newest message, the memory `m₂`): `mismatch` if it is not `e`, else
`EINTR` (`interrupted`) or a sleep at the scheduler's `wait p e sh`, after which a pending
interrupt makes it `interrupted`, else `woken`. At each stop `t` exists (`t < m₁.threads.size`). -/
theorem WP.osFutexWait_charged {p : Ptr} {e : BitVec 32} {sh : Bool}
    {Q : WaitResult → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ b₀ m₀, (Os.takeInterrupt.run m).run = some (.ok (b₀, m₀)) →
      ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m₀ ∧
      P.Charged t (.pick (waitCount p e false)) m₀.threads.size G g ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      t < m₁.threads.size →
      (∀ er, ((futexWord p).run { m₁ with current := t }).run = some (.error er) → P.ErrOk er) ∧
      (((futexWord p).run { m₁ with current := t }).run = none → P.Partial) ∧
      ∀ v m₂, ((futexWord p).run { m₁ with current := t }).run = some (.ok (v, m₂)) →
        m₂.threads.size = m₁.threads.size ∧
        (v ≠ e → Q .mismatch G₁ m₂ k) ∧
        (v = e → Q .interrupted G₁ m₂ k ∧
          ∀ k', k = k' + 1 → ∃ g', P.inv (upd G₁ t g') m₂ ∧
            P.Charged t (.wait p e sh) m₂.threads.size G₁ g' ∧ ∀ G₂ m₃, G₂ t = g' → P.inv G₂ m₃ →
            t < m₃.threads.size → P.Step t (.wait p e sh) G₂ m₃ fun _ G₄ m₄ =>
              Q (if m₄.os.interrupts.contains m₄.current then .interrupted else .woken) G₄
                (if m₄.os.interrupts.contains m₄.current then
                  { m₄.leaveSc true with
                    os := { m₄.os with interrupts := m₄.os.interrupts.erase m₄.current } }
                  else m₄) k')) :
    P.WP t (Os.futexWait p e false sh : ConcM Tgt WaitResult) Q G m n := by
  refine WP.osFutexWaitCore fun b₀ m₀ h₀ k hk => ?_
  obtain ⟨g, hi, hch, hc⟩ := h b₀ m₀ h₀ k hk
  refine ⟨g, hi, hch, fun G₁ m₁ hg hi₁ ht => ?_⟩
  obtain ⟨herr, hnone, hk'⟩ := hc G₁ m₁ hg hi₁ ht
  refine ⟨herr, hnone, fun v m₂ hr => ?_⟩
  obtain ⟨hsz, hne, heq⟩ := hk' v m₂ hr
  refine ⟨hsz, hne, fun hv => ?_⟩
  obtain ⟨hint, hw⟩ := heq hv
  refine ⟨hint, nofun, WP.bind (WP.syncC fun k' hk'' => ?_)⟩
  obtain ⟨g', hi', hch', hs⟩ := hw k' hk''
  refine ⟨g', hi', hch', fun G₂ m₃ hg' hi₂ ht₂ => Step.mono P ?_ (hs G₂ m₃ hg' hi₂ ht₂)⟩
  intro _ G₄ m₄ hq
  refine WP.bind (WP.liftMem (fun er he => by rw [takeInterrupt_run] at he; cases he)
    (fun b m₅ h₅ => ?_) fun hn => by rw [takeInterrupt_run] at hn; cases hn)
  rw [takeInterrupt_run] at h₅; cases h₅
  exact ⟨by split <;> rfl, WP.pure' hq⟩

open Os in
/-- `WP.osFutexWait_charged` without a turn cost. -/
theorem WP.osFutexWait {p : Ptr} {e : BitVec 32} {sh : Bool}
    {Q : WaitResult → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ b₀ m₀, (Os.takeInterrupt.run m).run = some (.ok (b₀, m₀)) →
      ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m₀ ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      t < m₁.threads.size →
      (∀ er, ((futexWord p).run { m₁ with current := t }).run = some (.error er) → P.ErrOk er) ∧
      (((futexWord p).run { m₁ with current := t }).run = none → P.Partial) ∧
      ∀ v m₂, ((futexWord p).run { m₁ with current := t }).run = some (.ok (v, m₂)) →
        m₂.threads.size = m₁.threads.size ∧
        (v ≠ e → Q .mismatch G₁ m₂ k) ∧
        (v = e → Q .interrupted G₁ m₂ k ∧
          ∀ k', k = k' + 1 → ∃ g', P.inv (upd G₁ t g') m₂ ∧ ∀ G₂ m₃, G₂ t = g' → P.inv G₂ m₃ →
            t < m₃.threads.size → P.Step t (.wait p e sh) G₂ m₃ fun _ G₄ m₄ =>
              Q (if m₄.os.interrupts.contains m₄.current then .interrupted else .woken) G₄
                (if m₄.os.interrupts.contains m₄.current then
                  { m₄.leaveSc true with
                    os := { m₄.os with interrupts := m₄.os.interrupts.erase m₄.current } }
                  else m₄) k'))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (Os.futexWait p e false sh : ConcM Tgt WaitResult) Q G m n :=
  WP.osFutexWait_charged fun b₀ m₀ h₀ => Charged.free hcost fun k hk =>
    let ⟨g, hi, hc⟩ := h b₀ m₀ h₀ k hk
    ⟨g, hi, fun G₁ m₁ hg hi₁ ht =>
      let ⟨herr, hnone, hk'⟩ := hc G₁ m₁ hg hi₁ ht
      ⟨herr, hnone, fun v m₂ hr =>
        let ⟨hsz, hne, heq⟩ := hk' v m₂ hr
        ⟨hsz, hne, fun hv => (heq hv).imp_right (Charged.free hcost)⟩⟩⟩

open Os in
/-- **An OS futex wait with a timeout** (`Os.futexWait p e true sh`, OSF-01) by thread `t`: as
`WP.osFutexWait` up to its compare, where it can also end at once with `timedOut`. If it sleeps, `t`
joins the futex queue in the turn of the compare, whatever wake it has, and stops with the ghost value
`g'`. It goes on at any later turn (a stop at `yield`: no thread has to wake it, so the rule asks for
no `P.Live`) and leaves the queue (`Os.timedResume`, `Os.timedResume_ok`). -/
theorem WP.osFutexWaitTimed_charged {p : Ptr} {e : BitVec 32} {sh : Bool}
    {Q : WaitResult → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ b₀ m₀, (Os.takeInterrupt.run m).run = some (.ok (b₀, m₀)) →
      ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m₀ ∧
      P.Charged t (.pick (waitCount p e true)) m₀.threads.size G g ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      t < m₁.threads.size →
      (∀ er, ((futexWord p).run { m₁ with current := t }).run = some (.error er) → P.ErrOk er) ∧
      (((futexWord p).run { m₁ with current := t }).run = none → P.Partial) ∧
      ∀ v m₂, ((futexWord p).run { m₁ with current := t }).run = some (.ok (v, m₂)) →
        m₂.threads.size = m₁.threads.size ∧
        (v ≠ e → Q .mismatch G₁ m₂ k) ∧
        (v = e → Q .interrupted G₁ m₂ k ∧ Q .timedOut G₁ m₂ k ∧
          ∃ key, m₂.keyAt p sh = some key ∧ ∀ k', k = k' + 1 →
            ∃ g', P.inv (upd G₁ t g') { m₂ with waiters := m₂.waiters.push (m₂.current, key) } ∧
              P.Charged t .yield m₂.threads.size G₁ g' ∧
              ∀ G₂ m₃, G₂ t = g' → P.inv G₂ m₃ → t < m₃.threads.size →
                ∀ r m₄, (timedResume.run { m₃ with current := t }).run = some (.ok (r, m₄)) →
                  Q r G₂ m₄ k')) :
    P.WP t (Os.futexWait p e true sh : ConcM Tgt WaitResult) Q G m n := by
  refine WP.osFutexWaitCore fun b₀ m₀ h₀ k hk => ?_
  obtain ⟨g, hi, hch, hc⟩ := h b₀ m₀ h₀ k hk
  refine ⟨g, hi, hch, fun G₁ m₁ hg hi₁ ht => ?_⟩
  obtain ⟨herr, hnone, hk'⟩ := hc G₁ m₁ hg hi₁ ht
  refine ⟨herr, hnone, fun v m₂ hr => ?_⟩
  obtain ⟨hsz, hne, heq⟩ := hk' v m₂ hr
  refine ⟨hsz, hne, fun hv => ?_⟩
  obtain ⟨hint, htm, key, hkey, hw⟩ := heq hv
  have hen : ((enqueue p sh).run m₂).run =
      some (.ok ((), { m₂ with waiters := m₂.waiters.push (m₂.current, key) })) := by
    unfold enqueue
    rw [StateT.run_bind, futexKeyOf_run hkey]
    rfl
  refine ⟨hint, fun _ => htm, WP.bind (WP.liftMem (fun er he => by rw [hen] at he; cases he)
    (fun u m₃ h₃ => ?_) fun hn => by rw [hen] at hn; cases hn)⟩
  rw [hen] at h₃; cases h₃
  refine ⟨rfl, WP.bind (WP.syncC fun k' hk'' => ?_)⟩
  obtain ⟨g', hi', hch', hs⟩ := hw k' hk''
  refine ⟨g', hi', hch', fun G₂ m₃ hg' hi₂ ht₂ => ?_⟩
  refine WP.liftMem (fun er he => by rw [timedResume_run] at he; cases he)
    (fun r m₄ h₄ => ⟨?_, hs G₂ m₃ hg' hi₂ ht₂ r m₄ h₄⟩)
    fun hn => by rw [timedResume_run] at hn; cases hn
  obtain ⟨b, o, rfl, -⟩ := timedResume_ok h₄
  rfl

open Os in
/-- `WP.osFutexWaitTimed_charged` without a turn cost. -/
theorem WP.osFutexWaitTimed {p : Ptr} {e : BitVec 32} {sh : Bool}
    {Q : WaitResult → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ b₀ m₀, (Os.takeInterrupt.run m).run = some (.ok (b₀, m₀)) →
      ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m₀ ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      t < m₁.threads.size →
      (∀ er, ((futexWord p).run { m₁ with current := t }).run = some (.error er) → P.ErrOk er) ∧
      (((futexWord p).run { m₁ with current := t }).run = none → P.Partial) ∧
      ∀ v m₂, ((futexWord p).run { m₁ with current := t }).run = some (.ok (v, m₂)) →
        m₂.threads.size = m₁.threads.size ∧
        (v ≠ e → Q .mismatch G₁ m₂ k) ∧
        (v = e → Q .interrupted G₁ m₂ k ∧ Q .timedOut G₁ m₂ k ∧
          ∃ key, m₂.keyAt p sh = some key ∧ ∀ k', k = k' + 1 →
            ∃ g', P.inv (upd G₁ t g') { m₂ with waiters := m₂.waiters.push (m₂.current, key) } ∧
              ∀ G₂ m₃, G₂ t = g' → P.inv G₂ m₃ → t < m₃.threads.size →
                ∀ r m₄, (timedResume.run { m₃ with current := t }).run = some (.ok (r, m₄)) →
                  Q r G₂ m₄ k'))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (Os.futexWait p e true sh : ConcM Tgt WaitResult) Q G m n :=
  WP.osFutexWaitTimed_charged fun b₀ m₀ h₀ => Charged.free hcost fun k hk =>
    let ⟨g, hi, hc⟩ := h b₀ m₀ h₀ k hk
    ⟨g, hi, fun G₁ m₁ hg hi₁ ht =>
      let ⟨herr, hnone, hk'⟩ := hc G₁ m₁ hg hi₁ ht
      ⟨herr, hnone, fun v m₂ hr =>
        let ⟨hsz, hne, heq⟩ := hk' v m₂ hr
        ⟨hsz, hne, fun hv => (heq hv).imp_right (.imp_right fun ⟨key, hkey, hw⟩ =>
          ⟨key, hkey, Charged.free hcost hw⟩)⟩⟩⟩

open Os in
/-- **A macOS wait's return code** (`Darwin.ulockResult`, OSF-01) by thread `t`: after a wake, a
spurious return or a mismatch it stops with the ghost value `g` at the oracle's pick and goes on
with `-EFAULT` or a non-negative `c_int` (`--ull_nwaiters`; `Darwin.WaitCode`); `-EINTR` and
`-ETIMEDOUT` return at once. At the pick `t` exists (`t < m₁.threads.size`). -/
theorem WP.ulockResult_charged {r : WaitResult} {Q : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop}
    (h : r = .woken ∨ r = .mismatch → ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      P.Charged t (.pick fun _ => Darwin.ulockWaiters + 1) m.threads.size G g ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → t < m₁.threads.size →
        ∀ s, Darwin.WaitCode r s → Q s G₁ { m₁ with current := t } k)
    (he : r = .interrupted ∨ r = .timedOut → ∀ s, Darwin.WaitCode r s → Q s G m n) :
    P.WP t (Darwin.ulockResult r : ConcM Tgt (BitVec 32)) Q G m n := by
  cases r
  case interrupted => exact WP.pure' (he (.inl rfl) _ rfl)
  case timedOut => exact WP.pure' (he (.inr rfl) _ rfl)
  all_goals
    unfold Darwin.ulockResult Os.pick
    refine WP.bind (WP.syncC fun k hk => ?_)
    obtain ⟨g, hg, hch, hc⟩ := h (by simp) k hk
    refine ⟨g, hg, hch, fun G₁ m₁ hg₁ hi₁ ht₁ c hcr => WP.pure' (hc G₁ m₁ hg₁ hi₁ ht₁ _ ?_)⟩
    have hlt : c < Darwin.ulockWaiters + 1 :=
      hcr.elim id fun ⟨h0, _⟩ => by simp [Darwin.ulockWaiters] at h0
    exact Darwin.ulockCode_waitCode hlt

open Os in
/-- `WP.ulockResult_charged` without a turn cost. -/
theorem WP.ulockResult {r : WaitResult} {Q : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop}
    (h : r = .woken ∨ r = .mismatch → ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → t < m₁.threads.size →
        ∀ s, Darwin.WaitCode r s → Q s G₁ { m₁ with current := t } k)
    (he : r = .interrupted ∨ r = .timedOut → ∀ s, Darwin.WaitCode r s → Q s G m n)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (Darwin.ulockResult r : ConcM Tgt (BitVec 32)) Q G m n :=
  WP.ulockResult_charged (fun hr => Charged.free hcost (h hr)) he

open Os in
/-- **A macOS wait's return code at a protocol whose invariant survives a stop**: the thread keeps
its ghost value `g` over the oracle's stop (`WP.ulockResult`). A protocol supplies only `hstay`,
that its invariant holds at a stop of a thread that exists, with `current := t` (`FLock.Fits.curT`
for every lock-based protocol). -/
theorem WP.ulockResult_stay {r : WaitResult} {g : γ}
    (hstay : ∀ G₁ m₁, P.inv G₁ m₁ → t < m₁.threads.size → P.inv G₁ { m₁ with current := t })
    (hc : m.current = t) (hi : P.inv (upd G t g) m)
    {Q : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d ≤ n → ∀ s G₁ m', Darwin.WaitCode r s → m'.current = t →
      P.inv (upd G₁ t g) m' → Q s G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (Darwin.ulockResult r : ConcM Tgt (BitVec 32)) Q G m n :=
  WP.ulockResult (fun _ k hk => ⟨g, hi, fun G₁ m₁ hg₁ hi₁ ht s hs =>
      h k (by omega) s G₁ _ hs rfl (by rw [← hg₁, upd_same]; exact hstay G₁ m₁ hi₁ ht)⟩)
    (fun _ s hs => h n (Nat.le_refl _) s G m hs hc hi) hcost

/-- **An oracle stop** (`Os.pick`; the `live` choice of a macOS wake's code, `Darwin.wakeCode`)
by thread `t` at a protocol whose invariant survives a stop: the thread keeps its ghost value `g`
over the stop and goes on with any choice. A protocol supplies only `hstay`, as for
`WP.ulockResult_stay`. -/
theorem WP.pick_stay {c : Mem → Nat} {g : γ}
    (hstay : ∀ G₁ m₁, P.inv G₁ m₁ → t < m₁.threads.size → P.inv G₁ { m₁ with current := t })
    (hi : P.inv (upd G t g) m) {Q : Nat → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ a G₁ m', m'.current = t → P.inv (upd G₁ t g) m' → Q a G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (Os.pick c : ConcM Tgt Nat) Q G m n :=
  WP.sync (fun k hk => ⟨g, hi, fun G₁ m₁ hg₁ hi₁ ht a _ =>
    h k hk a G₁ _ rfl (by rw [← hg₁, upd_same]; exact hstay G₁ m₁ hi₁ ht)⟩) hcost

/-! ## Address validation -/

open Os

/-- A live writable word of the model (`Mem.wordAt`) from its block facts. -/
theorem _root_.Zig.Mem.wordAt_of {m : Mem} {b : BlockId} {blk : Block} {o : Nat}
    (hb : m.blocks[b]? = some blk) (hl : blk.live = true) (hs : o + 4 ≤ blk.bytes.size)
    (ha : (blk.addr + o) % 4 = 0) (hk : blk.kind ≠ .constGlobal) (hlo : blk.kind.mappedLo ≤ o) :
    m.wordAt ⟨some b, (o : Int)⟩ = true := by
  have hacc : m.access ⟨some b, (o : Int)⟩ 4 4 = pure (b, blk, (o : Int).toNat) :=
    access_of rfl hb hl (Int.natCast_nonneg o) (by show (o : Int) + ((4 : Nat) : Int) ≤ _; omega)
      (by simpa using ha) (by simpa using hlo)
  have hw : m.accessW ⟨some b, (o : Int)⟩ 4 4 = pure (b, blk, (o : Int).toNat) := by
    unfold Mem.accessW
    rw [hacc]
    show (if blk.kind = .constGlobal then (throw Error.illegal : Result _)
      else pure (b, blk, (o : Int).toNat)) = _
    simp [hk]
  unfold Mem.wordAt
  rw [hw]
  rfl

/-- A live writable word has an aligned numeric address, resolved without a state change. -/
theorem _root_.Zig.Mem.wordAt_ptrAddr {m : Mem} {p : Ptr} (h : m.wordAt p = true) :
    ∃ a, (Zig.ptrAddr p).run m = pure (a, m) ∧ a % 4 = 0 := by
  unfold Mem.wordAt at h
  split at h
  · rename_i r hr
    obtain ⟨hb, hblk, -, h0, -, ha, -⟩ := access_eq (accessW_pure hr).1
    obtain ⟨bo, off⟩ := p
    cases hb
    simp only at h0 ha
    exact ⟨_, Zig.ptrAddr_run hblk off, by omega⟩
  · cases h

/-- `get_futex_key` at a live writable word forms the key: a private key at every such word, a
shared one at a word of an anonymous block (`Mem.anonAt`). -/
theorem Linux.futexKey_wordAt {p : Ptr} {a : Int} {s : Bool} {abi : Linux.Abi} {m : Mem}
    (h : m.wordAt p = true) (hs : s = true → m.anonAt p = true) :
    (Linux.futexKey p a s abi).run m = pure (none, m) := by
  cases s
  · simp [Linux.futexKey, h, zig_unfold]
  · simp [Linux.futexKey, h, hs rfl, zig_unfold]

/-- `get_futex_key` reads only: it forms the key, returns an error code, or refuses. -/
theorem Linux.futexKey_cases (p : Ptr) (a : Int) (s : Bool) (abi : Linux.Abi) (m : Mem) :
    (∃ r, (Linux.futexKey p a s abi).run m = pure (r, m)) ∨
      (Linux.futexKey p a s abi).run m = throw .illegal := by
  unfold Linux.futexKey
  simp only [zig_unfold]
  repeat' split
  all_goals first | exact .inl ⟨_, rfl⟩ | exact .inr rfl

/-- **Key validation in a protocol** (`Linux.futexKey`): no stop, no state change. A refusal must
be allowed by the protocol's error policy. -/
theorem WP.futexKey {p : Ptr} {a : Int} {s : Bool} {abi : Linux.Abi}
    {Q : Option (BitVec 64) → (ThreadId → γ) → Mem → Nat → Prop}
    (herr : ∀ er, ((Linux.futexKey p a s abi).run m).run = some (.error er) → P.ErrOk er)
    (h : ∀ r, (Linux.futexKey p a s abi).run m = pure (r, m) → Q r G m n) :
    P.WP t (ConcM.liftMem (Linux.futexKey p a s abi) : ConcM Tgt (Option (BitVec 64))) Q G m n := by
  rcases Linux.futexKey_cases p a s abi m with ⟨r, hr⟩ | he
  · refine WP.liftMem (fun er he => (MemM.noErr_of_run hr er he).elim) (fun r' m' he => ?_)
      (fun hn => by rw [hr] at hn; cases hn)
    rw [hr] at he
    cases he
    exact ⟨rfl, h r hr⟩
  · exact WP.liftMem herr (fun _ _ he' => by rw [he] at he'; cases he')
      (fun hn => by rw [he] at hn; cases hn)

/-- `ulock`'s address check passes a live writable word without resolving its address. -/
theorem Darwin.ulockAddr_wordAt {p : Ptr} {al : Bool} {m : Mem} (h : m.wordAt p = true) :
    (Darwin.ulockAddr (some p) al).run m = pure (some p, m) := by
  simp [Darwin.ulockAddr, h, zig_unfold]

/-! ## The rows with std's arguments (`@[fsym]`) -/

/-- `os.linux.futex_4arg(uaddr, .{ .cmd = .WAIT, .private = _ }, val, null)` (OSF-01, std's
untimed `Thread.Futex.wait` on Linux): immediate EINVAL for an unaligned address; then the
key (`Linux.futexKey`: shared without `FUTEX_PRIVATE`), which can return EFAULT; otherwise the
untimed OS wait for the word whose value at the target's byte order is `e` (its message
`abi.order.swapBits e`), with `futex_4arg`'s return code. Validation spends no scheduling
turn. -/
@[fsym] theorem WP.futex_4arg {p : Ptr} {op e : BitVec 32} {abi : Linux.Abi}
    (hop : op = Linux.FUTEX_WAIT ∨ op = Linux.FUTEX_WAIT ||| Linux.FUTEX_PRIVATE)
    {Q : BitVec 64 → (ThreadId → γ) → Mem → Nat → Prop}
    (herr : ∀ er, ((Zig.ptrAddr p).run m).run = some (.error er) → P.ErrOk er)
    (h : ∀ a, (Zig.ptrAddr p).run m = pure (a, m) →
      (a % 4 = 0 →
        (∀ er, ((Linux.futexKey p a (op = Linux.FUTEX_WAIT) abi).run m).run = some (.error er) →
          P.ErrOk er) ∧
        ∀ r, (Linux.futexKey p a (op = Linux.FUTEX_WAIT) abi).run m = pure (r, m) →
          (r = none → P.WP t (Os.futexWait p (abi.order.swapBits e) false (op = Linux.FUTEX_WAIT) :
              ConcM Tgt WaitResult)
            (fun r => Q (Linux.waitCode r abi)) G m n) ∧
          (∀ c, r = some c → Q c G m n)) ∧
      (a % 4 ≠ 0 → Q (negErrno Linux.E.INVAL) G m n)) :
    P.WP t (Linux.futex_4arg p op e none abi : ConcM Tgt (BitVec 64)) Q G m n := by
  have hc : ¬ (op ≠ Linux.FUTEX_WAIT ∧ op ≠ Linux.FUTEX_WAIT ||| Linux.FUTEX_PRIVATE) :=
    fun ⟨h1, h2⟩ => hop.elim h1 h2
  unfold Linux.futex_4arg
  simp only [hc, ↓reduceIte, Option.isSome_none]
  refine WP.bind (WP.ptrAddr herr fun a ha => ?_)
  by_cases hal : a % 4 = 0
  · simp only [hal, ne_eq, not_true_eq_false, ↓reduceIte]
    obtain ⟨hke, hk⟩ := (h a ha).1 hal
    refine WP.bind (WP.futexKey hke fun r hr => ?_)
    rcases r with _ | c
    · refine WP.bind (WP.mono (fun r _ _ _ hq => ?_) ((hk none hr).1 rfl))
      cases r <;> exact WP.pure' hq
    · exact WP.pure' ((hk _ hr).2 c rfl)
  · simp only [hal, ne_eq, not_false_eq_true, ↓reduceIte]
    exact WP.pure' ((h a ha).2 hal)

/-- `os.linux.futex_3arg(uaddr, .{ .cmd = .WAKE, .private = _ }, val)` (OSF-02, std's
`Thread.Futex.wake` on Linux): immediate EINVAL for an unaligned address; then the key
(`Linux.futexKey`), which can return EFAULT; otherwise the OS wake of up to `wakeLimit val`
waiters, with the number woken. -/
@[fsym] theorem WP.futex_3arg {p : Ptr} {op v : BitVec 32} {abi : Linux.Abi}
    (hop : op = Linux.FUTEX_WAKE ∨ op = Linux.FUTEX_WAKE ||| Linux.FUTEX_PRIVATE)
    {Q : BitVec 64 → (ThreadId → γ) → Mem → Nat → Prop}
    (herr : ∀ er, ((Zig.ptrAddr p).run m).run = some (.error er) → P.ErrOk er)
    (h : ∀ a, (Zig.ptrAddr p).run m = pure (a, m) →
      (a % 4 = 0 →
        (∀ er, ((Linux.futexKey p a (op = Linux.FUTEX_WAKE) abi).run m).run = some (.error er) →
          P.ErrOk er) ∧
        ∀ r, (Linux.futexKey p a (op = Linux.FUTEX_WAKE) abi).run m = pure (r, m) →
          (r = none →
            P.WP t (Os.futexWake p (op = Linux.FUTEX_WAKE) (some (Linux.wakeLimit v))
              false : ConcM Tgt (Option Nat)) (fun r => Q (BitVec.ofNat 64 (r.getD 0))) G m n) ∧
          (∀ c, r = some c → Q c G m n)) ∧
      (a % 4 ≠ 0 → Q (negErrno Linux.E.INVAL) G m n)) :
    P.WP t (Linux.futex_3arg p op v abi : ConcM Tgt (BitVec 64)) Q G m n := by
  have hc : ¬ (op ≠ Linux.FUTEX_WAKE ∧ op ≠ Linux.FUTEX_WAKE ||| Linux.FUTEX_PRIVATE) :=
    fun ⟨h1, h2⟩ => hop.elim h1 h2
  unfold Linux.futex_3arg
  simp only [hc, ↓reduceIte]
  refine WP.bind (WP.ptrAddr herr fun a ha => ?_)
  by_cases hal : a % 4 = 0
  · simp only [hal, ne_eq, not_true_eq_false, ↓reduceIte]
    obtain ⟨hke, hk⟩ := (h a ha).1 hal
    refine WP.bind (WP.futexKey hke fun r hr => ?_)
    rcases r with _ | c
    · exact WP.bind (WP.mono (fun r _ _ _ hq => WP.pure' hq) ((hk none hr).1 rfl))
    · exact WP.pure' ((hk _ hr).2 c rfl)
  · simp only [hal, ne_eq, not_false_eq_true, ↓reduceIte]
    exact WP.pure' ((h a ha).2 hal)

/-- The successful wait specialization, at a live writable word (`Mem.wordAt`: an aligned
address, and the private key forms), of an anonymous block for a shared wait (`Mem.anonAt`).
The automatic arguments are applicability guards: `fsym` must prove them before selecting this
case. -/
@[fsym] theorem WP.futex_4arg_of_aligned {p : Ptr} {op e : BitVec 32} {abi : Linux.Abi}
    (hop : op = Linux.FUTEX_WAIT ∨ op = Linux.FUTEX_WAIT ||| Linux.FUTEX_PRIVATE)
    {Q : BitVec 64 → (ThreadId → γ) → Mem → Nat → Prop}
    (hword : m.wordAt p = true := by first | assumption | decide)
    (hanon : decide (op = Linux.FUTEX_WAIT) = true → m.anonAt p = true := by
      first | assumption | exact fun h => absurd h (by decide) | decide)
    (h : P.WP t (Os.futexWait p (abi.order.swapBits e) false (op = Linux.FUTEX_WAIT) :
      ConcM Tgt WaitResult) (fun r => Q (Linux.waitCode r abi)) G m n) :
    P.WP t (Linux.futex_4arg p op e none abi : ConcM Tgt (BitVec 64)) Q G m n := by
  obtain ⟨a, ha, hal⟩ := Mem.wordAt_ptrAddr hword
  refine WP.futex_4arg hop (fun er he => (MemM.noErr_of_run ha er he).elim) fun a' hr => ?_
  have he := Zig.ptrAddr_value_eq ha hr
  subst a'
  have hk := Linux.futexKey_wordAt (a := a) (s := op = Linux.FUTEX_WAIT) (abi := abi) hword
    hanon
  refine ⟨fun _ => ⟨fun er he => (MemM.noErr_of_run hk er he).elim, fun r hr => ?_⟩,
    fun hn => (hn hal).elim⟩
  obtain rfl : r = none := by
    simpa [zig_unfold, ExceptT.run] using congrArg ExceptT.run (hr.symm.trans hk)
  exact ⟨fun _ => h, fun _ hc => by cases hc⟩

/-- The successful wake specialization, at a live writable word, of an anonymous block for a
shared wake; no word access. The wake is at the word's key in the request's domain, resolved
when it wakes (`Os.futexWake`). -/
@[fsym] theorem WP.futex_3arg_of_aligned {p : Ptr} {op v : BitVec 32} {abi : Linux.Abi}
    (hop : op = Linux.FUTEX_WAKE ∨ op = Linux.FUTEX_WAKE ||| Linux.FUTEX_PRIVATE)
    {Q : BitVec 64 → (ThreadId → γ) → Mem → Nat → Prop}
    (hword : m.wordAt p = true := by first | assumption | decide)
    (hanon : decide (op = Linux.FUTEX_WAKE) = true → m.anonAt p = true := by
      first | assumption | exact fun h => absurd h (by decide) | decide)
    (h : P.WP t (Os.futexWake p (op = Linux.FUTEX_WAKE) (some (Linux.wakeLimit v)) false :
      ConcM Tgt (Option Nat)) (fun r => Q (BitVec.ofNat 64 (r.getD 0))) G m n) :
    P.WP t (Linux.futex_3arg p op v abi : ConcM Tgt (BitVec 64)) Q G m n := by
  obtain ⟨a, ha, hal⟩ := Mem.wordAt_ptrAddr hword
  refine WP.futex_3arg hop (fun er he => (MemM.noErr_of_run ha er he).elim) fun a' hr => ?_
  have he := Zig.ptrAddr_value_eq ha hr
  subst a'
  have hk := Linux.futexKey_wordAt (a := a) (s := op = Linux.FUTEX_WAKE) (abi := abi) hword
    hanon
  refine ⟨fun _ => ⟨fun er he => (MemM.noErr_of_run hk er he).elim, fun r hr => ?_⟩,
    fun hn => (hn hal).elim⟩
  obtain rfl : r = none := by
    simpa [zig_unfold, ExceptT.run] using congrArg ExceptT.run (hr.symm.trans hk)
  exact ⟨fun _ => h, fun _ hc => by cases hc⟩

/-- The returned-error wait specialization, at the same ghost state, memory and depth.
Both address guards must close before `fsym` can select the error case. -/
@[fsym] theorem WP.futex_4arg_of_unaligned {p : Ptr} {op e : BitVec 32} {abi : Linux.Abi}
    {a : Int}
    (hop : op = Linux.FUTEX_WAIT ∨ op = Linux.FUTEX_WAIT ||| Linux.FUTEX_PRIVATE)
    {Q : BitVec 64 → (ThreadId → γ) → Mem → Nat → Prop}
    (ha : (Zig.ptrAddr p).run m = pure (a, m) := by first | assumption | rfl)
    (hal : a % 4 ≠ 0 := by first | assumption | decide)
    (h : Q (negErrno Linux.E.INVAL) G m n) :
    P.WP t (Linux.futex_4arg p op e none abi : ConcM Tgt (BitVec 64)) Q G m n := by
  refine WP.futex_4arg hop (fun er he => (MemM.noErr_of_run ha er he).elim) fun a' hr => ?_
  have he := Zig.ptrAddr_value_eq ha hr
  subst a'
  exact ⟨fun hz => (hal hz).elim, fun _ => h⟩

/-- The returned-error wake specialization. Like validation, it consumes no scheduling turn. -/
@[fsym] theorem WP.futex_3arg_of_unaligned {p : Ptr} {op v : BitVec 32} {abi : Linux.Abi}
    {a : Int}
    (hop : op = Linux.FUTEX_WAKE ∨ op = Linux.FUTEX_WAKE ||| Linux.FUTEX_PRIVATE)
    {Q : BitVec 64 → (ThreadId → γ) → Mem → Nat → Prop}
    (ha : (Zig.ptrAddr p).run m = pure (a, m) := by first | assumption | rfl)
    (hal : a % 4 ≠ 0 := by first | assumption | decide)
    (h : Q (negErrno Linux.E.INVAL) G m n) :
    P.WP t (Linux.futex_3arg p op v abi : ConcM Tgt (BitVec 64)) Q G m n := by
  refine WP.futex_3arg hop (fun er he => (MemM.noErr_of_run ha er he).elim) fun a' hr => ?_
  have he := Zig.ptrAddr_value_eq ha hr
  subst a'
  exact ⟨fun hz => (hal hz).elim, fun _ => h⟩

/-- libc `__ulock_wait2(UL{ .op = .COMPARE_AND_WAIT, .NO_ERRNO = true }, ptr, val, 0, 0)` (OSF-01,
std's untimed `Thread.Futex.wait` on macOS) at a live writable word: the untimed OS wait, then
its return code (`Darwin.ulockResult`, `WP.ulockResult`). -/
@[fsym] theorem WP.ulock_wait2 {op : BitVec 32} {p : Ptr} {v : BitVec 64}
    (hop : op = Darwin.UL_COMPARE_AND_WAIT_NO_ERRNO) (hv : v.toNat < 2 ^ 32)
    {Q : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop}
    (hword : m.wordAt p = true := by first | assumption | decide)
    (h : P.WP t (Os.futexWait p (v.setWidth 32) false : ConcM Tgt WaitResult)
      (fun r => P.WP t (Darwin.ulockResult r : ConcM Tgt (BitVec 32)) Q) G m n) :
    P.WP t (Darwin.__ulock_wait2 op (some p) v 0 0 : ConcM Tgt (BitVec 32)) Q G m n := by
  unfold Darwin.__ulock_wait2 Darwin.ulockWait
  have hc : ¬ (op ≠ Darwin.UL_COMPARE_AND_WAIT_NO_ERRNO ∨ 2 ^ 32 ≤ v.toNat) := by
    rintro (h1 | h2)
    · exact h1 hop
    · omega
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, hc]
  have hk := Darwin.ulockAddr_wordAt (al := true) hword
  refine WP.bind (WP.liftMem (fun er he => (MemM.noErr_of_run hk er he).elim) (fun r m' he => ?_)
    (fun hn => by rw [hk] at hn; cases hn))
  rw [hk] at he
  cases he
  exact ⟨rfl, WP.bind h⟩

/-- libc `__ulock_wake(UL{ .op = .COMPARE_AND_WAIT, .NO_ERRNO = true, .WAKE_ALL = _ }, ptr, 0)`
(OSF-02, std's `Thread.Futex.wake` on macOS, which sets `WAKE_ALL` for more than one waiter): the
OS wake of one waiter or of all, with a spurious `EINTR`, at a live writable word, at its
(private, `ULK_UADDR`) key, resolved when it wakes (`Os.futexWake`), after the oracle's stop for
its return code's `live` (`Darwin.wakeCode`; `WP.pick_stay`, `FLock.wp_pick`). -/
@[fsym] theorem WP.ulock_wake {op : BitVec 32} {p : Ptr}
    (hop : op = Darwin.UL_COMPARE_AND_WAIT_NO_ERRNO ∨
      op = Darwin.UL_COMPARE_AND_WAIT_NO_ERRNO ||| Darwin.UL_WAKE_ALL)
    {Q : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop}
    (hword : m.wordAt p = true := by first | assumption | decide)
    (h : P.WP t (Os.pick fun _ => 2 : ConcM Tgt Nat) (fun live =>
      P.WP t (Os.futexWake p false (Darwin.wakeMax op) true : ConcM Tgt (Option Nat))
        (fun r => Q (Darwin.wakeCode live r))) G m n) :
    P.WP t (Darwin.__ulock_wake op (some p) 0 : ConcM Tgt (BitVec 32)) Q G m n := by
  unfold Darwin.__ulock_wake
  have hc : ¬ ((op ≠ Darwin.UL_COMPARE_AND_WAIT_NO_ERRNO ∧
      op ≠ Darwin.UL_COMPARE_AND_WAIT_NO_ERRNO ||| Darwin.UL_WAKE_ALL) ∨ (0 : BitVec 64) ≠ 0) :=
    fun h => h.elim (fun ⟨h1, h2⟩ => hop.elim h1 h2) (· rfl)
  simp only [hc, ↓reduceIte]
  have hk := Darwin.ulockAddr_wordAt (al := false) hword
  refine WP.bind (WP.liftMem (fun er he => (MemM.noErr_of_run hk er he).elim) (fun r m' he => ?_)
    (fun hn => by rw [hk] at hn; cases hn))
  rw [hk] at he
  cases he
  exact ⟨rfl, WP.bind (WP.mono (fun _ _ _ _ hq =>
    WP.bind (WP.mono (fun _ _ _ _ hq' => WP.pure' hq') hq)) h)⟩

end Proto
end Conc
end Zig
