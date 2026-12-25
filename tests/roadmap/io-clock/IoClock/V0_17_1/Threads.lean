import ZigLean.Sep.Os.EnvHostThread
import ZigLean.Sep.Sync.IoSlots
import ZigLean.Sep.Sync.StructRest
import IoClock.V0_17_1.Runs
import IoClock.V0_17_1.Clock

/-!
# Two threads that read one clock at once

* `now_shared`, `nowShared_slot`: `Io.Threaded.now` over a clock that any number of threads share
  (`clockAtLeast`, `ZigLean/Sep/Os/EnvClock.lean`). The slot meets the same clock contract with order as
  for one thread (`now_slot`), with a state that can be copied for another thread and put together again
  (`ClocksShared.dup`, `ClocksShared.join`).
* `laps_wp`: the client `laps` of **every** `Io` whose slot meets that contract with such a state. Two
  threads read the clock with no lock, and `main` reads it after it joined both: no duration is negative,
  and neither thread's is longer than `main`'s. Nothing relates the two threads' readings (`Neg.lean`).
* `lapsThreaded_every`: over the vtable of `Io.Threaded.io`, under every schedule.
-/

namespace IoClock.V0_17_1.Threads
open Zig Zig.FAssn Zig.Os Zig.Conc Zig.Conc.Proto IoClock.V0_17_1.Clock

variable [Ext]

/-! ## The slot over a shared clock -/

set_option maxHeartbeats 1000000 in
/-- **`Io.Threaded.nowPosix` on a shared clock** gives some read of it, not before the `n`-th. -/
theorem nowPosix_shared [HasEnv] {c : Io_Clock} {k : Clock} {n : Nat} (hk : osClock c = some k)
    (hl : ∀ i, HasEnv.env.clock k i < timespecLimit) :
    CTriple (clockAtLeast n ⋆ plain) (Io_Threaded_nowPosix c)
      (fun r => FAssn.ex fun i : Nat => ⟪n ≤ i ∧ nanos r = HasEnv.env.clock k i⟫ ⋆
        clockAtLeast (i + 1) ⋆ plain) := by
  have hs := fun i => toNat_secOf (hl i)
  have hn := fun i => toNat_nsecOf (HasEnv.env.clock k i)
  unfold timespecLimit at hl
  cases c <;> cases hk <;>
    fsym [Auto.intCast_nonneg_step, Auto.mul_nonneg_step, Auto.add_nonneg_step]

theorem now_shared [HasEnv] {c : Io_Clock} {k : Clock} {n : Nat} {t : Ptr} (hk : osClock c = some k)
    (hl : ∀ i, HasEnv.env.clock k i < timespecLimit) :
    CTriple (clockAtLeast n ⋆ (threadedAt t ⋆ plain)) (Io_Threaded_now (some t) c)
      (fun r => FAssn.ex fun i : Nat => ⟪n ≤ i ∧ nanos r = HasEnv.env.clock k i⟫ ⋆
        clockAtLeast (i + 1) ⋆ (threadedAt t ⋆ plain)) := by
  unfold threadedAt
  fsym [nowPosix_shared hk hl]

/-- What a thread that shares the slot's clocks holds: they are at `lo` or later. -/
abbrev ClocksShared [HasEnv] (t : Ptr) (lo : Io_Clock → Int) : FAssn :=
  clocksShared HasEnv.env osClock lo ⋆ (threadedAt t ⋆ plain)

omit [Ext] in
theorem threadedAt_persistent (t : Ptr) : Persistent (threadedAt t) :=
  .ex fun _ => .ex fun _ => Persistent.lift.sep Persistent.known

omit [Ext] in
/-- **The slot's state for one more thread.** -/
theorem ClocksShared.dup [HasEnv] {t : Ptr} (lo : Io_Clock → Int) :
    EUpd (ClocksShared t lo) (ClocksShared t lo ⋆ ClocksShared t lo) :=
  .trans (.frame clocksShared_dup) <| .trans (.frameL (.trans (.frame (.of_imp fun _ => (threadedAt_persistent t).dup))
    (.frameL EUpd.plain_dup))) (.of_imp fun _ h => ac_cast h (by ac_rfl))

omit [Ext] in
/-- **The states of two threads as one**, with what either knows of the clocks. -/
theorem ClocksShared.join [HasEnv] {t : Ptr} (lo lo' : Io_Clock → Int) :
    EUpd (ClocksShared t lo ⋆ ClocksShared t lo') (ClocksShared t fun c => max (lo c) (lo' c)) :=
  .trans (.of_imp fun _ h => ac_cast h (by ac_rfl)) <|
    .trans (Q := (clocksShared HasEnv.env osClock lo ⋆ clocksShared HasEnv.env osClock lo') ⋆
      (threadedAt t ⋆ plain)) (.frameL (threadedAt_persistent t |>.drop)) (.frame clocksShared_join)

/-- **The translated slot `now` of `Io.Threaded` meets the clock contract with order in every thread**, over
the state that the threads share. -/
theorem nowShared_slot [HasEnv] (hmono : HasEnv.env.ClockMono)
    (hlt : ∀ k i, HasEnv.env.clock k i < timespecLimit) (t : Ptr) (lo : Io_Clock → Int) :
    FnSpec (clockOrdPre (fun c => (osClock c).isSome) (some t) (ClocksShared t) lo)
      (clockOrdPost (KindMono osClock) nanos Range (ClocksShared t) lo)
      (fun a => Io_Threaded_now a.1 a.2) :=
  clockOrd_of_reads hmono hlt (fun _ k _ hk => now_shared hk (hlt k)) lo

/-! ## The client of every `Io` -/

section Client
variable [HasEnv] {D mono : Io_Clock → Prop} {A B : Int} {R : (Io_Clock → Int) → FAssn}

/-- What a thread of `laps` holds: the vtable's slot `now` with the function `f`, and the slot's state. -/
def Reader (io : V0_17_1.Io) (f : Ptr) (R : (Io_Clock → Int) → FAssn) (lo : Io_Clock → Int) : FAssn :=
  vtR (io.vtable.add 704) [f] ⋆ R lo

/-- What `laps` asks of the `Io`: its slot `now` holds a function `f` that meets the clock contract with
order, over a state `R` that can be copied for another thread and put together again. -/
structure Shares (io : V0_17_1.Io) (f : Ptr) (D mono : Io_Clock → Prop) (A B : Int)
    (R : (Io_Clock → Int) → FAssn) : Prop where
  vt : 0 ≤ io.vtable.off
  range : B - A ≤ 2 ^ 95
  now : ∀ lo, FnSpec (clockOrdPre D io.userdata R lo)
    (clockOrdPost mono nanos (fun _ v => A ≤ v ∧ v < B) R lo) (tbl.callOr env f)
  dup : ∀ lo, EUpd (R lo) (R lo ⋆ R lo)
  join : ∀ lo lo', EUpd (R lo ⋆ R lo') (R fun c => max (lo c) (lo' c))

variable {io : V0_17_1.Io} {f : Ptr} (hR : Shares io f D mono A B R) {c : Io_Clock} (hD : D c) (hm : mono c)

include hR in
theorem Reader.dup (lo : Io_Clock → Int) :
    EUpd (Reader io f R lo) (Reader io f R lo ⋆ Reader io f R lo) :=
  .trans (.frame (.of_imp fun _ => vtR_dup)) <| .trans (.frameL (hR.dup lo))
    (.of_imp fun _ h => by unfold Reader; exact ac_cast h (by ac_rfl))

include hR in
theorem Reader.join (lo lo' : Io_Clock → Int) :
    EUpd (Reader io f R lo ⋆ Reader io f R lo') (Reader io f R fun c => max (lo c) (lo' c)) :=
  .trans (.of_imp fun _ h => by unfold Reader at h; exact ac_cast h (by ac_rfl)) <|
    .trans (Q := vtR (io.vtable.add 704) [f] ⋆ (R lo ⋆ R lo')) vtR_drop (.frameL (hR.join lo lo'))

include hR hD hm

set_option maxHeartbeats 1000000 in
/-- std's `Io.Clock.Timestamp.now` in a thread. -/
theorem now_reader (lo : Io_Clock → Int) :
    CTriple (Reader io f R lo) (Io_Clock_Timestamp_now io c) (fun s => FAssn.ex fun lo' : Io_Clock → Int =>
      ⟪s.clock = c ∧ A ≤ nanos s.raw ∧ lo c ≤ nanos s.raw ∧ nanos s.raw ≤ lo' c⟫ ⋆ Reader io f R lo') := by
  have hv := hR.vt
  unfold Reader
  fsym [FnSpec.clockOrd hR.now c hD hm]

set_option maxHeartbeats 1000000 in
/-- std's `Io.Clock.Timestamp.untilNow` in a thread, from a reading that the thread knows of. -/
theorem untilNow_reader {s : Io_Clock_Timestamp} (hc : s.clock = c) (hA : A ≤ nanos s.raw)
    (lo : Io_Clock → Int) (hs : nanos s.raw ≤ lo c) :
    CTriple (Reader io f R lo) (Io_Clock_Timestamp_untilNow s io)
      (fun d => FAssn.ex fun lo' : Io_Clock → Int =>
        ⟪lo c ≤ nanos s.raw + d.raw.nanoseconds.toInt ∧ nanos s.raw + d.raw.nanoseconds.toInt ≤ lo' c⟫ ⋆
          Reader io f R lo') := by
  have hv := hR.vt
  have hr := hR.range
  unfold Reader
  fsym [FnSpec.clockOrd hR.now c hD hm]

omit hR hD hm

/-- **What a thread of `laps` is given and gives back**: a share of the clocks and its own result, and then
the time since `start`, which is before every later reading of a thread that knows of its end. -/
inductive Contract (io : V0_17_1.Io) (f : Ptr) (R : (Io_Clock → Int) → FAssn) (c : Io_Clock) (A : Int) :
    Tgt → FAssn → FAssn → Prop
  | lap (s : Io_Clock_Timestamp) (out : Ptr) (X : Nat) (lo : Io_Clock → Int) :
    Contract io f R c A (.lap (io, s, out))
      (⟪s.clock = c ∧ A ≤ nanos s.raw ∧ nanos s.raw ≤ lo c⟫ ⋆ Reader io f R lo ⋆
        up (bytesAt out X 16 .stack (Array.replicate 16 .undef)))
      (FAssn.ex fun d : Io_Duration => FAssn.ex fun lo' : Io_Clock → Int =>
        ⟪0 ≤ d.nanoseconds.toInt ∧ nanos s.raw + d.nanoseconds.toInt ≤ lo' c⟫ ⋆ Reader io f R lo' ⋆
          up (pts out 16 d))

attribute [local fsym_atom] Reader

include hR hD hm

set_option maxHeartbeats 1000000 in
/-- The body of a thread of `laps`. -/
theorem lap_ct (s : Io_Clock_Timestamp) (out : Ptr) (X : Nat) (lo : Io_Clock → Int) :
    CTriple (⟪s.clock = c ∧ A ≤ nanos s.raw ∧ nanos s.raw ≤ lo c⟫ ⋆ Reader io f R lo ⋆
        up (bytesAt out X 16 .stack (Array.replicate 16 .undef)))
      (lap io s out)
      (fun _ => FAssn.ex fun d : Io_Duration => FAssn.ex fun lo' : Io_Clock → Int =>
        ⟪0 ≤ d.nanoseconds.toInt ∧ nanos s.raw + d.nanoseconds.toInt ≤ lo' c⟫ ⋆ Reader io f R lo' ⋆
          up (pts out 16 d)) := by
  refine CTriple.lift fun ⟨hc, hA, hs⟩ => ?_
  fsym [untilNow_reader hR hD hm hc hA lo hs]

/-- The threads keep their contract. -/
theorem contract_wp (tgt : Tgt) (P K : FAssn) (hC : Contract io f R c A tgt P K) (t : ThreadId)
    (G : ThreadId → Res × FJ) (m : Mem) (r : Res) (n : Nat) (hcur : m.current = t) (hb : P r)
    (hi : (ForkJoin.proto (Contract io f R c A)).inv (upd G t (r, .run K [])) m) :
    (ForkJoin.proto (Contract io f R c A)).WP t (dispatch tgt) (fun _ G' m' _ =>
      ∃ r', K r' ∧ (ForkJoin.proto (Contract io f R c A)).inv (upd G' t (r', .run K [])) m') G m n := by
  cases hC with
  | lap s out X lo => exact ForkJoin.kid_of_call (lap_ct hR hD hm s out X lo) hcur hb hi

/-- What `laps` promises: no duration is negative, and neither thread's is longer than `main`'s. -/
def Ordered (l : Laps) : Prop :=
  0 ≤ l.a.nanoseconds.toInt ∧ l.a.nanoseconds.toInt ≤ l.total.nanoseconds.toInt ∧
    0 ≤ l.b.nanoseconds.toInt ∧ l.b.nanoseconds.toInt ≤ l.total.nanoseconds.toInt

set_option maxHeartbeats 4000000 in
/-- **`laps`** in `main`, from any bound `lo` that `main` knows, beside anything else `F` that `main` has. -/
theorem laps_wp (lo : Io_Clock → Int) {F : FAssn} {G : ThreadId → Res × FJ} {m : Mem} {r : Res} {n : Nat}
    (hcur : m.current = 0) (hp : (Reader io f R lo ⋆ plain ⋆ F) r)
    (hi : (ForkJoin.proto (Contract io f R c A)).inv (upd G 0 (r, .run emp [])) m) :
    (ForkJoin.proto (Contract io f R c A)).WP 0 (laps io c) (fun v G m _ => (∃ l, v = .ok l ∧ Ordered l) ∧
      ∃ r K, (ForkJoin.proto (Contract io f R c A)).inv (upd G 0 (r, .run K [])) m) G m n := by
  unfold laps Ordered
  fsym [ForkJoin.wp_step (C := Contract io f R c A), ForkJoin.wp_free (C := Contract io f R c A),
    ForkJoin.wp_call (C := Contract io f R c A) (now_reader hR hD hm _),
    ForkJoin.wp_call (C := Contract io f R c A) (untilNow_reader hR hD hm ?_ ?_ _ ?_),
    ForkJoin.wp_spawn_upd (C := Contract io f R c A) (.lap _ _ _ _) (Reader.dup hR _),
    ForkJoin.wp_join_upd (C := Contract io f R c A) (hk := .refl _) (Reader.join hR _ _),
    ForkJoin.wp_join_upd (C := Contract io f R c A) (hk := .swap _ _ _) (Reader.join hR _ _)]

end Client

/-! ## Over `Io.Threaded`, on every schedule -/

section Threaded
variable [HasEnv] (hmono : HasEnv.env.ClockMono) (hlt : ∀ k i, HasEnv.env.clock k i < timespecLimit)
include hmono hlt

/-- **std's `Io.Threaded` is an `Io` whose clock any number of threads may read at once.** -/
theorem threaded_shares (t : Ptr) : Shares ⟨some t, threadedVt⟩ threadedNow (fun c => (osClock c).isSome)
    (KindMono osClock) 0 timespecLimit (ClocksShared t) where
  vt := Int.le_refl 0
  range := by decide
  now lo := Table.contract_of_sel (C := FnSpec _ _) (by rfl) env (nowShared_slot hmono hlt t lo)
  dup := .dup
  join := .join

/-- **`laps` over std's `Io.Threaded` on every schedule** (every oracle `o`, every `fuel`, every placement),
on a monotone clock of OSK-01, in a program whose globals `gs` hold the vtable's slot and the `Io.Threaded`
at `t`: a run that returns gives ordered durations, and no run gives an error (no data race, no deadlock, no
overflow, no panic). -/
theorem lapsThreaded_every {t : Ptr} {c : Io_Clock} {k : Clock} (hk : osClock c = some k)
    (hm : k.monotone = true) {σ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs)
    (hE : (Mem.ofGlobals σ gs).Knows (vtR (threadedVt.add 704) [threadedNow] ⋆ threadedAt t))
    (env : Zig.Env) (henv : env.spawn = .available) (fuel : Nat) (o : Nat → Nat) :
    (∀ v m, (Sched.run env dispatch fuel o (lapsThreaded t c) (Mem.ofGlobals σ gs)).run =
      some (.ok (v, m)) → ∃ l, v = .ok l ∧ Ordered l) ∧
    ∀ e, e ≠ .stackOverflow →
      (Sched.run env dispatch fuel o (lapsThreaded t c) (Mem.ofGlobals σ gs)).run ≠ some (.error e) := by
  have hS := threaded_shares hmono hlt t
  have hD : (osClock c).isSome := by simp [hk]
  refine ForkJoin.results henv (contract_wp hS hD ⟨k, hk, hm⟩)
    (by rw [Mem.ofGlobals_threads]; rfl) fun n => ?_
  -- `main` holds what the globals are and the clocks, which it shares
  obtain ⟨r, hr, hg, ho, hth, -⟩ := FOwned.start_globals_main hfit hE rfl
  obtain ⟨r', ho', hr'⟩ := ho.addEnv_main (k := .clock) (by rw [hth]; exact Nat.one_pos) hr
    (fun _ => by rw [hg]; rfl) (Mem.env _ .clock)
  rw [Mem.putEnv_env] at ho'
  have hi := ForkJoin.start (C := Contract ⟨some t, threadedVt⟩ threadedNow (ClocksShared t) c 0) (K := emp)
    ho' hth
  obtain ⟨r₂, hr₂, hi⟩ := ForkJoin.isP.eupd ⟨_, _, rfl⟩ hi rfl hr' <|
    .trans (.frame .clock_share) <| .trans (.frameL (.frameL .plain_dup)) <|
      .of_imp (Q := Reader ⟨some t, threadedVt⟩ threadedNow (ClocksShared t) (fun _ => 0) ⋆ plain ⋆
        Backdrop (vtR (threadedVt.add 704) [threadedNow] ⋆ threadedAt t)) fun r h =>
      ac_cast (sep_mono_left clocksOver_intro (sep_mono_right (sep_mono_left fun _ =>
        Backdrop.copy (Persistent.vtR.sep (threadedAt_persistent t))) h)) (by unfold Reader; ac_rfl)
  unfold lapsThreaded
  fsym [ForkJoin.wp_step (C := Contract ⟨some t, threadedVt⟩ threadedNow (ClocksShared t) c 0),
    laps_wp hS hD ⟨k, hk, hm⟩]

end Threaded

/-! ## A program -/

/-- The program's globals and one `Io.Threaded` (its bytes are never read). -/
abbrev globalsT : List (Array Byte × Nat × BlockKind) := globals0 ++ [(Array.replicate 8 .undef, 8, .global)]

/-- The `Io.Threaded`. -/
abbrev tObj : Ptr := ⟨some globals0.length, 0⟩

omit [Ext] in
/-- The start memory has what `lapsThreaded_every` asks of the globals, under every placement. -/
theorem globalsT_ok (σ : Placement) : Mem.GlobalsFit globalsT ∧
    (Mem.ofGlobals σ globalsT).Knows (vtR (threadedVt.add 704) [threadedNow] ⋆ threadedAt tObj) := by
  have hfit : Mem.GlobalsFit globalsT := by decide +kernel
  refine ⟨hfit, .sep Persistent.vtR ?_ ?_⟩
  · have hv : ∃ bs a, globalsT[213]? = some (bs, a, .constGlobal) ∧ 0 < a ∧ 8 ∣ a ∧ 704 + 8 ≤ bs.size ∧
        Enc.decode (bs.extract 704 (704 + 8)) = pure threadedNow :=
      ⟨_, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    obtain ⟨bs, a, hj, ha0, ha, hs, hf⟩ := hv
    exact (IoVtable.slot_of_global (S := ⟨none, threadedVt⟩) (v := 0) (o := 704) hj ha0 ha rfl (by decide)
      (by omega) (by simpa using hf)).right
  · refine (ptrAligned.of_global (j := globals0.length) (a := 8) (bs := Array.replicate 8 .undef) (k := .global)
      hfit (by simp) (by decide)).mono fun r ⟨⟨b, A⟩, h⟩ => ?_
    obtain ⟨⟨h1, h2, h3, h4⟩, h⟩ := sep_lift.1 h
    simp only [Int.add_zero] at h2 h3 h4
    exact ⟨b, A, sep_lift.2 ⟨⟨h1, Int.le_refl 0, by simpa using h2, by simp; omega, by simp; omega⟩, h⟩⟩

section
open IoClock.V0_17_1.Runs
attribute [local instance] Ext.closed

/-- One schedule completes in the environment of `Runs.lean`, whose `awake` ticks once per read: `main`'s
reads are the first and the last, so `lapsThreaded_every` is not empty. -/
theorem laps_complete : ((Sched.run ⟨.any, .available⟩ dispatch 500 (fun _ => 0) (lapsThreaded tObj .awake)
    (Mem.ofGlobals .fresh globalsT)).run.map (·.map fun p => p.1.map fun l =>
      (l.a.nanoseconds.toInt, l.b.nanoseconds.toInt, l.total.nanoseconds.toInt))) =
        some (.ok (.ok (1, 2, 3))) := by
  decide +kernel

end

end IoClock.V0_17_1.Threads
