import ZigLean.Sep.Core.StartSize
import ZigLean.Sep.Mem.TryBlock
import ZigLean.Sep.Mem.TryPayload
import ZigLean.Sep.Os.EnvHostThread
import ZigLean.Sep.Sync.ForkJoin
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

omit [Ext] in
/-- A read of a shared clock (`FTotalTriple.readClock_shared`) whose readings fit a `timespec`, with what the
seconds and the nanoseconds of the reading are. -/
theorem readClock_fits [HasEnv] {k : Clock} {n : Nat} (hl : ∀ i, HasEnv.env.clock k i < timespecLimit) :
    FTotalTriple (clockAtLeast n) (Os.readClock HasEnv.env k)
      (fun v => FAssn.ex fun i : Nat => ⟪n ≤ i ∧ v = HasEnv.env.clock k i ∧ v < 2 ^ 63 * 1000000000 ∧
        (secOf v).toNat = v / 1000000000 ∧ (nsecOf v).toNat = v % 1000000000⟫ ⋆ clockAtLeast (i + 1)) :=
  FTotalTriple.readClock_shared.post fun _ _ ⟨i, h⟩ =>
    let ⟨⟨hi, hv⟩, h⟩ := sep_lift.1 h
    ⟨i, sep_lift.2 ⟨⟨hi, hv, hv ▸ hl i, toNat_secOf (hv ▸ hl i), toNat_nsecOf _⟩, h⟩⟩

set_option maxHeartbeats 1000000 in
/-- **`Io.Threaded.nowPosix` on a shared clock** gives some read of it, not before the `n`-th. -/
theorem nowPosix_shared [HasEnv] {c : Io_Clock} {k : Clock} {n : Nat} (hk : osClock c = some k)
    (hl : ∀ i, HasEnv.env.clock k i < timespecLimit) :
    CTriple (clockAtLeast n ⋆ plain) (Io_Threaded_nowPosix c)
      (fun r => FAssn.ex fun i : Nat => ⟪n ≤ i ∧ nanos r = HasEnv.env.clock k i⟫ ⋆
        clockAtLeast (i + 1) ⋆ plain) := by
  cases c <;> cases hk <;>
    fsym [readClock_fits hl, Auto.intCast_nonneg_step, Auto.mul_nonneg_step, Auto.add_nonneg_step]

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
  .trans (.frame clocksShared_dup) <| .trans (.frameL (.trans
    (.frame (.of_imp fun _ => (threadedAt_persistent t).dup)) (.frameL EUpd.plain_dup))) (.of_imp fun _ h => ac_cast h (by unfold ClocksShared; ac_rfl))

omit [Ext] in
/-- **The states of two threads as one**, with what either knows of the clocks. -/
theorem ClocksShared.join [HasEnv] {t : Ptr} (lo lo' : Io_Clock → Int) :
    EUpd (ClocksShared t lo ⋆ ClocksShared t lo') (ClocksShared t fun c => Max.max (lo c) (lo' c)) :=
  .trans (.of_imp (P' := (threadedAt t ⋆ ((clocksShared HasEnv.env osClock lo ⋆
      clocksShared HasEnv.env osClock lo') ⋆ (threadedAt t ⋆ plain))) ⋆ plain) fun _ h =>
        ac_cast h (by unfold ClocksShared; ac_rfl)) <|
    .trans (.drop fun _ h => by
      obtain ⟨_, _, -, rfl, ⟨a, b, c⟩, ⟨a', b', c'⟩⟩ := h
      exact ⟨by rw [a, a', FHeap.empty_union], by rw [b, b', Know.none_union], by
        rw [c, c']; exact .add ⟨fun _ _ => rfl, fun _ _ => rfl⟩ ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩) <|
    .trans (threadedAt_persistent t).drop (.frame clocksShared_join)

/-- **The translated slot `now` of `Io.Threaded` meets the clock contract with order in every thread**, over
the state that the threads share. -/
theorem nowShared_slot [HasEnv] (hmono : HasEnv.env.ClockMono)
    (hlt : ∀ k i, HasEnv.env.clock k i < timespecLimit) (t : Ptr) (lo : Io_Clock → Int) :
    FnSpec (clockOrdPre (fun c => (osClock c).isSome) (some t) (ClocksShared t) lo)
      (clockOrdPost (KindMono osClock) nanos Range (ClocksShared t) lo)
      (fun a => Io_Threaded_now a.1 a.2) :=
  clockOrd_of_reads hmono hlt (fun _ k _ hk => now_shared hk (hlt k)) lo

/-! ## The result of `laps`

`laps` returns its struct through a local of the type `!Laps`: the "no error" code, a store of each field, and
a load of the whole union. `fsym` has rules for a union that one store fills (engine-ledger row
`errunion-local-record`). -/

section Result
variable {q : Ptr} {b : BlockId} {S : Nat} {bs : Array Byte}

omit [Ext]

/-- A duration's bytes read back, in either version's encoding of an `i96`. -/
instance : LawfulEnc Io_Duration :=
  Enc.record_lawful
    (by first | exact intEncExt_lawfulEnc .little true 96 | exact (inferInstance : LawfulEnc (BitVec 96)))
    (by decide) fun _ => rfl

theorem laps_offsets : errUnionOffsets (Enc.size Laps) (Enc.align Laps) = (48, 0) := by decide

/-- The "no error" code in `laps`'s result local. -/
theorem laps_setOk (hq : q.block = some b) (h0 : q.off = 0) (hS : S % 16 = 0) (hs : bs.size = 64) :
    FTTotalTriple (up (bytesAt q S 64 .stack bs) ⋆ bext b 64 .stack) (errSetOk Laps 16 q)
      (fun r => ⟪r = q⟫ ⋆ (up (bytesAt q S 64 .stack (writeBytes bs 48 (errBytes none))) ⋆
        bext b 64 .stack)) := by
  have ha : (S + q.off.toNat + (errUnionOffsets (Enc.size Laps) (Enc.align Laps)).1) % Nat.min 16 2 = 0 := by
    rw [laps_offsets, h0]; simp; omega
  have hk : Enc.size (Except ErrName Laps) ≤ bs.size := hs ▸ (by decide)
  have h := FTTotalTriple.ofSeq (FTotalTriple.errSetOk_block (α := Laps) (al := 16) (S := 64) (K := .stack)
    hq ha hk (by decide)) (.errSetOk_block ha hk (by decide))
  simpa only [laps_offsets, Int.natCast_zero, Ptr.add_zero] using h

/-- The bytes of `laps`'s result local after the three stores. -/
abbrev lapsBytes (bs : Array Byte) (x y z : Io_Duration) : Array Byte :=
  writeBytes (writeBytes (writeBytes (writeBytes bs 48 (errBytes none)) 0 (Enc.encode x)) 16 (Enc.encode y)) 32
    (Enc.encode z)

theorem lapsBytes_decode {d : ErrorDomain} (hs : bs.size = 64) (x y z : Io_Duration) :
    (lapsBytes bs x y z).size = 64 ∧
      (errorUnionEnc d inferInstance).decode (lapsBytes bs x y z) =
        pure (.ok ⟨x, y, z⟩ : Except ErrName Laps) := by
  have he : ∀ v : Io_Duration, (Enc.encode v).size = 16 := LawfulEnc.size_encode
  have hn : (errBytes none).size = 2 := rfl
  have h1 := writeBytes_size bs 48 (errBytes none) (by omega)
  have h2 := writeBytes_size (writeBytes bs 48 (errBytes none)) 0 (Enc.encode x) (by have := he x; omega)
  have h3 := writeBytes_size (writeBytes (writeBytes bs 48 (errBytes none)) 0 (Enc.encode x)) 16
    (Enc.encode y) (by have := he y; omega)
  have h4 := writeBytes_size (writeBytes (writeBytes (writeBytes bs 48 (errBytes none)) 0 (Enc.encode x)) 16
    (Enc.encode y)) 32 (Enc.encode z) (by have := he z; omega)
  have hx := he x; have hy := he y; have hz := he z
  have rd : ∀ v : Io_Duration, Enc.decode (Enc.encode v) = (pure v : Result Io_Duration) :=
    LawfulEnc.decode_encode
  refine ⟨h4.trans (h3.trans (h2.trans (h1.trans hs))),
    errorUnionEnc_decode (errUnion_decode_of_parts ?_ ?_) rfl⟩
  · rw [laps_offsets]
    show errOfBytes ((lapsBytes bs x y z).extract 48 (48 + 2)) = _
    rw [extract_writeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega),
      extract_writeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega),
      extract_writeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega),
      show 48 + 2 = 48 + (errBytes none).size from rfl, extract_writeBytes _ _ _ (by omega)]
    exact errOfBytes_errBytes none
  · rw [laps_offsets]
    refine Enc.record_decodeAt_of_reads (o := 0) (.cons ?_ (.cons ?_ (.last ?_)))
    · refine (Enc.decodeAt_extract (p := 0) rfl (by decide)).trans ?_
      show Enc.decode ((lapsBytes bs x y z).extract 0 (0 + 16)) = _
      rw [extract_writeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega),
        extract_writeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega), ← hx,
        extract_writeBytes _ _ _ (by omega)]
      exact rd x
    · refine (Enc.decodeAt_extract (p := 16) rfl (by decide)).trans ?_
      show Enc.decode ((lapsBytes bs x y z).extract 16 (16 + 16)) = _
      rw [extract_writeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega)]
      conv => lhs; rw [show 16 + 16 = 16 + (Enc.encode y).size by omega]
      rw [extract_writeBytes _ _ _ (by omega)]
      exact rd y
    · refine (Enc.decodeAt_extract (p := 32) rfl (by decide)).trans ?_
      show Enc.decode ((lapsBytes bs x y z).extract 32 (32 + 16)) = _
      rw [show 32 + 16 = 32 + (Enc.encode z).size by omega, extract_writeBytes _ _ _ (by omega)]
      exact rd z

/-- The load of `laps`'s result. -/
theorem laps_load {d : ErrorDomain} (hq : q.block = some b) (h0 : q.off = 0) (hS : S % 16 = 0)
    (hs : bs.size = 64) (x y z : Io_Duration) :
    FTTotalTriple (up (bytesAt q S 64 .stack (lapsBytes bs x y z)) ⋆ bext b 64 .stack)
      (@load (Except ErrName Laps) (errorUnionEnc d inferInstance) 16 q)
      (fun v => ⟪v = .ok ⟨x, y, z⟩⟫ ⋆ (up (bytesAt q S 64 .stack (lapsBytes bs x y z)) ⋆
        bext b 64 .stack)) := by
  obtain ⟨hn, hd⟩ := lapsBytes_decode (d := d) hs x y z
  have hk : @Enc.size (Except ErrName Laps) (errorUnionEnc d inferInstance) = (lapsBytes bs x y z).size :=
    hn ▸ rfl
  exact .ofSeq (@FTotalTriple.loadBlock _ (errorUnionEnc d inferInstance) _ _ _ _ _ _ _ _ hq
    (by rw [hk, hn]; decide)
    (Nat.le_of_eq hk) (by rw [hk, Array.extract_size]; exact hd) (by simp [h0, hS]))
    (@ThreadLocal.load_block0 _ _ _ _ _ _ _ _ (errorUnionEnc d inferInstance) (Nat.le_of_eq hk))

end Result

/-! ## The client of every `Io` -/

section Client
variable [HasEnv] {D mono : Io_Clock → Prop} {A B : Int} {R : (Io_Clock → Int) → FAssn}

/-- What a thread of `laps` holds: the vtable's slot `now` with the function `f`, and the slot's state. -/
def Reader (io : V0_17_1.Io) (f : Ptr) (R : (Io_Clock → Int) → FAssn) (lo : Io_Clock → Int) : FAssn :=
  vtR (io.vtable.add 704) [f] ⋆ R lo

/-! What the client asks of the `Io`: its slot `now` holds a function `f` that meets the clock contract with
order (`h`), with timestamps that `i96` can subtract, over a state `R` that can be copied for another thread
(`hdup`) and put together again (`hjoin`). -/

variable {io : V0_17_1.Io} {f : Ptr} (hv : 0 ≤ io.vtable.off) (hAB : B - A ≤ 2 ^ 95)
  (h : ∀ lo, FnSpec (clockOrdPre D io.userdata R lo)
    (clockOrdPost mono nanos (fun _ v => A ≤ v ∧ v < B) R lo) (tbl.callOr env f))
  (hdup : ∀ lo, EUpd (R lo) (R lo ⋆ R lo))
  (hjoin : ∀ lo lo', EUpd (R lo ⋆ R lo') (R fun c => Max.max (lo c) (lo' c)))
  {c : Io_Clock} (hD : D c) (hm : mono c)

omit [Ext] [HasEnv] in
include hdup in
theorem Reader.dup (lo : Io_Clock → Int) :
    EUpd (Reader io f R lo) (Reader io f R lo ⋆ Reader io f R lo) :=
  .trans (.frame (.of_imp fun _ => vtR_dup)) <| .trans (.frameL (hdup lo))
    (.of_imp fun _ h => by unfold Reader; exact ac_cast h (by ac_rfl))

omit [Ext] [HasEnv] in
include hjoin in
theorem Reader.join (lo lo' : Io_Clock → Int) :
    EUpd (Reader io f R lo ⋆ Reader io f R lo') (Reader io f R fun c => Max.max (lo c) (lo' c)) :=
  .trans (.of_imp fun _ h => by unfold Reader at h; exact ac_cast h (by ac_rfl)) <|
    .trans (P' := vtR (io.vtable.add 704) [f] ⋆ (R lo ⋆ R lo')) vtR_drop (.frameL (hjoin lo lo'))

include hv h hD hm

set_option maxHeartbeats 1000000 in
/-- std's `Io.Clock.Timestamp.now` in a thread. -/
theorem now_reader (lo : Io_Clock → Int) :
    CTriple (Reader io f R lo) (Io_Clock_Timestamp_now io c) (fun s => FAssn.ex fun raw : Io_Timestamp =>
      FAssn.ex fun lo' : Io_Clock → Int =>
        ⟪s = ⟨raw, c⟩ ∧ A ≤ nanos raw ∧ nanos raw < B ∧ lo c ≤ nanos raw ∧ nanos raw ≤ lo' c⟫ ⋆
          Reader io f R lo') := by
  unfold Reader
  fsym [FnSpec.clockOrd h c hD hm]

attribute [local fsym_atom] Reader

include hAB

set_option maxHeartbeats 1000000 in
/-- std's `Io.Clock.Timestamp.untilNow` in a thread, from a reading that the thread knows of. -/
theorem untilNow_reader {raw : Io_Timestamp} (hA : A ≤ nanos raw) (lo : Io_Clock → Int)
    (hs : nanos raw ≤ lo c) :
    CTriple (Reader io f R lo) (Io_Clock_Timestamp_untilNow ⟨raw, c⟩ io)
      (fun d => FAssn.ex fun lo' : Io_Clock → Int =>
        ⟪lo c ≤ nanos raw + d.raw.nanoseconds.toInt ∧ nanos raw + d.raw.nanoseconds.toInt ≤ lo' c⟫ ⋆
          Reader io f R lo') := by
  fsym [now_reader hv h hD hm lo]

include hjoin in
/-- std's `Io.Clock.Timestamp.untilNow` in a thread that has joined two others: it is after all that the
three knew. -/
theorem untilNow_joined {raw : Io_Timestamp} (hA : A ≤ nanos raw) (lo lo₁ lo₂ : Io_Clock → Int)
    (hs : nanos raw ≤ lo c) :
    CTriple (Reader io f R lo ⋆ Reader io f R lo₁ ⋆ Reader io f R lo₂) (Io_Clock_Timestamp_untilNow ⟨raw, c⟩ io)
      (fun d => FAssn.ex fun lo' : Io_Clock → Int =>
        ⟪lo c ≤ nanos raw + d.raw.nanoseconds.toInt ∧ lo₁ c ≤ nanos raw + d.raw.nanoseconds.toInt ∧
          lo₂ c ≤ nanos raw + d.raw.nanoseconds.toInt⟫ ⋆ Reader io f R lo') :=
  (CTriple.eupd ((EUpd.frameL (Reader.join hjoin lo₁ lo₂)).trans (Reader.join hjoin lo _))
    (untilNow_reader hv hAB h hD hm hA _ (Int.le_trans hs (Int.le_max_left ..)))).post
    fun _ _ ⟨lo', h⟩ =>
      let ⟨⟨h1, _⟩, h⟩ := sep_lift.1 h
      ⟨lo', sep_lift.2 ⟨⟨(Int.max_le.1 h1).1, (Int.max_le.1 (Int.max_le.1 h1).2).1,
        (Int.max_le.1 (Int.max_le.1 h1).2).2⟩, h⟩⟩

omit hv hAB h hD hm

/-- **What a thread of `laps` is given and gives back**: a share of the clocks and its own result, and then
the time since `start`, which is before every later reading of a thread that knows of its end. -/
inductive Contract (io : V0_17_1.Io) (f : Ptr) (R : (Io_Clock → Int) → FAssn) (c : Io_Clock) (A : Int) :
    Tgt → FAssn → FAssn → Prop
  | lap (raw : Io_Timestamp) (out : Ptr) (X : Nat) (bg : Array Byte) (lo : Io_Clock → Int) :
    Contract io f R c A (.lap (io, ⟨raw, c⟩, out))
      (⟪A ≤ nanos raw ∧ nanos raw ≤ lo c ∧ (X + out.off.toNat) % 16 = 0 ∧ bg.size = 16⟫ ⋆
        Reader io f R lo ⋆ up (bytesAt out X 16 .stack bg))
      (FAssn.ex fun d : Io_Duration => FAssn.ex fun lo' : Io_Clock → Int =>
        ⟪0 ≤ d.nanoseconds.toInt ∧ nanos raw + d.nanoseconds.toInt ≤ lo' c⟫ ⋆ Reader io f R lo' ⋆
          up (pts out 16 d))

-- a thread and `main` call these by their contracts
attribute [local irreducible] Io_Clock_Timestamp_now Io_Clock_Timestamp_untilNow

include hv hAB h hD hm

set_option maxHeartbeats 1000000 in
/-- The body of a thread of `laps`. -/
theorem lap_ct (raw : Io_Timestamp) (out : Ptr) (X : Nat) (bg : Array Byte) (lo : Io_Clock → Int) :
    CTriple (⟪A ≤ nanos raw ∧ nanos raw ≤ lo c ∧ (X + out.off.toNat) % 16 = 0 ∧ bg.size = 16⟫ ⋆
        Reader io f R lo ⋆ up (bytesAt out X 16 .stack bg))
      (lap io ⟨raw, c⟩ out)
      (fun _ => FAssn.ex fun d : Io_Duration => FAssn.ex fun lo' : Io_Clock → Int =>
        ⟪0 ≤ d.nanoseconds.toInt ∧ nanos raw + d.nanoseconds.toInt ≤ lo' c⟫ ⋆ Reader io f R lo' ⋆
          up (pts out 16 d)) := by
  refine CTriple.lift fun ⟨hA, hs, hX, hbg⟩ => ?_
  fsym [untilNow_reader hv hAB h hD hm hA lo hs]

/-- The threads keep their contract. -/
theorem contract_wp (tgt : Tgt) (P K : FAssn) (hC : Contract io f R c A tgt P K) (t : ThreadId)
    (G : ThreadId → Res × FJ) (m : Mem) (r : Res) (n : Nat) (hcur : m.current = t) (hb : P r)
    (hi : (ForkJoin.proto (Contract io f R c A)).inv (upd G t (r, .run K [])) m) :
    (ForkJoin.proto (Contract io f R c A)).WP t (dispatch tgt) (fun _ G' m' _ =>
      ∃ r', K r' ∧ (ForkJoin.proto (Contract io f R c A)).inv (upd G' t (r', .run K [])) m') G m n := by
  cases hC with
  | lap raw out X bg lo => exact ForkJoin.kid_of_call (lap_ct hv hAB h hD hm raw out X bg lo) hcur hb hi

/-- What `laps` promises: no duration is negative, and neither thread's is longer than `main`'s. -/
def Ordered (l : Laps) : Prop :=
  0 ≤ l.a.nanoseconds.toInt ∧ l.a.nanoseconds.toInt ≤ l.total.nanoseconds.toInt ∧
    0 ≤ l.b.nanoseconds.toInt ∧ l.b.nanoseconds.toInt ≤ l.total.nanoseconds.toInt

include hdup hjoin in
set_option maxHeartbeats 4000000 in
/-- **`laps`** in `main`, from any bound `lo` that `main` knows, beside anything else `F` that `main` has. -/
theorem laps_wp (lo : Io_Clock → Int) {F : FAssn} {G : ThreadId → Res × FJ} {m : Mem} {r : Res} {n : Nat}
    (hcur : m.current = 0) (hp : (Reader io f R lo ⋆ plain ⋆ F) r)
    (hi : (ForkJoin.proto (Contract io f R c A)).inv (upd G 0 (r, .run emp [])) m) :
    (ForkJoin.proto (Contract io f R c A)).WP 0 (laps io c) (fun v G m _ => (∃ l, v = .ok l ∧ Ordered l) ∧
      ∃ r K, (ForkJoin.proto (Contract io f R c A)).inv (upd G 0 (r, .run K [])) m) G m n := by
  unfold laps Ordered
  fsym [ForkJoin.wp_step (C := Contract io f R c A), ForkJoin.wp_free (C := Contract io f R c A),
    ForkJoin.wp_call (C := Contract io f R c A) (now_reader hv h hD hm _),
    ForkJoin.wp_call (C := Contract io f R c A) (untilNow_joined hv hAB h hjoin hD hm ?_ _ _ _ ?_),
    ForkJoin.wp_spawn_upd (C := Contract io f R c A) (.lap _ _ _ _ _) (Reader.dup hdup _),
    ForkJoin.wp_join (C := Contract io f R c A) (hk := .refl _),
    ForkJoin.wp_join (C := Contract io f R c A) (hk := .swap _ _ _),
    laps_setOk, laps_load]

end Client

/-! ## Over `Io.Threaded`, on every schedule -/

section Threaded
variable [HasEnv] (hmono : HasEnv.env.ClockMono) (hlt : ∀ k i, HasEnv.env.clock k i < timespecLimit)
include hmono hlt

/-- The dispatch at `Io.Threaded.now`'s address meets the contract in every thread. -/
theorem threadedShared_dispatch (t : Ptr) (lo : Io_Clock → Int) :
    FnSpec (clockOrdPre (fun c => (osClock c).isSome) (some t) (ClocksShared t) lo)
      (clockOrdPost (KindMono osClock) nanos Range (ClocksShared t) lo) (tbl.callOr env threadedNow) :=
  Table.contract_of_sel (C := FnSpec _ _) (by rfl) env (nowShared_slot hmono hlt t lo)

/-- **`laps` over std's `Io.Threaded` on every schedule** (every oracle `o`, every `fuel`, every placement),
on a monotone clock of OSK-01, in a program whose globals `gs` hold the vtable's slot and the `Io.Threaded`
at `t`: a run that returns gives ordered durations, and no run gives an error (no data race, no deadlock, no
overflow, no panic), a stack overflow aside. -/
theorem lapsThreaded_every {t : Ptr} {c : Io_Clock} {k : Clock} (hk : osClock c = some k)
    (hm : k.monotone = true) {σ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs)
    (hE : (Mem.ofGlobals σ gs).Knows (vtR (threadedVt.add 704) [threadedNow] ⋆ threadedAt t))
    (env : Zig.Env) (henv : env.spawn = .available) (fuel : Nat) (o : Nat → Nat) :
    (∀ v m, (Sched.run env dispatch fuel o (lapsThreaded t c) (Mem.ofGlobals σ gs)).run =
      some (.ok (v, m)) → ∃ l, v = .ok l ∧ Ordered l) ∧
    ∀ e, e ≠ .stackOverflow →
      (Sched.run env dispatch fuel o (lapsThreaded t c) (Mem.ofGlobals σ gs)).run ≠ some (.error e) := by
  have hv : 0 ≤ (⟨some t, threadedVt⟩ : V0_17_1.Io).vtable.off := Int.le_refl 0
  have hAB : (timespecLimit : Int) - 0 ≤ 2 ^ 95 := by decide
  have hS := threadedShared_dispatch hmono hlt t
  have hD : (osClock c).isSome := by simp [hk]
  refine ForkJoin.results henv (contract_wp hv hAB hS hD ⟨k, hk, hm⟩)
    (by rw [Mem.ofGlobals_threads]; rfl) fun n => ?_
  -- `main` holds what the globals are and the clocks, which it shares
  obtain ⟨r, hr, hg, ho, hth, -⟩ := FOwned.start_globals_main hfit hE rfl
  obtain ⟨r', ho', hr'⟩ := ho.addEnv_main (k := .clock) (by rw [hth]; exact Nat.one_pos) hr
    (fun _ => by rw [hg]; rfl) (Mem.env _ .clock)
  rw [Mem.putEnv_env] at ho'
  have hi := ForkJoin.start (C := Contract ⟨some t, threadedVt⟩ threadedNow (ClocksShared t) c 0) (K := emp)
    ho' hth (by show (Mem.ofGlobals σ gs).born.size = 1; rw [Mem.ofGlobals_eq]; rfl)
  obtain ⟨r₂, hr₂, hi⟩ := ForkJoin.eupd hi hr'
    (.trans (.frame .clock_share) (.frameL (.frameL .plain_dup)))
  have hp : (Reader ⟨some t, threadedVt⟩ threadedNow (ClocksShared t) (fun _ => 0) ⋆ plain ⋆
      Backdrop (vtR (threadedVt.add 704) [threadedNow] ⋆ threadedAt t)) r₂ := by
    have h : (clocksOver clockAtLeast HasEnv.env osClock (fun _ => 0) ⋆
        (((vtR (threadedVt.add 704) [threadedNow] ⋆ threadedAt t) ⋆
          Backdrop (vtR (threadedVt.add 704) [threadedNow] ⋆ threadedAt t)) ⋆ (plain ⋆ plain))) r₂ :=
      sep_mono clocksOver_intro
        (fun _ => sep_mono_left fun _ => Backdrop.copy (Persistent.vtR.sep (threadedAt_persistent t))) hr₂
    unfold Reader ClocksShared clocksShared
    exact ac_cast h (by ac_rfl)
  have e : lapsThreaded t c = laps ⟨some t, threadedVt⟩ c := by
    simp only [lapsThreaded, Io_Threaded_io, fsym_norm, bind_pure]
  rw [e]
  exact laps_wp hv hAB hS ClocksShared.dup ClocksShared.join hD ⟨k, hk, hm⟩ _ rfl hp hi

end Threaded

/-! ## A program -/

/-- The program's globals and one `Io.Threaded` (its bytes are never read). -/
abbrev globalsT : List (Array Byte × Nat × BlockKind) :=
  globals0 ++ [(Array.replicate 8 .undef, 8, .global)]

/-- The `Io.Threaded`. -/
abbrev tObj : Ptr := ⟨some globals0.length, 0⟩

omit [Ext] in
set_option maxRecDepth 4000 in
/-- An `Io.VTable`'s bytes reach past its slot `now`, and hold it at 704. -/
theorem vtable_now (vt : Io_VTable) : 704 + 8 ≤ (Enc.encode vt).size ∧
    Enc.decode ((Enc.encode vt).extract 704 (704 + Enc.size Ptr)) = pure vt.now := by
  unfold instEncIo_VTable
  refine ⟨Nat.le_trans (by decide) (Nat.le_of_eq
      (@LawfulEnc.size_encode _ _ (Enc.record_lawful ?hl ?ho fun _ => rfl) vt).symm),
    Enc.record_field (α := Ptr) (v := vt) (i := 88) (o := 704) ?hl ?ho ?h⟩
  case ho => decide +kernel
  case h => simp only [Enc.Parts.parts, List.getElem?_cons_succ, List.getElem?_cons_zero]
  repeat first | exact (inferInstance : LawfulEnc Ptr) | refine ⟨inferInstance, ?_⟩

omit [Ext] in
set_option maxRecDepth 8000 in
/-- The globals fit the address space, by their sizes (`ZigLean/Sep/Core/StartSize.lean`). -/
theorem globalsT_fit : Mem.GlobalsFit globalsT := by
  refine .of_sizes (ns := ?_) ?sizes ?fit
  case sizes =>
    simp only [globalsT, globals0, List.map_append, List.map_cons, List.map_nil, Enc.size_record,
      Enc.partSizes_cons, Enc.partSizes_last, LawfulEnc.size_encode, Array.size_replicate]
    rfl
  case fit => decide +kernel

omit [Ext] in
set_option maxRecDepth 8000 in
/-- **The start memory has what `lapsThreaded_every` asks of the globals**, under every placement. -/
theorem globalsT_knows (σ : Placement) :
    (Mem.ofGlobals σ globalsT).Knows (vtR (threadedVt.add 704) [threadedNow] ⋆ threadedAt tObj) := by
  obtain ⟨vt, hj, hvt⟩ : ∃ vt : Io_VTable,
      globalsT[threadedVt.block.getD 0]? = some (Enc.encode vt, 8, .constGlobal) ∧
        vt.now = threadedNow := ⟨_, rfl, rfl⟩
  obtain ⟨hs, hf⟩ := vtable_now vt
  rw [hvt] at hf
  generalize Enc.encode vt = bs at hj hs hf
  refine .sep Persistent.vtR (IoVtable.slot_of_global (S := ⟨none, threadedVt⟩) (v := 0) (o := 704) hj
    (by decide) (by decide) rfl (by decide) (show 0 + 704 + 8 ≤ _ by omega) hf).right ?_
  refine (ptrAligned.of_global (a := 8) (bs := Array.replicate 8 .undef) (k := .global) globalsT_fit
    List.getElem?_concat_length (by decide)).mono fun r ⟨⟨b, A⟩, h⟩ => ?_
  obtain ⟨⟨h1, h2, h3, h4⟩, h⟩ := sep_lift.1 h
  simp only [Int.add_zero] at h2 h3 h4
  refine ⟨b, A, sep_lift.2 ⟨⟨h1, Int.le_refl 0, ?_, ?_, ?_⟩, h⟩⟩ <;>
    simp only [Int.toNat_zero, Nat.add_zero] <;> omega

end IoClock.V0_17_1.Threads
