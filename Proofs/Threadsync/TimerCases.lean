import ZigLean.Sep.Std.ThreadTimer
import ZigLean.Sep.Mem.TryBlock
import ZigLean.Sep.Fsym.Auto
import Proofs.Threadsync.Cases

/-! `std.time.Timer` for every Threadsync golden profile. `Proofs/Threadsync/Timer.lean` supplies the
text over the target's names (`common`) and the Linux names; the macOS names (libc's `timespec` and
errno, the clock `UPTIME_RAW`) are their own source here. -/

open Zig Zig.Conc Zig.FAssn Zig.Os

namespace Threadsync.CaseContracts.V0_15_2.H_64617277696e

open Threadsync.Gen.V0_15_2.H_64617277696e

namespace Timer

-- BEGIN case instances source darwin
/-- `posix.timespec` of the target. -/
abbrev Ts := c_timespec__struct_1

/-- The clock that `Instant.now` reads on the target: `CLOCK.UPTIME_RAW`. -/
abbrev clk : Clock := .awake

/-- Its id. -/
abbrev clkId := c_clockid_t__enum_1.UPTIME_RAW

/-- The errno of the result `0` is `SUCCESS`, as a step. -/
theorem errno_zero {P : FAssn} :
    FTotalTriple P (posix_errno__anon_2a72ec54dc4d 0) (fun r => ⟪r = c_darwin_E.SUCCESS⟫ ⋆ P) := by
  unfold posix_errno__anon_2a72ec54dc4d
  fsym
-- END case instances

-- BEGIN case instances from common
/-- The `Instant` at `v` nanoseconds. -/
def inst (v : Nat) : time_Instant :=
  ⟨⟨secOf v, nsecOf v⟩⟩

instance : LawfulEnc Ts :=
  Enc.record_lawful (by exact ⟨inferInstance, (inferInstance : LawfulEnc (BitVec 64))⟩) (by decide)
    fun _ => rfl

instance : LawfulEnc time_Instant :=
  Enc.record_lawful (inferInstance : LawfulEnc Ts) (by decide) fun _ => rfl

/-- The bytes of a `timespec`. -/
theorem ts_encode (x y : BitVec 64) :
    Enc.encode (⟨x, y⟩ : Ts) = timespecBytes x y := by
  rw [Enc.record_encode]
  simp only [Enc.Parts.parts, fields_eq, List.foldl, writePart]
  exact timespecBytes_all (by simp) x y

theorem inst_encode_ts (x y : BitVec 64) :
    Enc.encode (⟨⟨x, y⟩⟩ : time_Instant) = timespecBytes x y := by
  rw [Enc.record_encode]
  simp only [Enc.Parts.parts, fields_eq, List.foldl, writePart]
  rw [ts_encode, writeBytes_all (by simp [timespecBytes_size])]

theorem inst_encode (v : Nat) : Enc.encode (inst v) = Zig.Timer.instBytes v := inst_encode_ts _ _

theorem inst_decode (v : Nat) :
    (Enc.decode (Zig.Timer.instBytes v) : Result time_Instant) = pure (inst v) := by
  rw [← inst_encode]; exact LawfulEnc.decode_encode _

theorem timer_encode (s p : Nat) :
    Enc.encode (⟨inst s, inst p⟩ : time_Timer) = Zig.Timer.bytes s p := by
  have hi : ∀ v, (Enc.encode (inst v)).size = 16 := fun v => by
    rw [inst_encode, Zig.Timer.instBytes_size]
  rw [Enc.record_encode]
  simp only [Enc.Parts.parts, fields_eq, List.foldl, writePart]
  have e := writeBytes_append (a := Array.replicate 32 Byte.undef) (o := 0)
    (cs := Enc.encode (inst s)) (ds := Enc.encode (inst p)) (by rw [hi, hi]; simp)
  rw [hi, Nat.zero_add] at e
  rw [e, writeBytes_all (by simp [hi]), inst_encode, inst_encode]
  rfl

/-- `Instant.order` is `gt` exactly for a later reading. -/
theorem order_gt {a b : Nat} (ha : a < timespecLimit) (hb : b < timespecLimit) :
    ∃ o, time_Instant_order (inst a) (inst b) = pure o ∧ (o == math_Order.gt) = decide (b < a) := by
  obtain ⟨⟨e₁, l₁, g₁⟩, e₂, l₂, g₂⟩ := Zig.Timer.cmp_fields ha hb
  rcases Nat.lt_trichotomy (a / 1000000000) (b / 1000000000) with h | h | h
  · refine ⟨.lt, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
    simp [zig_run, Zig.call, inst, e₁, l₁, h, Nat.ne_of_lt h]
  · have hs := e₁.mpr h
    rcases Nat.lt_trichotomy (a % 1000000000) (b % 1000000000) with h' | h' | h'
    · refine ⟨.lt, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
      simp [zig_run, Zig.call, inst, hs, e₂, l₂, h', Nat.ne_of_lt h']
    · refine ⟨.eq, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
      simp [zig_run, Zig.call, inst, hs, e₂.mpr h']
    · refine ⟨.gt, ?_, by rw [decide_eq_true (by omega)]; rfl⟩
      simp [zig_run, Zig.call, inst, hs, e₂, l₂, g₂, h', Nat.ne_of_gt h', Nat.lt_asymm h']
  · refine ⟨.gt, ?_, by rw [decide_eq_true (by omega)]; rfl⟩
    simp [zig_run, Zig.call, inst, e₁, l₁, g₁, h, Nat.ne_of_gt h, Nat.lt_asymm h]

/-- `Instant.since` is the library's chain of checked operations. -/
theorem since_eq (a b : Nat) : time_Instant_since (inst a) (inst b) = Zig.Timer.since a b := by
  rw [time_Instant_since, inst, inst, Zig.Timer.since, Zig.Timer.sinceOf]
  -- a step that unfolds the literal does not end
  generalize (1000000000 : BitVec 64) = k
  -- the kernel's check of unrecorded `rfl` steps does not end either
  simp -implicitDefEqProofs only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
    monadLift_self, pure_bind, bind_assoc, map_bind, map_pure, bind_pure]

section
variable {q : Ptr} {b : BlockId} {A : Nat} {x y : BitVec 64}

/-- The load of a `timespec` from its block, after the stores of its two fields. -/
theorem load_ts {bs : Array Byte} (hs : bs.size = 16) (hq : q.block = some b) (h0 : q.off = 0)
    (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 16 .stack
        (writeBytes (writeBytes bs 0 (Enc.encode x)) 8 (Enc.encode y))) ⋆ bext b 16 .stack)
      (load Ts 8 q)
      (fun v => ⟪v = ⟨x, y⟩⟫ ⋆ (up (bytesAt q A 16 .stack
        (writeBytes (writeBytes bs 0 (Enc.encode x)) 8 (Enc.encode y))) ⋆ bext b 16 .stack)) := by
  rw [timespecBytes_all hs]
  have hs : Enc.size Ts ≤ (timespecBytes x y).size := by
    rw [timespecBytes_size]; decide
  exact .ofSeq (FTotalTriple.loadBlock hq (by decide) hs (by
    show Enc.decode ((timespecBytes x y).extract 0 16) = _
    rw [← timespecBytes_size x y, Array.extract_size, ← ts_encode]
    exact LawfulEnc.decode_encode _) (by simp [h0, hA])) (.load_block0 hs)

theorem union_offsets : errUnionOffsets (Enc.size time_Instant) (Enc.align time_Instant) = (16, 0) := by
  decide

/-- `Instant.now`'s result local with the "no error" code. -/
theorem now_setOk (hq : q.block = some b) (h0 : q.off = 0) (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 24 .stack (Array.replicate 24 Byte.undef)) ⋆ bext b 24 .stack)
      (errSetOk time_Instant 8 q) (fun r => ⟪r = q⟫ ⋆ (up (bytesAt q A 24 .stack
        (writeBytes (Array.replicate 24 Byte.undef) 16 (errBytes none))) ⋆ bext b 24 .stack)) := by
  have ha : (A + q.off.toNat + (errUnionOffsets (Enc.size time_Instant) (Enc.align time_Instant)).1) %
      Nat.min 8 2 = 0 := by
    rw [union_offsets, h0]; simp; omega
  have h := FTTotalTriple.ofSeq (FTotalTriple.errSetOk_block (α := time_Instant) (al := 8) (A := A)
    (S := 24) (K := .stack) (bs := Array.replicate 24 Byte.undef) hq ha (by decide) (by decide))
    (.errSetOk_block ha (by decide) (by decide))
  simp only [union_offsets, Int.natCast_zero, Ptr.add_zero] at h
  exact h

/-- The store of the reading in `Instant.now`'s result local. -/
theorem now_store {bs : Array Byte} (hs : bs.size = 24) (h0 : q.off = 0) (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 24 .stack bs)) (store 8 q (⟨x, y⟩ : Ts))
      (fun _ => up (bytesAt q A 24 .stack
        (writeBytes bs 0 (Enc.encode (⟨x, y⟩ : Ts))))) := by
  have he : (Enc.encode (⟨x, y⟩ : Ts)).size = 16 := by
    rw [ts_encode, timespecBytes_size]
  have h := FTTotalTriple.ofSeq (FTotalTriple.storeBytesAt (p := q) (A := A) (S := 24) (K := .stack)
    (al := 8) (bs := bs) (k := 0) (⟨x, y⟩ : Ts) (by decide) (by rw [he]; decide)
    (by rw [he, hs]; decide) (by simp [h0, hA]) (by decide))
    (.store_lawful (.bytesAt_add (k := 0) (by rw [hs]; decide)))
  simpa only [Ptr.add_zero, Int.toNat_zero] using h

/-- `Instant.now`'s result local with the reading. -/
theorem now_load {d : ErrorDomain} (hq : q.block = some b) (h0 : q.off = 0) (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 24 .stack (writeBytes (writeBytes (Array.replicate 24 Byte.undef) 16
        (errBytes none)) 0 (Enc.encode (⟨x, y⟩ : Ts)))) ⋆ bext b 24 .stack)
      (@load (Except ErrName time_Instant) (errorUnionEnc d inferInstance) 8 q)
      (fun v => ⟪v = .ok ⟨⟨x, y⟩⟩⟫ ⋆ (up (bytesAt q A 24 .stack (writeBytes (writeBytes
        (Array.replicate 24 Byte.undef) 16 (errBytes none)) 0
        (Enc.encode (⟨x, y⟩ : Ts)))) ⋆ bext b 24 .stack)) := by
  have h := FTotalTriple.loadBlock_setOk (α := time_Instant) (d := d) (y := ⟨⟨x, y⟩⟩) (al := 8) (A := A)
    (S := 24) (K := .stack) (bs := Array.replicate 24 Byte.undef) hq (by decide) (by simp [h0, hA])
  simp only [union_offsets, inst_encode_ts, ← ts_encode] at h
  refine .ofSeq h (@ThreadLocal.load_block0 _ _ _ _ _ _ _ _ (errorUnionEnc d inferInstance) ?_)
  have he : (Enc.encode (⟨x, y⟩ : Ts)).size = 16 := by
    rw [ts_encode, timespecBytes_size]
  have h1 := writeBytes_size (Array.replicate 24 Byte.undef) 16 (errBytes none) (by decide)
  rw [writeBytes_size _ _ _ (by rw [he, h1]; decide), h1]
  exact (by decide : errUnionSize (Enc.size time_Instant) (Enc.align time_Instant) ≤
    (Array.replicate 24 Byte.undef).size)

end

section
/-! The timer in a stack block: its bytes `Timer.bytes s p`. -/

variable {tp : Ptr} {b : BlockId} {A S s p : Nat}

/-- The pointer to `previous`. -/
theorem project_previous (hb : tp.block = some b) :
    FTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (ptrProject tp (·.add 16))
      (fun x => ⟪x = tp.add 16⟫ ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) :=
  FTotalTriple.ptrProject_bytesAt hb (by decide) (by rw [Zig.Timer.bytes_size]; decide)
    (by rw [Zig.Timer.bytes_size]; decide)

/-- The load of `previous`. -/
theorem load_previous (hal : (A + tp.off.toNat) % 8 = 0) :
    FTTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (load time_Instant 8 (tp.add 16))
      (fun x => ⟪x = inst p⟫ ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) :=
  .ofSeq (FTotalTriple.loadBytesAt (k := 16) (by decide) (by decide)
    (by rw [Zig.Timer.bytes_size]; decide)
    (by
      show Enc.decode ((Zig.Timer.bytes s p).extract 16 (16 + 16)) = _
      rw [Zig.Timer.bytes_previous]; exact inst_decode p) (by simp; omega))
    (.load (.bytesAt_add (k := 16) (by rw [Zig.Timer.bytes_size]; decide)))

/-- The load of `started`. -/
theorem load_started (hal : (A + tp.off.toNat) % 8 = 0) :
    FTTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (load time_Instant 8 tp)
      (fun x => ⟪x = inst s⟫ ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) := by
  have h := FTTotalTriple.ofSeq (FTotalTriple.loadBytesAt (T := time_Instant) (p := tp) (A := A) (S := S)
    (K := .stack) (al := 8) (bs := Zig.Timer.bytes s p) (k := 0) (v := inst s) (by decide) (by decide)
    (by rw [Zig.Timer.bytes_size]; decide)
    (by
      show Enc.decode ((Zig.Timer.bytes s p).extract 0 (0 + 16)) = _
      rw [Zig.Timer.bytes_started]; exact inst_decode s) (by simpa using hal))
    (.load (.bytesAt_add (k := 0) (by rw [Zig.Timer.bytes_size]; decide)))
  simpa only [Ptr.add_zero] using h

/-- The store of `previous`. -/
theorem store_previous {v : Nat} (hal : (A + tp.off.toNat) % 8 = 0) :
    FTTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (store 8 (tp.add 16) (inst v))
      (fun _ => up (bytesAt tp A S .stack (Zig.Timer.bytes s v))) := by
  have he : (Enc.encode (inst v)).size = 16 := by rw [inst_encode, Zig.Timer.instBytes_size]
  have h := FTTotalTriple.ofSeq (FTotalTriple.storeBytesAt (p := tp) (A := A) (S := S) (K := .stack)
    (al := 8) (bs := Zig.Timer.bytes s p) (k := 16) (inst v) (by decide) (by rw [he]; decide)
    (by rw [he, Zig.Timer.bytes_size]; decide) (by simp; omega) (by decide))
    (.store_lawful (.bytesAt_add (k := 16) (by rw [Zig.Timer.bytes_size]; decide)))
  have e : writeBytes (Zig.Timer.bytes s p) (16 : Int).toNat (Enc.encode (inst v)) =
      Zig.Timer.bytes s v := by
    rw [inst_encode]; exact Zig.Timer.bytes_setPrevious s p v
  rwa [e] at h

/-- `Instant.order` on two readings, the first one later, as a step. -/
theorem order_later {P : FAssn} {x y : Nat} (hx : x < timespecLimit) (hy : y < timespecLimit)
    (hxy : y < x) :
    FTotalTriple P (StateT.lift (time_Instant_order (inst x) (inst y)) : MemM math_Order)
      (fun o => ⟪o = math_Order.gt⟫ ⋆ P) := by
  obtain ⟨o, h, ho⟩ := order_gt hx hy
  exact Auto.result_step (post := (· = _))
    (fun _ => ⟨o, h, eq_of_beq (ho.trans (decide_eq_true hxy))⟩) trivial

/-- `Instant.order` on two readings, the first one not later, as a step. -/
theorem order_not_later {P : FAssn} {x y : Nat} (hx : x < timespecLimit) (hy : y < timespecLimit)
    (hxy : x ≤ y) :
    FTotalTriple P (StateT.lift (time_Instant_order (inst x) (inst y)) : MemM math_Order)
      (fun o => ⟪o ≠ math_Order.gt⟫ ⋆ P) := by
  obtain ⟨o, h, ho⟩ := order_gt hx hy
  exact Auto.result_step (post := (· ≠ _))
    (fun _ => ⟨o, h, ne_of_beq_false (ho.trans (decide_eq_false (Nat.not_lt.mpr hxy)))⟩) trivial

/-- `Instant.since` on two readings at most `2^64 - 10^9` nanoseconds apart, as a step. -/
theorem since_step {P : FAssn} {x y : Nat} (hyx : y ≤ x) (hx : x < timespecLimit)
    (hd : x - y ≤ 2 ^ 64 - 1000000000) :
    FTotalTriple P (StateT.lift (time_Instant_since (inst x) (inst y)) : MemM (BitVec 64))
      (fun r => ⟪r = BitVec.ofNat 64 (x - y)⟫ ⋆ P) :=
  Auto.result_step (post := (· = _))
    (fun _ => ⟨_, by rw [since_eq, Zig.Timer.since_eq hyx hx hd], rfl⟩) trivial

variable [Zig.Os.HasEnv] {n : Nat}

/-- **`posix.clock_gettime(clkId)`**: the next read of the clock. -/
theorem gettime_ct :
    CTriple (clockOwn n ⋆ plain) (posix_clock_gettime clkId)
      (fun r => ⟪r = .ok (inst (Zig.Os.HasEnv.env.clock clk n)).timestamp⟫ ⋆
        (clockOwn (n + 1) ⋆ plain)) := by
  unfold posix_clock_gettime
  fsym [errno_zero, load_ts, inst]

/-- **`Instant.now()`**: the next read of the clock. -/
theorem now_ct :
    CTriple (clockOwn n ⋆ plain) time_Instant_now
      (fun r => ⟪r = .ok (inst (Zig.Os.HasEnv.env.clock clk n))⟫ ⋆ (clockOwn (n + 1) ⋆ plain)) := by
  unfold time_Instant_now
  fsym [gettime_ct, now_setOk, now_store, now_load, inst]

/-- **`Timer.start()`**: both fields are the next read of the clock. -/
theorem start_ct :
    CTriple (clockOwn n ⋆ plain) time_Timer_start
      (fun r => ⟪r = .ok ⟨inst (Zig.Os.HasEnv.env.clock clk n), inst (Zig.Os.HasEnv.env.clock clk n)⟩⟫ ⋆
        (clockOwn (n + 1) ⋆ plain)) := by
  unfold time_Timer_start
  fsym [now_ct]

/-- **`Timer.sample(tp)`**: the later of the next read of the clock and `previous`, which is `previous`
after it. -/
theorem sample_ct (hb : tp.block = some b) (hal : (A + tp.off.toNat) % 8 = 0) (hp : p < timespecLimit)
    (hv : Zig.Os.HasEnv.env.clock clk n < timespecLimit) :
    CTriple ((clockOwn n ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) ⋆ plain) (time_Timer_sample tp)
      (fun r => ⟪r = inst (max p (Zig.Os.HasEnv.env.clock clk n))⟫ ⋆ ((clockOwn (n + 1) ⋆
        up (bytesAt tp A S .stack (Zig.Timer.bytes s (max p (Zig.Os.HasEnv.env.clock clk n))))) ⋆ plain)) := by
  unfold time_Timer_sample
  rcases Nat.lt_or_ge p (Zig.Os.HasEnv.env.clock clk n) with h | h
  · rw [Nat.max_eq_right (Nat.le_of_lt h)]
    fsym [now_ct, project_previous hb, load_previous hal, store_previous hal, order_later hv hp h]
  · rw [Nat.max_eq_left h]
    fsym [now_ct, project_previous hb, load_previous hal, store_previous hal, order_not_later hv hp h]

/-- **`Timer.read(tp)`**: the nanoseconds from `started` to the later of the next read of the clock and
`previous`. -/
theorem read_ct (hb : tp.block = some b) (hal : (A + tp.off.toNat) % 8 = 0) (hp : p < timespecLimit)
    (hv : Zig.Os.HasEnv.env.clock clk n < timespecLimit) (hsp : s ≤ p)
    (hd : max p (Zig.Os.HasEnv.env.clock clk n) - s ≤ 2 ^ 64 - 1000000000) :
    CTriple ((clockOwn n ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) ⋆ plain) (time_Timer_read tp)
      (fun r => ⟪r = BitVec.ofNat 64 (max p (Zig.Os.HasEnv.env.clock clk n) - s)⟫ ⋆ ((clockOwn (n + 1) ⋆
        up (bytesAt tp A S .stack (Zig.Timer.bytes s (max p (Zig.Os.HasEnv.env.clock clk n))))) ⋆ plain)) := by
  unfold time_Timer_read
  fsym [sample_ct hb hal hp hv, load_started hal,
    since_step (Nat.le_trans hsp (Nat.le_max_left _ _)) (Nat.max_lt.mpr ⟨hp, hv⟩) hd]

/-- `std.time.Timer` in this program (`TimerCode`). -/
def timerCode : TimerCode Tgt Zig.Os.HasEnv.env where
  clock := clk
  T := time_Timer
  start := time_Timer_start
  read := time_Timer_read
  start_ct V hv := by
    refine CTriple.pre (P := FAssn.ex fun n => ⟪∀ i, n ≤ i → V clk (Zig.Os.HasEnv.env.clock clk i)⟫ ⋆
      (clockOwn n ⋆ plain)) ?_ fun r h => ?_
    · refine CTriple.ex fun n => CTriple.lift fun hn => (start_ct (n := n)).post fun x r h => ?_
      obtain ⟨rfl, r₁, r₂, hd, rfl, hc, hpl⟩ := sep_lift.mp h
      refine ⟨r₁, r₂, hd, rfl, ⟨_, sep_lift.mpr ⟨⟨⟨hn n (Nat.le_refl n), hv.clock_lt clk n⟩, _, rfl,
        timer_encode _ _⟩, n + 1, sep_lift.mpr ⟨fun i hi => hn i (by omega), hc⟩⟩⟩, hpl⟩
    · obtain ⟨r₁, r₂, hd, rfl, ⟨n, hc⟩, hpl⟩ := h
      obtain ⟨hn, hc⟩ := sep_lift.mp hc
      exact ⟨n, sep_lift.mpr ⟨hn, r₁, r₂, hd, rfl, hc, hpl⟩⟩
  read_ct V hv hV := by
    intro tp b A S s p hb hal hs hp hsp
    refine CTriple.pre (P := FAssn.ex fun n => ⟪∀ i, n ≤ i → V clk (Zig.Os.HasEnv.env.clock clk i)⟫ ⋆
      ((clockOwn n ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) ⋆ plain)) ?_ fun r h => ?_
    · refine CTriple.ex fun n => CTriple.lift fun hn => ?_
      have hr : Reading V clk (max p (Zig.Os.HasEnv.env.clock clk n)) := by
        rcases Nat.le_total p (Zig.Os.HasEnv.env.clock clk n) with h | h
        · rw [Nat.max_eq_right h]; exact ⟨hn n (Nat.le_refl n), hv.clock_lt clk n⟩
        · rw [Nat.max_eq_left h]; exact hp
      refine (read_ct hb hal hp.2 (hv.clock_lt clk n) hsp (by
        have := hV _ _ hs.1 hr.1; omega)).post fun x r h => ?_
      obtain ⟨rfl, r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, hB⟩, hpl⟩ := sep_lift.mp h
      exact ⟨_, r₂, hd, rfl, ⟨_, sep_lift.mpr ⟨⟨hr, Nat.le_max_left _ _, rfl⟩, r₃, r₄, hd', rfl,
        ⟨n + 1, sep_lift.mpr ⟨fun i hi => hn i (by omega), hc⟩⟩, hB⟩⟩, hpl⟩
    · obtain ⟨r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, ⟨n, hc⟩, hB⟩, hpl⟩ := h
      obtain ⟨hn, hc⟩ := sep_lift.mp hc
      exact ⟨n, sep_lift.mpr ⟨hn, _, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, hB⟩, hpl⟩⟩

end
-- END case instances

end Timer

end Threadsync.CaseContracts.V0_15_2.H_64617277696e

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e7578

open Threadsync.Gen.V0_15_2.H_6c696e7578

namespace Timer

-- BEGIN case instances from linux
/-- `posix.timespec` of the target. -/
abbrev Ts := os_linux_timespec__struct_1

/-- The clock that `Instant.now` reads on the target: `CLOCK.BOOTTIME`. -/
abbrev clk : Clock := .boot

/-- Its id. -/
abbrev clkId := os_linux_clockid_t.BOOTTIME

/-- The errno of the result `0` is `SUCCESS`, as a step. -/
theorem errno_zero {P : FAssn} :
    FTotalTriple P (StateT.lift (posix_errno__anon_c57b4435c781 0) : MemM os_linux_E__enum_1)
      (fun r => ⟪r = os_linux_E__enum_1.SUCCESS⟫ ⋆ P) :=
  Auto.result_step (post := (· = _)) (fun _ => ⟨_, rfl, rfl⟩) trivial
-- END case instances

-- BEGIN case instances from common
/-- The `Instant` at `v` nanoseconds. -/
def inst (v : Nat) : time_Instant :=
  ⟨⟨secOf v, nsecOf v⟩⟩

instance : LawfulEnc Ts :=
  Enc.record_lawful (by exact ⟨inferInstance, (inferInstance : LawfulEnc (BitVec 64))⟩) (by decide)
    fun _ => rfl

instance : LawfulEnc time_Instant :=
  Enc.record_lawful (inferInstance : LawfulEnc Ts) (by decide) fun _ => rfl

/-- The bytes of a `timespec`. -/
theorem ts_encode (x y : BitVec 64) :
    Enc.encode (⟨x, y⟩ : Ts) = timespecBytes x y := by
  rw [Enc.record_encode]
  simp only [Enc.Parts.parts, fields_eq, List.foldl, writePart]
  exact timespecBytes_all (by simp) x y

theorem inst_encode_ts (x y : BitVec 64) :
    Enc.encode (⟨⟨x, y⟩⟩ : time_Instant) = timespecBytes x y := by
  rw [Enc.record_encode]
  simp only [Enc.Parts.parts, fields_eq, List.foldl, writePart]
  rw [ts_encode, writeBytes_all (by simp [timespecBytes_size])]

theorem inst_encode (v : Nat) : Enc.encode (inst v) = Zig.Timer.instBytes v := inst_encode_ts _ _

theorem inst_decode (v : Nat) :
    (Enc.decode (Zig.Timer.instBytes v) : Result time_Instant) = pure (inst v) := by
  rw [← inst_encode]; exact LawfulEnc.decode_encode _

theorem timer_encode (s p : Nat) :
    Enc.encode (⟨inst s, inst p⟩ : time_Timer) = Zig.Timer.bytes s p := by
  have hi : ∀ v, (Enc.encode (inst v)).size = 16 := fun v => by
    rw [inst_encode, Zig.Timer.instBytes_size]
  rw [Enc.record_encode]
  simp only [Enc.Parts.parts, fields_eq, List.foldl, writePart]
  have e := writeBytes_append (a := Array.replicate 32 Byte.undef) (o := 0)
    (cs := Enc.encode (inst s)) (ds := Enc.encode (inst p)) (by rw [hi, hi]; simp)
  rw [hi, Nat.zero_add] at e
  rw [e, writeBytes_all (by simp [hi]), inst_encode, inst_encode]
  rfl

/-- `Instant.order` is `gt` exactly for a later reading. -/
theorem order_gt {a b : Nat} (ha : a < timespecLimit) (hb : b < timespecLimit) :
    ∃ o, time_Instant_order (inst a) (inst b) = pure o ∧ (o == math_Order.gt) = decide (b < a) := by
  obtain ⟨⟨e₁, l₁, g₁⟩, e₂, l₂, g₂⟩ := Zig.Timer.cmp_fields ha hb
  rcases Nat.lt_trichotomy (a / 1000000000) (b / 1000000000) with h | h | h
  · refine ⟨.lt, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
    simp [zig_run, Zig.call, inst, e₁, l₁, h, Nat.ne_of_lt h]
  · have hs := e₁.mpr h
    rcases Nat.lt_trichotomy (a % 1000000000) (b % 1000000000) with h' | h' | h'
    · refine ⟨.lt, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
      simp [zig_run, Zig.call, inst, hs, e₂, l₂, h', Nat.ne_of_lt h']
    · refine ⟨.eq, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
      simp [zig_run, Zig.call, inst, hs, e₂.mpr h']
    · refine ⟨.gt, ?_, by rw [decide_eq_true (by omega)]; rfl⟩
      simp [zig_run, Zig.call, inst, hs, e₂, l₂, g₂, h', Nat.ne_of_gt h', Nat.lt_asymm h']
  · refine ⟨.gt, ?_, by rw [decide_eq_true (by omega)]; rfl⟩
    simp [zig_run, Zig.call, inst, e₁, l₁, g₁, h, Nat.ne_of_gt h, Nat.lt_asymm h]

/-- `Instant.since` is the library's chain of checked operations. -/
theorem since_eq (a b : Nat) : time_Instant_since (inst a) (inst b) = Zig.Timer.since a b := by
  rw [time_Instant_since, inst, inst, Zig.Timer.since, Zig.Timer.sinceOf]
  -- a step that unfolds the literal does not end
  generalize (1000000000 : BitVec 64) = k
  -- the kernel's check of unrecorded `rfl` steps does not end either
  simp -implicitDefEqProofs only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
    monadLift_self, pure_bind, bind_assoc, map_bind, map_pure, bind_pure]

section
variable {q : Ptr} {b : BlockId} {A : Nat} {x y : BitVec 64}

/-- The load of a `timespec` from its block, after the stores of its two fields. -/
theorem load_ts {bs : Array Byte} (hs : bs.size = 16) (hq : q.block = some b) (h0 : q.off = 0)
    (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 16 .stack
        (writeBytes (writeBytes bs 0 (Enc.encode x)) 8 (Enc.encode y))) ⋆ bext b 16 .stack)
      (load Ts 8 q)
      (fun v => ⟪v = ⟨x, y⟩⟫ ⋆ (up (bytesAt q A 16 .stack
        (writeBytes (writeBytes bs 0 (Enc.encode x)) 8 (Enc.encode y))) ⋆ bext b 16 .stack)) := by
  rw [timespecBytes_all hs]
  have hs : Enc.size Ts ≤ (timespecBytes x y).size := by
    rw [timespecBytes_size]; decide
  exact .ofSeq (FTotalTriple.loadBlock hq (by decide) hs (by
    show Enc.decode ((timespecBytes x y).extract 0 16) = _
    rw [← timespecBytes_size x y, Array.extract_size, ← ts_encode]
    exact LawfulEnc.decode_encode _) (by simp [h0, hA])) (.load_block0 hs)

theorem union_offsets : errUnionOffsets (Enc.size time_Instant) (Enc.align time_Instant) = (16, 0) := by
  decide

/-- `Instant.now`'s result local with the "no error" code. -/
theorem now_setOk (hq : q.block = some b) (h0 : q.off = 0) (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 24 .stack (Array.replicate 24 Byte.undef)) ⋆ bext b 24 .stack)
      (errSetOk time_Instant 8 q) (fun r => ⟪r = q⟫ ⋆ (up (bytesAt q A 24 .stack
        (writeBytes (Array.replicate 24 Byte.undef) 16 (errBytes none))) ⋆ bext b 24 .stack)) := by
  have ha : (A + q.off.toNat + (errUnionOffsets (Enc.size time_Instant) (Enc.align time_Instant)).1) %
      Nat.min 8 2 = 0 := by
    rw [union_offsets, h0]; simp; omega
  have h := FTTotalTriple.ofSeq (FTotalTriple.errSetOk_block (α := time_Instant) (al := 8) (A := A)
    (S := 24) (K := .stack) (bs := Array.replicate 24 Byte.undef) hq ha (by decide) (by decide))
    (.errSetOk_block ha (by decide) (by decide))
  simp only [union_offsets, Int.natCast_zero, Ptr.add_zero] at h
  exact h

/-- The store of the reading in `Instant.now`'s result local. -/
theorem now_store {bs : Array Byte} (hs : bs.size = 24) (h0 : q.off = 0) (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 24 .stack bs)) (store 8 q (⟨x, y⟩ : Ts))
      (fun _ => up (bytesAt q A 24 .stack
        (writeBytes bs 0 (Enc.encode (⟨x, y⟩ : Ts))))) := by
  have he : (Enc.encode (⟨x, y⟩ : Ts)).size = 16 := by
    rw [ts_encode, timespecBytes_size]
  have h := FTTotalTriple.ofSeq (FTotalTriple.storeBytesAt (p := q) (A := A) (S := 24) (K := .stack)
    (al := 8) (bs := bs) (k := 0) (⟨x, y⟩ : Ts) (by decide) (by rw [he]; decide)
    (by rw [he, hs]; decide) (by simp [h0, hA]) (by decide))
    (.store_lawful (.bytesAt_add (k := 0) (by rw [hs]; decide)))
  simpa only [Ptr.add_zero, Int.toNat_zero] using h

/-- `Instant.now`'s result local with the reading. -/
theorem now_load {d : ErrorDomain} (hq : q.block = some b) (h0 : q.off = 0) (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 24 .stack (writeBytes (writeBytes (Array.replicate 24 Byte.undef) 16
        (errBytes none)) 0 (Enc.encode (⟨x, y⟩ : Ts)))) ⋆ bext b 24 .stack)
      (@load (Except ErrName time_Instant) (errorUnionEnc d inferInstance) 8 q)
      (fun v => ⟪v = .ok ⟨⟨x, y⟩⟩⟫ ⋆ (up (bytesAt q A 24 .stack (writeBytes (writeBytes
        (Array.replicate 24 Byte.undef) 16 (errBytes none)) 0
        (Enc.encode (⟨x, y⟩ : Ts)))) ⋆ bext b 24 .stack)) := by
  have h := FTotalTriple.loadBlock_setOk (α := time_Instant) (d := d) (y := ⟨⟨x, y⟩⟩) (al := 8) (A := A)
    (S := 24) (K := .stack) (bs := Array.replicate 24 Byte.undef) hq (by decide) (by simp [h0, hA])
  simp only [union_offsets, inst_encode_ts, ← ts_encode] at h
  refine .ofSeq h (@ThreadLocal.load_block0 _ _ _ _ _ _ _ _ (errorUnionEnc d inferInstance) ?_)
  have he : (Enc.encode (⟨x, y⟩ : Ts)).size = 16 := by
    rw [ts_encode, timespecBytes_size]
  have h1 := writeBytes_size (Array.replicate 24 Byte.undef) 16 (errBytes none) (by decide)
  rw [writeBytes_size _ _ _ (by rw [he, h1]; decide), h1]
  exact (by decide : errUnionSize (Enc.size time_Instant) (Enc.align time_Instant) ≤
    (Array.replicate 24 Byte.undef).size)

end

section
/-! The timer in a stack block: its bytes `Timer.bytes s p`. -/

variable {tp : Ptr} {b : BlockId} {A S s p : Nat}

/-- The pointer to `previous`. -/
theorem project_previous (hb : tp.block = some b) :
    FTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (ptrProject tp (·.add 16))
      (fun x => ⟪x = tp.add 16⟫ ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) :=
  FTotalTriple.ptrProject_bytesAt hb (by decide) (by rw [Zig.Timer.bytes_size]; decide)
    (by rw [Zig.Timer.bytes_size]; decide)

/-- The load of `previous`. -/
theorem load_previous (hal : (A + tp.off.toNat) % 8 = 0) :
    FTTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (load time_Instant 8 (tp.add 16))
      (fun x => ⟪x = inst p⟫ ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) :=
  .ofSeq (FTotalTriple.loadBytesAt (k := 16) (by decide) (by decide)
    (by rw [Zig.Timer.bytes_size]; decide)
    (by
      show Enc.decode ((Zig.Timer.bytes s p).extract 16 (16 + 16)) = _
      rw [Zig.Timer.bytes_previous]; exact inst_decode p) (by simp; omega))
    (.load (.bytesAt_add (k := 16) (by rw [Zig.Timer.bytes_size]; decide)))

/-- The load of `started`. -/
theorem load_started (hal : (A + tp.off.toNat) % 8 = 0) :
    FTTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (load time_Instant 8 tp)
      (fun x => ⟪x = inst s⟫ ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) := by
  have h := FTTotalTriple.ofSeq (FTotalTriple.loadBytesAt (T := time_Instant) (p := tp) (A := A) (S := S)
    (K := .stack) (al := 8) (bs := Zig.Timer.bytes s p) (k := 0) (v := inst s) (by decide) (by decide)
    (by rw [Zig.Timer.bytes_size]; decide)
    (by
      show Enc.decode ((Zig.Timer.bytes s p).extract 0 (0 + 16)) = _
      rw [Zig.Timer.bytes_started]; exact inst_decode s) (by simpa using hal))
    (.load (.bytesAt_add (k := 0) (by rw [Zig.Timer.bytes_size]; decide)))
  simpa only [Ptr.add_zero] using h

/-- The store of `previous`. -/
theorem store_previous {v : Nat} (hal : (A + tp.off.toNat) % 8 = 0) :
    FTTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (store 8 (tp.add 16) (inst v))
      (fun _ => up (bytesAt tp A S .stack (Zig.Timer.bytes s v))) := by
  have he : (Enc.encode (inst v)).size = 16 := by rw [inst_encode, Zig.Timer.instBytes_size]
  have h := FTTotalTriple.ofSeq (FTotalTriple.storeBytesAt (p := tp) (A := A) (S := S) (K := .stack)
    (al := 8) (bs := Zig.Timer.bytes s p) (k := 16) (inst v) (by decide) (by rw [he]; decide)
    (by rw [he, Zig.Timer.bytes_size]; decide) (by simp; omega) (by decide))
    (.store_lawful (.bytesAt_add (k := 16) (by rw [Zig.Timer.bytes_size]; decide)))
  have e : writeBytes (Zig.Timer.bytes s p) (16 : Int).toNat (Enc.encode (inst v)) =
      Zig.Timer.bytes s v := by
    rw [inst_encode]; exact Zig.Timer.bytes_setPrevious s p v
  rwa [e] at h

/-- `Instant.order` on two readings, the first one later, as a step. -/
theorem order_later {P : FAssn} {x y : Nat} (hx : x < timespecLimit) (hy : y < timespecLimit)
    (hxy : y < x) :
    FTotalTriple P (StateT.lift (time_Instant_order (inst x) (inst y)) : MemM math_Order)
      (fun o => ⟪o = math_Order.gt⟫ ⋆ P) := by
  obtain ⟨o, h, ho⟩ := order_gt hx hy
  exact Auto.result_step (post := (· = _))
    (fun _ => ⟨o, h, eq_of_beq (ho.trans (decide_eq_true hxy))⟩) trivial

/-- `Instant.order` on two readings, the first one not later, as a step. -/
theorem order_not_later {P : FAssn} {x y : Nat} (hx : x < timespecLimit) (hy : y < timespecLimit)
    (hxy : x ≤ y) :
    FTotalTriple P (StateT.lift (time_Instant_order (inst x) (inst y)) : MemM math_Order)
      (fun o => ⟪o ≠ math_Order.gt⟫ ⋆ P) := by
  obtain ⟨o, h, ho⟩ := order_gt hx hy
  exact Auto.result_step (post := (· ≠ _))
    (fun _ => ⟨o, h, ne_of_beq_false (ho.trans (decide_eq_false (Nat.not_lt.mpr hxy)))⟩) trivial

/-- `Instant.since` on two readings at most `2^64 - 10^9` nanoseconds apart, as a step. -/
theorem since_step {P : FAssn} {x y : Nat} (hyx : y ≤ x) (hx : x < timespecLimit)
    (hd : x - y ≤ 2 ^ 64 - 1000000000) :
    FTotalTriple P (StateT.lift (time_Instant_since (inst x) (inst y)) : MemM (BitVec 64))
      (fun r => ⟪r = BitVec.ofNat 64 (x - y)⟫ ⋆ P) :=
  Auto.result_step (post := (· = _))
    (fun _ => ⟨_, by rw [since_eq, Zig.Timer.since_eq hyx hx hd], rfl⟩) trivial

variable [Zig.Os.HasEnv] {n : Nat}

/-- **`posix.clock_gettime(clkId)`**: the next read of the clock. -/
theorem gettime_ct :
    CTriple (clockOwn n ⋆ plain) (posix_clock_gettime clkId)
      (fun r => ⟪r = .ok (inst (Zig.Os.HasEnv.env.clock clk n)).timestamp⟫ ⋆
        (clockOwn (n + 1) ⋆ plain)) := by
  unfold posix_clock_gettime
  fsym [errno_zero, load_ts, inst]

/-- **`Instant.now()`**: the next read of the clock. -/
theorem now_ct :
    CTriple (clockOwn n ⋆ plain) time_Instant_now
      (fun r => ⟪r = .ok (inst (Zig.Os.HasEnv.env.clock clk n))⟫ ⋆ (clockOwn (n + 1) ⋆ plain)) := by
  unfold time_Instant_now
  fsym [gettime_ct, now_setOk, now_store, now_load, inst]

/-- **`Timer.start()`**: both fields are the next read of the clock. -/
theorem start_ct :
    CTriple (clockOwn n ⋆ plain) time_Timer_start
      (fun r => ⟪r = .ok ⟨inst (Zig.Os.HasEnv.env.clock clk n), inst (Zig.Os.HasEnv.env.clock clk n)⟩⟫ ⋆
        (clockOwn (n + 1) ⋆ plain)) := by
  unfold time_Timer_start
  fsym [now_ct]

/-- **`Timer.sample(tp)`**: the later of the next read of the clock and `previous`, which is `previous`
after it. -/
theorem sample_ct (hb : tp.block = some b) (hal : (A + tp.off.toNat) % 8 = 0) (hp : p < timespecLimit)
    (hv : Zig.Os.HasEnv.env.clock clk n < timespecLimit) :
    CTriple ((clockOwn n ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) ⋆ plain) (time_Timer_sample tp)
      (fun r => ⟪r = inst (max p (Zig.Os.HasEnv.env.clock clk n))⟫ ⋆ ((clockOwn (n + 1) ⋆
        up (bytesAt tp A S .stack (Zig.Timer.bytes s (max p (Zig.Os.HasEnv.env.clock clk n))))) ⋆ plain)) := by
  unfold time_Timer_sample
  rcases Nat.lt_or_ge p (Zig.Os.HasEnv.env.clock clk n) with h | h
  · rw [Nat.max_eq_right (Nat.le_of_lt h)]
    fsym [now_ct, project_previous hb, load_previous hal, store_previous hal, order_later hv hp h]
  · rw [Nat.max_eq_left h]
    fsym [now_ct, project_previous hb, load_previous hal, store_previous hal, order_not_later hv hp h]

/-- **`Timer.read(tp)`**: the nanoseconds from `started` to the later of the next read of the clock and
`previous`. -/
theorem read_ct (hb : tp.block = some b) (hal : (A + tp.off.toNat) % 8 = 0) (hp : p < timespecLimit)
    (hv : Zig.Os.HasEnv.env.clock clk n < timespecLimit) (hsp : s ≤ p)
    (hd : max p (Zig.Os.HasEnv.env.clock clk n) - s ≤ 2 ^ 64 - 1000000000) :
    CTriple ((clockOwn n ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) ⋆ plain) (time_Timer_read tp)
      (fun r => ⟪r = BitVec.ofNat 64 (max p (Zig.Os.HasEnv.env.clock clk n) - s)⟫ ⋆ ((clockOwn (n + 1) ⋆
        up (bytesAt tp A S .stack (Zig.Timer.bytes s (max p (Zig.Os.HasEnv.env.clock clk n))))) ⋆ plain)) := by
  unfold time_Timer_read
  fsym [sample_ct hb hal hp hv, load_started hal,
    since_step (Nat.le_trans hsp (Nat.le_max_left _ _)) (Nat.max_lt.mpr ⟨hp, hv⟩) hd]

/-- `std.time.Timer` in this program (`TimerCode`). -/
def timerCode : TimerCode Tgt Zig.Os.HasEnv.env where
  clock := clk
  T := time_Timer
  start := time_Timer_start
  read := time_Timer_read
  start_ct V hv := by
    refine CTriple.pre (P := FAssn.ex fun n => ⟪∀ i, n ≤ i → V clk (Zig.Os.HasEnv.env.clock clk i)⟫ ⋆
      (clockOwn n ⋆ plain)) ?_ fun r h => ?_
    · refine CTriple.ex fun n => CTriple.lift fun hn => (start_ct (n := n)).post fun x r h => ?_
      obtain ⟨rfl, r₁, r₂, hd, rfl, hc, hpl⟩ := sep_lift.mp h
      refine ⟨r₁, r₂, hd, rfl, ⟨_, sep_lift.mpr ⟨⟨⟨hn n (Nat.le_refl n), hv.clock_lt clk n⟩, _, rfl,
        timer_encode _ _⟩, n + 1, sep_lift.mpr ⟨fun i hi => hn i (by omega), hc⟩⟩⟩, hpl⟩
    · obtain ⟨r₁, r₂, hd, rfl, ⟨n, hc⟩, hpl⟩ := h
      obtain ⟨hn, hc⟩ := sep_lift.mp hc
      exact ⟨n, sep_lift.mpr ⟨hn, r₁, r₂, hd, rfl, hc, hpl⟩⟩
  read_ct V hv hV := by
    intro tp b A S s p hb hal hs hp hsp
    refine CTriple.pre (P := FAssn.ex fun n => ⟪∀ i, n ≤ i → V clk (Zig.Os.HasEnv.env.clock clk i)⟫ ⋆
      ((clockOwn n ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) ⋆ plain)) ?_ fun r h => ?_
    · refine CTriple.ex fun n => CTriple.lift fun hn => ?_
      have hr : Reading V clk (max p (Zig.Os.HasEnv.env.clock clk n)) := by
        rcases Nat.le_total p (Zig.Os.HasEnv.env.clock clk n) with h | h
        · rw [Nat.max_eq_right h]; exact ⟨hn n (Nat.le_refl n), hv.clock_lt clk n⟩
        · rw [Nat.max_eq_left h]; exact hp
      refine (read_ct hb hal hp.2 (hv.clock_lt clk n) hsp (by
        have := hV _ _ hs.1 hr.1; omega)).post fun x r h => ?_
      obtain ⟨rfl, r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, hB⟩, hpl⟩ := sep_lift.mp h
      exact ⟨_, r₂, hd, rfl, ⟨_, sep_lift.mpr ⟨⟨hr, Nat.le_max_left _ _, rfl⟩, r₃, r₄, hd', rfl,
        ⟨n + 1, sep_lift.mpr ⟨fun i hi => hn i (by omega), hc⟩⟩, hB⟩⟩, hpl⟩
    · obtain ⟨r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, ⟨n, hc⟩, hB⟩, hpl⟩ := h
      obtain ⟨hn, hc⟩ := sep_lift.mp hc
      exact ⟨n, sep_lift.mpr ⟨hn, _, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, hB⟩, hpl⟩⟩

end
-- END case instances

end Timer

end Threadsync.CaseContracts.V0_15_2.H_6c696e7578
namespace Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_15_2.H_6c696e75782d61617263683634

namespace Timer

-- BEGIN case instances from linux
/-- `posix.timespec` of the target. -/
abbrev Ts := os_linux_timespec__struct_1

/-- The clock that `Instant.now` reads on the target: `CLOCK.BOOTTIME`. -/
abbrev clk : Clock := .boot

/-- Its id. -/
abbrev clkId := os_linux_clockid_t.BOOTTIME

/-- The errno of the result `0` is `SUCCESS`, as a step. -/
theorem errno_zero {P : FAssn} :
    FTotalTriple P (StateT.lift (posix_errno__anon_c57b4435c781 0) : MemM os_linux_E__enum_1)
      (fun r => ⟪r = os_linux_E__enum_1.SUCCESS⟫ ⋆ P) :=
  Auto.result_step (post := (· = _)) (fun _ => ⟨_, rfl, rfl⟩) trivial
-- END case instances

-- BEGIN case instances from common
/-- The `Instant` at `v` nanoseconds. -/
def inst (v : Nat) : time_Instant :=
  ⟨⟨secOf v, nsecOf v⟩⟩

instance : LawfulEnc Ts :=
  Enc.record_lawful (by exact ⟨inferInstance, (inferInstance : LawfulEnc (BitVec 64))⟩) (by decide)
    fun _ => rfl

instance : LawfulEnc time_Instant :=
  Enc.record_lawful (inferInstance : LawfulEnc Ts) (by decide) fun _ => rfl

/-- The bytes of a `timespec`. -/
theorem ts_encode (x y : BitVec 64) :
    Enc.encode (⟨x, y⟩ : Ts) = timespecBytes x y := by
  rw [Enc.record_encode]
  simp only [Enc.Parts.parts, fields_eq, List.foldl, writePart]
  exact timespecBytes_all (by simp) x y

theorem inst_encode_ts (x y : BitVec 64) :
    Enc.encode (⟨⟨x, y⟩⟩ : time_Instant) = timespecBytes x y := by
  rw [Enc.record_encode]
  simp only [Enc.Parts.parts, fields_eq, List.foldl, writePart]
  rw [ts_encode, writeBytes_all (by simp [timespecBytes_size])]

theorem inst_encode (v : Nat) : Enc.encode (inst v) = Zig.Timer.instBytes v := inst_encode_ts _ _

theorem inst_decode (v : Nat) :
    (Enc.decode (Zig.Timer.instBytes v) : Result time_Instant) = pure (inst v) := by
  rw [← inst_encode]; exact LawfulEnc.decode_encode _

theorem timer_encode (s p : Nat) :
    Enc.encode (⟨inst s, inst p⟩ : time_Timer) = Zig.Timer.bytes s p := by
  have hi : ∀ v, (Enc.encode (inst v)).size = 16 := fun v => by
    rw [inst_encode, Zig.Timer.instBytes_size]
  rw [Enc.record_encode]
  simp only [Enc.Parts.parts, fields_eq, List.foldl, writePart]
  have e := writeBytes_append (a := Array.replicate 32 Byte.undef) (o := 0)
    (cs := Enc.encode (inst s)) (ds := Enc.encode (inst p)) (by rw [hi, hi]; simp)
  rw [hi, Nat.zero_add] at e
  rw [e, writeBytes_all (by simp [hi]), inst_encode, inst_encode]
  rfl

/-- `Instant.order` is `gt` exactly for a later reading. -/
theorem order_gt {a b : Nat} (ha : a < timespecLimit) (hb : b < timespecLimit) :
    ∃ o, time_Instant_order (inst a) (inst b) = pure o ∧ (o == math_Order.gt) = decide (b < a) := by
  obtain ⟨⟨e₁, l₁, g₁⟩, e₂, l₂, g₂⟩ := Zig.Timer.cmp_fields ha hb
  rcases Nat.lt_trichotomy (a / 1000000000) (b / 1000000000) with h | h | h
  · refine ⟨.lt, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
    simp [zig_run, Zig.call, inst, e₁, l₁, h, Nat.ne_of_lt h]
  · have hs := e₁.mpr h
    rcases Nat.lt_trichotomy (a % 1000000000) (b % 1000000000) with h' | h' | h'
    · refine ⟨.lt, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
      simp [zig_run, Zig.call, inst, hs, e₂, l₂, h', Nat.ne_of_lt h']
    · refine ⟨.eq, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
      simp [zig_run, Zig.call, inst, hs, e₂.mpr h']
    · refine ⟨.gt, ?_, by rw [decide_eq_true (by omega)]; rfl⟩
      simp [zig_run, Zig.call, inst, hs, e₂, l₂, g₂, h', Nat.ne_of_gt h', Nat.lt_asymm h']
  · refine ⟨.gt, ?_, by rw [decide_eq_true (by omega)]; rfl⟩
    simp [zig_run, Zig.call, inst, e₁, l₁, g₁, h, Nat.ne_of_gt h, Nat.lt_asymm h]

/-- `Instant.since` is the library's chain of checked operations. -/
theorem since_eq (a b : Nat) : time_Instant_since (inst a) (inst b) = Zig.Timer.since a b := by
  rw [time_Instant_since, inst, inst, Zig.Timer.since, Zig.Timer.sinceOf]
  -- a step that unfolds the literal does not end
  generalize (1000000000 : BitVec 64) = k
  -- the kernel's check of unrecorded `rfl` steps does not end either
  simp -implicitDefEqProofs only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
    monadLift_self, pure_bind, bind_assoc, map_bind, map_pure, bind_pure]

section
variable {q : Ptr} {b : BlockId} {A : Nat} {x y : BitVec 64}

/-- The load of a `timespec` from its block, after the stores of its two fields. -/
theorem load_ts {bs : Array Byte} (hs : bs.size = 16) (hq : q.block = some b) (h0 : q.off = 0)
    (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 16 .stack
        (writeBytes (writeBytes bs 0 (Enc.encode x)) 8 (Enc.encode y))) ⋆ bext b 16 .stack)
      (load Ts 8 q)
      (fun v => ⟪v = ⟨x, y⟩⟫ ⋆ (up (bytesAt q A 16 .stack
        (writeBytes (writeBytes bs 0 (Enc.encode x)) 8 (Enc.encode y))) ⋆ bext b 16 .stack)) := by
  rw [timespecBytes_all hs]
  have hs : Enc.size Ts ≤ (timespecBytes x y).size := by
    rw [timespecBytes_size]; decide
  exact .ofSeq (FTotalTriple.loadBlock hq (by decide) hs (by
    show Enc.decode ((timespecBytes x y).extract 0 16) = _
    rw [← timespecBytes_size x y, Array.extract_size, ← ts_encode]
    exact LawfulEnc.decode_encode _) (by simp [h0, hA])) (.load_block0 hs)

theorem union_offsets : errUnionOffsets (Enc.size time_Instant) (Enc.align time_Instant) = (16, 0) := by
  decide

/-- `Instant.now`'s result local with the "no error" code. -/
theorem now_setOk (hq : q.block = some b) (h0 : q.off = 0) (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 24 .stack (Array.replicate 24 Byte.undef)) ⋆ bext b 24 .stack)
      (errSetOk time_Instant 8 q) (fun r => ⟪r = q⟫ ⋆ (up (bytesAt q A 24 .stack
        (writeBytes (Array.replicate 24 Byte.undef) 16 (errBytes none))) ⋆ bext b 24 .stack)) := by
  have ha : (A + q.off.toNat + (errUnionOffsets (Enc.size time_Instant) (Enc.align time_Instant)).1) %
      Nat.min 8 2 = 0 := by
    rw [union_offsets, h0]; simp; omega
  have h := FTTotalTriple.ofSeq (FTotalTriple.errSetOk_block (α := time_Instant) (al := 8) (A := A)
    (S := 24) (K := .stack) (bs := Array.replicate 24 Byte.undef) hq ha (by decide) (by decide))
    (.errSetOk_block ha (by decide) (by decide))
  simp only [union_offsets, Int.natCast_zero, Ptr.add_zero] at h
  exact h

/-- The store of the reading in `Instant.now`'s result local. -/
theorem now_store {bs : Array Byte} (hs : bs.size = 24) (h0 : q.off = 0) (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 24 .stack bs)) (store 8 q (⟨x, y⟩ : Ts))
      (fun _ => up (bytesAt q A 24 .stack
        (writeBytes bs 0 (Enc.encode (⟨x, y⟩ : Ts))))) := by
  have he : (Enc.encode (⟨x, y⟩ : Ts)).size = 16 := by
    rw [ts_encode, timespecBytes_size]
  have h := FTTotalTriple.ofSeq (FTotalTriple.storeBytesAt (p := q) (A := A) (S := 24) (K := .stack)
    (al := 8) (bs := bs) (k := 0) (⟨x, y⟩ : Ts) (by decide) (by rw [he]; decide)
    (by rw [he, hs]; decide) (by simp [h0, hA]) (by decide))
    (.store_lawful (.bytesAt_add (k := 0) (by rw [hs]; decide)))
  simpa only [Ptr.add_zero, Int.toNat_zero] using h

/-- `Instant.now`'s result local with the reading. -/
theorem now_load {d : ErrorDomain} (hq : q.block = some b) (h0 : q.off = 0) (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 24 .stack (writeBytes (writeBytes (Array.replicate 24 Byte.undef) 16
        (errBytes none)) 0 (Enc.encode (⟨x, y⟩ : Ts)))) ⋆ bext b 24 .stack)
      (@load (Except ErrName time_Instant) (errorUnionEnc d inferInstance) 8 q)
      (fun v => ⟪v = .ok ⟨⟨x, y⟩⟩⟫ ⋆ (up (bytesAt q A 24 .stack (writeBytes (writeBytes
        (Array.replicate 24 Byte.undef) 16 (errBytes none)) 0
        (Enc.encode (⟨x, y⟩ : Ts)))) ⋆ bext b 24 .stack)) := by
  have h := FTotalTriple.loadBlock_setOk (α := time_Instant) (d := d) (y := ⟨⟨x, y⟩⟩) (al := 8) (A := A)
    (S := 24) (K := .stack) (bs := Array.replicate 24 Byte.undef) hq (by decide) (by simp [h0, hA])
  simp only [union_offsets, inst_encode_ts, ← ts_encode] at h
  refine .ofSeq h (@ThreadLocal.load_block0 _ _ _ _ _ _ _ _ (errorUnionEnc d inferInstance) ?_)
  have he : (Enc.encode (⟨x, y⟩ : Ts)).size = 16 := by
    rw [ts_encode, timespecBytes_size]
  have h1 := writeBytes_size (Array.replicate 24 Byte.undef) 16 (errBytes none) (by decide)
  rw [writeBytes_size _ _ _ (by rw [he, h1]; decide), h1]
  exact (by decide : errUnionSize (Enc.size time_Instant) (Enc.align time_Instant) ≤
    (Array.replicate 24 Byte.undef).size)

end

section
/-! The timer in a stack block: its bytes `Timer.bytes s p`. -/

variable {tp : Ptr} {b : BlockId} {A S s p : Nat}

/-- The pointer to `previous`. -/
theorem project_previous (hb : tp.block = some b) :
    FTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (ptrProject tp (·.add 16))
      (fun x => ⟪x = tp.add 16⟫ ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) :=
  FTotalTriple.ptrProject_bytesAt hb (by decide) (by rw [Zig.Timer.bytes_size]; decide)
    (by rw [Zig.Timer.bytes_size]; decide)

/-- The load of `previous`. -/
theorem load_previous (hal : (A + tp.off.toNat) % 8 = 0) :
    FTTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (load time_Instant 8 (tp.add 16))
      (fun x => ⟪x = inst p⟫ ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) :=
  .ofSeq (FTotalTriple.loadBytesAt (k := 16) (by decide) (by decide)
    (by rw [Zig.Timer.bytes_size]; decide)
    (by
      show Enc.decode ((Zig.Timer.bytes s p).extract 16 (16 + 16)) = _
      rw [Zig.Timer.bytes_previous]; exact inst_decode p) (by simp; omega))
    (.load (.bytesAt_add (k := 16) (by rw [Zig.Timer.bytes_size]; decide)))

/-- The load of `started`. -/
theorem load_started (hal : (A + tp.off.toNat) % 8 = 0) :
    FTTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (load time_Instant 8 tp)
      (fun x => ⟪x = inst s⟫ ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) := by
  have h := FTTotalTriple.ofSeq (FTotalTriple.loadBytesAt (T := time_Instant) (p := tp) (A := A) (S := S)
    (K := .stack) (al := 8) (bs := Zig.Timer.bytes s p) (k := 0) (v := inst s) (by decide) (by decide)
    (by rw [Zig.Timer.bytes_size]; decide)
    (by
      show Enc.decode ((Zig.Timer.bytes s p).extract 0 (0 + 16)) = _
      rw [Zig.Timer.bytes_started]; exact inst_decode s) (by simpa using hal))
    (.load (.bytesAt_add (k := 0) (by rw [Zig.Timer.bytes_size]; decide)))
  simpa only [Ptr.add_zero] using h

/-- The store of `previous`. -/
theorem store_previous {v : Nat} (hal : (A + tp.off.toNat) % 8 = 0) :
    FTTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (store 8 (tp.add 16) (inst v))
      (fun _ => up (bytesAt tp A S .stack (Zig.Timer.bytes s v))) := by
  have he : (Enc.encode (inst v)).size = 16 := by rw [inst_encode, Zig.Timer.instBytes_size]
  have h := FTTotalTriple.ofSeq (FTotalTriple.storeBytesAt (p := tp) (A := A) (S := S) (K := .stack)
    (al := 8) (bs := Zig.Timer.bytes s p) (k := 16) (inst v) (by decide) (by rw [he]; decide)
    (by rw [he, Zig.Timer.bytes_size]; decide) (by simp; omega) (by decide))
    (.store_lawful (.bytesAt_add (k := 16) (by rw [Zig.Timer.bytes_size]; decide)))
  have e : writeBytes (Zig.Timer.bytes s p) (16 : Int).toNat (Enc.encode (inst v)) =
      Zig.Timer.bytes s v := by
    rw [inst_encode]; exact Zig.Timer.bytes_setPrevious s p v
  rwa [e] at h

/-- `Instant.order` on two readings, the first one later, as a step. -/
theorem order_later {P : FAssn} {x y : Nat} (hx : x < timespecLimit) (hy : y < timespecLimit)
    (hxy : y < x) :
    FTotalTriple P (StateT.lift (time_Instant_order (inst x) (inst y)) : MemM math_Order)
      (fun o => ⟪o = math_Order.gt⟫ ⋆ P) := by
  obtain ⟨o, h, ho⟩ := order_gt hx hy
  exact Auto.result_step (post := (· = _))
    (fun _ => ⟨o, h, eq_of_beq (ho.trans (decide_eq_true hxy))⟩) trivial

/-- `Instant.order` on two readings, the first one not later, as a step. -/
theorem order_not_later {P : FAssn} {x y : Nat} (hx : x < timespecLimit) (hy : y < timespecLimit)
    (hxy : x ≤ y) :
    FTotalTriple P (StateT.lift (time_Instant_order (inst x) (inst y)) : MemM math_Order)
      (fun o => ⟪o ≠ math_Order.gt⟫ ⋆ P) := by
  obtain ⟨o, h, ho⟩ := order_gt hx hy
  exact Auto.result_step (post := (· ≠ _))
    (fun _ => ⟨o, h, ne_of_beq_false (ho.trans (decide_eq_false (Nat.not_lt.mpr hxy)))⟩) trivial

/-- `Instant.since` on two readings at most `2^64 - 10^9` nanoseconds apart, as a step. -/
theorem since_step {P : FAssn} {x y : Nat} (hyx : y ≤ x) (hx : x < timespecLimit)
    (hd : x - y ≤ 2 ^ 64 - 1000000000) :
    FTotalTriple P (StateT.lift (time_Instant_since (inst x) (inst y)) : MemM (BitVec 64))
      (fun r => ⟪r = BitVec.ofNat 64 (x - y)⟫ ⋆ P) :=
  Auto.result_step (post := (· = _))
    (fun _ => ⟨_, by rw [since_eq, Zig.Timer.since_eq hyx hx hd], rfl⟩) trivial

variable [Zig.Os.HasEnv] {n : Nat}

/-- **`posix.clock_gettime(clkId)`**: the next read of the clock. -/
theorem gettime_ct :
    CTriple (clockOwn n ⋆ plain) (posix_clock_gettime clkId)
      (fun r => ⟪r = .ok (inst (Zig.Os.HasEnv.env.clock clk n)).timestamp⟫ ⋆
        (clockOwn (n + 1) ⋆ plain)) := by
  unfold posix_clock_gettime
  fsym [errno_zero, load_ts, inst]

/-- **`Instant.now()`**: the next read of the clock. -/
theorem now_ct :
    CTriple (clockOwn n ⋆ plain) time_Instant_now
      (fun r => ⟪r = .ok (inst (Zig.Os.HasEnv.env.clock clk n))⟫ ⋆ (clockOwn (n + 1) ⋆ plain)) := by
  unfold time_Instant_now
  fsym [gettime_ct, now_setOk, now_store, now_load, inst]

/-- **`Timer.start()`**: both fields are the next read of the clock. -/
theorem start_ct :
    CTriple (clockOwn n ⋆ plain) time_Timer_start
      (fun r => ⟪r = .ok ⟨inst (Zig.Os.HasEnv.env.clock clk n), inst (Zig.Os.HasEnv.env.clock clk n)⟩⟫ ⋆
        (clockOwn (n + 1) ⋆ plain)) := by
  unfold time_Timer_start
  fsym [now_ct]

/-- **`Timer.sample(tp)`**: the later of the next read of the clock and `previous`, which is `previous`
after it. -/
theorem sample_ct (hb : tp.block = some b) (hal : (A + tp.off.toNat) % 8 = 0) (hp : p < timespecLimit)
    (hv : Zig.Os.HasEnv.env.clock clk n < timespecLimit) :
    CTriple ((clockOwn n ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) ⋆ plain) (time_Timer_sample tp)
      (fun r => ⟪r = inst (max p (Zig.Os.HasEnv.env.clock clk n))⟫ ⋆ ((clockOwn (n + 1) ⋆
        up (bytesAt tp A S .stack (Zig.Timer.bytes s (max p (Zig.Os.HasEnv.env.clock clk n))))) ⋆ plain)) := by
  unfold time_Timer_sample
  rcases Nat.lt_or_ge p (Zig.Os.HasEnv.env.clock clk n) with h | h
  · rw [Nat.max_eq_right (Nat.le_of_lt h)]
    fsym [now_ct, project_previous hb, load_previous hal, store_previous hal, order_later hv hp h]
  · rw [Nat.max_eq_left h]
    fsym [now_ct, project_previous hb, load_previous hal, store_previous hal, order_not_later hv hp h]

/-- **`Timer.read(tp)`**: the nanoseconds from `started` to the later of the next read of the clock and
`previous`. -/
theorem read_ct (hb : tp.block = some b) (hal : (A + tp.off.toNat) % 8 = 0) (hp : p < timespecLimit)
    (hv : Zig.Os.HasEnv.env.clock clk n < timespecLimit) (hsp : s ≤ p)
    (hd : max p (Zig.Os.HasEnv.env.clock clk n) - s ≤ 2 ^ 64 - 1000000000) :
    CTriple ((clockOwn n ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) ⋆ plain) (time_Timer_read tp)
      (fun r => ⟪r = BitVec.ofNat 64 (max p (Zig.Os.HasEnv.env.clock clk n) - s)⟫ ⋆ ((clockOwn (n + 1) ⋆
        up (bytesAt tp A S .stack (Zig.Timer.bytes s (max p (Zig.Os.HasEnv.env.clock clk n))))) ⋆ plain)) := by
  unfold time_Timer_read
  fsym [sample_ct hb hal hp hv, load_started hal,
    since_step (Nat.le_trans hsp (Nat.le_max_left _ _)) (Nat.max_lt.mpr ⟨hp, hv⟩) hd]

/-- `std.time.Timer` in this program (`TimerCode`). -/
def timerCode : TimerCode Tgt Zig.Os.HasEnv.env where
  clock := clk
  T := time_Timer
  start := time_Timer_start
  read := time_Timer_read
  start_ct V hv := by
    refine CTriple.pre (P := FAssn.ex fun n => ⟪∀ i, n ≤ i → V clk (Zig.Os.HasEnv.env.clock clk i)⟫ ⋆
      (clockOwn n ⋆ plain)) ?_ fun r h => ?_
    · refine CTriple.ex fun n => CTriple.lift fun hn => (start_ct (n := n)).post fun x r h => ?_
      obtain ⟨rfl, r₁, r₂, hd, rfl, hc, hpl⟩ := sep_lift.mp h
      refine ⟨r₁, r₂, hd, rfl, ⟨_, sep_lift.mpr ⟨⟨⟨hn n (Nat.le_refl n), hv.clock_lt clk n⟩, _, rfl,
        timer_encode _ _⟩, n + 1, sep_lift.mpr ⟨fun i hi => hn i (by omega), hc⟩⟩⟩, hpl⟩
    · obtain ⟨r₁, r₂, hd, rfl, ⟨n, hc⟩, hpl⟩ := h
      obtain ⟨hn, hc⟩ := sep_lift.mp hc
      exact ⟨n, sep_lift.mpr ⟨hn, r₁, r₂, hd, rfl, hc, hpl⟩⟩
  read_ct V hv hV := by
    intro tp b A S s p hb hal hs hp hsp
    refine CTriple.pre (P := FAssn.ex fun n => ⟪∀ i, n ≤ i → V clk (Zig.Os.HasEnv.env.clock clk i)⟫ ⋆
      ((clockOwn n ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) ⋆ plain)) ?_ fun r h => ?_
    · refine CTriple.ex fun n => CTriple.lift fun hn => ?_
      have hr : Reading V clk (max p (Zig.Os.HasEnv.env.clock clk n)) := by
        rcases Nat.le_total p (Zig.Os.HasEnv.env.clock clk n) with h | h
        · rw [Nat.max_eq_right h]; exact ⟨hn n (Nat.le_refl n), hv.clock_lt clk n⟩
        · rw [Nat.max_eq_left h]; exact hp
      refine (read_ct hb hal hp.2 (hv.clock_lt clk n) hsp (by
        have := hV _ _ hs.1 hr.1; omega)).post fun x r h => ?_
      obtain ⟨rfl, r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, hB⟩, hpl⟩ := sep_lift.mp h
      exact ⟨_, r₂, hd, rfl, ⟨_, sep_lift.mpr ⟨⟨hr, Nat.le_max_left _ _, rfl⟩, r₃, r₄, hd', rfl,
        ⟨n + 1, sep_lift.mpr ⟨fun i hi => hn i (by omega), hc⟩⟩, hB⟩⟩, hpl⟩
    · obtain ⟨r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, ⟨n, hc⟩, hB⟩, hpl⟩ := h
      obtain ⟨hn, hc⟩ := sep_lift.mp hc
      exact ⟨n, sep_lift.mpr ⟨hn, _, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, hB⟩, hpl⟩⟩

end
-- END case instances

end Timer

end Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634


namespace Threadsync.CaseContracts.V0_14_1.H_6c696e7578

open Threadsync.Gen.V0_14_1.H_6c696e7578

namespace Timer

-- BEGIN case instances from linux
/-- `posix.timespec` of the target. -/
abbrev Ts := os_linux_timespec__struct_1

/-- The clock that `Instant.now` reads on the target: `CLOCK.BOOTTIME`. -/
abbrev clk : Clock := .boot

/-- Its id. -/
abbrev clkId := os_linux_clockid_t.BOOTTIME

/-- The errno of the result `0` is `SUCCESS`, as a step. -/
theorem errno_zero {P : FAssn} :
    FTotalTriple P (StateT.lift (posix_errno__anon_c57b4435c781 0) : MemM os_linux_E__enum_1)
      (fun r => ⟪r = os_linux_E__enum_1.SUCCESS⟫ ⋆ P) :=
  Auto.result_step (post := (· = _)) (fun _ => ⟨_, rfl, rfl⟩) trivial
-- END case instances

-- BEGIN case instances from common
/-- The `Instant` at `v` nanoseconds. -/
def inst (v : Nat) : time_Instant :=
  ⟨⟨secOf v, nsecOf v⟩⟩

instance : LawfulEnc Ts :=
  Enc.record_lawful (by exact ⟨inferInstance, (inferInstance : LawfulEnc (BitVec 64))⟩) (by decide)
    fun _ => rfl

instance : LawfulEnc time_Instant :=
  Enc.record_lawful (inferInstance : LawfulEnc Ts) (by decide) fun _ => rfl

/-- The bytes of a `timespec`. -/
theorem ts_encode (x y : BitVec 64) :
    Enc.encode (⟨x, y⟩ : Ts) = timespecBytes x y := by
  rw [Enc.record_encode]
  simp only [Enc.Parts.parts, fields_eq, List.foldl, writePart]
  exact timespecBytes_all (by simp) x y

theorem inst_encode_ts (x y : BitVec 64) :
    Enc.encode (⟨⟨x, y⟩⟩ : time_Instant) = timespecBytes x y := by
  rw [Enc.record_encode]
  simp only [Enc.Parts.parts, fields_eq, List.foldl, writePart]
  rw [ts_encode, writeBytes_all (by simp [timespecBytes_size])]

theorem inst_encode (v : Nat) : Enc.encode (inst v) = Zig.Timer.instBytes v := inst_encode_ts _ _

theorem inst_decode (v : Nat) :
    (Enc.decode (Zig.Timer.instBytes v) : Result time_Instant) = pure (inst v) := by
  rw [← inst_encode]; exact LawfulEnc.decode_encode _

theorem timer_encode (s p : Nat) :
    Enc.encode (⟨inst s, inst p⟩ : time_Timer) = Zig.Timer.bytes s p := by
  have hi : ∀ v, (Enc.encode (inst v)).size = 16 := fun v => by
    rw [inst_encode, Zig.Timer.instBytes_size]
  rw [Enc.record_encode]
  simp only [Enc.Parts.parts, fields_eq, List.foldl, writePart]
  have e := writeBytes_append (a := Array.replicate 32 Byte.undef) (o := 0)
    (cs := Enc.encode (inst s)) (ds := Enc.encode (inst p)) (by rw [hi, hi]; simp)
  rw [hi, Nat.zero_add] at e
  rw [e, writeBytes_all (by simp [hi]), inst_encode, inst_encode]
  rfl

/-- `Instant.order` is `gt` exactly for a later reading. -/
theorem order_gt {a b : Nat} (ha : a < timespecLimit) (hb : b < timespecLimit) :
    ∃ o, time_Instant_order (inst a) (inst b) = pure o ∧ (o == math_Order.gt) = decide (b < a) := by
  obtain ⟨⟨e₁, l₁, g₁⟩, e₂, l₂, g₂⟩ := Zig.Timer.cmp_fields ha hb
  rcases Nat.lt_trichotomy (a / 1000000000) (b / 1000000000) with h | h | h
  · refine ⟨.lt, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
    simp [zig_run, Zig.call, inst, e₁, l₁, h, Nat.ne_of_lt h]
  · have hs := e₁.mpr h
    rcases Nat.lt_trichotomy (a % 1000000000) (b % 1000000000) with h' | h' | h'
    · refine ⟨.lt, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
      simp [zig_run, Zig.call, inst, hs, e₂, l₂, h', Nat.ne_of_lt h']
    · refine ⟨.eq, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
      simp [zig_run, Zig.call, inst, hs, e₂.mpr h']
    · refine ⟨.gt, ?_, by rw [decide_eq_true (by omega)]; rfl⟩
      simp [zig_run, Zig.call, inst, hs, e₂, l₂, g₂, h', Nat.ne_of_gt h', Nat.lt_asymm h']
  · refine ⟨.gt, ?_, by rw [decide_eq_true (by omega)]; rfl⟩
    simp [zig_run, Zig.call, inst, e₁, l₁, g₁, h, Nat.ne_of_gt h, Nat.lt_asymm h]

/-- `Instant.since` is the library's chain of checked operations. -/
theorem since_eq (a b : Nat) : time_Instant_since (inst a) (inst b) = Zig.Timer.since a b := by
  rw [time_Instant_since, inst, inst, Zig.Timer.since, Zig.Timer.sinceOf]
  -- a step that unfolds the literal does not end
  generalize (1000000000 : BitVec 64) = k
  -- the kernel's check of unrecorded `rfl` steps does not end either
  simp -implicitDefEqProofs only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
    monadLift_self, pure_bind, bind_assoc, map_bind, map_pure, bind_pure]

section
variable {q : Ptr} {b : BlockId} {A : Nat} {x y : BitVec 64}

/-- The load of a `timespec` from its block, after the stores of its two fields. -/
theorem load_ts {bs : Array Byte} (hs : bs.size = 16) (hq : q.block = some b) (h0 : q.off = 0)
    (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 16 .stack
        (writeBytes (writeBytes bs 0 (Enc.encode x)) 8 (Enc.encode y))) ⋆ bext b 16 .stack)
      (load Ts 8 q)
      (fun v => ⟪v = ⟨x, y⟩⟫ ⋆ (up (bytesAt q A 16 .stack
        (writeBytes (writeBytes bs 0 (Enc.encode x)) 8 (Enc.encode y))) ⋆ bext b 16 .stack)) := by
  rw [timespecBytes_all hs]
  have hs : Enc.size Ts ≤ (timespecBytes x y).size := by
    rw [timespecBytes_size]; decide
  exact .ofSeq (FTotalTriple.loadBlock hq (by decide) hs (by
    show Enc.decode ((timespecBytes x y).extract 0 16) = _
    rw [← timespecBytes_size x y, Array.extract_size, ← ts_encode]
    exact LawfulEnc.decode_encode _) (by simp [h0, hA])) (.load_block0 hs)

theorem union_offsets : errUnionOffsets (Enc.size time_Instant) (Enc.align time_Instant) = (16, 0) := by
  decide

/-- `Instant.now`'s result local with the "no error" code. -/
theorem now_setOk (hq : q.block = some b) (h0 : q.off = 0) (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 24 .stack (Array.replicate 24 Byte.undef)) ⋆ bext b 24 .stack)
      (errSetOk time_Instant 8 q) (fun r => ⟪r = q⟫ ⋆ (up (bytesAt q A 24 .stack
        (writeBytes (Array.replicate 24 Byte.undef) 16 (errBytes none))) ⋆ bext b 24 .stack)) := by
  have ha : (A + q.off.toNat + (errUnionOffsets (Enc.size time_Instant) (Enc.align time_Instant)).1) %
      Nat.min 8 2 = 0 := by
    rw [union_offsets, h0]; simp; omega
  have h := FTTotalTriple.ofSeq (FTotalTriple.errSetOk_block (α := time_Instant) (al := 8) (A := A)
    (S := 24) (K := .stack) (bs := Array.replicate 24 Byte.undef) hq ha (by decide) (by decide))
    (.errSetOk_block ha (by decide) (by decide))
  simp only [union_offsets, Int.natCast_zero, Ptr.add_zero] at h
  exact h

/-- The store of the reading in `Instant.now`'s result local. -/
theorem now_store {bs : Array Byte} (hs : bs.size = 24) (h0 : q.off = 0) (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 24 .stack bs)) (store 8 q (⟨x, y⟩ : Ts))
      (fun _ => up (bytesAt q A 24 .stack
        (writeBytes bs 0 (Enc.encode (⟨x, y⟩ : Ts))))) := by
  have he : (Enc.encode (⟨x, y⟩ : Ts)).size = 16 := by
    rw [ts_encode, timespecBytes_size]
  have h := FTTotalTriple.ofSeq (FTotalTriple.storeBytesAt (p := q) (A := A) (S := 24) (K := .stack)
    (al := 8) (bs := bs) (k := 0) (⟨x, y⟩ : Ts) (by decide) (by rw [he]; decide)
    (by rw [he, hs]; decide) (by simp [h0, hA]) (by decide))
    (.store_lawful (.bytesAt_add (k := 0) (by rw [hs]; decide)))
  simpa only [Ptr.add_zero, Int.toNat_zero] using h

/-- `Instant.now`'s result local with the reading. -/
theorem now_load {d : ErrorDomain} (hq : q.block = some b) (h0 : q.off = 0) (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 24 .stack (writeBytes (writeBytes (Array.replicate 24 Byte.undef) 16
        (errBytes none)) 0 (Enc.encode (⟨x, y⟩ : Ts)))) ⋆ bext b 24 .stack)
      (@load (Except ErrName time_Instant) (errorUnionEnc d inferInstance) 8 q)
      (fun v => ⟪v = .ok ⟨⟨x, y⟩⟩⟫ ⋆ (up (bytesAt q A 24 .stack (writeBytes (writeBytes
        (Array.replicate 24 Byte.undef) 16 (errBytes none)) 0
        (Enc.encode (⟨x, y⟩ : Ts)))) ⋆ bext b 24 .stack)) := by
  have h := FTotalTriple.loadBlock_setOk (α := time_Instant) (d := d) (y := ⟨⟨x, y⟩⟩) (al := 8) (A := A)
    (S := 24) (K := .stack) (bs := Array.replicate 24 Byte.undef) hq (by decide) (by simp [h0, hA])
  simp only [union_offsets, inst_encode_ts, ← ts_encode] at h
  refine .ofSeq h (@ThreadLocal.load_block0 _ _ _ _ _ _ _ _ (errorUnionEnc d inferInstance) ?_)
  have he : (Enc.encode (⟨x, y⟩ : Ts)).size = 16 := by
    rw [ts_encode, timespecBytes_size]
  have h1 := writeBytes_size (Array.replicate 24 Byte.undef) 16 (errBytes none) (by decide)
  rw [writeBytes_size _ _ _ (by rw [he, h1]; decide), h1]
  exact (by decide : errUnionSize (Enc.size time_Instant) (Enc.align time_Instant) ≤
    (Array.replicate 24 Byte.undef).size)

end

section
/-! The timer in a stack block: its bytes `Timer.bytes s p`. -/

variable {tp : Ptr} {b : BlockId} {A S s p : Nat}

/-- The pointer to `previous`. -/
theorem project_previous (hb : tp.block = some b) :
    FTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (ptrProject tp (·.add 16))
      (fun x => ⟪x = tp.add 16⟫ ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) :=
  FTotalTriple.ptrProject_bytesAt hb (by decide) (by rw [Zig.Timer.bytes_size]; decide)
    (by rw [Zig.Timer.bytes_size]; decide)

/-- The load of `previous`. -/
theorem load_previous (hal : (A + tp.off.toNat) % 8 = 0) :
    FTTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (load time_Instant 8 (tp.add 16))
      (fun x => ⟪x = inst p⟫ ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) :=
  .ofSeq (FTotalTriple.loadBytesAt (k := 16) (by decide) (by decide)
    (by rw [Zig.Timer.bytes_size]; decide)
    (by
      show Enc.decode ((Zig.Timer.bytes s p).extract 16 (16 + 16)) = _
      rw [Zig.Timer.bytes_previous]; exact inst_decode p) (by simp; omega))
    (.load (.bytesAt_add (k := 16) (by rw [Zig.Timer.bytes_size]; decide)))

/-- The load of `started`. -/
theorem load_started (hal : (A + tp.off.toNat) % 8 = 0) :
    FTTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (load time_Instant 8 tp)
      (fun x => ⟪x = inst s⟫ ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) := by
  have h := FTTotalTriple.ofSeq (FTotalTriple.loadBytesAt (T := time_Instant) (p := tp) (A := A) (S := S)
    (K := .stack) (al := 8) (bs := Zig.Timer.bytes s p) (k := 0) (v := inst s) (by decide) (by decide)
    (by rw [Zig.Timer.bytes_size]; decide)
    (by
      show Enc.decode ((Zig.Timer.bytes s p).extract 0 (0 + 16)) = _
      rw [Zig.Timer.bytes_started]; exact inst_decode s) (by simpa using hal))
    (.load (.bytesAt_add (k := 0) (by rw [Zig.Timer.bytes_size]; decide)))
  simpa only [Ptr.add_zero] using h

/-- The store of `previous`. -/
theorem store_previous {v : Nat} (hal : (A + tp.off.toNat) % 8 = 0) :
    FTTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (store 8 (tp.add 16) (inst v))
      (fun _ => up (bytesAt tp A S .stack (Zig.Timer.bytes s v))) := by
  have he : (Enc.encode (inst v)).size = 16 := by rw [inst_encode, Zig.Timer.instBytes_size]
  have h := FTTotalTriple.ofSeq (FTotalTriple.storeBytesAt (p := tp) (A := A) (S := S) (K := .stack)
    (al := 8) (bs := Zig.Timer.bytes s p) (k := 16) (inst v) (by decide) (by rw [he]; decide)
    (by rw [he, Zig.Timer.bytes_size]; decide) (by simp; omega) (by decide))
    (.store_lawful (.bytesAt_add (k := 16) (by rw [Zig.Timer.bytes_size]; decide)))
  have e : writeBytes (Zig.Timer.bytes s p) (16 : Int).toNat (Enc.encode (inst v)) =
      Zig.Timer.bytes s v := by
    rw [inst_encode]; exact Zig.Timer.bytes_setPrevious s p v
  rwa [e] at h

/-- `Instant.order` on two readings, the first one later, as a step. -/
theorem order_later {P : FAssn} {x y : Nat} (hx : x < timespecLimit) (hy : y < timespecLimit)
    (hxy : y < x) :
    FTotalTriple P (StateT.lift (time_Instant_order (inst x) (inst y)) : MemM math_Order)
      (fun o => ⟪o = math_Order.gt⟫ ⋆ P) := by
  obtain ⟨o, h, ho⟩ := order_gt hx hy
  exact Auto.result_step (post := (· = _))
    (fun _ => ⟨o, h, eq_of_beq (ho.trans (decide_eq_true hxy))⟩) trivial

/-- `Instant.order` on two readings, the first one not later, as a step. -/
theorem order_not_later {P : FAssn} {x y : Nat} (hx : x < timespecLimit) (hy : y < timespecLimit)
    (hxy : x ≤ y) :
    FTotalTriple P (StateT.lift (time_Instant_order (inst x) (inst y)) : MemM math_Order)
      (fun o => ⟪o ≠ math_Order.gt⟫ ⋆ P) := by
  obtain ⟨o, h, ho⟩ := order_gt hx hy
  exact Auto.result_step (post := (· ≠ _))
    (fun _ => ⟨o, h, ne_of_beq_false (ho.trans (decide_eq_false (Nat.not_lt.mpr hxy)))⟩) trivial

/-- `Instant.since` on two readings at most `2^64 - 10^9` nanoseconds apart, as a step. -/
theorem since_step {P : FAssn} {x y : Nat} (hyx : y ≤ x) (hx : x < timespecLimit)
    (hd : x - y ≤ 2 ^ 64 - 1000000000) :
    FTotalTriple P (StateT.lift (time_Instant_since (inst x) (inst y)) : MemM (BitVec 64))
      (fun r => ⟪r = BitVec.ofNat 64 (x - y)⟫ ⋆ P) :=
  Auto.result_step (post := (· = _))
    (fun _ => ⟨_, by rw [since_eq, Zig.Timer.since_eq hyx hx hd], rfl⟩) trivial

variable [Zig.Os.HasEnv] {n : Nat}

/-- **`posix.clock_gettime(clkId)`**: the next read of the clock. -/
theorem gettime_ct :
    CTriple (clockOwn n ⋆ plain) (posix_clock_gettime clkId)
      (fun r => ⟪r = .ok (inst (Zig.Os.HasEnv.env.clock clk n)).timestamp⟫ ⋆
        (clockOwn (n + 1) ⋆ plain)) := by
  unfold posix_clock_gettime
  fsym [errno_zero, load_ts, inst]

/-- **`Instant.now()`**: the next read of the clock. -/
theorem now_ct :
    CTriple (clockOwn n ⋆ plain) time_Instant_now
      (fun r => ⟪r = .ok (inst (Zig.Os.HasEnv.env.clock clk n))⟫ ⋆ (clockOwn (n + 1) ⋆ plain)) := by
  unfold time_Instant_now
  fsym [gettime_ct, now_setOk, now_store, now_load, inst]

/-- **`Timer.start()`**: both fields are the next read of the clock. -/
theorem start_ct :
    CTriple (clockOwn n ⋆ plain) time_Timer_start
      (fun r => ⟪r = .ok ⟨inst (Zig.Os.HasEnv.env.clock clk n), inst (Zig.Os.HasEnv.env.clock clk n)⟩⟫ ⋆
        (clockOwn (n + 1) ⋆ plain)) := by
  unfold time_Timer_start
  fsym [now_ct]

/-- **`Timer.sample(tp)`**: the later of the next read of the clock and `previous`, which is `previous`
after it. -/
theorem sample_ct (hb : tp.block = some b) (hal : (A + tp.off.toNat) % 8 = 0) (hp : p < timespecLimit)
    (hv : Zig.Os.HasEnv.env.clock clk n < timespecLimit) :
    CTriple ((clockOwn n ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) ⋆ plain) (time_Timer_sample tp)
      (fun r => ⟪r = inst (max p (Zig.Os.HasEnv.env.clock clk n))⟫ ⋆ ((clockOwn (n + 1) ⋆
        up (bytesAt tp A S .stack (Zig.Timer.bytes s (max p (Zig.Os.HasEnv.env.clock clk n))))) ⋆ plain)) := by
  unfold time_Timer_sample
  rcases Nat.lt_or_ge p (Zig.Os.HasEnv.env.clock clk n) with h | h
  · rw [Nat.max_eq_right (Nat.le_of_lt h)]
    fsym [now_ct, project_previous hb, load_previous hal, store_previous hal, order_later hv hp h]
  · rw [Nat.max_eq_left h]
    fsym [now_ct, project_previous hb, load_previous hal, store_previous hal, order_not_later hv hp h]

/-- **`Timer.read(tp)`**: the nanoseconds from `started` to the later of the next read of the clock and
`previous`. -/
theorem read_ct (hb : tp.block = some b) (hal : (A + tp.off.toNat) % 8 = 0) (hp : p < timespecLimit)
    (hv : Zig.Os.HasEnv.env.clock clk n < timespecLimit) (hsp : s ≤ p)
    (hd : max p (Zig.Os.HasEnv.env.clock clk n) - s ≤ 2 ^ 64 - 1000000000) :
    CTriple ((clockOwn n ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) ⋆ plain) (time_Timer_read tp)
      (fun r => ⟪r = BitVec.ofNat 64 (max p (Zig.Os.HasEnv.env.clock clk n) - s)⟫ ⋆ ((clockOwn (n + 1) ⋆
        up (bytesAt tp A S .stack (Zig.Timer.bytes s (max p (Zig.Os.HasEnv.env.clock clk n))))) ⋆ plain)) := by
  unfold time_Timer_read
  fsym [sample_ct hb hal hp hv, load_started hal,
    since_step (Nat.le_trans hsp (Nat.le_max_left _ _)) (Nat.max_lt.mpr ⟨hp, hv⟩) hd]

/-- `std.time.Timer` in this program (`TimerCode`). -/
def timerCode : TimerCode Tgt Zig.Os.HasEnv.env where
  clock := clk
  T := time_Timer
  start := time_Timer_start
  read := time_Timer_read
  start_ct V hv := by
    refine CTriple.pre (P := FAssn.ex fun n => ⟪∀ i, n ≤ i → V clk (Zig.Os.HasEnv.env.clock clk i)⟫ ⋆
      (clockOwn n ⋆ plain)) ?_ fun r h => ?_
    · refine CTriple.ex fun n => CTriple.lift fun hn => (start_ct (n := n)).post fun x r h => ?_
      obtain ⟨rfl, r₁, r₂, hd, rfl, hc, hpl⟩ := sep_lift.mp h
      refine ⟨r₁, r₂, hd, rfl, ⟨_, sep_lift.mpr ⟨⟨⟨hn n (Nat.le_refl n), hv.clock_lt clk n⟩, _, rfl,
        timer_encode _ _⟩, n + 1, sep_lift.mpr ⟨fun i hi => hn i (by omega), hc⟩⟩⟩, hpl⟩
    · obtain ⟨r₁, r₂, hd, rfl, ⟨n, hc⟩, hpl⟩ := h
      obtain ⟨hn, hc⟩ := sep_lift.mp hc
      exact ⟨n, sep_lift.mpr ⟨hn, r₁, r₂, hd, rfl, hc, hpl⟩⟩
  read_ct V hv hV := by
    intro tp b A S s p hb hal hs hp hsp
    refine CTriple.pre (P := FAssn.ex fun n => ⟪∀ i, n ≤ i → V clk (Zig.Os.HasEnv.env.clock clk i)⟫ ⋆
      ((clockOwn n ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) ⋆ plain)) ?_ fun r h => ?_
    · refine CTriple.ex fun n => CTriple.lift fun hn => ?_
      have hr : Reading V clk (max p (Zig.Os.HasEnv.env.clock clk n)) := by
        rcases Nat.le_total p (Zig.Os.HasEnv.env.clock clk n) with h | h
        · rw [Nat.max_eq_right h]; exact ⟨hn n (Nat.le_refl n), hv.clock_lt clk n⟩
        · rw [Nat.max_eq_left h]; exact hp
      refine (read_ct hb hal hp.2 (hv.clock_lt clk n) hsp (by
        have := hV _ _ hs.1 hr.1; omega)).post fun x r h => ?_
      obtain ⟨rfl, r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, hB⟩, hpl⟩ := sep_lift.mp h
      exact ⟨_, r₂, hd, rfl, ⟨_, sep_lift.mpr ⟨⟨hr, Nat.le_max_left _ _, rfl⟩, r₃, r₄, hd', rfl,
        ⟨n + 1, sep_lift.mpr ⟨fun i hi => hn i (by omega), hc⟩⟩, hB⟩⟩, hpl⟩
    · obtain ⟨r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, ⟨n, hc⟩, hB⟩, hpl⟩ := h
      obtain ⟨hn, hc⟩ := sep_lift.mp hc
      exact ⟨n, sep_lift.mpr ⟨hn, _, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, hB⟩, hpl⟩⟩

end
-- END case instances

end Timer

end Threadsync.CaseContracts.V0_14_1.H_6c696e7578

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_14_1.H_6c696e75782d61617263683634

namespace Timer

-- BEGIN case instances from linux
/-- `posix.timespec` of the target. -/
abbrev Ts := os_linux_timespec__struct_1

/-- The clock that `Instant.now` reads on the target: `CLOCK.BOOTTIME`. -/
abbrev clk : Clock := .boot

/-- Its id. -/
abbrev clkId := os_linux_clockid_t.BOOTTIME

/-- The errno of the result `0` is `SUCCESS`, as a step. -/
theorem errno_zero {P : FAssn} :
    FTotalTriple P (StateT.lift (posix_errno__anon_c57b4435c781 0) : MemM os_linux_E__enum_1)
      (fun r => ⟪r = os_linux_E__enum_1.SUCCESS⟫ ⋆ P) :=
  Auto.result_step (post := (· = _)) (fun _ => ⟨_, rfl, rfl⟩) trivial
-- END case instances

-- BEGIN case instances from common
/-- The `Instant` at `v` nanoseconds. -/
def inst (v : Nat) : time_Instant :=
  ⟨⟨secOf v, nsecOf v⟩⟩

instance : LawfulEnc Ts :=
  Enc.record_lawful (by exact ⟨inferInstance, (inferInstance : LawfulEnc (BitVec 64))⟩) (by decide)
    fun _ => rfl

instance : LawfulEnc time_Instant :=
  Enc.record_lawful (inferInstance : LawfulEnc Ts) (by decide) fun _ => rfl

/-- The bytes of a `timespec`. -/
theorem ts_encode (x y : BitVec 64) :
    Enc.encode (⟨x, y⟩ : Ts) = timespecBytes x y := by
  rw [Enc.record_encode]
  simp only [Enc.Parts.parts, fields_eq, List.foldl, writePart]
  exact timespecBytes_all (by simp) x y

theorem inst_encode_ts (x y : BitVec 64) :
    Enc.encode (⟨⟨x, y⟩⟩ : time_Instant) = timespecBytes x y := by
  rw [Enc.record_encode]
  simp only [Enc.Parts.parts, fields_eq, List.foldl, writePart]
  rw [ts_encode, writeBytes_all (by simp [timespecBytes_size])]

theorem inst_encode (v : Nat) : Enc.encode (inst v) = Zig.Timer.instBytes v := inst_encode_ts _ _

theorem inst_decode (v : Nat) :
    (Enc.decode (Zig.Timer.instBytes v) : Result time_Instant) = pure (inst v) := by
  rw [← inst_encode]; exact LawfulEnc.decode_encode _

theorem timer_encode (s p : Nat) :
    Enc.encode (⟨inst s, inst p⟩ : time_Timer) = Zig.Timer.bytes s p := by
  have hi : ∀ v, (Enc.encode (inst v)).size = 16 := fun v => by
    rw [inst_encode, Zig.Timer.instBytes_size]
  rw [Enc.record_encode]
  simp only [Enc.Parts.parts, fields_eq, List.foldl, writePart]
  have e := writeBytes_append (a := Array.replicate 32 Byte.undef) (o := 0)
    (cs := Enc.encode (inst s)) (ds := Enc.encode (inst p)) (by rw [hi, hi]; simp)
  rw [hi, Nat.zero_add] at e
  rw [e, writeBytes_all (by simp [hi]), inst_encode, inst_encode]
  rfl

/-- `Instant.order` is `gt` exactly for a later reading. -/
theorem order_gt {a b : Nat} (ha : a < timespecLimit) (hb : b < timespecLimit) :
    ∃ o, time_Instant_order (inst a) (inst b) = pure o ∧ (o == math_Order.gt) = decide (b < a) := by
  obtain ⟨⟨e₁, l₁, g₁⟩, e₂, l₂, g₂⟩ := Zig.Timer.cmp_fields ha hb
  rcases Nat.lt_trichotomy (a / 1000000000) (b / 1000000000) with h | h | h
  · refine ⟨.lt, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
    simp [zig_run, Zig.call, inst, e₁, l₁, h, Nat.ne_of_lt h]
  · have hs := e₁.mpr h
    rcases Nat.lt_trichotomy (a % 1000000000) (b % 1000000000) with h' | h' | h'
    · refine ⟨.lt, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
      simp [zig_run, Zig.call, inst, hs, e₂, l₂, h', Nat.ne_of_lt h']
    · refine ⟨.eq, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
      simp [zig_run, Zig.call, inst, hs, e₂.mpr h']
    · refine ⟨.gt, ?_, by rw [decide_eq_true (by omega)]; rfl⟩
      simp [zig_run, Zig.call, inst, hs, e₂, l₂, g₂, h', Nat.ne_of_gt h', Nat.lt_asymm h']
  · refine ⟨.gt, ?_, by rw [decide_eq_true (by omega)]; rfl⟩
    simp [zig_run, Zig.call, inst, e₁, l₁, g₁, h, Nat.ne_of_gt h, Nat.lt_asymm h]

/-- `Instant.since` is the library's chain of checked operations. -/
theorem since_eq (a b : Nat) : time_Instant_since (inst a) (inst b) = Zig.Timer.since a b := by
  rw [time_Instant_since, inst, inst, Zig.Timer.since, Zig.Timer.sinceOf]
  -- a step that unfolds the literal does not end
  generalize (1000000000 : BitVec 64) = k
  -- the kernel's check of unrecorded `rfl` steps does not end either
  simp -implicitDefEqProofs only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
    monadLift_self, pure_bind, bind_assoc, map_bind, map_pure, bind_pure]

section
variable {q : Ptr} {b : BlockId} {A : Nat} {x y : BitVec 64}

/-- The load of a `timespec` from its block, after the stores of its two fields. -/
theorem load_ts {bs : Array Byte} (hs : bs.size = 16) (hq : q.block = some b) (h0 : q.off = 0)
    (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 16 .stack
        (writeBytes (writeBytes bs 0 (Enc.encode x)) 8 (Enc.encode y))) ⋆ bext b 16 .stack)
      (load Ts 8 q)
      (fun v => ⟪v = ⟨x, y⟩⟫ ⋆ (up (bytesAt q A 16 .stack
        (writeBytes (writeBytes bs 0 (Enc.encode x)) 8 (Enc.encode y))) ⋆ bext b 16 .stack)) := by
  rw [timespecBytes_all hs]
  have hs : Enc.size Ts ≤ (timespecBytes x y).size := by
    rw [timespecBytes_size]; decide
  exact .ofSeq (FTotalTriple.loadBlock hq (by decide) hs (by
    show Enc.decode ((timespecBytes x y).extract 0 16) = _
    rw [← timespecBytes_size x y, Array.extract_size, ← ts_encode]
    exact LawfulEnc.decode_encode _) (by simp [h0, hA])) (.load_block0 hs)

theorem union_offsets : errUnionOffsets (Enc.size time_Instant) (Enc.align time_Instant) = (16, 0) := by
  decide

/-- `Instant.now`'s result local with the "no error" code. -/
theorem now_setOk (hq : q.block = some b) (h0 : q.off = 0) (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 24 .stack (Array.replicate 24 Byte.undef)) ⋆ bext b 24 .stack)
      (errSetOk time_Instant 8 q) (fun r => ⟪r = q⟫ ⋆ (up (bytesAt q A 24 .stack
        (writeBytes (Array.replicate 24 Byte.undef) 16 (errBytes none))) ⋆ bext b 24 .stack)) := by
  have ha : (A + q.off.toNat + (errUnionOffsets (Enc.size time_Instant) (Enc.align time_Instant)).1) %
      Nat.min 8 2 = 0 := by
    rw [union_offsets, h0]; simp; omega
  have h := FTTotalTriple.ofSeq (FTotalTriple.errSetOk_block (α := time_Instant) (al := 8) (A := A)
    (S := 24) (K := .stack) (bs := Array.replicate 24 Byte.undef) hq ha (by decide) (by decide))
    (.errSetOk_block ha (by decide) (by decide))
  simp only [union_offsets, Int.natCast_zero, Ptr.add_zero] at h
  exact h

/-- The store of the reading in `Instant.now`'s result local. -/
theorem now_store {bs : Array Byte} (hs : bs.size = 24) (h0 : q.off = 0) (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 24 .stack bs)) (store 8 q (⟨x, y⟩ : Ts))
      (fun _ => up (bytesAt q A 24 .stack
        (writeBytes bs 0 (Enc.encode (⟨x, y⟩ : Ts))))) := by
  have he : (Enc.encode (⟨x, y⟩ : Ts)).size = 16 := by
    rw [ts_encode, timespecBytes_size]
  have h := FTTotalTriple.ofSeq (FTotalTriple.storeBytesAt (p := q) (A := A) (S := 24) (K := .stack)
    (al := 8) (bs := bs) (k := 0) (⟨x, y⟩ : Ts) (by decide) (by rw [he]; decide)
    (by rw [he, hs]; decide) (by simp [h0, hA]) (by decide))
    (.store_lawful (.bytesAt_add (k := 0) (by rw [hs]; decide)))
  simpa only [Ptr.add_zero, Int.toNat_zero] using h

/-- `Instant.now`'s result local with the reading. -/
theorem now_load {d : ErrorDomain} (hq : q.block = some b) (h0 : q.off = 0) (hA : A % 8 = 0) :
    FTTotalTriple (up (bytesAt q A 24 .stack (writeBytes (writeBytes (Array.replicate 24 Byte.undef) 16
        (errBytes none)) 0 (Enc.encode (⟨x, y⟩ : Ts)))) ⋆ bext b 24 .stack)
      (@load (Except ErrName time_Instant) (errorUnionEnc d inferInstance) 8 q)
      (fun v => ⟪v = .ok ⟨⟨x, y⟩⟩⟫ ⋆ (up (bytesAt q A 24 .stack (writeBytes (writeBytes
        (Array.replicate 24 Byte.undef) 16 (errBytes none)) 0
        (Enc.encode (⟨x, y⟩ : Ts)))) ⋆ bext b 24 .stack)) := by
  have h := FTotalTriple.loadBlock_setOk (α := time_Instant) (d := d) (y := ⟨⟨x, y⟩⟩) (al := 8) (A := A)
    (S := 24) (K := .stack) (bs := Array.replicate 24 Byte.undef) hq (by decide) (by simp [h0, hA])
  simp only [union_offsets, inst_encode_ts, ← ts_encode] at h
  refine .ofSeq h (@ThreadLocal.load_block0 _ _ _ _ _ _ _ _ (errorUnionEnc d inferInstance) ?_)
  have he : (Enc.encode (⟨x, y⟩ : Ts)).size = 16 := by
    rw [ts_encode, timespecBytes_size]
  have h1 := writeBytes_size (Array.replicate 24 Byte.undef) 16 (errBytes none) (by decide)
  rw [writeBytes_size _ _ _ (by rw [he, h1]; decide), h1]
  exact (by decide : errUnionSize (Enc.size time_Instant) (Enc.align time_Instant) ≤
    (Array.replicate 24 Byte.undef).size)

end

section
/-! The timer in a stack block: its bytes `Timer.bytes s p`. -/

variable {tp : Ptr} {b : BlockId} {A S s p : Nat}

/-- The pointer to `previous`. -/
theorem project_previous (hb : tp.block = some b) :
    FTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (ptrProject tp (·.add 16))
      (fun x => ⟪x = tp.add 16⟫ ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) :=
  FTotalTriple.ptrProject_bytesAt hb (by decide) (by rw [Zig.Timer.bytes_size]; decide)
    (by rw [Zig.Timer.bytes_size]; decide)

/-- The load of `previous`. -/
theorem load_previous (hal : (A + tp.off.toNat) % 8 = 0) :
    FTTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (load time_Instant 8 (tp.add 16))
      (fun x => ⟪x = inst p⟫ ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) :=
  .ofSeq (FTotalTriple.loadBytesAt (k := 16) (by decide) (by decide)
    (by rw [Zig.Timer.bytes_size]; decide)
    (by
      show Enc.decode ((Zig.Timer.bytes s p).extract 16 (16 + 16)) = _
      rw [Zig.Timer.bytes_previous]; exact inst_decode p) (by simp; omega))
    (.load (.bytesAt_add (k := 16) (by rw [Zig.Timer.bytes_size]; decide)))

/-- The load of `started`. -/
theorem load_started (hal : (A + tp.off.toNat) % 8 = 0) :
    FTTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (load time_Instant 8 tp)
      (fun x => ⟪x = inst s⟫ ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) := by
  have h := FTTotalTriple.ofSeq (FTotalTriple.loadBytesAt (T := time_Instant) (p := tp) (A := A) (S := S)
    (K := .stack) (al := 8) (bs := Zig.Timer.bytes s p) (k := 0) (v := inst s) (by decide) (by decide)
    (by rw [Zig.Timer.bytes_size]; decide)
    (by
      show Enc.decode ((Zig.Timer.bytes s p).extract 0 (0 + 16)) = _
      rw [Zig.Timer.bytes_started]; exact inst_decode s) (by simpa using hal))
    (.load (.bytesAt_add (k := 0) (by rw [Zig.Timer.bytes_size]; decide)))
  simpa only [Ptr.add_zero] using h

/-- The store of `previous`. -/
theorem store_previous {v : Nat} (hal : (A + tp.off.toNat) % 8 = 0) :
    FTTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (store 8 (tp.add 16) (inst v))
      (fun _ => up (bytesAt tp A S .stack (Zig.Timer.bytes s v))) := by
  have he : (Enc.encode (inst v)).size = 16 := by rw [inst_encode, Zig.Timer.instBytes_size]
  have h := FTTotalTriple.ofSeq (FTotalTriple.storeBytesAt (p := tp) (A := A) (S := S) (K := .stack)
    (al := 8) (bs := Zig.Timer.bytes s p) (k := 16) (inst v) (by decide) (by rw [he]; decide)
    (by rw [he, Zig.Timer.bytes_size]; decide) (by simp; omega) (by decide))
    (.store_lawful (.bytesAt_add (k := 16) (by rw [Zig.Timer.bytes_size]; decide)))
  have e : writeBytes (Zig.Timer.bytes s p) (16 : Int).toNat (Enc.encode (inst v)) =
      Zig.Timer.bytes s v := by
    rw [inst_encode]; exact Zig.Timer.bytes_setPrevious s p v
  rwa [e] at h

/-- `Instant.order` on two readings, the first one later, as a step. -/
theorem order_later {P : FAssn} {x y : Nat} (hx : x < timespecLimit) (hy : y < timespecLimit)
    (hxy : y < x) :
    FTotalTriple P (StateT.lift (time_Instant_order (inst x) (inst y)) : MemM math_Order)
      (fun o => ⟪o = math_Order.gt⟫ ⋆ P) := by
  obtain ⟨o, h, ho⟩ := order_gt hx hy
  exact Auto.result_step (post := (· = _))
    (fun _ => ⟨o, h, eq_of_beq (ho.trans (decide_eq_true hxy))⟩) trivial

/-- `Instant.order` on two readings, the first one not later, as a step. -/
theorem order_not_later {P : FAssn} {x y : Nat} (hx : x < timespecLimit) (hy : y < timespecLimit)
    (hxy : x ≤ y) :
    FTotalTriple P (StateT.lift (time_Instant_order (inst x) (inst y)) : MemM math_Order)
      (fun o => ⟪o ≠ math_Order.gt⟫ ⋆ P) := by
  obtain ⟨o, h, ho⟩ := order_gt hx hy
  exact Auto.result_step (post := (· ≠ _))
    (fun _ => ⟨o, h, ne_of_beq_false (ho.trans (decide_eq_false (Nat.not_lt.mpr hxy)))⟩) trivial

/-- `Instant.since` on two readings at most `2^64 - 10^9` nanoseconds apart, as a step. -/
theorem since_step {P : FAssn} {x y : Nat} (hyx : y ≤ x) (hx : x < timespecLimit)
    (hd : x - y ≤ 2 ^ 64 - 1000000000) :
    FTotalTriple P (StateT.lift (time_Instant_since (inst x) (inst y)) : MemM (BitVec 64))
      (fun r => ⟪r = BitVec.ofNat 64 (x - y)⟫ ⋆ P) :=
  Auto.result_step (post := (· = _))
    (fun _ => ⟨_, by rw [since_eq, Zig.Timer.since_eq hyx hx hd], rfl⟩) trivial

variable [Zig.Os.HasEnv] {n : Nat}

/-- **`posix.clock_gettime(clkId)`**: the next read of the clock. -/
theorem gettime_ct :
    CTriple (clockOwn n ⋆ plain) (posix_clock_gettime clkId)
      (fun r => ⟪r = .ok (inst (Zig.Os.HasEnv.env.clock clk n)).timestamp⟫ ⋆
        (clockOwn (n + 1) ⋆ plain)) := by
  unfold posix_clock_gettime
  fsym [errno_zero, load_ts, inst]

/-- **`Instant.now()`**: the next read of the clock. -/
theorem now_ct :
    CTriple (clockOwn n ⋆ plain) time_Instant_now
      (fun r => ⟪r = .ok (inst (Zig.Os.HasEnv.env.clock clk n))⟫ ⋆ (clockOwn (n + 1) ⋆ plain)) := by
  unfold time_Instant_now
  fsym [gettime_ct, now_setOk, now_store, now_load, inst]

/-- **`Timer.start()`**: both fields are the next read of the clock. -/
theorem start_ct :
    CTriple (clockOwn n ⋆ plain) time_Timer_start
      (fun r => ⟪r = .ok ⟨inst (Zig.Os.HasEnv.env.clock clk n), inst (Zig.Os.HasEnv.env.clock clk n)⟩⟫ ⋆
        (clockOwn (n + 1) ⋆ plain)) := by
  unfold time_Timer_start
  fsym [now_ct]

/-- **`Timer.sample(tp)`**: the later of the next read of the clock and `previous`, which is `previous`
after it. -/
theorem sample_ct (hb : tp.block = some b) (hal : (A + tp.off.toNat) % 8 = 0) (hp : p < timespecLimit)
    (hv : Zig.Os.HasEnv.env.clock clk n < timespecLimit) :
    CTriple ((clockOwn n ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) ⋆ plain) (time_Timer_sample tp)
      (fun r => ⟪r = inst (max p (Zig.Os.HasEnv.env.clock clk n))⟫ ⋆ ((clockOwn (n + 1) ⋆
        up (bytesAt tp A S .stack (Zig.Timer.bytes s (max p (Zig.Os.HasEnv.env.clock clk n))))) ⋆ plain)) := by
  unfold time_Timer_sample
  rcases Nat.lt_or_ge p (Zig.Os.HasEnv.env.clock clk n) with h | h
  · rw [Nat.max_eq_right (Nat.le_of_lt h)]
    fsym [now_ct, project_previous hb, load_previous hal, store_previous hal, order_later hv hp h]
  · rw [Nat.max_eq_left h]
    fsym [now_ct, project_previous hb, load_previous hal, store_previous hal, order_not_later hv hp h]

/-- **`Timer.read(tp)`**: the nanoseconds from `started` to the later of the next read of the clock and
`previous`. -/
theorem read_ct (hb : tp.block = some b) (hal : (A + tp.off.toNat) % 8 = 0) (hp : p < timespecLimit)
    (hv : Zig.Os.HasEnv.env.clock clk n < timespecLimit) (hsp : s ≤ p)
    (hd : max p (Zig.Os.HasEnv.env.clock clk n) - s ≤ 2 ^ 64 - 1000000000) :
    CTriple ((clockOwn n ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) ⋆ plain) (time_Timer_read tp)
      (fun r => ⟪r = BitVec.ofNat 64 (max p (Zig.Os.HasEnv.env.clock clk n) - s)⟫ ⋆ ((clockOwn (n + 1) ⋆
        up (bytesAt tp A S .stack (Zig.Timer.bytes s (max p (Zig.Os.HasEnv.env.clock clk n))))) ⋆ plain)) := by
  unfold time_Timer_read
  fsym [sample_ct hb hal hp hv, load_started hal,
    since_step (Nat.le_trans hsp (Nat.le_max_left _ _)) (Nat.max_lt.mpr ⟨hp, hv⟩) hd]

/-- `std.time.Timer` in this program (`TimerCode`). -/
def timerCode : TimerCode Tgt Zig.Os.HasEnv.env where
  clock := clk
  T := time_Timer
  start := time_Timer_start
  read := time_Timer_read
  start_ct V hv := by
    refine CTriple.pre (P := FAssn.ex fun n => ⟪∀ i, n ≤ i → V clk (Zig.Os.HasEnv.env.clock clk i)⟫ ⋆
      (clockOwn n ⋆ plain)) ?_ fun r h => ?_
    · refine CTriple.ex fun n => CTriple.lift fun hn => (start_ct (n := n)).post fun x r h => ?_
      obtain ⟨rfl, r₁, r₂, hd, rfl, hc, hpl⟩ := sep_lift.mp h
      refine ⟨r₁, r₂, hd, rfl, ⟨_, sep_lift.mpr ⟨⟨⟨hn n (Nat.le_refl n), hv.clock_lt clk n⟩, _, rfl,
        timer_encode _ _⟩, n + 1, sep_lift.mpr ⟨fun i hi => hn i (by omega), hc⟩⟩⟩, hpl⟩
    · obtain ⟨r₁, r₂, hd, rfl, ⟨n, hc⟩, hpl⟩ := h
      obtain ⟨hn, hc⟩ := sep_lift.mp hc
      exact ⟨n, sep_lift.mpr ⟨hn, r₁, r₂, hd, rfl, hc, hpl⟩⟩
  read_ct V hv hV := by
    intro tp b A S s p hb hal hs hp hsp
    refine CTriple.pre (P := FAssn.ex fun n => ⟪∀ i, n ≤ i → V clk (Zig.Os.HasEnv.env.clock clk i)⟫ ⋆
      ((clockOwn n ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) ⋆ plain)) ?_ fun r h => ?_
    · refine CTriple.ex fun n => CTriple.lift fun hn => ?_
      have hr : Reading V clk (max p (Zig.Os.HasEnv.env.clock clk n)) := by
        rcases Nat.le_total p (Zig.Os.HasEnv.env.clock clk n) with h | h
        · rw [Nat.max_eq_right h]; exact ⟨hn n (Nat.le_refl n), hv.clock_lt clk n⟩
        · rw [Nat.max_eq_left h]; exact hp
      refine (read_ct hb hal hp.2 (hv.clock_lt clk n) hsp (by
        have := hV _ _ hs.1 hr.1; omega)).post fun x r h => ?_
      obtain ⟨rfl, r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, hB⟩, hpl⟩ := sep_lift.mp h
      exact ⟨_, r₂, hd, rfl, ⟨_, sep_lift.mpr ⟨⟨hr, Nat.le_max_left _ _, rfl⟩, r₃, r₄, hd', rfl,
        ⟨n + 1, sep_lift.mpr ⟨fun i hi => hn i (by omega), hc⟩⟩, hB⟩⟩, hpl⟩
    · obtain ⟨r₁, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, ⟨n, hc⟩, hB⟩, hpl⟩ := h
      obtain ⟨hn, hc⟩ := sep_lift.mp hc
      exact ⟨n, sep_lift.mpr ⟨hn, _, r₂, hd, rfl, ⟨r₃, r₄, hd', rfl, hc, hB⟩, hpl⟩⟩

end
-- END case instances

end Timer

end Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634
