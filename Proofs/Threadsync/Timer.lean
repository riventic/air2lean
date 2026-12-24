import Proofs.Threadsync.Gen
import ZigLean.Sep.Std.ThreadTimer
import ZigLean.Sep.Fsym.Auto

/-!
# `std.time.Timer` in this program's translation

`Timer.start` and `Timer.read` of the generated code meet `TimerCode`'s contracts
(`ZigLean/Sep/Std/ThreadTimer.lean`), down to the OS row `clock_gettime` (premise OSK-01): the walk of
`posix.clock_gettime`, `Instant.now`, `Timer.start`, `Timer.sample` and `Timer.read` by `fsym`, and
the pure `Instant.order` and `Instant.since` on the readings' nanoseconds. The instances for the other
profiles are in `Proofs/Threadsync/TimerCases.lean`.
-/

open Zig Zig.Conc Zig.FAssn Zig.Os

namespace Threadsync

namespace Timer

-- BEGIN case instances source linux
/-- The `Instant` at `v` nanoseconds. -/
def inst (v : Nat) : time_Instant :=
  ⟨⟨BitVec.ofNat 64 (v / 1000000000), BitVec.ofNat 64 (v % 1000000000)⟩⟩

instance : LawfulEnc time_Instant :=
  Enc.record_lawful (Enc.record_lawful
    (by exact ⟨inferInstance, (inferInstance : LawfulEnc (BitVec 64))⟩) (by decide)
    fun _ => rfl) (by decide) fun _ => rfl

theorem inst_encode (v : Nat) : Enc.encode (inst v) = Zig.Timer.instBytes v := by
  have hs : ∀ w : BitVec 64, (Enc.encode w).size = 8 := fun w => LawfulEnc.size_encode w
  simp only [inst, Enc.record_encode, Enc.Parts.parts, fields_eq, List.foldl, writePart]
  rw [timespecBytes_all (by simp), writeBytes_all (by simp [timespecBytes_size])]
  rfl

theorem inst_decode (v : Nat) :
    (Enc.decode (Zig.Timer.instBytes v) : Result time_Instant) = pure (inst v) := by
  rw [← inst_encode]; exact LawfulEnc.decode_encode _

theorem timer_encode (s p : Nat) :
    Enc.encode (⟨inst s, inst p⟩ : time_Timer) = Zig.Timer.bytes s p := by
  have hi : ∀ v, (Enc.encode (inst v)).size = 16 := fun v => by
    rw [inst_encode, Zig.Timer.instBytes_size]
  simp only [Enc.record_encode, Enc.Parts.parts, fields_eq, List.foldl, writePart]
  have e := writeBytes_append (a := Array.replicate 32 Byte.undef) (o := 0)
    (cs := Enc.encode (inst s)) (ds := Enc.encode (inst p)) (by rw [hi, hi]; simp)
  rw [hi] at e
  rw [e, writeBytes_all (by simp [hi]), inst_encode, inst_encode]
  rfl

/-- `Instant.order` is `gt` exactly for a later reading. -/
theorem order_gt {a b : Nat} (ha : a < timespecLimit) (hb : b < timespecLimit) :
    ∃ o, time_Instant_order (inst a) (inst b) = pure o ∧ (o == math_Order.gt) = decide (b < a) := by
  unfold timespecLimit at ha hb
  obtain ⟨e₁, l₁, g₁⟩ := Zig.Timer.cmp (x := a / 1000000000) (y := b / 1000000000) (by omega) (by omega)
  obtain ⟨e₂, l₂, g₂⟩ := Zig.Timer.cmp (x := a % 1000000000) (y := b % 1000000000) (by omega) (by omega)
  rcases Nat.lt_trichotomy (a / 1000000000) (b / 1000000000) with h | h | h
  · refine ⟨.lt, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
    simp [zig_run, Zig.call, inst, e₁, l₁, h, Nat.ne_of_lt h]
  · rcases Nat.lt_trichotomy (a % 1000000000) (b % 1000000000) with h' | h' | h'
    · refine ⟨.lt, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
      simp [zig_run, Zig.call, inst, h, e₂, l₂, h', Nat.ne_of_lt h']
    · refine ⟨.eq, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
      simp [zig_run, Zig.call, inst, h, h']
    · refine ⟨.gt, ?_, by rw [decide_eq_true (by omega)]; rfl⟩
      simp [zig_run, Zig.call, inst, h, e₂, l₂, g₂, h', Nat.ne_of_gt h', Nat.lt_asymm h']
  · refine ⟨.gt, ?_, by rw [decide_eq_true (by omega)]; rfl⟩
    simp [zig_run, Zig.call, inst, e₁, l₁, g₁, h, Nat.ne_of_gt h, Nat.lt_asymm h]

/-- `Instant.since` is the library's chain of checked operations. -/
theorem since_eq (a b : Nat) : time_Instant_since (inst a) (inst b) = Zig.Timer.since a b := by
  simp [zig_run, inst, Zig.Timer.since, Zig.Timer.sinceOf]

/-- A pure function with a known result, as a step. -/
theorem pure_step {P : FAssn} {α : Type} {x : Result α} {v : α} (h : x = pure v) :
    FTotalTriple P (StateT.lift x : MemM α) (fun r => ⟪r = v⟫ ⋆ P) := by
  subst h
  exact (FTotalTriple.ret (Q := fun r => ⟪r = v⟫ ⋆ P) v).pre fun _ hp => sep_lift.mpr ⟨rfl, hp⟩

/-- The errno of the result `0` is `SUCCESS`. -/
theorem errno_zero : posix_errno__anon_c57b4435c781 0 = pure os_linux_E__enum_1.SUCCESS := rfl

section
variable [Zig.Os.HasEnv] {n : Nat}

/-- **`posix.clock_gettime(BOOTTIME)`**: the next read of the clock. -/
theorem gettime_ct :
    CTriple (clockOwn n ⋆ plain) (posix_clock_gettime os_linux_clockid_t.BOOTTIME)
      (fun r => ⟪r = .ok (inst (Zig.Os.HasEnv.env.clock .boot n)).timestamp⟫ ⋆
        (clockOwn (n + 1) ⋆ plain)) := by
  unfold posix_clock_gettime
  fsym [CTriple.linux_clock_gettime (clk := os_linux_clockid_t.BOOTTIME.toBits) (k := .boot) rfl,
    pure_step errno_zero]

/-- **`Instant.now()`**: the next read of the clock. -/
theorem now_ct :
    CTriple (clockOwn n ⋆ plain) time_Instant_now
      (fun r => ⟪r = .ok (inst (Zig.Os.HasEnv.env.clock .boot n))⟫ ⋆ (clockOwn (n + 1) ⋆ plain)) := by
  unfold time_Instant_now
  fsym [gettime_ct]

/-- **`Timer.start()`**: both fields are the next read of the clock. -/
theorem start_ct :
    CTriple (clockOwn n ⋆ plain) time_Timer_start
      (fun r => ⟪r = .ok ⟨inst (Zig.Os.HasEnv.env.clock .boot n), inst (Zig.Os.HasEnv.env.clock .boot n)⟩⟫ ⋆
        (clockOwn (n + 1) ⋆ plain)) := by
  unfold time_Timer_start
  fsym [now_ct]

/-! The timer in a stack block: its bytes `Timer.bytes s p`. -/

variable {tp : Ptr} {b : BlockId} {A S s p : Nat}

/-- The load of `previous`. -/
theorem load_previous (hal : (A + tp.off.toNat) % 8 = 0) :
    FTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (load time_Instant 8 (tp.add 16))
      (fun x => ⟪x = inst p⟫ ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) :=
  FTotalTriple.loadBytesAt (k := 16) (by decide) (by decide)
    (by rw [Zig.Timer.bytes_size]; decide)
    (by
      show Enc.decode ((Zig.Timer.bytes s p).extract 16 (16 + 16)) = _
      rw [Zig.Timer.bytes_previous]; exact inst_decode p) (by simp; omega)

/-- The load of `started`. -/
theorem load_started (hal : (A + tp.off.toNat) % 8 = 0) :
    FTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (load time_Instant 8 tp)
      (fun x => ⟪x = inst s⟫ ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) := by
  have h := FTotalTriple.loadBytesAt (T := time_Instant) (p := tp) (A := A) (S := S) (K := .stack)
    (al := 8) (bs := Zig.Timer.bytes s p) (k := 0) (v := inst s) (by decide) (by decide)
    (by rw [Zig.Timer.bytes_size]; decide)
    (by
      show Enc.decode ((Zig.Timer.bytes s p).extract 0 (0 + 16)) = _
      rw [Zig.Timer.bytes_started]; exact inst_decode s) (by simpa using hal)
  simpa only [Ptr.add_zero] using h

/-- The store of `previous`. -/
theorem store_previous {v : Nat} (hal : (A + tp.off.toNat) % 8 = 0) :
    FTotalTriple (up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) (store 8 (tp.add 16) (inst v))
      (fun _ => up (bytesAt tp A S .stack (Zig.Timer.bytes s v))) := by
  have he : (Enc.encode (inst v)).size = 16 := by rw [inst_encode, Zig.Timer.instBytes_size]
  have h := FTotalTriple.storeBytesAt (p := tp) (A := A) (S := S) (K := .stack) (al := 8)
    (bs := Zig.Timer.bytes s p) (k := 16) (inst v) (by decide) (by rw [he]; decide)
    (by rw [he, Zig.Timer.bytes_size]; decide) (by simp; omega) (by decide)
  have e : writeBytes (Zig.Timer.bytes s p) (16 : Int).toNat (Enc.encode (inst v)) =
      Zig.Timer.bytes s v := by
    rw [inst_encode]; exact Zig.Timer.bytes_setPrevious s p v
  rwa [e] at h

/-- `Instant.order` on two readings, as a step. -/
theorem order_step {P : FAssn} {x y : Nat} (hx : x < timespecLimit) (hy : y < timespecLimit) :
    FTotalTriple P (StateT.lift (time_Instant_order (inst x) (inst y)) : MemM math_Order)
      (fun o => ⟪(o == math_Order.gt) = decide (y < x)⟫ ⋆ P) := by
  obtain ⟨o, h, ho⟩ := order_gt hx hy
  rw [h]
  exact (FTotalTriple.ret (Q := fun o => ⟪(o == math_Order.gt) = decide (y < x)⟫ ⋆ P) o).pre
    fun _ hp => sep_lift.mpr ⟨ho, hp⟩

/-- `Instant.since` on two readings at most `2^64 - 10^9` nanoseconds apart, as a step. -/
theorem since_step {P : FAssn} {x y : Nat} (hyx : y ≤ x) (hx : x < timespecLimit)
    (hd : x - y ≤ 2 ^ 64 - 1000000000) :
    FTotalTriple P (StateT.lift (time_Instant_since (inst x) (inst y)) : MemM (BitVec 64))
      (fun r => ⟪r = BitVec.ofNat 64 (x - y)⟫ ⋆ P) := by
  rw [since_eq, Zig.Timer.since_eq hyx hx hd]
  exact (FTotalTriple.ret (Q := fun r => ⟪r = BitVec.ofNat 64 (x - y)⟫ ⋆ P) _).pre
    fun _ hp => sep_lift.mpr ⟨rfl, hp⟩

/-- **`Timer.sample(tp)`**: the later of the next read of the clock and `previous`, which is `previous`
after it. -/
theorem sample_ct (hb : tp.block = some b) (hal : (A + tp.off.toNat) % 8 = 0) (hp : p < timespecLimit)
    (hv : Zig.Os.HasEnv.env.clock .boot n < timespecLimit) :
    CTriple ((clockOwn n ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) ⋆ plain) (time_Timer_sample tp)
      (fun r => ⟪r = inst (max p (Zig.Os.HasEnv.env.clock .boot n))⟫ ⋆ ((clockOwn (n + 1) ⋆
        up (bytesAt tp A S .stack (Zig.Timer.bytes s (max p (Zig.Os.HasEnv.env.clock .boot n))))) ⋆ plain)) := by
  have hsz := Zig.Timer.bytes_size
  unfold time_Timer_sample
  rcases Nat.lt_or_ge p (Zig.Os.HasEnv.env.clock .boot n) with h | h
  · rw [Nat.max_eq_right (Nat.le_of_lt h)]
    fsym [now_ct, load_previous hal, store_previous hal, order_step hv hp, hsz]
  · rw [Nat.max_eq_left h]
    fsym [now_ct, load_previous hal, store_previous hal, order_step hv hp, hsz]

/-- **`Timer.read(tp)`**: the nanoseconds from `started` to the later of the next read of the clock and
`previous`. -/
theorem read_ct (hb : tp.block = some b) (hal : (A + tp.off.toNat) % 8 = 0) (hp : p < timespecLimit)
    (hv : Zig.Os.HasEnv.env.clock .boot n < timespecLimit) (hsp : s ≤ p)
    (hd : max p (Zig.Os.HasEnv.env.clock .boot n) - s ≤ 2 ^ 64 - 1000000000) :
    CTriple ((clockOwn n ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) ⋆ plain) (time_Timer_read tp)
      (fun r => ⟪r = BitVec.ofNat 64 (max p (Zig.Os.HasEnv.env.clock .boot n) - s)⟫ ⋆ ((clockOwn (n + 1) ⋆
        up (bytesAt tp A S .stack (Zig.Timer.bytes s (max p (Zig.Os.HasEnv.env.clock .boot n))))) ⋆ plain)) := by
  unfold time_Timer_read
  fsym [sample_ct hb hal hp hv, load_started hal,
    since_step (Nat.le_trans hsp (Nat.le_max_left _ _)) (Nat.max_lt.mpr ⟨hp, hv⟩) hd]

/-- `std.time.Timer` in this program (`TimerCode`). -/
def timerCode : TimerCode Tgt Zig.Os.HasEnv.env where
  clock := .boot
  T := time_Timer
  start := time_Timer_start
  read := time_Timer_read
  start_ct V hv := by
    refine CTriple.pre (P := FAssn.ex fun n => ⟪∀ i, n ≤ i → V .boot (Zig.Os.HasEnv.env.clock .boot i)⟫ ⋆
      (clockOwn n ⋆ plain)) ?_ fun r h => ?_
    · refine CTriple.ex fun n => CTriple.lift fun hn => (start_ct (n := n)).post fun x r h => ?_
      obtain ⟨rfl, r₁, r₂, hd, rfl, hc, hpl⟩ := sep_lift.mp h
      refine ⟨r₁, r₂, hd, rfl, ⟨_, sep_lift.mpr ⟨⟨⟨hn n (Nat.le_refl n), hv.clock_lt .boot n⟩, _, rfl,
        timer_encode _ _⟩, n + 1, sep_lift.mpr ⟨fun i hi => hn i (by omega), hc⟩⟩⟩, hpl⟩
    · obtain ⟨r₁, r₂, hd, rfl, ⟨n, hc⟩, hpl⟩ := h
      obtain ⟨hn, hc⟩ := sep_lift.mp hc
      exact ⟨n, sep_lift.mpr ⟨hn, r₁, r₂, hd, rfl, hc, hpl⟩⟩
  read_ct V hv hV := by
    intro tp b A S s p hb hal hs hp hsp
    refine CTriple.pre (P := FAssn.ex fun n => ⟪∀ i, n ≤ i → V .boot (Zig.Os.HasEnv.env.clock .boot i)⟫ ⋆
      ((clockOwn n ⋆ up (bytesAt tp A S .stack (Zig.Timer.bytes s p))) ⋆ plain)) ?_ fun r h => ?_
    · refine CTriple.ex fun n => CTriple.lift fun hn => ?_
      have hr : Reading V .boot (max p (Zig.Os.HasEnv.env.clock .boot n)) := by
        rcases Nat.le_total p (Zig.Os.HasEnv.env.clock .boot n) with h | h
        · rw [Nat.max_eq_right h]; exact ⟨hn n (Nat.le_refl n), hv.clock_lt .boot n⟩
        · rw [Nat.max_eq_left h]; exact hp
      refine (read_ct hb hal hp.2 (hv.clock_lt .boot n) hsp (by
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

end Threadsync
