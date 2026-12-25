import ZigLean.Sep.Os.EnvClock
import ZigLean.Sep.Os.OsFutexTimed
import ZigLean.Sep.Core.Room
import ZigLean.Sep.Fsym.AutoRules

/-!
# `std.time.Timer` (Zig 0.14.1 and 0.15.2)

`Timer.start` reads the monotonic clock and keeps the reading twice, as `started` and `previous`.
`Timer.read` reads the clock again, keeps the larger of the reading and `previous` in `previous`, and
returns the nanoseconds from `started` to it (`Instant.since`).

`TimerCode` is that code in a program's generated code, with its two contracts (`CTriple`) on the state
of the clock (`clockIn env V k`, premise OSK-01): the thread that has the state is the only one that
reads clocks, and from the next read on the clock's readings lie in the range `V k`
(`clockReadIn`'s `V`, for the OS clocks `Os.Clock`).

**The hypothesis `Os.ElapsedFits V k`.** `Instant.since` computes the elapsed nanoseconds in a `u64`
with checked arithmetic, and the clock model bounds a reading only by the largest `timespec`
(`Os.timespecLimit`, about `2^93` nanoseconds; `Os.Env.ClockLt`, part of OSK-01). So `Timer.read` can
panic with a clock that OSK-01 allows, one that reads `0` and then `2^64` (`since_overflow`; about 584
years apart). `read_ct` therefore takes
`Os.ElapsedFits V k`: two readings in `V k` are at most `2^64 - 10^9` nanoseconds apart. Premise OSK-03
(`Os.Env.ClockFits`) gives it: the readings of a clock that does not go back lie in the range
`Os.FitsU64` (`Os.Env.ClockFits.reading`), and that range has the property (`Os.ElapsedFits.fitsU64`).
-/

namespace Zig

open FAssn Conc

namespace Os

/-- **The elapsed time of clock `k` fits in a `u64`** (module doc): of two readings in the range `V k`,
one is at most `2^64 - 10^9` nanoseconds above the other. -/
def ElapsedFits (V : Clock → Int → Prop) (k : Clock) : Prop :=
  ∀ a b, V k a → V k b → b - a ≤ 2 ^ 64 - 1000000000

/-- The readings that premise OSK-03 allows (`Env.ClockFits`). -/
def FitsU64 (_ : Clock) (v : Int) : Prop := 0 ≤ v ∧ v ≤ 2 ^ 64 - 1000000000

theorem ElapsedFits.fitsU64 (k : Clock) : ElapsedFits FitsU64 k :=
  fun a b ⟨ha, _⟩ ⟨_, hb⟩ => by omega

/-- Under premise OSK-03 each reading of a clock that does not go back is in the range `FitsU64`. -/
theorem Env.ClockFits.reading {env : Os.Env} (h : env.ClockFits) {k : Clock} (hk : k.monotone = true)
    (i : Nat) : FitsU64 k (env.clock k i) :=
  ⟨Int.natCast_nonneg _, by have := h k hk i; omega⟩

/-- **The state of the clock** for the one thread that reads it: from the next read on, the readings
of clock `k` lie in the range `V k`. -/
def clockIn (env : Os.Env) (V : Clock → Int → Prop) (k : Clock) : FAssn :=
  ex fun n => ⟪∀ i, n ≤ i → V k (env.clock k i)⟫ ⋆ clockOwn n

/-- A reading of clock `k` in the range `V k`, in nanoseconds; it is a `timespec`. -/
def Reading (V : Clock → Int → Prop) (k : Clock) (v : Nat) : Prop := V k v ∧ v < timespecLimit

end Os

open Os

namespace Timer

/-- The bytes of an `Instant` at `v` nanoseconds: its `timespec`. -/
def instBytes (v : Nat) : Array Byte :=
  timespecBytes (secOf v) (nsecOf v)

/-- The bytes of a `Timer`: `started`, then `previous`. -/
def bytes (s p : Nat) : Array Byte := instBytes s ++ instBytes p

theorem instBytes_size (v : Nat) : (instBytes v).size = 16 := timespecBytes_size _ _

theorem bytes_size (s p : Nat) : (bytes s p).size = 32 := by
  rw [bytes, Array.size_append, instBytes_size, instBytes_size]

theorem bytes_started (s p : Nat) : (bytes s p).extract 0 (0 + 16) = instBytes s := by
  rw [bytes, Array.extract_append, instBytes_size,
    Array.extract_eq_self_of_le (by rw [instBytes_size]; decide),
    Array.extract_eq_empty_of_le (by rw [instBytes_size]; decide), Array.append_empty]

theorem bytes_previous (s p : Nat) : (bytes s p).extract 16 (16 + 16) = instBytes p := by
  rw [bytes, Array.extract_append, instBytes_size,
    Array.extract_eq_empty_of_le (by rw [instBytes_size]; decide), Array.empty_append]
  exact Array.extract_eq_self_of_le (by rw [instBytes_size]; decide)

/-- The store of `previous`. -/
theorem bytes_setPrevious (s p v : Nat) : writeBytes (bytes s p) 16 (instBytes v) = bytes s v := by
  rw [writeBytes_eq, instBytes_size, bytes_size, ← Nat.zero_add 16, bytes_started,
    Array.extract_eq_empty_of_le (by rw [bytes_size]; decide), Array.append_empty, bytes]

/-! ## `Instant.order` and `Instant.since` -/

/-- The signed comparisons of two `isize`s that are not negative are those of their numbers. -/
theorem cmp {x y : Nat} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) :
    (BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y) ∧
      Zig.lt true (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) ∧
      Zig.gt true (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (y < x) := by
  have ht : ∀ {z : Nat}, z < 2 ^ 63 → (BitVec.ofNat 64 z).toNat = z := fun h => by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hi : ∀ {z : Nat}, z < 2 ^ 63 → (BitVec.ofNat 64 z).toInt = z := fun h => by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [ht h]; omega), ht h]
  refine ⟨?_, ?_, ?_⟩
  · rw [← BitVec.toNat_inj, ht hx, ht hy]
  · simp [Zig.lt, BitVec.slt, hi hx, hi hy]
  · simp [Zig.gt, Zig.lt, BitVec.slt, hi hx, hi hy]

/-- The order of two readings in the fields of their `timespec`s. -/
theorem cmp_fields {a b : Nat} (ha : a < timespecLimit) (hb : b < timespecLimit) :
    ((secOf a = secOf b ↔ a / 1000000000 = b / 1000000000) ∧
      Zig.lt true (secOf a) (secOf b) = decide (a / 1000000000 < b / 1000000000) ∧
      Zig.gt true (secOf a) (secOf b) = decide (b / 1000000000 < a / 1000000000)) ∧
    (nsecOf a = nsecOf b ↔ a % 1000000000 = b % 1000000000) ∧
      Zig.lt true (nsecOf a) (nsecOf b) = decide (a % 1000000000 < b % 1000000000) ∧
      Zig.gt true (nsecOf a) (nsecOf b) = decide (b % 1000000000 < a % 1000000000) := by
  unfold timespecLimit at ha hb
  unfold secOf nsecOf
  exact ⟨cmp (by omega) (by omega), cmp (by omega) (by omega)⟩

/-- `Instant.since` on the fields of its two `timespec`s: the generated chain of checked operations. -/
def sinceOf (s₁ n₁ s₀ n₀ : BitVec 64) : Result (BitVec 64) := do
  let d ← Zig.sub true s₁ s₀
  let d ← Zig.intCast true false 64 d
  let d ← Zig.mul false d (1000000000 : BitVec 64)
  let a ← Zig.intCast true false 32 n₁
  let a ← Zig.intCast false false 64 a (safe := false)
  let e ← Zig.add false d a
  let b ← Zig.intCast true false 32 n₀
  let b ← Zig.intCast false false 64 b (safe := false)
  Zig.sub false e b

/-- `since` on the seconds and nanoseconds of two readings. -/
def since (v s : Nat) : Result (BitVec 64) :=
  sinceOf (secOf v) (nsecOf v) (secOf s) (nsecOf s)

/-- A cast of a value that fits: the same number. -/
theorem intCast_nat {n m v : Nat} {s₁ safe : Bool} (h₁ : 2 * v < 2 ^ n) (h₂ : v < 2 ^ m) :
    Zig.intCast s₁ false m (BitVec.ofNat n v) safe = pure (BitVec.ofNat m v) := by
  have hv : Zig.val s₁ (BitVec.ofNat n v) = v := by
    have ht : (BitVec.ofNat n v).toNat = v := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    cases s₁
    · simp [Zig.val, ht]
    · simp only [Zig.val, ↓reduceIte]
      rw [BitVec.toInt_eq_toNat_of_lt (by rw [ht]; exact h₁), ht]
  have h₂' : (v : Int) ≤ 2 ^ m - 1 := by
    have : ((2 ^ m : Nat) : Int) = 2 ^ m := by norm_cast
    omega
  unfold Zig.intCast
  simp only [hv, Zig.intLo_unsigned, Zig.intHi_unsigned, h₂', Int.natCast_nonneg, and_self,
    ↓reduceIte, BitVec.ofInt_natCast]

/-- **The nanoseconds from `s` to `v`**, for readings at most `2^64 - 10^9` apart. -/
theorem since_eq {v s : Nat} (hsv : s ≤ v) (hv : v < timespecLimit) (hd : v - s ≤ 2 ^ 64 - 1000000000) :
    since v s = pure (BitVec.ofNat 64 (v - s)) := by
  unfold timespecLimit at hv
  have hq : s / 1000000000 ≤ v / 1000000000 := Nat.div_le_div_right hsv
  have e1 : Zig.sub true (BitVec.ofNat 64 (v / 1000000000)) (BitVec.ofNat 64 (s / 1000000000)) =
      pure (BitVec.ofNat 64 (v / 1000000000 - s / 1000000000)) := by
    have h : (BitVec.ofNat 64 (v / 1000000000)).ssubOverflow (BitVec.ofNat 64 (s / 1000000000)) =
        false := by
      have hx : (BitVec.ofNat 64 (v / 1000000000)).toInt = (v / 1000000000 : Nat) := by
        rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
      have hy : (BitVec.ofNat 64 (s / 1000000000)).toInt = (s / 1000000000 : Nat) := by
        rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
      unfold BitVec.ssubOverflow
      rw [hx, hy]
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    unfold Zig.sub
    simp only [h, ↓reduceIte, Bool.false_eq_true]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]; omega
  have e2 : ∀ a b : Nat, a * b < 2 ^ 64 → a < 2 ^ 64 → b < 2 ^ 64 →
      Zig.mul false (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = pure (BitVec.ofNat 64 (a * b)) := by
    intro a b h ha hb
    rw [Auto.mul_ok (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb]; exact h), BitVec.ofNat_mul]
  have e3 : ∀ a b : Nat, a + b < 2 ^ 64 →
      Zig.add false (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = pure (BitVec.ofNat 64 (a + b)) := by
    intro a b h
    rw [Auto.add_ok (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega), BitVec.ofNat_add]
  have e4 : ∀ a b : Nat, b ≤ a → a < 2 ^ 64 →
      Zig.sub false (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = pure (BitVec.ofNat 64 (a - b)) := by
    intro a b h ha
    rw [Auto.sub_ok (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]; omega
  unfold since sinceOf secOf nsecOf
  rw [e1]
  simp only [pure_bind]
  rw [intCast_nat (by omega) (by omega)]
  simp only [pure_bind]
  rw [show (1000000000 : BitVec 64) = BitVec.ofNat 64 1000000000 from rfl,
    e2 _ _ (by omega) (by omega) (by omega)]
  simp only [pure_bind]
  rw [intCast_nat (by omega) (by omega)]
  simp only [pure_bind]
  rw [intCast_nat (by omega) (by omega)]
  simp only [pure_bind]
  rw [e3 _ _ (by omega)]
  simp only [pure_bind]
  rw [intCast_nat (by omega) (by omega)]
  simp only [pure_bind]
  rw [intCast_nat (by omega) (by omega)]
  simp only [pure_bind]
  rw [e4 _ _ (by omega) (by omega)]
  congr 2
  omega

/-- **The hypothesis `ElapsedFits` is needed**: `Instant.since` panics on the readings `0` and
`2^64`. -/
theorem since_overflow : since (2 ^ 64) 0 = throw .overflow := by
  unfold since secOf nsecOf
  rfl

/-- The readings `0` and then `2^64` for good: monotone, and below the largest `timespec`. -/
def overflowClock (env : Os.Env) : Os.Env := { env with clock := fun _ i => if i = 0 then 0 else 2 ^ 64 }

/-- That clock meets what premise OSK-01 says of every clock (`Env.ClockMono`, `Env.ClockLt`), so OSK-01
does not exclude the panic of `since_overflow`. -/
theorem overflowClock_osk (env : Os.Env) :
    (overflowClock env).ClockMono ∧ (overflowClock env).ClockLt :=
  ⟨fun _ _ i j hij => by simp only [overflowClock]; split <;> split <;> omega,
    fun _ i => by simp only [overflowClock, timespecLimit]; split <;> decide⟩

/-- Premise OSK-03 excludes it. -/
theorem overflowClock_not_fits (env : Os.Env) : ¬ (overflowClock env).ClockFits :=
  fun h => absurd (h .boot rfl 1) (by simp [overflowClock])

/-- A clock that counts up to 1000 and stays there. -/
def steadyClock (env : Os.Env) : Os.Env := { env with clock := fun _ i => Nat.min i 1000 }

/-- **The premises on the clocks hold together**: `steadyClock` meets OSK-01 and OSK-03. -/
theorem steadyClock_osk (env : Os.Env) :
    (steadyClock env).ClockMono ∧ (steadyClock env).ClockLt ∧ (steadyClock env).ClockFits :=
  ⟨fun _ _ i j hij => by simp only [steadyClock, Nat.min_def]; split <;> split <;> omega,
    fun _ i => Nat.lt_of_le_of_lt (Nat.min_le_right i 1000) (by decide),
    fun _ _ i => Nat.le_trans (Nat.min_le_right i 1000) (by decide)⟩

end Timer

/-- **`std.time.Timer` in a program's generated code** (module doc): `start` and `read`, and their
contracts for every range `V` of the clock. -/
structure TimerCode (Tgt : Type) (env : Os.Env) where
  /-- The clock that `Instant.now` reads on this target. -/
  clock : Clock
  /-- `Timer`. -/
  T : Type
  [enc : Enc T]
  start : ConcM Tgt (Except ErrName T)
  read : Ptr → ConcM Tgt (BitVec 64)
  /-- **`Timer.start()`**: a timer that started at a reading `s` of the clock. -/
  start_ct : ∀ V, env.ClockLt → CTriple (clockIn env V clock ⋆ plain) start
    (fun r => (ex fun s => ⟪Reading V clock s ∧ ∃ t, r = .ok t ∧ Enc.encode t = Timer.bytes s s⟫ ⋆
      clockIn env V clock) ⋆ plain)
  /-- **`Timer.read(tp)`** on a timer in a stack block: the nanoseconds from `started` to a reading `v`
  that is not below `previous`, which becomes `previous`. -/
  read_ct : ∀ V, env.ClockLt → ElapsedFits V clock → ∀ {tp : Ptr} {b : BlockId} {A S s p : Nat},
    tp.block = some b → (A + tp.off.toNat) % 8 = 0 → Reading V clock s → Reading V clock p → s ≤ p →
    CTriple ((clockIn env V clock ⋆ up (bytesAt tp A S .stack (Timer.bytes s p))) ⋆ plain) (read tp)
      (fun x => (ex fun v => ⟪Reading V clock v ∧ p ≤ v ∧ x = BitVec.ofNat 64 (v - s)⟫ ⋆
        (clockIn env V clock ⋆ up (bytesAt tp A S .stack (Timer.bytes s v)))) ⋆ plain)

attribute [instance] TimerCode.enc

end Zig
