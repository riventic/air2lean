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
  Enc.record_lawful (Enc.record_lawful (by exact ⟨inferInstance, inferInstance⟩) (by decide)
    fun _ => rfl) (by decide) fun _ => rfl

theorem inst_encode (v : Nat) : Enc.encode (inst v) = Zig.Timer.instBytes v := by
  have hs : ∀ w : BitVec 64, (Enc.encode w).size = 8 := fun w => LawfulEnc.size_encode w
  simp only [inst, Enc.record_encode, Enc.Parts.parts, fields_eq, List.foldl, writePart]
  rw [timespecBytes_all (by simp), writeBytes_all (by simp [timespecBytes_size])]
  rfl

theorem inst_decode (v : Nat) :
    (Enc.decode (Zig.Timer.instBytes v) : Result time_Instant) = pure (inst v) := by
  rw [← inst_encode]; exact LawfulEnc.decode_encode _

/-- `Instant.order` is `gt` exactly for a later reading. -/
theorem order_gt {a b : Nat} (ha : a < timespecLimit) (hb : b < timespecLimit) :
    ∃ o, time_Instant_order (inst a) (inst b) = pure o ∧ (o == math_Order.gt) = decide (b < a) := by
  unfold timespecLimit at ha hb
  obtain ⟨e₁, l₁, g₁⟩ := Zig.Timer.cmp (x := a / 1000000000) (y := b / 1000000000) (by omega) (by omega)
  obtain ⟨e₂, l₂, g₂⟩ := Zig.Timer.cmp (x := a % 1000000000) (y := b % 1000000000) (by omega) (by omega)
  rcases Nat.lt_trichotomy (a / 1000000000) (b / 1000000000) with h | h | h
  · refine ⟨.lt, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
    rw [decide_eq_false (by omega)] at e₁; rw [decide_eq_true h] at l₁
    simp [zig_run, inst, e₁, l₁]; rfl
  · rw [decide_eq_true h] at e₁
    rcases Nat.lt_trichotomy (a % 1000000000) (b % 1000000000) with h' | h' | h'
    · refine ⟨.lt, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
      rw [decide_eq_false (by omega)] at e₂; rw [decide_eq_true h'] at l₂
      simp [zig_run, inst, e₁, e₂, l₂]; rfl
    · refine ⟨.eq, ?_, by rw [decide_eq_false (by omega)]; rfl⟩
      rw [decide_eq_true h'] at e₂
      simp [zig_run, inst, e₁, e₂]; rfl
    · refine ⟨.gt, ?_, by rw [decide_eq_true (by omega)]; rfl⟩
      rw [decide_eq_false (by omega)] at e₂ l₂; rw [decide_eq_true h'] at g₂
      simp [zig_run, inst, e₁, e₂, l₂, g₂]; rfl
  · refine ⟨.gt, ?_, by rw [decide_eq_true (by omega)]; rfl⟩
    rw [decide_eq_false (by omega)] at e₁ l₁; rw [decide_eq_true h] at g₁
    simp [zig_run, inst, e₁, l₁, g₁]; rfl

/-- `Instant.since` is the library's chain of checked operations. -/
theorem since_eq (a b : Nat) : time_Instant_since (inst a) (inst b) = Zig.Timer.since a b := by
  simp [zig_run, inst, Zig.Timer.since, Zig.Timer.sinceOf]

section
variable [Zig.Os.HasEnv] {n : Nat}

set_option trace.fsym true in
/-- **`Instant.now()`**: the next read of the clock. -/
theorem now_ct :
    CTriple (clockOwn n ⋆ plain) time_Instant_now
      (fun r => ⟪r = .ok (inst (Zig.Os.HasEnv.env.clock .boot n))⟫ ⋆ (clockOwn (n + 1) ⋆ plain)) := by
  unfold time_Instant_now
  fsym [posix_clock_gettime]

/-- **`Timer.start()`**: both fields are the next read of the clock. -/
theorem start_ct :
    CTriple (clockOwn n ⋆ plain) time_Timer_start
      (fun r => ⟪r = .ok ⟨inst (Zig.Os.HasEnv.env.clock .boot n), inst (Zig.Os.HasEnv.env.clock .boot n)⟩⟫ ⋆
        (clockOwn (n + 1) ⋆ plain)) := by
  unfold time_Timer_start
  fsym [now_ct]

end
-- END case instances

end Timer

end Threadsync
