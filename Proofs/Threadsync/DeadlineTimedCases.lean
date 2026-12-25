import Proofs.Threadsync.DeadlineInitCases
import Proofs.Threadsync.TimerCases
import ZigLean.Sep.Std.ThreadDeadline

/-! `Thread.Futex.Deadline` with a timeout for every Threadsync golden profile, from the text of
`Proofs/Threadsync/DeadlineTimed.lean`. -/

open Zig Zig.Conc

namespace Threadsync.CaseContracts.V0_15_2.H_6c696e7578

open Threadsync.Gen.V0_15_2.H_6c696e7578

-- BEGIN case instances
/-- `math.sub(u64, a, b)` returns: the difference or `error.Overflow`. -/
theorem math_sub_cases (a b : BitVec 64) : ∃ r, math_sub__anon_85a035d52c51 a b = pure r := by
  cases h : a.usubOverflow b
  · exact ⟨.ok (a - b), by simp [zig_run, Zig.subWithOverflow, h]⟩
  · exact ⟨.error "Overflow", by simp [zig_run, Zig.subWithOverflow, h]⟩

/-- `Deadline.init`'s fresh local. -/
theorem dinit_undef : Bytes.setUndef Thread_Futex_Deadline (Bytes.undef Thread_Futex_Deadline) 0 =
    Array.replicate 48 Byte.undef := by
  decide +kernel

/-- `Thread.Futex.Deadline` with a timeout in this program (`ThreadDeadlineCode`). -/
def deadlineCode [Zig.Os.HasEnv] : ThreadDeadlineCode Tgt Zig.Os.HasEnv.env where
  toThreadFutexCode := futexCode
  TF := Futex.futexTimed
  TM := Timer.timerCode
  dinit_some := ⟨_, fun d => by
      show Thread_Futex_Deadline_init (some d) = time_Timer_start >>= _
      unfold Thread_Futex_Deadline_init
      simp only [fsym_norm, StateT.run'_eq, StateT.run_bind, pure_bind, bind_assoc, StateT.run_modify,
        StateT.run_get, StateT.run_pure, map_bind, dinit_undef, Bytes.set,
        ThreadDeadline.init_timeout (Array.size_replicate ..), Option.isSome_some, ↓reduceIte]
      rfl, fun d x => by
      rfl⟩
  dwait_some := ⟨_, _, _, fun _ _ _ => by
      show Thread_Futex_Deadline_wait _ _ _ = _
      simp only [Thread_Futex_Deadline_wait, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl,
    fun _ _ d v => by
      obtain ⟨r, h⟩ := math_sub_cases d v
      simp only [h]
      cases r <;> exact ⟨_, rfl⟩, fun _ => by rfl⟩

-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e7578
namespace Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_15_2.H_6c696e75782d61617263683634

-- BEGIN case instances
/-- `math.sub(u64, a, b)` returns: the difference or `error.Overflow`. -/
theorem math_sub_cases (a b : BitVec 64) : ∃ r, math_sub__anon_85a035d52c51 a b = pure r := by
  cases h : a.usubOverflow b
  · exact ⟨.ok (a - b), by simp [zig_run, Zig.subWithOverflow, h]⟩
  · exact ⟨.error "Overflow", by simp [zig_run, Zig.subWithOverflow, h]⟩

/-- `Deadline.init`'s fresh local. -/
theorem dinit_undef : Bytes.setUndef Thread_Futex_Deadline (Bytes.undef Thread_Futex_Deadline) 0 =
    Array.replicate 48 Byte.undef := by
  decide +kernel

/-- `Thread.Futex.Deadline` with a timeout in this program (`ThreadDeadlineCode`). -/
def deadlineCode [Zig.Os.HasEnv] : ThreadDeadlineCode Tgt Zig.Os.HasEnv.env where
  toThreadFutexCode := futexCode
  TF := Futex.futexTimed
  TM := Timer.timerCode
  dinit_some := ⟨_, fun d => by
      show Thread_Futex_Deadline_init (some d) = time_Timer_start >>= _
      unfold Thread_Futex_Deadline_init
      simp only [fsym_norm, StateT.run'_eq, StateT.run_bind, pure_bind, bind_assoc, StateT.run_modify,
        StateT.run_get, StateT.run_pure, map_bind, dinit_undef, Bytes.set,
        ThreadDeadline.init_timeout (Array.size_replicate ..), Option.isSome_some, ↓reduceIte]
      rfl, fun d x => by
      rfl⟩
  dwait_some := ⟨_, _, _, fun _ _ _ => by
      show Thread_Futex_Deadline_wait _ _ _ = _
      simp only [Thread_Futex_Deadline_wait, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl,
    fun _ _ d v => by
      obtain ⟨r, h⟩ := math_sub_cases d v
      simp only [h]
      cases r <;> exact ⟨_, rfl⟩, fun _ => by rfl⟩

-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_6c696e75782d61617263683634

namespace Threadsync.CaseContracts.V0_15_2.H_64617277696e

open Threadsync.Gen.V0_15_2.H_64617277696e

-- BEGIN case instances
/-- `math.sub(u64, a, b)` returns: the difference or `error.Overflow`. -/
theorem math_sub_cases (a b : BitVec 64) : ∃ r, math_sub__anon_85a035d52c51 a b = pure r := by
  cases h : a.usubOverflow b
  · exact ⟨.ok (a - b), by simp [zig_run, Zig.subWithOverflow, h]⟩
  · exact ⟨.error "Overflow", by simp [zig_run, Zig.subWithOverflow, h]⟩

/-- `Deadline.init`'s fresh local. -/
theorem dinit_undef : Bytes.setUndef Thread_Futex_Deadline (Bytes.undef Thread_Futex_Deadline) 0 =
    Array.replicate 48 Byte.undef := by
  decide +kernel

/-- `Thread.Futex.Deadline` with a timeout in this program (`ThreadDeadlineCode`). -/
def deadlineCode [Zig.Os.HasEnv] : ThreadDeadlineCode Tgt Zig.Os.HasEnv.env where
  toThreadFutexCode := futexCode
  TF := Futex.futexTimed
  TM := Timer.timerCode
  dinit_some := ⟨_, fun d => by
      show Thread_Futex_Deadline_init (some d) = time_Timer_start >>= _
      unfold Thread_Futex_Deadline_init
      simp only [fsym_norm, StateT.run'_eq, StateT.run_bind, pure_bind, bind_assoc, StateT.run_modify,
        StateT.run_get, StateT.run_pure, map_bind, dinit_undef, Bytes.set,
        ThreadDeadline.init_timeout (Array.size_replicate ..), Option.isSome_some, ↓reduceIte]
      rfl, fun d x => by
      rfl⟩
  dwait_some := ⟨_, _, _, fun _ _ _ => by
      show Thread_Futex_Deadline_wait _ _ _ = _
      simp only [Thread_Futex_Deadline_wait, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl,
    fun _ _ d v => by
      obtain ⟨r, h⟩ := math_sub_cases d v
      simp only [h]
      cases r <;> exact ⟨_, rfl⟩, fun _ => by rfl⟩

-- END case instances

end Threadsync.CaseContracts.V0_15_2.H_64617277696e


namespace Threadsync.CaseContracts.V0_14_1.H_6c696e7578

open Threadsync.Gen.V0_14_1.H_6c696e7578

-- BEGIN case instances
/-- `math.sub(u64, a, b)` returns: the difference or `error.Overflow`. -/
theorem math_sub_cases (a b : BitVec 64) : ∃ r, math_sub__anon_85a035d52c51 a b = pure r := by
  cases h : a.usubOverflow b
  · exact ⟨.ok (a - b), by simp [zig_run, Zig.subWithOverflow, h]⟩
  · exact ⟨.error "Overflow", by simp [zig_run, Zig.subWithOverflow, h]⟩

/-- `Deadline.init`'s fresh local. -/
theorem dinit_undef : Bytes.setUndef Thread_Futex_Deadline (Bytes.undef Thread_Futex_Deadline) 0 =
    Array.replicate 48 Byte.undef := by
  decide +kernel

/-- `Thread.Futex.Deadline` with a timeout in this program (`ThreadDeadlineCode`). -/
def deadlineCode [Zig.Os.HasEnv] : ThreadDeadlineCode Tgt Zig.Os.HasEnv.env where
  toThreadFutexCode := futexCode
  TF := Futex.futexTimed
  TM := Timer.timerCode
  dinit_some := ⟨_, fun d => by
      show Thread_Futex_Deadline_init (some d) = time_Timer_start >>= _
      unfold Thread_Futex_Deadline_init
      simp only [fsym_norm, StateT.run'_eq, StateT.run_bind, pure_bind, bind_assoc, StateT.run_modify,
        StateT.run_get, StateT.run_pure, map_bind, dinit_undef, Bytes.set,
        ThreadDeadline.init_timeout (Array.size_replicate ..), Option.isSome_some, ↓reduceIte]
      rfl, fun d x => by
      rfl⟩
  dwait_some := ⟨_, _, _, fun _ _ _ => by
      show Thread_Futex_Deadline_wait _ _ _ = _
      simp only [Thread_Futex_Deadline_wait, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl,
    fun _ _ d v => by
      obtain ⟨r, h⟩ := math_sub_cases d v
      simp only [h]
      cases r <;> exact ⟨_, rfl⟩, fun _ => by rfl⟩

-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e7578

namespace Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634

open Threadsync.Gen.V0_14_1.H_6c696e75782d61617263683634

-- BEGIN case instances
/-- `math.sub(u64, a, b)` returns: the difference or `error.Overflow`. -/
theorem math_sub_cases (a b : BitVec 64) : ∃ r, math_sub__anon_85a035d52c51 a b = pure r := by
  cases h : a.usubOverflow b
  · exact ⟨.ok (a - b), by simp [zig_run, Zig.subWithOverflow, h]⟩
  · exact ⟨.error "Overflow", by simp [zig_run, Zig.subWithOverflow, h]⟩

/-- `Deadline.init`'s fresh local. -/
theorem dinit_undef : Bytes.setUndef Thread_Futex_Deadline (Bytes.undef Thread_Futex_Deadline) 0 =
    Array.replicate 48 Byte.undef := by
  decide +kernel

/-- `Thread.Futex.Deadline` with a timeout in this program (`ThreadDeadlineCode`). -/
def deadlineCode [Zig.Os.HasEnv] : ThreadDeadlineCode Tgt Zig.Os.HasEnv.env where
  toThreadFutexCode := futexCode
  TF := Futex.futexTimed
  TM := Timer.timerCode
  dinit_some := ⟨_, fun d => by
      show Thread_Futex_Deadline_init (some d) = time_Timer_start >>= _
      unfold Thread_Futex_Deadline_init
      simp only [fsym_norm, StateT.run'_eq, StateT.run_bind, pure_bind, bind_assoc, StateT.run_modify,
        StateT.run_get, StateT.run_pure, map_bind, dinit_undef, Bytes.set,
        ThreadDeadline.init_timeout (Array.size_replicate ..), Option.isSome_some, ↓reduceIte]
      rfl, fun d x => by
      rfl⟩
  dwait_some := ⟨_, _, _, fun _ _ _ => by
      show Thread_Futex_Deadline_wait _ _ _ = _
      simp only [Thread_Futex_Deadline_wait, bind_assoc, pure_bind, Norm.ite_bind] <;> rfl,
    fun _ _ d v => by
      obtain ⟨r, h⟩ := math_sub_cases d v
      simp only [h]
      cases r <;> exact ⟨_, rfl⟩, fun _ => by rfl⟩

-- END case instances

end Threadsync.CaseContracts.V0_14_1.H_6c696e75782d61617263683634
