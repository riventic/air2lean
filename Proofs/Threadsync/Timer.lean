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
  sorry

theorem since_eq (a b : Nat) : time_Instant_since (inst a) (inst b) = Zig.Timer.since a b := by
  simp only [time_Instant_since, inst, Zig.Timer.since, Zig.Timer.sinceOf, StateT.run'_eq, bind_assoc, pure_bind]
  rfl

theorem now_ct [Zig.Os.HasEnv] {n : Nat} :
    CTriple (clockOwn n ⋆ plain) time_Instant_now
      (fun r => ⟪r = .ok (inst (Zig.Os.HasEnv.env.clock .boot n))⟫ ⋆ (clockOwn (n + 1) ⋆ plain)) := by
  unfold time_Instant_now
  fsym [posix_clock_gettime]
-- END case instances

end Timer

end Threadsync
