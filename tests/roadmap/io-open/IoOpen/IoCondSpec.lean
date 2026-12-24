import IoOpen.IoFutexSpec
import ZigLean.Sep.Std.IoCond

/-!
# std's `Io.Condition` over every `std.Io`: Zig 0.17.1 (docs/interfaces.md, "std.Io")

std's translated `Io.Condition.waitUncancelable`, `signal` and `broadcast` as a `CondImpl`, for
every `Io` whose futex slots meet the contract `IoFutexImpl`, with std's `Io.Mutex` over the same
`Io` (`ioMutex`). 0.17.1's wait holds its loops itself (`WaitShape.direct`). `V0_16_0/IoCondSpec.lean`
is the instance for 0.16.0, under the same names.
-/

namespace IoOpen.IoCondSpec

open Zig Zig.Conc IoOpen.IoFutex IoOpen.IoFutexSpec

variable [Ext]

/-- `Io.Condition`'s code in this program, over the futex slots of its `Io` values. -/
def ioCondCode (F : IoFutexImpl Tgt) : IoCondCode Tgt (IoFutexSlots.ops slots) where
  M := ioMutex F
  S := Io_Condition_State
  wa := Io_Condition_State.waiters
  si := Io_Condition_State.signals
  pack := Io_Condition_State.mk
  dassert := debug_assert
  σs := Io_Condition_signalLocals
  Es := Io_Condition_signalExit
  sprev := Io_Condition_signalLocals.prev_state
  ssetPrev s v := { s with prev_state := v }
  sret := .ret
  sstop := .br10
  srep := .rep11
  sagain := Io_Condition_signal.again11
  sbody := Io_Condition_signal.loop11
  sbody_eq _ _ := by
    simp only [Io_Condition_signal.loop11, wakes_eq, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  signal := Io_Condition_signal
  signal_eq := ⟨_, _, fun _ _ => by
    simp only [Io_Condition_signal, IoCondCode.signalOf, bind_assoc, pure_bind]; rfl,
    by rfl, by rfl, by rfl⟩
  σb := Io_Condition_broadcastLocals
  Eb := Io_Condition_broadcastExit
  bprev := Io_Condition_broadcastLocals.prev_state
  bsetPrev s v := { s with prev_state := v }
  bret := .ret
  bstop := .br10
  brep := .rep11
  bagain := Io_Condition_broadcast.again11
  bbody := Io_Condition_broadcast.loop11
  bbody_eq _ _ := by
    simp only [Io_Condition_broadcast.loop11, wakes_eq, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  broadcast := Io_Condition_broadcast
  broadcast_eq := ⟨_, _, fun _ _ => by
    simp only [Io_Condition_broadcast, IoCondCode.signalOf, bind_assoc, pure_bind]; rfl,
    by rfl, by rfl, by rfl⟩
  σ := Io_Condition_waitUncancelableLocals
  E := Io_Condition_waitUncancelableExit
  ep := Io_Condition_waitUncancelableLocals.epoch
  setEp s v := { s with epoch := v }
  prev := Io_Condition_waitUncancelableLocals.prev_state
  setPrev s v := { s with prev_state := v }
  done := .ret
  istop := .br44
  irep := .rep45
  orep := .rep22
  iagain := Io_Condition_waitUncancelable.again45
  oagain := Io_Condition_waitUncancelable.again22
  inner := Io_Condition_waitUncancelable.loop45
  inner_eq _ _ _ := by
    simp only [Io_Condition_waitUncancelable.loop45, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  outer := Io_Condition_waitUncancelable.loop22
  outer_eq := ⟨_, fun _ _ _ => by
    simp only [Io_Condition_waitUncancelable.loop22, waits_eq, IoCondCode.outerOf, bind_assoc,
      pure_bind]
    rfl, by rfl, by rfl⟩
  R := Unit
  rv := ()
  core := Io_Condition_waitUncancelable
  core_eq := ⟨_, fun _ _ _ => by
    simp only [Io_Condition_waitUncancelable, IoCondCode.coreOf, bind_assoc, pure_bind]; rfl,
    by rfl⟩
  wait := Io_Condition_waitUncancelable
  wait_eq := .direct fun _ _ _ => by simp only [bind_pure_unit]

/-- **std's translated `Io.Condition` is a condition** (`CondImpl`), over every implementation `F`
of the futex contract behind the vtable. -/
def ioCond (F : IoFutexImpl Tgt) : CondImpl Tgt IoFutex.Io :=
  (ioCondCode F).implOf F (F.Env slots) (F.env_persistent slots) (fun _ _ => F.env_agreesAt)
    fun _ _ h => h

end IoOpen.IoCondSpec
