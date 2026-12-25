import CondLate.Spec016
import ZigLean.Sep.Sync.StructRest

/-!
# std's `Io.Condition`, over every `std.Io`: Zig 0.16.0

The text of `Cond.lean` for 0.16.0, under the same names: `waitUncancelable` is `waitInner` with the
argument `uncancelable`. `check.sh` compiles it as `CondLate.Cond`.
-/

namespace CondLate.Cond

open Zig Zig.Conc Zig.Conc.Proto CondLate.Spec

/-- The version's `bool` in memory. -/
abbrev eb : BoolEnc := .loose

variable [Ext]

/-- `signal`, `broadcast` and `waitUncancelable` in this program, over the futex slots of its `Io`
values. -/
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
  σ := Io_Condition_waitInnerLocals
  E := Io_Condition_waitInnerExit
  ep := Io_Condition_waitInnerLocals.epoch
  setEp s v := { s with epoch := v }
  prev := Io_Condition_waitInnerLocals.prev_state
  setPrev s v := { s with prev_state := v }
  done := .ret (.ok ())
  istop := .br55
  irep := .rep56
  orep := .rep23
  iagain := Io_Condition_waitInner.again56
  oagain := Io_Condition_waitInner.again23
  inner := Io_Condition_waitInner.loop56
  inner_eq _ _ _ := by
    simp only [Io_Condition_waitInner.loop56, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  outer p io q := Io_Condition_waitInner.loop23 p io q true
  outer_eq := ⟨_, fun _ _ _ => by
    simp only [Io_Condition_waitInner.loop23, waits_eq, IoCondCode.outerOf, bind_assoc, pure_bind,
      Norm.ite_bind, ↓reduceIte, isNonErr, isErr, Bool.not_false]; rfl,
    by simp only [pure_bind], by simp only [pure_bind]⟩
  R := Except ErrName Unit
  rv := .ok ()
  core p io q := Io_Condition_waitInner p io q true
  core_eq := ⟨_, fun _ _ _ => by
    simp only [Io_Condition_waitInner, IoCondCode.coreOf, bind_assoc, pure_bind]; rfl, by rfl⟩
  wait := Io_Condition_waitUncancelable
  wait_eq := .call (σ := Io_Condition_waitUncancelableLocals) _
    Io_Condition_waitUncancelableExit.ret _ (fun _ _ _ => by
      simp only [Io_Condition_waitUncancelable, pure_bind]; rfl)
      (by simp only [isNonErr, isErr, Bool.not_false, ↓reduceIte, pure_bind]) (by rfl)

/-- **std's translated `Io.Condition` is a condition** (`CondImpl`), over every implementation `F`
of the futex contract behind the vtable. -/
def ioCond (F : IoFutexImpl Tgt) : CondImpl Tgt CondLate.Io :=
  (ioCondCode F).implOf F (F.Env slots) (F.env_persistent slots) (fun _ _ => F.env_agreesAt)
    fun _ _ h => h

end CondLate.Cond
