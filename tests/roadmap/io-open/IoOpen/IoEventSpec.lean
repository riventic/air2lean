import IoOpen.IoFutexSpec
import ZigLean.Sep.Std.IoEvent

/-!
# std's `Io.Event` over every `std.Io` (docs/interfaces.md, "std.Io")

std's translated `Io.Event.waitUncancelable` and `Io.Event.set` as an `EventImpl`, for every `Io`
whose two futex slots meet the contract `IoFutexImpl`. The general walks are
`ZigLean/Sep/Std/IoEvent.lean`; this file gives the names and the unfolding equations.
-/

namespace IoOpen.IoEventSpec

open Zig Zig.Conc IoOpen.IoFutex IoOpen.IoFutexSpec

variable [Ext]

/-- `Io.Event`'s code in this program, over the futex slots of its `Io` values. -/
def ioEventCode : IoEventCode Tgt (IoFutexSlots.ops slots) where
  ε := Io_Event
  unset := .unset
  waiting := .waiting
  isSet := .is_set
  μ := Io_Event_setLocals
  ν := Io_Event_setExit
  smid := .br3
  sret := .ret
  kX p io
    | .waiting => do
      Zig.callC ((IoFutexSlots.ops slots).wake io p (4294967295 : BitVec 32))
      pure .br3
    | .unset | .is_set => pure .br3
  kS
    | .br3 => pure .ret
    | e => pure e
  sfin
    | .ret => pure ()
    | _ => throw .panic
  set := Io_Event_set
  set_eq _ _ := by simp only [Io_Event_set, wakes_eq, IoEventCode.setOf, pure_bind]; rfl
  σ := Io_Event_waitUncancelableLocals
  E := Io_Event_waitUncancelableExit
  ret := .ret
  mid := .br2
  rep := .rep17
  again := Io_Event_waitUncancelable.again17
  kB v := do
    match ← ((match v with
      | .unset => throw .unreachable
      | .waiting => pure .br18
      | .is_set => pure .ret) :
        CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit) with
    | .br18 => pure .rep17
    | e => pure e
  body := Io_Event_waitUncancelable.loop17
  body_eq _ _ := by
    simp only [Io_Event_waitUncancelable.loop17, waits_eq, IoEventCode.bodyOf, bind_assoc,
      pure_bind]
    rfl
  kP v := do
    match ← ((match v with
      | .unset => throw .unreachable
      | .waiting => pure .br7
      | .is_set => pure .ret) :
        CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit) with
    | .br7 => pure .br2
    | e => pure e
  kL p io
    | .br2 => Zig.loop (Io_Event_waitUncancelable.loop17 p io) Io_Event_waitUncancelable.again17
    | e => pure e
  fin
    | .ret => pure ()
    | _ => throw .panic
  wait := Io_Event_waitUncancelable
  wait_eq _ _ := by
    simp only [Io_Event_waitUncancelable, IoEventCode.waitOf, bind_assoc, pure_bind]
    rfl

/-- **std's translated `Io.Event` is an event** (`EventImpl`), over every implementation `F` of the
futex contract behind the vtable. -/
def ioEvent (F : IoFutexImpl Tgt) : EventImpl Tgt IoFutex.Io :=
  ioEventCode.implOf F (F.Env slots) (F.env_persistent slots) fun _ _ => F.env_agreesAt

end IoOpen.IoEventSpec
