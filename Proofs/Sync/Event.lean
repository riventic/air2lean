import Proofs.Sync.Gen
import ZigLean.Sep.Full.IoEvent
import ZigLean.Sep.Full.IoFutexHand

/-!
# `Io.Event` of `examples/sync` as an event (`EventImpl`)

The per-item obligation of `Io.Event` (Zig 0.16.0's std code; 0.17.1 translates to the same code)
in this program's generated code: its `waitUncancelable` and `set` are `Io.Event`'s code
(`IoEventCode`, `ZigLean/Sep/Full/IoEvent.lean`), so they satisfy the event contract
(`EventImpl`) for every protocol that has the event next to a lock. This file gives the program's
names and the unfolding equations; the program's `Io` futex slots are the hand model's
(`IoFutexImpl.hand`, STD-05, transitional).
-/

open Zig Zig.Conc Zig.Full

namespace Sync

/-- `Io.Event`'s code in this program. -/
def ioEventCode : IoEventCode Tgt IoFutexImpl.hand where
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
      Zig.futexWakeC io p (4294967295 : BitVec 32)
      pure .br3
    | .unset | .is_set => pure .br3
  kS
    | .br3 => pure .ret
    | e => pure e
  sfin
    | .ret => pure ()
    | _ => throw .panic
  set := Io_Event_set
  set_eq _ _ := by simp only [Io_Event_set, IoEventCode.setOf, pure_bind]; rfl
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
    simp only [Io_Event_waitUncancelable.loop17, IoEventCode.bodyOf, bind_assoc, pure_bind]; rfl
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

/-- **`Io.Event` is an event** (`EventImpl`) in this program. -/
def ioEvent : EventImpl Tgt := ioEventCode.impl

end Sync
