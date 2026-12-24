import IoOpen.IoSemSpec
import ZigLean.Sep.Std.IoRwLock

/-!
# std's `Io.RwLock` over every `std.Io` (docs/interfaces.md, "std.Io")

std's translated `Io.RwLock.lockUncancelable`, `unlock`, `lockSharedUncancelable` and
`unlockShared` as an `RwLockImpl`, for every `Io` whose futex slots meet the contract
`IoFutexImpl`, with std's `Io.Mutex` and `Io.Semaphore` over the same `Io` (`ioMutex`, `ioSem`).
-/

namespace IoOpen.IoRwLockSpec

open Zig Zig.Conc IoOpen.IoFutex IoOpen.IoFutexSpec IoOpen.IoSemSpec

variable [Ext]

/-- `Io.RwLock`'s code in this program. -/
def ioRwLockCode (F : IoFutexImpl Tgt) : IoRwLockCode Tgt IoFutex.Io where
  M := ioMutex F
  S := ioSem F
  c_eq := rfl
  σL := Io_RwLock_lockUncancelableLocals
  EL := Io_RwLock_lockUncancelableExit
  lret := .ret
  lmid := .br8
  lock := Io_RwLock_lockUncancelable
  lock_eq := ⟨_, _, fun _ _ => by
    simp only [Io_RwLock_lockUncancelable, IoRwLockCode.lockOf, pure_bind]
    rfl, by rfl, by rfl⟩
  σU := Io_RwLock_unlockLocals
  EU := Io_RwLock_unlockExit
  uret := .ret
  unlock := Io_RwLock_unlock
  unlock_eq := ⟨_, fun _ _ => by
    simp only [Io_RwLock_unlock, IoRwLockCode.unlockOf, pure_bind]
    rfl, by rfl⟩
  σR := Io_RwLock_lockSharedUncancelableLocals
  ER := Io_RwLock_lockSharedUncancelableExit
  getSt s := s.state
  setSt s v := { s with state := v }
  get_set _ _ := rfl
  rret := .ret
  rslow := .br7
  rfail := .br15
  rnext := .br9
  rrep := .rep8
  again := Io_RwLock_lockSharedUncancelable.again8
  again_rep := rfl
  again_ret := rfl
  again_slow := rfl
  body := Io_RwLock_lockSharedUncancelable.loop8
  body_eq := ⟨_, _, fun _ => by
    simp only [Io_RwLock_lockSharedUncancelable.loop8, IoRwLockCode.bodyOf, bind_assoc, pure_bind]
    rfl, fun _ => by rfl, by rfl, by rfl, by rfl, by rfl⟩
  lockShared := Io_RwLock_lockSharedUncancelable
  lockShared_eq := ⟨_, _, fun _ _ => by
    simp only [Io_RwLock_lockSharedUncancelable, IoRwLockCode.lockSharedOf, pure_bind]
    rfl, fun _ _ => by rfl, fun _ _ => by rfl, by rfl⟩
  σS := Io_RwLock_unlockSharedLocals
  ES := Io_RwLock_unlockSharedExit
  sret := .ret
  smid := .br4
  s8 := .br8
  unlockShared := Io_RwLock_unlockShared
  unlockShared_eq := ⟨_, _, _, fun _ _ => by
    simp only [Io_RwLock_unlockShared, IoRwLockCode.unlockSharedOf, bind_assoc, pure_bind]
    rfl, fun _ _ => by rfl, fun _ _ => by rfl, by rfl, by rfl⟩

/-- **std's translated `Io.RwLock` is a reader/writer lock** (`RwLockImpl`), over every
implementation `F` of the futex contract behind the vtable. -/
def ioRwLock (F : IoFutexImpl Tgt) : RwLockImpl Tgt IoFutex.Io := (ioRwLockCode F).impl

end IoOpen.IoRwLockSpec
