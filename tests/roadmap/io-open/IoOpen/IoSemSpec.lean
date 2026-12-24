import IoOpen.IoCondSpec
import ZigLean.Sep.Std.IoSem

/-!
# std's `Io.Semaphore` over every `std.Io` (docs/interfaces.md, "std.Io")

std's translated `Io.Semaphore.waitUncancelable` and `post` as a `SemImpl`, for every `Io` whose
futex slots meet the contract `IoFutexImpl`, with std's `Io.Mutex` and `Io.Condition` over the same
`Io` (`ioMutex`, `ioCond`).
-/

namespace IoOpen.IoSemSpec

open Zig Zig.Conc IoOpen.IoFutex IoOpen.IoFutexSpec IoOpen.IoCondSpec

variable [Ext]

/-- `Io.Semaphore`'s code in this program. -/
def ioSemCode (F : IoFutexImpl Tgt) : IoSemCode Tgt IoFutex.Io where
  M := ioMutex F
  C := ioCond F
  c_eq := rfl
  σ := Io_Semaphore_waitUncancelableLocals
  E := Io_Semaphore_waitUncancelableExit
  ret := .ret
  stop := .br4
  rep := .rep5
  again := Io_Semaphore_waitUncancelable.again5
  body := Io_Semaphore_waitUncancelable.loop5
  body_eq _ _ := by
    simp only [Io_Semaphore_waitUncancelable.loop5, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  wait := Io_Semaphore_waitUncancelable
  wait_eq := ⟨_, _, fun _ _ => by
    simp only [Io_Semaphore_waitUncancelable, IoSemCode.waitOf, IoSemCode.lockLoopOf, bind_assoc,
      pure_bind]; rfl,
    fun _ _ => by simp only [IoSemCode.takeOf, bind_assoc, pure_bind, Norm.ite_bind]; rfl,
    by rfl⟩
  σp := Io_Semaphore_postLocals
  Ep := Io_Semaphore_postExit
  pret := .ret
  post := Io_Semaphore_post
  post_eq := ⟨_, fun _ _ => by
    simp only [Io_Semaphore_post, IoSemCode.postOf, pure_bind]; rfl, by rfl⟩

/-- **std's translated `Io.Semaphore` is a semaphore** (`SemImpl`), over every implementation `F`
of the futex contract behind the vtable. -/
def ioSem (F : IoFutexImpl Tgt) : SemImpl Tgt IoFutex.Io := (ioSemCode F).impl

end IoOpen.IoSemSpec
