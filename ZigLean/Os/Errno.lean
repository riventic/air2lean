import ZigLean.Mem.Alloc

/-!
# The `errno` cell (premises OSK-02, OSM-01)

libc keeps one `errno` per thread: a `c_int` whose address `__error()` (macOS) and
`__errno_location()` (musl, `&__pthread_self()->errno_val`) return. The model's cell is a block of
kind `.errno t` that thread `t` makes when it first asks for the address (`OsState.errno`).

**Who writes it.** The program, through the pointer, and libc: a failing call stores its error
code there. The program can hold the pointer across such a call, so the change has to reach the
cell itself. `Mem.changeErrno` is that change: the calling thread's cell gets an arbitrary value
(the oracle `Mem.arbitrary`). It is not `undefined`: the native cell has some definite value, and
native code that reads it goes on. A thread that has no cell yet needs no step: the first value of a new cell
is arbitrary too, so it covers every change before (`e = __error()` after a failed `mmap` finds
`ENOMEM` natively).

**Ownership.** libc changes the cell whatever its caller owns, so the bytes of an `errno`
cell are not in the heap of the separation logic (`BlockKind.mappedLo`): no frame can say that its value
stays. A thread's cell is never changed by another thread's calls.

**One thread.** An access of the cell by another thread is `.illegal` (`BlockKind.accessLo`). C
leaves it implementation-defined (C11 6.2.4p4), and it would race with the owner's libc calls, whose
writes the model does not record. So the model is conservative where an access ordered after them is
fine natively.

The cell lives as long as the memory. Natively it ends with its thread, so a program that uses the
pointer after that thread ended is outside the premise.
-/

namespace Zig

/-- The block of the calling thread's `errno` cell, if the thread has asked for its address. -/
def Mem.errnoBlock (m : Mem) : Option BlockId :=
  (m.os.errno.find? (·.1 == m.current)).map (·.2)

/-- The memory with `v` in the `errno` cell `b`. -/
def Mem.setErrno (m : Mem) (b : BlockId) (v : BitVec 32) : Mem :=
  match m.blocks[b]? with
  | some blk =>
    if blk.kind = .errno m.current ∧ blk.bytes.size = 4 then
      { m with blocks := m.blocks.set! b { blk with bytes := Enc.encode v } }
    else m
  | none => m

/-- The memory after a libc call that may have changed the calling thread's `errno`: the cell, if
there is one, has the oracle's next word (`arbitraryWord`). -/
def Mem.changeErrno (m : Mem) : Mem :=
  match m.errnoBlock with
  | none => m
  | some b => ({ m with arbitraryNext := m.arbitraryNext + 1 } : Mem).setErrno b
      ((m.arbitrary.getD m.arbitraryNext 0).setWidth 32)

namespace Os

/-- The return of a libc call that may have changed the calling thread's `errno` (module doc):
the result `f` may read the memory after the call. -/
def errnoReturn {α : Type} (f : Mem → α) : MemM α := do
  modify Mem.changeErrno
  return f (← get)

/-- The address of the calling thread's `errno` cell (module doc). -/
def errnoPtr : MemM Ptr := do
  let m ← get
  match m.errnoBlock with
  | some b => pure ⟨some b, 0⟩
  | none =>
    let p ← alloc (.errno m.current) 4 4
    modify fun m' =>
      { m' with os := { m'.os with errno := m'.os.errno.push (m.current, m.blocks.size) } }
    errnoReturn fun _ => p

end Os
end Zig
