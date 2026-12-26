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

**Undefined.** The program can store `undefined` through the pointer. The native cell then has some
definite value, so the next `errnoPtr` gives an arbitrary one to a cell with undefined bytes. A load
before that is `.unspecified`, as of any undefined bytes.

**One thread.** An access of the cell by another thread is `.illegal` (`BlockKind.accessLo`). C
leaves it implementation-defined (C11 6.2.4p4), and it would race with the owner's libc calls, whose
writes the model does not record. So the model is conservative where an access ordered after them is
fine natively.

The cell lives as long as the memory. Natively it ends with its thread, so a program that uses the
pointer after that thread ended is outside the premise.
-/

namespace Zig

/-- The block is a live `errno` cell of thread `t`: 4 bytes at an aligned address. -/
def Block.isErrnoOf (blk : Block) (t : ThreadId) : Bool :=
  blk.kind = .errno t && blk.live && blk.bytes.size == 4 && blk.addr % 4 == 0

/-- The block is a live `errno` cell of thread `t` that holds a value: what `Os.errnoPtr` returns the
address of, and what stays true of the block (`KFact.errno`, `ZigLean/Sep/Core/Res.lean`). -/
def Block.ErrnoCell (blk : Block) (t : ThreadId) : Prop :=
  blk.isErrnoOf t = true ∧ ∃ v : BitVec 32, Enc.decode blk.bytes = (pure v : Result (BitVec 32))

/-- The bytes of the block are a defined 32-bit value. -/
def Block.holdsWord (blk : Block) : Bool :=
  match (Enc.decode blk.bytes : Result (BitVec 32)).run with
  | some (.ok _) => true
  | _ => false

/-- The block of the calling thread's `errno` cell, if the thread has asked for its address. The
register `OsState.errno` is an index into the blocks: the block itself says that it is the cell.
It always does in a memory that a run reaches, since `errnoPtr` registers only cells and no step
ends one. -/
def Mem.errnoBlock (m : Mem) : Option BlockId :=
  (m.os.errno.find? fun e => e.1 == m.current && m.blocks[e.2]?.any (·.isErrnoOf m.current)).map (·.2)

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
  | some b =>
    if m.blocks[b]?.any (·.holdsWord) then pure ⟨some b, 0⟩ else errnoReturn fun _ => ⟨some b, 0⟩
  | none =>
    let p ← alloc (.errno m.current) 4 4
    modify fun m' =>
      { m' with os := { m'.os with errno := m'.os.errno.push (m.current, m.blocks.size) } }
    errnoReturn fun _ => p

end Os

namespace Block

variable {blk nb : Block} {t : ThreadId}

theorem isErrnoOf_iff : blk.isErrnoOf t = true ↔
    blk.kind = .errno t ∧ blk.live = true ∧ blk.bytes.size = 4 ∧ blk.addr % 4 = 0 := by
  simp [isErrnoOf, and_assoc]

/-- A block with a byte that a resource can own is no `errno` cell (`BlockKind.mappedLo`). -/
theorem ErrnoCell.of_lo (h : blk.kind.mappedLo < blk.bytes.size) : blk.ErrnoCell t → nb.ErrnoCell t :=
  fun ⟨hc, _⟩ => by
    obtain ⟨hk, -, hs, -⟩ := isErrnoOf_iff.mp hc
    rw [hk, hs] at h; exact absurd h (Nat.lt_irrefl 4)

/-- A block of another kind is no `errno` cell. -/
theorem ErrnoCell.of_kind (h : blk.kind ≠ .errno t) : blk.ErrnoCell t → nb.ErrnoCell t :=
  fun ⟨hc, _⟩ => absurd (isErrnoOf_iff.mp hc).1 h

/-- **A write to bytes that a resource can own keeps an `errno` cell**: a cell has none, so the
write is empty. -/
theorem ErrnoCell.write {o : Nat} {bs : Array Byte} (hlo : blk.kind.mappedLo ≤ o)
    (hn : o + bs.size ≤ blk.bytes.size) :
    blk.ErrnoCell t → ({ blk with bytes := writeBytes blk.bytes o bs } : Block).ErrnoCell t := by
  by_cases h : blk.kind.mappedLo < blk.bytes.size
  · exact ErrnoCell.of_lo h
  · obtain rfl : bs = #[] := Array.eq_empty_of_size_eq_zero (by omega)
    have e : writeBytes blk.bytes o #[] = blk.bytes := by
      simp [writeBytes_eq, Array.extract_append_extract, Nat.max_eq_right (show o ≤ _ by simpa using hn)]
    rw [e]; exact id

end Block
end Zig
