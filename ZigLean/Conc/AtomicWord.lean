import ZigLean.Conc.Call

/-!
# `unordered` loads and stores (C10, premise ORD-08)

An extension of the RC11 approximation of `ZigLean/Mem/Thread.lean` with LLVM's `unordered`,
which Zig passes on unchanged. Sema accepts it only on `@atomicLoad` and `@atomicStore`, so there
is no `unordered` RMW or `cmpxchg` (`docs/research/C10.md`).

`unordered` promises no tearing and no value that no store wrote, but neither synchronization nor
per-location coherence with the thread's other accesses. So an `unordered` op does not consult
the thread's own view of the location (`Mem.seen`), and it does not change it:

- A load reads any message that is not older than the newest one that happened before it
  (`hbFloorPos`). Two such loads can read two messages in the wrong order.
- A store goes to any place after that message, but not between an RMW and the message it read
  (`unorderedSlots`): also before a message that the thread read. It carries no release clock.
  The thread's later reads still see the store or a newer message, because the store happened
  before them.

Both admit every outcome of the `monotonic` op, and more. The store takes part in the location's
modification order, which LangRef promises only for `monotonic` and stronger writes; premise
ORD-08 states why the compiled code has one.

A message holds the location's bytes, so one byte-level op (`unorderedPrep`, `storeUnorderedAt`)
serves every value kind: integers, packed values (an enum, a `bool`, a packed struct) through
their bits, and pointers (`Zig.Ptr`, `Option Zig.Ptr`) through their bytes, which keep the
provenance (`ZigLean/Mem/AtomicPtr.lean`).

Each op is an oracle choice (`pickC`) followed by the `MemM` op at that choice, as for the
integer ops (`ZigLean/Conc/Call.lean`).
-/

namespace Zig

/-- The oldest position an `unordered` read can read at location `li`: the newest message that
happened before the reader. The thread's earlier reads (`Mem.seen`) do not bound it. -/
def hbFloorPos (m : Mem) (li : Nat) : Nat :=
  let l := m.atomics[li]!
  let c := m.clocks[m.current]!
  l.msgs.zipIdx.foldl (fun a (x, i) => if VClock.le x.clock c then Nat.max a i else a) 0

/-- The positions an `unordered` read can read, newest first. -/
def unorderedOpts (m : Mem) (li : Nat) : Array Nat :=
  let n := (m.atomics[li]!).msgs.size
  let f := hbFloorPos m li
  (Array.range (n - f)).map fun k => n - 1 - k

/-- An `unordered` read of `size` bytes at `p`: the access, the race record, the location and
its options. -/
def unorderedPrep (size align : Nat) (p : Ptr) : MemM (Nat × Array Nat) := do
  let m ← get
  let (b, _, o) ← m.access p size align
  recordAccess b o size .atomicRead
  let li ← locIdx b o size
  pure (li, unorderedOpts (← get) li)

def unorderedCount (size align : Nat) (p : Ptr) : Mem → Nat :=
  optCount ((·.2) <$> unorderedPrep size align p)

/-- `atomic_load .unordered` of an `n`-bit integer: option `c` of `unorderedCount`. No
observation, no synchronization. -/
def atomicLoadUnorderedAt {n : Nat} (c : Nat) (align : Nat) (p : Ptr) : MemM (BitVec n) := do
  let (li, opts) ← unorderedPrep (intSize n) align p
  let some pos := opts[c]? | throw .illegal
  intOfBytes n ((← get).atomics[li]!.msgs[pos]!.bytes)

/-- `atomic_load .unordered` of an enum, a `bool` or a packed struct with `n` bits
(`atomicLoadAs`). -/
def atomicLoadUnorderedAsAt (α : Type) {n : Nat} [Packed α n] (c : Nat) (align : Nat) (p : Ptr) :
    MemM α := do
  StateT.lift (Packed.ofBits? (← atomicLoadUnorderedAt (n := n) c align p))

/-- `atomic_load .unordered` of an 8-byte pointer value. -/
def atomicLoadUnorderedEncAt (α : Type) [Enc α] (c : Nat) (align : Nat) (p : Ptr) : MemM α := do
  let (li, opts) ← unorderedPrep 8 align p
  let some pos := opts[c]? | throw .illegal
  Enc.decode ((← get).atomics[li]!.msgs[pos]!.bytes)

/-- The places (the index of the new message) that an `unordered` store can take, the end first:
`writeSlots` from the happens-before floor alone. -/
def unorderedSlots (m : Mem) (li : Nat) : Array Nat :=
  let l := m.atomics[li]!
  let n := l.msgs.size
  let f := hbFloorPos m li
  ((Array.range (n - f)).map fun k => n - k).filter fun p => p == n || !l.hasRmwAfter (p - 1)

/-- An `unordered` write of `size` bytes at `p`: the access, the race record, the location and
its places. -/
def unorderedStorePrep (size align : Nat) (p : Ptr) : MemM (Nat × Array Nat) := do
  let (b, _, o) ← (← get).accessW p size align
  recordAccess b o size .atomicWrite
  let li ← locIdx b o size
  pure (li, unorderedSlots (← get) li)

def unorderedStoreCount (size align : Nat) (p : Ptr) : Mem → Nat :=
  optCount ((·.2) <$> unorderedStorePrep size align p)

/-- `atomic_store_unordered` of the `size` bytes `bytes`: place `c` of `unorderedStoreCount`. No
release clock, and the thread's own view stays as it was: an update would replace a newer message
that the thread read. -/
def storeUnorderedAt (c size align : Nat) (p : Ptr) (bytes : Array Byte) : MemM Unit := do
  let (li, slots) ← unorderedStorePrep size align p
  let some slot := slots[c]? | throw .illegal
  let m ← get
  insertMsg li slot
    { id := m.nextMsg, bytes, clock := m.clocks[m.current]!, writer := some m.current }

/-- `atomic_store_unordered` of an `n`-bit integer (the message bytes of `atomicStoreAt`). -/
def atomicStoreUnorderedAt {n : Nat} (c : Nat) (align : Nat) (p : Ptr) (v : BitVec n) : MemM Unit :=
  storeUnorderedAt c (intSize n) align p (padTo (intSize n) (intBytes v))

/-- `atomic_store_unordered` of an enum, a `bool` or a packed struct with `n` bits
(`atomicStoreAs`). -/
def atomicStoreUnorderedAsAt {α : Type} {n : Nat} [Packed α n] (c : Nat) (align : Nat) (p : Ptr)
    (v : α) : MemM Unit :=
  atomicStoreUnorderedAt c align p (Packed.toBits v)

/-- `atomic_store_unordered` of an 8-byte pointer value (`atomicStorePtrAt`'s message bytes). -/
def atomicStoreUnorderedEncAt {α : Type} [Enc α] (c : Nat) (align : Nat) (p : Ptr) (v : α) :
    MemM Unit :=
  storeUnorderedAt c 8 align p (Enc.encode v)

variable {Tgt σ : Type}

def atomicLoadUnorderedC {n : Nat} (align : Nat) (p : Ptr) : CM Tgt σ (BitVec n) := do
  let c ← pickC (unorderedCount (intSize n) align p)
  callMC (atomicLoadUnorderedAt c align p)

def atomicLoadUnorderedEncC (α : Type) [Enc α] (align : Nat) (p : Ptr) : CM Tgt σ α := do
  let c ← pickC (unorderedCount 8 align p)
  callMC (atomicLoadUnorderedEncAt α c align p)

/-- `atomic_load .unordered` of an enum, a `bool` or a packed struct with `n` bits
(`ArenaAllocator`'s `Node.Size`): the integer load, decoded as for the other typed atomics
(`atomicLoadAs`). -/
def atomicLoadUnorderedAsC (α : Type) {n : Nat} [Packed α n] (align : Nat) (p : Ptr) : CM Tgt σ α := do
  let c ← pickC (unorderedCount (intSize n) align p)
  callMC (atomicLoadUnorderedAsAt α c align p)

def atomicStoreUnorderedC {n : Nat} (align : Nat) (p : Ptr) (v : BitVec n) : CM Tgt σ Unit := do
  let c ← pickC (unorderedStoreCount (intSize n) align p)
  callMC (atomicStoreUnorderedAt c align p v)

def atomicStoreUnorderedAsC {α : Type} {n : Nat} [Packed α n] (align : Nat) (p : Ptr) (v : α) :
    CM Tgt σ Unit := do
  let c ← pickC (unorderedStoreCount (intSize n) align p)
  callMC (atomicStoreUnorderedAsAt c align p v)

def atomicStoreUnorderedEncC {α : Type} [Enc α] (align : Nat) (p : Ptr) (v : α) :
    CM Tgt σ Unit := do
  let c ← pickC (unorderedStoreCount 8 align p)
  callMC (atomicStoreUnorderedEncAt c align p v)

end Zig
