import ZigLean.Basic
import ZigLean.Env.Host

/-!
# Byte-level memory

A CompCert-style memory: a list of blocks, each an array of bytes. A pointer is a block and a
byte offset, so a pointer stored in memory keeps its block (`Byte.ptrFrag`). Blocks are never
removed: `free` marks a block dead, and every later access to it throws `.illegal`.

A function that uses memory (`docs/generated-code.md` §Memory) returns `Zig.MemM α`, and its
body runs in `Zig.MM σ ε`. A pure function keeps `Zig.Result α` and `Zig.M σ ε`.

Each block gets an address when it is made: a global at program start, a stack block at
function entry, a heap or allocator block at `alloc`. The address is chosen by the environment,
the placement oracle `Mem.place` (`docs/address-placement.md`, MM-1): a proposal is taken if it
satisfies what Zig guarantees and nothing more (`Mem.placeOk`: not 0, a multiple of the block's
alignment, inside the address space (`Placement.addrLimit`), disjoint from every live block; no
gap and no order). A block that the placement cannot fit inside the address space is never made
(`Mem.roomFor`, `alloc`). A generated
program-start memory takes the placement as a parameter (`mem0 σ`), so a theorem about it holds
for every placement. Block ids stay unique, and every lifetime check uses the block id, not the
address (`docs/address-reuse.md`).
-/

namespace Zig

abbrev BlockId := Nat

/-- A pointer: a block and a byte offset into it. `block = none`: a pointer without a block;
every access through it throws `.illegal`. Its offset is its address, or negative for a pointer
that has none (`undefPtr`). -/
structure Ptr where
  block : Option BlockId
  off : Int
  deriving DecidableEq, Repr, Inhabited

/-- The pointer `n` bytes after `p` (`struct_field_ptr`). -/
@[inline] def Ptr.add (p : Ptr) (n : Int) : Ptr := { p with off := p.off + n }

/-- `p` is an `undefined` pointer (`undefPtr`): it has no block and no address, which a negative
offset stands for. This predicate is the one place that reads the encoding. An `undefined` pointer is
* **carried**: a copy, a cast and an offset of it (`ptrProject`) is the same `undefined` pointer, and
  no step turns it into a pointer with an address or an address into it (`ptrProject_isUndef`);
* **not observed**: an operation whose result depends on its address or on whether it is null
  (`ptrAddr`, `optPtrIsSome`, a compare-exchange, a futex key) throws `.unspecified`, not
  `.illegal`: the native program goes on with some value there (`Error.nativeStops`);
* **not accessed**: a load or store through it is `.illegal`, as native code may touch any memory. -/
def Ptr.isUndef (p : Ptr) : Bool := p.block.isNone && decide (p.off < 0)

/-- A pointer into a block is not `undefined`. -/
@[simp] theorem Ptr.isUndef_some (b : BlockId) (o : Int) : (⟨some b, o⟩ : Ptr).isUndef = false := rfl

theorem Ptr.isUndef_of_block {p : Ptr} {b : BlockId} (h : p.block = some b) : p.isUndef = false := by
  simp [Ptr.isUndef, h]

/-- An address (`@ptrFromInt`, null) is not `undefined`. -/
theorem Ptr.isUndef_of_off {p : Ptr} (h : 0 ≤ p.off) : p.isUndef = false := by
  simp [Ptr.isUndef]; omega

/-- The pointer to item `i` after `p`, for items of `size` bytes (`ptr_add`, `ptr_elem_ptr`). -/
@[inline] def Ptr.elem (p : Ptr) (size : Nat) (i : BitVec 64) : Ptr := p.add (size * i.toNat)

/-- The pointer to item `i` before `p` (`ptr_sub`). -/
@[inline] def Ptr.elemSub (p : Ptr) (size : Nat) (i : BitVec 64) : Ptr := p.add (-(size * i.toNat))

/-- A slice `[]T`: the pointer to item 0, and the item count. -/
structure Slice where
  ptr : Ptr
  len : BitVec 64
  deriving DecidableEq, Repr, Inhabited

/-- A value that the model keeps as a handle where the target has data it does not translate:
`std.Io` (two pointers: the implementation's state and its `vtable`)
and `std.Thread` (a platform handle, `pthread_t` or a pointer; the model keeps its `ThreadId`).
Also the objects that a hand-written std model owns inside the program's memory, where the
native implementation writes its own record and the model writes none or another one
(`docs/architecture-audit/2026-11-26-std-model-handles.md`): `std.Io.Group` (`token`, `state`;
the model keeps the group's tasks in `Mem.groups`, and `ioGroupBusy` is the `token` of a group with
tasks, `Zig.Thread.groupToken`) and the `any_future` word of
`std.Io.Future(T)` (the model keeps its runtime record, `none` once consumed). And the four
bytes of an `os_unfair_lock` that a thread holds or waits for (`unfairLock`, `Zig.unfairHeld`;
premise OSL-01): their encoding is the C library's and opaque, so no view of them gives a value
(`docs/architecture-audit/2026-12-08-os-unfair-lock-word.md`). -/
inductive ModelHandle where
  | io
  | thread (tid : Nat)
  | ioGroup
  | ioGroupBusy (last : Nat)
  | future (task : Option Ptr)
  | unfairLock
  deriving DecidableEq, Repr, Inhabited

inductive Byte where
  | undef
  | int (b : BitVec 8)
  /-- Byte `i` (little-endian) of the 8-byte pointer `p`. -/
  | ptrFrag (p : Ptr) (i : Fin 8)
  /-- Byte `i` of the model handle `h`. The target's bytes there are data that the model does not
  have (an address, a `vtable`), so only `h`'s own decoder reads them: every other view of them
  (`std.mem.asBytes(&io)`, a cast through `*anyopaque`) throws `.unspecified`, never
  bytes the model invented (`docs/architecture-audit/model-handle-bytes.md`). -/
  | handle (h : ModelHandle) (i : Fin 16)
  /-- Byte `i` of the code of the error `e`: 2 bytes by default, 1 to 4 bytes for the error
  integer that `--error-limit` selects (`ZigLean/Mem/ErrWidth.lean`). The compiler numbers the
  errors per compilation, so the model keeps the name, as `ptrFrag` keeps the pointer (M20). -/
  | errFrag (e : ErrName) (i : Fin 4)
  /-- The low `m` bits of `b` are defined (`0 < m < 8`, `b`'s bits above are 0); the bits above
  are undefined: the last byte of a `uN` with `N % 8 ≠ 0` (`intBytes`). A read that needs a
  bit above `m` throws `.unspecified` (`intOfBytes`). No write makes one with `m ≥ 8`
  (`Byte.PartLt`, `ZigLean/ByteViews.lean`), and no integer read gives it a value (`byteBits`). -/
  | part (m : Nat) (b : BitVec 8)
  /-- The bits set in `d` are defined, with the values of `b`; the others are undefined (`b`'s
  bits there are 0). Only for a mask that is not all, none or the low bits (`.int`, `.undef`,
  `.part`): a bit-pointer store of a field or of `undefined` next to undefined bits
  (`Byte.ofDefBits`, `ZigLean/Mem/Enc.lean`). One exception: `.mask 1 b` is the byte of a
  `bool` store up to Zig 0.16 (`store i1`, `Zig.boolEncLoose`), which only a `bool` load reads;
  `ofDefBits` never makes it (`Zig.Byte.ofDefBits_ne_mask_one`). A read that needs a bit
  outside `d` throws `.unspecified` (`intOfBytes`). -/
  | mask (d b : BitVec 8)
  deriving DecidableEq, Repr, Inhabited

/-- The kind of a block. A `.heap` block is one of the C heap (libc's `malloc`, OSM-02). Every Zig
allocator (`std.heap.ArenaAllocator`, `FixedBufferAllocator`, `PageAllocator`, a user's) is
translated from its Zig code (`docs/allocator-model.md`): its
slices lie in the blocks it gets from its child or the OS (`.mapped`, a global buffer). -/
inductive BlockKind where
  | stack
  | heap
  | global
  /-- A `const` global, a string literal or a function: read-only. A write to it (through
  `@constCast`) throws `.illegal`. -/
  | constGlobal
  /-- An OS page mapping (`posix.mmap`, `ZigLean/Os/Mmap.lean`, premise OSM-01). The mapping's
  live bytes are the offsets from `lo` to the block's size: `munmap` of a page prefix moves `lo`
  up, of a page tail shrinks the bytes, of the whole mapping ends the block. An access below
  `lo` throws `.illegal` (`Mem.access`), as one past the size does. -/
  | mapped (lo : Nat)
  /-- The libc `errno` cell of thread `thread` (`Os.errnoPtr`, premise OSK-02): 4 bytes that the
  program accesses through the pointer it got, and that a libc call of the thread may change
  (`Mem.changeErrno`). So no resource owns them (`BlockKind.mappedLo`), and only that thread may
  access them (`BlockKind.accessLo`). -/
  | errno (thread : Nat)
  deriving DecidableEq, Repr

/-- The first live offset of a block: `lo` for an OS mapping (`.mapped lo`), 0 otherwise. -/
def BlockKind.liveLo : BlockKind → Nat
  | .mapped lo => lo
  | _ => 0

/-- The first offset of a block that thread `t` may access: the first live offset
(`BlockKind.liveLo`), but none of another thread's `errno` cell (4 bytes). Its owner's libc calls
write the cell without a recorded access, so no race check would see the conflict. -/
def BlockKind.accessLo (t : Nat) : BlockKind → Nat
  | .errno u => if u = t then 0 else 4
  | K => K.liveLo

/-- The first offset of a block that a resource of the separation logic can own (`Mem.heap`): the
first live offset (`BlockKind.liveLo`), but none of a thread's `errno` cell (4 bytes), which a libc
call of the thread changes whatever its caller owns (`Mem.changeErrno`). -/
def BlockKind.mappedLo : BlockKind → Nat
  | .mapped lo => lo
  | .errno _ => 4
  | _ => 0

/-- The block's pages are anonymous memory natively: a stack, a heap block or an OS mapping
(`mmap` admits only `MAP_PRIVATE | MAP_ANONYMOUS`, OSM-01). A global can lie on a file-backed
page. -/
def BlockKind.anon : BlockKind → Bool
  | .stack | .heap | .mapped _ => true
  | .global | .constGlobal | .errno _ => false

@[simp] theorem BlockKind.liveLo_mapped (lo : Nat) : (BlockKind.mapped lo).liveLo = lo := rfl
@[simp] theorem BlockKind.liveLo_stack : BlockKind.stack.liveLo = 0 := rfl
@[simp] theorem BlockKind.liveLo_heap : BlockKind.heap.liveLo = 0 := rfl
@[simp] theorem BlockKind.liveLo_global : BlockKind.global.liveLo = 0 := rfl
@[simp] theorem BlockKind.liveLo_constGlobal : BlockKind.constGlobal.liveLo = 0 := rfl
@[simp] theorem BlockKind.liveLo_errno (t : Nat) : (BlockKind.errno t).liveLo = 0 := rfl
@[simp] theorem BlockKind.mappedLo_mapped (lo : Nat) : (BlockKind.mapped lo).mappedLo = lo := rfl
@[simp] theorem BlockKind.mappedLo_stack : BlockKind.stack.mappedLo = 0 := rfl
@[simp] theorem BlockKind.mappedLo_heap : BlockKind.heap.mappedLo = 0 := rfl
@[simp] theorem BlockKind.mappedLo_global : BlockKind.global.mappedLo = 0 := rfl
@[simp] theorem BlockKind.mappedLo_constGlobal : BlockKind.constGlobal.mappedLo = 0 := rfl
@[simp] theorem BlockKind.mappedLo_errno (t : Nat) : (BlockKind.errno t).mappedLo = 4 := rfl
@[simp] theorem BlockKind.accessLo_mapped (t lo : Nat) : (BlockKind.mapped lo).accessLo t = lo := rfl
@[simp] theorem BlockKind.accessLo_stack (t : Nat) : BlockKind.stack.accessLo t = 0 := rfl
@[simp] theorem BlockKind.accessLo_heap (t : Nat) : BlockKind.heap.accessLo t = 0 := rfl
@[simp] theorem BlockKind.accessLo_global (t : Nat) : BlockKind.global.accessLo t = 0 := rfl
@[simp] theorem BlockKind.accessLo_constGlobal (t : Nat) : BlockKind.constGlobal.accessLo t = 0 := rfl
@[simp] theorem BlockKind.accessLo_errno (t : Nat) : (BlockKind.errno t).accessLo t = 0 := by
  simp [BlockKind.accessLo]

theorem BlockKind.liveLo_le (K : BlockKind) : K.liveLo ≤ K.mappedLo := by cases K <;> simp

theorem BlockKind.liveLo_le_accessLo (K : BlockKind) (t : Nat) : K.liveLo ≤ K.accessLo t := by
  cases K <;> simp

theorem BlockKind.accessLo_le (K : BlockKind) (t : Nat) : K.accessLo t ≤ K.mappedLo := by
  cases K <;> simp [BlockKind.accessLo]
  split <;> omega

structure Block where
  bytes : Array Byte
  align : Nat
  kind : BlockKind
  live : Bool
  /-- The address of byte 0 (`@intFromPtr`). -/
  addr : Nat
  deriving Repr

/-! ## Threads (`ZigLean/Mem/Thread.lean`, `docs/std-models.md` §Thread model)

Fork-join only: `std.Thread.spawn`/`.join`. Thread 0 is the thread the top-level call runs on;
every other id is a spawned thread, in spawn order. `Mem.clocks`/`Mem.threads` are indexed by
`ThreadId` and always the same size. -/

abbrev ThreadId := Nat

/-- A Lamport vector clock: component `i` is how many of thread `i`'s own recorded accesses the
clock's owner has observed (its own, plus every other thread's up to the last fork/join edge
with it). -/
abbrev VClock := Array Nat

namespace VClock

def get (c : VClock) (i : ThreadId) : Nat := c.getD i 0

/-- Bump `t`'s own component: one more of `t`'s own accesses. -/
def bump (c : VClock) (t : ThreadId) : VClock :=
  let c := if t < c.size then c else c ++ Array.replicate (t + 1 - c.size) 0
  c.set! t (c.get t + 1)

/-- Component-wise max: what a thread adopts when it observes another (a join edge). -/
def merge (a b : VClock) : VClock :=
  (Array.range (Nat.max a.size b.size)).map fun i => Nat.max (a.get i) (b.get i)

/-- `a` happened-before-or-equal `b`: every component of `a` is `≤` the same component of `b`. -/
def le (a b : VClock) : Bool :=
  (Array.range (Nat.max a.size b.size)).all fun i => Nat.ble (a.get i) (b.get i)

/-- Neither happened-before the other: two accesses with concurrent clocks are a race candidate
if their byte ranges overlap (`recordAccess`). -/
def concurrent (a b : VClock) : Bool := !le a b && !le b a

end VClock

/-- One memory access, for the race check. -/
inductive AccessKind where
  | read
  | write
  | atomicRead
  | atomicWrite
  deriving Repr, Inhabited, DecidableEq

def AccessKind.isWrite : AccessKind → Bool
  | .write | .atomicWrite => true
  | _ => false

def AccessKind.isAtomicWrite : AccessKind → Bool
  | .atomicWrite => true
  | _ => false

def AccessKind.isAtomic : AccessKind → Bool
  | .atomicRead | .atomicWrite => true
  | _ => false

/-- `none`: `a` and `b`, both touching the same bytes with concurrent clocks, do not race.
`some .illegal`: a data race (C11): at least one is a write and at least one is not atomic. Two
atomic accesses never race: the scheduler orders them (`ZigLean/Conc/Sched.lean`). -/
def racePair (a b : AccessKind) : Option Error :=
  if (a.isWrite || b.isWrite) && !(a.isAtomic && b.isAtomic) then some .illegal else none

/-- One thread: who spawned it (`spawner`: history, for the spawn budget and program order), and
what became of its join handle (C07). The handle is a value that any thread may hold, so the record
names no owner; it says who consumed it. The states, which are the only ones that the thread
operations reach (`Conc.Detach.HandlesOk`, `ZigLean/Conc/Detach.lean`):

| `joined` | `joiner` | `released` | the handle |
|---|---|---|---|
| `false` | `none` | `false` | open: a thread that the spawn happened before may join or detach it |
| `false` | `some j` | `false` | consumed by the join call of `j`, which waits for the end |
| `true` | `some j` | `false` | joined by `j`, which has the join edge |
| `true` | `none` | `true` | detached (it may still run), or a Linux `clone` thread that exited |

Index 0 (main) is `joined` with no joiner: it has no handle. `tls`: the thread's own instance of each
`threadlocal` global, as
`(key, instance block)` (`ZigLean/Mem/Tls.lean`); empty for a program without `threadlocal`
globals and for a thread that has not started. `gated`: a deferred `Io.Group` task
(`Thread.forkGated`); it does not start while its group still records it (`Mem.isGated`,
`ZigLean/Conc/Sched.lean`). -/
structure ThreadRec where
  spawner : ThreadId
  joined : Bool
  tls : Array (BlockId × BlockId) := #[]
  gated : Bool := false
  /-- The join obligation ended without a happens-before edge to any thread: `pthread_detach`, or
  a Linux `clone` thread's exit (`Os.markExited`). `Mem.freeRaces` then does not exempt the
  thread's accesses. -/
  released : Bool := false
  /-- The thread whose `join` call consumed the handle (`Thread.claim`). It stays after the join, so
  the end of a block knows which thread has the join edge (`Mem.freeRaces`). -/
  joiner : Option ThreadId := none
  deriving Repr, Inhabited

/-- What an `Io.Group` records (`Mem.groups`): a task, or its awaiter. std keeps both in the group's
status word (`num_running`, `have_awaiter`, `canceled`; `Group.Status`, `Io/Threaded.zig`). -/
inductive GroupEntry where
  /-- The group's task `tid`, until an await or a cancel takes it. -/
  | task (tid : ThreadId)
  /-- Thread `tid` awaits or cancels the group, from the take of its tasks until the call ends, also
  when all of them have ended (`Thread.groupTake`, `Thread.groupDone`). -/
  | awaiter (tid : ThreadId)
  deriving DecidableEq, Repr, Inhabited

def GroupEntry.isAwaiter : GroupEntry → Bool
  | .awaiter _ => true
  | .task _ => false

def GroupEntry.task? : GroupEntry → Option ThreadId
  | .task tid => some tid
  | .awaiter _ => none

/-- One recorded access, kept so a later overlapping access can check it for a race. -/
structure FootprintEntry where
  tid : ThreadId
  clock : VClock
  block : BlockId
  off : Nat
  len : Nat
  kind : AccessKind
  deriving Repr, Inhabited

/-- The ordering of an atomic op (`std.builtin.AtomicOrder`; `unordered` is outside the
subset). -/
inductive AtomicOrder where
  | relaxed | acquire | release | acqRel | seqCst
  deriving DecidableEq, Repr, Inhabited

def AtomicOrder.isAcq : AtomicOrder → Bool
  | .acquire | .acqRel | .seqCst => true
  | _ => false

def AtomicOrder.isRel : AtomicOrder → Bool
  | .release | .acqRel | .seqCst => true
  | _ => false

def AtomicOrder.isSc : AtomicOrder → Bool
  | .seqCst => true
  | _ => false

/-- One write to an atomic location (RC11, `ZigLean/Mem/Thread.lean`). -/
structure Msg where
  id : Nat
  bytes : Array Byte
  /-- The writer's clock at the write: the write happened before a thread whose clock is `≥`
  it. -/
  clock : VClock
  /-- The clock that an acquire read of this message adopts: the writer's clock for a release
  write, joined along a release sequence (the RMWs after it); empty otherwise. -/
  relClock : VClock
  /-- For an RMW: the id of the message it read. It stays right after that message. -/
  rmwOf : Option Nat := none
  /-- The thread of an atomic store or RMW (`none` for a plain write). It decides the owner check
  of a mutex unlock (`Thread.mutexOwnerCheck`, `ALoc.holder`) and whether a read is of another
  thread's message (`Mem.weakRead`). -/
  writer : Option ThreadId := none
  /-- The write was `seq_cst` (`ALoc.lastSc`). -/
  sc : Bool := false
  /-- The writer was off the SC order when it wrote the message (`Mem.scOff`). -/
  dirty : Bool := false
  deriving Repr, Inhabited

/-- An atomic location: its writes in modification order. -/
structure ALoc where
  block : BlockId
  off : Nat
  len : Nat
  msgs : Array Msg
  deriving Repr, Inhabited

/-- The differential harness's request cap (1 MiB), the legacy model default. It is selected
explicitly (`AllocPolicy.harness`); the model default has no fixed cap. -/
def maxAllocBytes : Nat := 1 <<< 20

/-- No fixed model cap: every `usize` request (fewer than 2^64 bytes) passes the size check. -/
def unboundedAllocBytes : Nat := 2 ^ 64

/-- How `@ptrFromInt` recovers a provenance when more than one block's address range covers
the address (`ptrFromAddr`): a freed block and a later block at its address (address reuse,
`docs/address-reuse.md`), or one block's one-past-the-end address that starts the next block (two
blocks may be adjacent, `docs/address-placement.md`). -/
inductive ProvenanceMode where
  /-- The default: the integer does not say which block it came from, so the recovery gives no
  provenance (`⟨none, n⟩`: the address only, every access `.illegal`). A stale integer never
  gains the provenance of the block that reuses its address. -/
  | strict
  /-- The address-sensitive contract: the address recovers the provenance of the live block that
  covers it (live blocks never share an address). A program that declares it asserts that each
  integer it converts belongs to that block, also a stale one. -/
  | liveBlock
  deriving DecidableEq, Repr, Inhabited

/-- The OS page-mapping oracle (premise OSM-01, `ZigLean/Os/Mmap.lean`). Whether an `mmap` or a
growing `mremap` fails is the allocator failure decision (`Mem.allocDenied`, one attempt index
for every request); this picks whether a growth that may move does move, and which error a length
beyond the address space gives, each from the attempt index and the requested length in bytes. -/
structure OsPolicy where
  /-- A growth with `MREMAP.MAYMOVE` moves the mapping to a fresh address. -/
  mremapMoves : Nat → Nat → Bool := fun _ _ => false
  /-- `mremap` to a length whose pages reach the end of the address space fails with
  `error.InvalidSyscallParameters` (`EINVAL`), not `error.OutOfMemory`. -/
  mremapInvalid : Nat → Nat → Bool := fun _ _ => false
  deriving Inhabited

/-- Selected allocator environment: a per-request cap, finite failure indices, an arbitrary
failure oracle over (attempt index, request bytes) and an optional live-heap budget.
The cap and finite list are special cases of the oracle (`AllocPolicy.asOracle` in
`ZigLean.Mem.AllocLemmas`).
It is not a claim about a native allocator's available memory. Addresses are not part of it:
the placement oracle (`Mem.place`) chooses the address of every block. -/
structure AllocPolicy where
  maxBytes : Nat := unboundedAllocBytes
  failures : List Nat := []
  /-- Arbitrary permitted failure decisions: `fails i n` fails attempt `i` of `n` bytes. -/
  fails : Nat → Nat → Bool := fun _ _ => false
  /-- Total live-heap bytes allowed after the request; `none` is unbounded. -/
  budget : Option Nat := none
  /-- `@ptrFromInt` of an address that more than one block covers. -/
  provenance : ProvenanceMode := .strict
  /-- The move choice of the OS page-mapping model (`ZigLean/Os/Mmap.lean`). -/
  os : OsPolicy := {}
  deriving Inhabited

/-- The oracles are functions, so they are shown opaquely. -/
instance : Repr AllocPolicy where
  reprPrec p _ := f!"\{ maxBytes := {repr p.maxBytes}, failures := {repr p.failures}, " ++
    f!"fails := <oracle>, budget := {repr p.budget}, " ++
    f!"provenance := {repr p.provenance}, os := <oracle> }"

/-- The differential harness policy: the legacy 1 MiB request cap and no other failures. -/
def AllocPolicy.harness : AllocPolicy := { maxBytes := maxAllocBytes }

/-! ## Device effects (L13, `ZigLean/Mem/Device.lean`, `docs/volatile-effects.md`)

Only the opt-in device semantics (`air2lean --device-contract`) reads or writes `Mem.dev`. The
default translation rejects every volatile access, so its programs never touch it. -/

/-- One observable device event: a volatile load (`read`) or store (`write`) of a declared
register `bits` wide at address `addr`, with the value read or written. -/
inductive DevEvent where
  | read (addr bits value : Nat)
  | write (addr bits value : Nat)
  /-- A declared `asm volatile` (by its template) with its register inputs and its output
  (`bits = 0`, `value = 0`: no output). -/
  | asm (template : String) (inputs : List Nat) (bits value : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The device's answer to a volatile read of `bits` bits at `addr`, given every event so far
(oldest first). It is arbitrary: a theorem quantifies over it. `none`: the device gives no
answer, and the read throws `.unspecified`. -/
abbrev DevOracle := List DevEvent → Nat → (bits : Nat) → Option (BitVec bits)

/-- The device's answer to a declared `asm volatile` with the template and register inputs,
given every event so far. -/
abbrev AsmOracle := List DevEvent → String → List Nat → (bits : Nat) → Option (BitVec bits)

/-- The environment and the observable trace of the device effects. -/
structure DevState where
  /-- The default oracle never answers: a device read needs an explicitly chosen oracle. -/
  oracle : DevOracle := fun _ _ _ => none
  /-- The same for the outputs of declared asm; the default never answers either. -/
  asmOracle : AsmOracle := fun _ _ _ _ => none
  /-- Every device event so far, in program order (oldest first). -/
  trace : List DevEvent := []
  deriving Inhabited

/-- The oracle is a function, so it is shown opaquely. -/
instance : Repr DevState where
  reprPrec d _ := f!"\{ oracle := <oracle>, asmOracle := <oracle>, trace := {repr d.trace} }"

/-! ## `noalias` scopes (`ZigLean/Mem/Noalias.lean`, `docs/illegal-behavior.md`) -/

/-- One access in the log of a `noalias` scope: its bytes, whether it writes, and its root, the
`noalias` parameter that the pointer of the access is based on (`none`: none of them). -/
structure NaEntry where
  block : BlockId
  off : Nat
  len : Nat
  write : Bool
  root : Option Nat
  deriving Repr, Inhabited

/-- One running call of a function with `noalias` parameters, on thread `tid`. `seen`: the
footprint entries before it are in `log` (or before the call); the ones after it are the
accesses of the instruction that the next `Zig.naMark` follows. -/
structure NaScope where
  tid : ThreadId
  seen : Nat
  log : Array NaEntry := #[]
  deriving Repr, Inhabited

/-- Address placement (MM-1, `docs/address-placement.md`): the environment's choice of the
address of each block, of every kind (global, stack, heap, allocator). `propose b` is the address
of block `b`; the model takes it if it is valid (`Mem.placeOk`), else the block gets the next
free address after every block (`Mem.top`). The oracle is an arbitrary function of the block id,
and a run is deterministic given it, so quantifying over it covers every address assignment
that keeps live blocks apart: every native layout, with or without address reuse.

Only read-only globals may overlap live blocks, each other, where their bytes agree (`Mem.sharedPlace?`).

`addrLimit` is the end of the user address space (O-H, premise SEM-07): no block ends above it,
of any kind. A theorem for every placement holds for every limit up to `2 ^ 63`, which covers
every modelled 64-bit target (user space in the lower half). The default is `2 ^ 47`, the smaller
of the two OS targets' limits (`Os.Target.addrLimit`). -/
structure Placement where
  propose : BlockId → Option Nat
  /-- The end of the user address space (module doc). -/
  addrLimit : Nat := 2 ^ 47
  addrLimit_le : addrLimit ≤ 2 ^ 63 := by decide
  /-- The start of thread `t`'s stack reserve (`Mem.withStack`, MM-18), if the placement picks
  one; an invalid proposal falls back to the first fit. For a native run it is address space the
  run never maps (premise STK-02). -/
  reserve : ThreadId → Option Nat := fun _ => none

/-- The placement that proposes nothing: every block at the next free address after every other
block, from 4096, with a 1-byte gap. Only for running a program (`#eval`, the differential
harness); a theorem about a generated program holds for every placement. -/
def Placement.fresh : Placement := { propose := fun _ => none }

instance : Inhabited Placement := ⟨.fresh⟩

/-- The oracle is a function, so it is shown opaquely. -/
instance : Repr Placement := ⟨fun _ _ => "<placement>"⟩

/-- The kernel's and libc's per-process state that the trusted OS thread primitives keep
(`ZigLean/Os/`, `docs/os-threads.md`). Only those models read or write it. -/
structure OsState where
  /-- The threads with a pending interrupt (`tgkill`/`pthread_kill` of `SIG.IO`, premise OSG-01). -/
  interrupts : Array ThreadId := #[]
  /-- The number of clock reads so far: the index of the next one into the clock oracle
  (premise OSK-01). -/
  clockReads : Nat := 0
  /-- Each thread's libc `errno` cell (a block of kind `.errno thread`), made when the thread first asks
  for its address (`Os.errnoPtr`). -/
  errno : Array (ThreadId × BlockId) := #[]
  /-- The threads that `pthread_detach` released: they stay signalable while they run. -/
  detached : Array ThreadId := #[]
  deriving Repr, Inhabited

/-- One entry of a thread's stack accounting (MM-18, `docs/architecture-audit/memory-model.md`):
a stack block (`some b`, live while the block is) or the frame charge of a recursive call
(`none`, live until `leaveFrame` closes it). -/
structure StackEntry where
  block : Option BlockId
  /-- The depth at its push: the end of the entry below it. -/
  base : Nat
  charge : Nat
  closed : Bool := false
  deriving Repr, Inhabited, DecidableEq

/-- A thread's native stack inside an OS mapping (MM-19): the offsets `[lo, hi)` of the mapping
`host`, at the addresses `[start, start + hi - lo)`. Linux `clone` gets the top of the stack
(`Os.Linux.clone`); the stack is the mapping's live part below it. While the thread runs the
mapping's first live offset is `hi` (`BlockKind.mapped`), so the mapping no longer occupies the
range and nobody can access it through the mapping; the thread's own stack blocks may lie in it,
and no other block may. The thread's end gives the range back to the mapping. -/
structure NativeStack where
  host : BlockId
  lo : Nat
  hi : Nat
  start : Nat
  deriving Repr, Inhabited, DecidableEq

/-- A thread's stack (MM-18). With a budget `S` the thread owns the reserve `[base, base + S)`,
which no other block meets, and its stack blocks and frames are charged LIFO: `entries` in push
order, popped lazily (`StackState.held`). Without a budget (`none`, the default) there is no
accounting: a stack block is placed like any other block. `native`: the thread's native stack
inside an OS mapping (MM-19), where its stack blocks may lie and no other block may. -/
structure StackState where
  budget : Option Nat := none
  base : Nat := 0
  entries : Array StackEntry := #[]
  native : Option NativeStack := none
  deriving Repr, Inhabited

/-- The key of a futex (premise OSF-02): its domain and the numeric address of the word. Linux's
`union futex_key` (v6.16 `kernel/futex/core.c`, `get_futex_key`) of a private futex is the
address space and the address; a shared futex on anonymous memory has the same address space and
address but `FUT_OFF_MMSHARED` in its offset, so the two never match. xnu's `ULK_UADDR` key is
the task and the address (process-local): `shared = true` is Linux's alone, and a Darwin row
forms only keys with `shared = false`. A process has one address space, so the model keeps only
the domain and the address.

The address is the `usize` that the kernel receives (`futexAddr` of the pointer's numeric
address), so every key is the native key's address, also for a pointer whose numeric address
lies outside `[0, 2 ^ 64)`. Two words of one block at offsets below `2 ^ 64` have different keys
without any bound on the block (`Mem.wordKey_ne_off`, `Mem.keyAt_ne_off`). -/
structure FutexKey where
  /-- A shared (not `FUTEX_PRIVATE_FLAG`) key. -/
  shared : Bool
  /-- The address of the word as a `usize`. -/
  addr : Nat
  deriving DecidableEq, Repr, Inhabited

structure Mem where
  blocks : Array Block := #[]
  /-- The address of every new block (`Mem.newAddr`). -/
  place : Placement := .fresh
  /-- The number of allocations so far (`Zig.rawAlloc`, `ZigLean/Mem/Alloc.lean`). -/
  allocs : Nat := 0
  /-- The allocation that fails: allocation number `failAt` (from 0), or none. -/
  failAt : Option Nat := none
  /-- Additional failures and the request-size bound. Defaults preserve the legacy model. -/
  allocPolicy : AllocPolicy := {}
  /-- The thread that is running right now. -/
  current : ThreadId := 0
  /-- `clocks[t]`: thread `t`'s own vector clock. Same size as `threads`. -/
  clocks : Array VClock := #[#[]]
  /-- `threads[t]`: bookkeeping for thread `t`, `t > 0` (`ZigLean/Mem/Thread.lean`). -/
  threads : Array ThreadRec := #[{ spawner := 0, joined := true }]
  /-- `born[t]`: the spawner's clock at the spawn of thread `t` (C07). Same size as `threads`. A
  thread that consumes the handle of `t` must have a clock above it (`Thread.handleOpen`): std's
  `join` and `detach` read what the spawner wrote before the thread started. -/
  born : Array VClock := #[#[]]
  /-- Every access recorded so far, across every thread. -/
  footprint : Array FootprintEntry := #[]
  /-- The atomic locations (RC11, `ZigLean/Mem/Thread.lean`). -/
  atomics : Array ALoc := #[]
  /-- `(t, loc, id)`: the last message of atomic location `loc` that thread `t` read or wrote. -/
  seen : Array (ThreadId × Nat × Nat) := #[]
  /-- The id of the next message. -/
  nextMsg : Nat := 0
  /-- The futex queue (the kernel's state, `ZigLean/Mem/Thread.lean`): the threads that wait at
  a futex, and its key (`FutexKey`: domain and numeric address, not the provenance pointer). A
  wake picks among them (`Thread.wakeSet`): the order is not a wake order. -/
  waiters : Array (ThreadId × FutexKey) := #[]
  /-- The threads that a futex wake woke: their wait goes on at their next turn. -/
  woken : Array ThreadId := #[]
  /-- What each `Io.Group` records, by the group's address: its tasks that no `await` or `cancel` has
  taken yet, in the order of their spawn, or the thread that awaits or cancels it
  (`ZigLean/Mem/Thread.lean`). -/
  groups : Array (Ptr × GroupEntry) := #[]
  /-- The thread-assignment budget of the `fallible` spawn policy (`ZigLean/Conc/Spawn.lean`):
  at most this many assigned child threads that no join has reclaimed. `none` (the default) sets
  no budget. The `available` policy ignores it. -/
  spawnLimit : Option Nat := none
  /-- The `Io` tasks with a cancelation request (`Io.Group.cancel`, `Io.Future.cancel`) that no
  cancelation point has delivered yet (`ZigLean/Mem/Thread.lean`, `ZigLean/Conc/Future.lean`,
  `docs/std-models.md` §Cancelation). Empty in every program without a cancel. -/
  cancels : Array ThreadId := #[]
  /-- The device oracle and the trace of device events (`ZigLean/Mem/Device.lean`). -/
  dev : DevState := {}
  /-- The installed environment of the bound OS primitives (`ZigLean/Env/Linux.lean`, E03). The
  default has no open handle, so a program that never calls one is unaffected. -/
  host : Env.Host := {}
  /-- `stacks[t]`: thread `t`'s stack budget, reserve and LIFO accounting (MM-5, MM-18;
  `Mem.stackOf`). Empty (the default, and every generated `mem0`): no thread has a budget, and a
  statement about such a memory assumes that the native stack holds every call chain it reaches
  (premise STK-01, `docs/premises.md`). `Mem.withStack` gives the main thread one. -/
  stacks : Array StackState := #[]
  /-- The running calls of functions with `noalias` parameters, innermost last
  (`ZigLean/Mem/Noalias.lean`). Empty in every program without one. -/
  noalias : Array NaScope := #[]
  /-- The explicit oracle of arbitrary words (`arbitraryWord`,
  `docs/allocator-model.md`): query `k` (from 0, in execution order) returns `arbitrary[k]`,
  `0` past the end. `@returnAddress()` and an `undefined` pointer operand read it. Every finite
  run makes finitely many queries, so a theorem about every initial `Mem` holds for every
  sequence of values; nothing ties a value to a real code address. -/
  arbitrary : Array (BitVec 64) := #[]
  /-- The number of `arbitraryWord` queries so far. -/
  arbitraryNext : Nat := 0
  /-- The state of the trusted OS thread primitives (`ZigLean/Os/`). -/
  os : OsState := {}
  /-- The threads off the SC order (premise ORD-07, `ZigLean/Mem/Thread.lean` §SC order): what
  such a thread knows of the other threads came to it by an edge that the order of the `seq_cst`
  operations need not respect, so no `seq_cst` floor holds for it. -/
  scOff : Array ThreadId := #[]
  /-- `(t, b, o)`: thread `t` compared the futex word at offset `o` of block `b` with its newest
  value (`Thread.futexWait`), so a write of the word by another thread runs after that compare. -/
  compared : Array (ThreadId × BlockId × Nat) := #[]
  /-- The address ranges `(address, bytes)` that threads off the SC order freed. A thread whose new
  block reuses one runs after that free (`Mem.reusesDirty`). -/
  dirtyFree : Array (Nat × Nat) := #[]
  /-- The step count (`Zig.tick`): one per loop-body run and per entry into a function of a
  recursive call group (`docs/sep-full-state.md` §Step ticks). An observation of the run only: no
  native counterpart, no other primitive reads or writes it, and it never fails (SEM-05). -/
  ticks : Nat := 0
  deriving Repr, Inhabited

/-- Thread `t` is a deferred task (`ThreadRec.gated`) that its group still records: no `await` or
`cancel` of the group has taken it (`Thread.groupTake`), so it has not started. -/
def Mem.isGated (m : Mem) (t : ThreadId) : Bool :=
  (m.threads[t]?.map (·.gated)).getD false && m.groups.any (·.2 == .task t)

/-- A thread awaits or cancels the group at `g` right now (`GroupEntry.awaiter`). -/
def Mem.groupAwaited (m : Mem) (g : Ptr) : Bool :=
  m.groups.any fun e => e.1 == g && e.2.isAwaiter

/-- The tasks that the group at `g` records, in the order of their spawn. -/
def Mem.groupTasks (m : Mem) (g : Ptr) : Array ThreadId :=
  m.groups.filterMap fun e => if e.1 == g then e.2.task? else none

/-- The state of a function that uses memory. -/
abbrev MemM (α : Type) := StateT Mem Result α

/-- The body monad of a function that uses memory: its locals over `MemM`. -/
abbrev MM (σ α : Type) := StateT σ MemM α

/-- The next value of the explicit oracle `Mem.arbitrary`. No memory access. -/
def arbitraryWord : MemM (BitVec 64) := do
  let m ← get
  set { m with arbitraryNext := m.arbitraryNext + 1 }
  pure (m.arbitrary.getD m.arbitraryNext 0)

/-- **One step** (`Mem.ticks`): the counter goes up by one. It never fails and never blocks, and
nothing else changes. Loop bodies and the entries of recursive call groups are to start with it
(the translator does not emit it yet, `docs/sep-full-state.md` §Step ticks); the full-state logic
pays it with a credit or runs it unmetered (`ZigLean/Sep/Core/Tick.lean`). -/
def tick : MemM Unit := modify fun m => { m with ticks := m.ticks + 1 }

/-- `@returnAddress()`: an arbitrary `usize` (`arbitraryWord`). Allocators only pass it along
as `ret_addr`. -/
def returnAddress : MemM (BitVec 64) := arbitraryWord

/-- An `undefined` pointer operand (e.g. the `ptr` of
`std.heap.page_allocator`): a pointer without a block at a negative offset, which has no address
(`addrIn`). `Ptr.isUndef` says what an operation does with it. An arbitrary but fixed address (the
oracle word alone) would claim too much: each use of an LLVM `undef` may see another value, so a
native `ReleaseSafe` build finds bit 1 of `@intFromPtr(p)` both clear and set
(`tests/roadmap/undef-operands`). The oracle word keeps two `undefined` pointers from being
provably the same pointer. -/
def undefPtr : MemM Ptr := do
  pure ⟨none, -1 - (← arbitraryWord).toNat⟩

/-- `n` rounded up to a multiple of `a` (`a = 0`: `n`). -/
def alignUp (n a : Nat) : Nat := if a = 0 then n else (n + a - 1) / a * a

/-- The block and the offset of an access of `n` bytes at `p` that needs alignment `align`.
Throws `.illegal` if the block is dead, the bytes are not all in the block (for an OS mapping:
not all at or above its first live offset; for an `errno` cell: of another thread,
`BlockKind.accessLo`), or the address is not a multiple of `align`. -/
def Mem.access (m : Mem) (p : Ptr) (n align : Nat) : Result (BlockId × Block × Nat) :=
  match p.block with
  | none => throw .illegal
  | some b =>
    match m.blocks[b]? with
    | none => throw .illegal
    | some blk =>
      if blk.live ∧ 0 ≤ p.off ∧ p.off + n ≤ blk.bytes.size ∧ (blk.addr + p.off.toNat) % align = 0 ∧
          blk.kind.accessLo m.current ≤ p.off.toNat
      then pure (b, blk, p.off.toNat) else throw .illegal

/-- `Mem.access` throws only `.illegal`. -/
theorem access_cases (m : Mem) (p : Ptr) (n al : Nat) :
    m.access p n al = throw .illegal ∨ ∃ b blk o, m.access p n al = pure (b, blk, o) := by
  unfold Mem.access
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · split
      · exact .inr ⟨_, _, _, rfl⟩
      · exact .inl rfl

/-- An access check always returns a checked location or an error, in every memory. -/
theorem Mem.access_run_ne_none (m : Mem) (p : Ptr) (n align : Nat) :
    (m.access p n align).run ≠ none := by
  rcases access_cases m p n align with h | ⟨b, blk, o, h⟩
  · rw [h]
    exact Result.throw_run_ne_none _
  · rw [h]
    exact Result.pure_run_ne_none _

/-- `Mem.access` for a write: a write to a `const` global throws `.illegal`. -/
def Mem.accessW (m : Mem) (p : Ptr) (n align : Nat) : Result (BlockId × Block × Nat) := do
  let r ← m.access p n align
  if r.2.1.kind = .constGlobal then throw .illegal else pure r

/-- The write access check also always returns a location or an error. -/
theorem Mem.accessW_run_ne_none (m : Mem) (p : Ptr) (n align : Nat) :
    (m.accessW p n align).run ≠ none := by
  unfold Mem.accessW
  refine Result.bind_run_ne_none (m.access_run_ne_none p n align) fun r => ?_
  split
  · exact Result.throw_run_ne_none _
  · exact Result.pure_run_ne_none _

private def writeBytesArray (a : Array Byte) (o : Nat) (bs : Array Byte) : Array Byte :=
  a.extract 0 o ++ bs ++ a.extract (o + bs.size) a.size

/-- `a` with the bytes from offset `o` on replaced by `bs` (`o + bs.size ≤ a.size`).
The kernel shares the unchanged suffix instead of rebuilding it with `Array.push`.
`writeBytes_eq` proves equality to the original array-splice equation for every
input, in bounds or not. Keep the implementation opaque to elaborator unification;
symbolic proofs use that equation instead of expanding concrete byte lists. -/
@[irreducible] def writeBytes (a : Array Byte) (o : Nat) (bs : Array Byte) : Array Byte :=
  let xs := a.toList
  (xs.take o ++ bs.toList ++ xs.drop (o + bs.size)).toArray

/-- The original array-splice equation. No bounds assumption is required. -/
theorem writeBytes_eq (a : Array Byte) (o : Nat) (bs : Array Byte) :
    writeBytes a o bs = a.extract 0 o ++ bs ++ a.extract (o + bs.size) a.size := by
  apply Array.ext'
  simp only [writeBytes, List.toList_toArray, Array.toList_append, Array.toList_extract,
    List.extract, List.drop_zero, Nat.sub_zero, ← Array.length_toList, ← List.length_drop,
    List.take_length]

/-- `a` with `bs[i]` written at `o + i` for every `i` from `i` on, one `set!` each: in place
when `a` is unshared, so a store costs its own bytes, not the block's. -/
private def writeBytesLoop (a : Array Byte) (o : Nat) (bs : Array Byte) (i : Nat) : Array Byte :=
  if h : i < bs.size then writeBytesLoop (a.set! (o + i) bs[i]) o bs (i + 1) else a
termination_by bs.size - i

private theorem writeBytesLoop_getElem? (a : Array Byte) (o : Nat) (bs : Array Byte) (i : Nat)
    (hfit : o + bs.size ≤ a.size) (j : Nat) :
    (writeBytesLoop a o bs i)[j]? = if o + i ≤ j ∧ j < o + bs.size then bs[j - o]? else a[j]? := by
  induction a, i using writeBytesLoop.induct o bs with
  | case1 a i h ih =>
    rw [writeBytesLoop, dif_pos h, ih (by simpa using hfit)]
    by_cases hji : j = o + i
    · subst hji
      simp [h, show o + i < a.size by omega]
    · by_cases hin : o + (i + 1) ≤ j ∧ j < o + bs.size
      · rw [if_pos hin, if_pos (by omega)]
      · rw [if_neg hin, if_neg (by omega)]
        simp [Ne.symm hji]
  | case2 a i h =>
    rw [writeBytesLoop, dif_neg h, if_neg (by omega)]

/-- The compiled `writeBytes`: the in-place loop when `bs` fits, else the splice. -/
private def writeBytesImpl (a : Array Byte) (o : Nat) (bs : Array Byte) : Array Byte :=
  if o + bs.size ≤ a.size then writeBytesLoop a o bs 0 else writeBytesArray a o bs

/-- The compiler uses native array operations through a checked function equality (a store
that fits writes its bytes in place); kernel reduction continues to use the list spine above. -/
@[csimp] private theorem writeBytes_eq_impl : writeBytes = writeBytesImpl := by
  funext a o bs
  rw [writeBytes_eq, writeBytesImpl]
  split
  · next hfit =>
    symm
    apply Array.ext_getElem?
    intro j
    rw [writeBytesLoop_getElem? a o bs 0 hfit j]
    simp only [Array.getElem?_append, Array.getElem?_extract, Array.size_append,
      Array.size_extract, Nat.add_zero]
    rw [Nat.min_eq_left (by omega : o ≤ a.size), Nat.min_self, Nat.sub_zero, Nat.zero_add]
    by_cases h1 : j < o
    · simp [h1, show j < o + bs.size by omega, show ¬ o ≤ j by omega]
    · by_cases h2 : j < o + bs.size
      · simp [h1, h2, show o ≤ j by omega]
      · rw [if_neg (by omega), if_neg h2]
        by_cases h3 : j < a.size
        · rw [if_pos (by omega)]; congr 1; omega
        · rw [if_neg (by omega)]; simp; omega
  · rfl

/-- The race error of the first (chronologically earliest) footprint entry of `fp` that overlaps
`block`/`off`/`len` with a concurrent clock and races with `kind` (`racePair`); `none` if no
entry races. `Array.findSome?` searches in order, so this matches recording the accesses one at a
time and stopping at the first conflict. A zero-length access (or entry) touches no byte, so it
races with nothing. -/
def raceAt (fp : Array FootprintEntry) (clock : VClock) (block : BlockId) (off len : Nat)
    (kind : AccessKind) : Option Error :=
  fp.findSome? fun e =>
    if e.block == block && 0 < len && 0 < e.len && off < e.off + e.len && e.off < off + len &&
        VClock.concurrent e.clock clock then racePair e.kind kind
    else none

/-- Only the main thread can run: it is the current thread and every spawned thread has been
joined. Then no recorded access is concurrent with the current one: the main thread's own
accesses happened before, and a join merged each joined thread's clock (which covers that
thread's accesses and, through its own joins, its children's) into the joiner's. A `released`
record (a detach, or a Linux `clone` thread's exit) is consumed without that merge, so it does
not count as joined: after `Thread.detach` the detached thread's accesses are still concurrent
with `main`'s (`docs/architecture-audit/2026-12-08-detached-solo-race.md`). -/
def Mem.solo (m : Mem) : Bool := m.current == 0 && m.threads.all fun r => r.joined && !r.released

/-- Block `b` is some thread's `errno` cell. -/
def Mem.isErrno (m : Mem) (b : BlockId) : Bool :=
  match m.blocks[b]? with
  | some { kind := .errno _, .. } => true
  | _ => false

/-- The race check of `recordAccess`: `raceAt` over the footprint, skipped when `m.solo` and for a
thread's `errno` cell. In every memory that a run from `Mem.ofGlobals` reaches, `raceAt` is `none`
in both cases, so the skip changes no outcome. With `m.solo` (`raceCheck_eq_raceAt` states it for
single-thread memories) it keeps a single-thread run linear instead of quadratic in its number of
accesses (MM-14). An access to an `errno` cell by another thread is `.illegal` before this check
(`Mem.access`, `BlockKind.accessLo`), so every recorded access to it is its owner's. A thread's
triple holds in every memory, also one whose record no run makes, so the check says it itself. -/
def raceCheck (m : Mem) (clock : VClock) (block : BlockId) (off len : Nat) (kind : AccessKind) :
    Option Error :=
  if m.solo || m.isErrno block then none else raceAt m.footprint clock block off len kind

/-- Thread `t` is on the SC order. -/
def Mem.onSc (m : Mem) (t : ThreadId) : Bool := !m.scOff.contains t

/-- `Mem.scOff` after the current thread leaves the SC order if `b`. -/
def Mem.scOffIf (m : Mem) (b : Bool) : Array ThreadId :=
  if b && m.onSc m.current then m.scOff.push m.current else m.scOff

/-- The current thread leaves the SC order if `b`; nothing else changes. -/
def Mem.leaveSc (m : Mem) (b : Bool) : Mem := { m with scOff := m.scOffIf b }

section

variable (m : Mem) (b : Bool)

@[simp] theorem Mem.leaveSc_blocks : (m.leaveSc b).blocks = m.blocks := rfl
@[simp] theorem Mem.leaveSc_place : (m.leaveSc b).place = m.place := rfl
@[simp] theorem Mem.leaveSc_allocs : (m.leaveSc b).allocs = m.allocs := rfl
@[simp] theorem Mem.leaveSc_failAt : (m.leaveSc b).failAt = m.failAt := rfl
@[simp] theorem Mem.leaveSc_allocPolicy : (m.leaveSc b).allocPolicy = m.allocPolicy := rfl
@[simp] theorem Mem.leaveSc_current : (m.leaveSc b).current = m.current := rfl
@[simp] theorem Mem.leaveSc_clocks : (m.leaveSc b).clocks = m.clocks := rfl
@[simp] theorem Mem.leaveSc_threads : (m.leaveSc b).threads = m.threads := rfl
@[simp] theorem Mem.leaveSc_footprint : (m.leaveSc b).footprint = m.footprint := rfl
@[simp] theorem Mem.leaveSc_atomics : (m.leaveSc b).atomics = m.atomics := rfl
@[simp] theorem Mem.leaveSc_seen : (m.leaveSc b).seen = m.seen := rfl
@[simp] theorem Mem.leaveSc_nextMsg : (m.leaveSc b).nextMsg = m.nextMsg := rfl
@[simp] theorem Mem.leaveSc_waiters : (m.leaveSc b).waiters = m.waiters := rfl
@[simp] theorem Mem.leaveSc_woken : (m.leaveSc b).woken = m.woken := rfl
@[simp] theorem Mem.leaveSc_groups : (m.leaveSc b).groups = m.groups := rfl
@[simp] theorem Mem.leaveSc_spawnLimit : (m.leaveSc b).spawnLimit = m.spawnLimit := rfl
@[simp] theorem Mem.leaveSc_cancels : (m.leaveSc b).cancels = m.cancels := rfl
@[simp] theorem Mem.leaveSc_dev : (m.leaveSc b).dev = m.dev := rfl
@[simp] theorem Mem.leaveSc_host : (m.leaveSc b).host = m.host := rfl
@[simp] theorem Mem.leaveSc_stacks : (m.leaveSc b).stacks = m.stacks := rfl
@[simp] theorem Mem.leaveSc_noalias : (m.leaveSc b).noalias = m.noalias := rfl
@[simp] theorem Mem.leaveSc_arbitrary : (m.leaveSc b).arbitrary = m.arbitrary := rfl
@[simp] theorem Mem.leaveSc_arbitraryNext : (m.leaveSc b).arbitraryNext = m.arbitraryNext := rfl
@[simp] theorem Mem.leaveSc_os : (m.leaveSc b).os = m.os := rfl
@[simp] theorem Mem.leaveSc_compared : (m.leaveSc b).compared = m.compared := rfl
@[simp] theorem Mem.leaveSc_dirtyFree : (m.leaveSc b).dirtyFree = m.dirtyFree := rfl
@[simp] theorem Mem.leaveSc_ticks : (m.leaveSc b).ticks = m.ticks := rfl

end

/-- `Mem.dirtyFree` after the current thread frees the `n` bytes at address `A`. -/
def Mem.freedRange (m : Mem) (A n : Nat) : Array (Nat × Nat) :=
  if m.onSc m.current then m.dirtyFree else m.dirtyFree.push (A, n)

/-- A new block of `n` bytes at address `A` reuses bytes that a thread off the SC order freed. The
free happens before the allocation (C11 7.22.3), as the end of a thread does before its join, so
the allocating thread leaves the SC order with it. -/
def Mem.reusesDirty (m : Mem) (A n : Nat) : Bool :=
  m.dirtyFree.any fun (B, k) => decide (A < B + k) && decide (B < A + n)

/-- An access of the kind `kind` to the `n` bytes at offset `o` of block `b` is an atomic write of
bytes in which another thread compared a futex word (`Mem.compared`). The compare read an older
value, and that edge is not in the SC order: the writer leaves it. -/
def Mem.writesCompared (m : Mem) (b : BlockId) (o n : Nat) (kind : AccessKind) : Bool :=
  kind.isAtomicWrite &&
    m.compared.any fun (t, b', o') => t != m.current && b' == b && o' < o + n && o < o' + 4

/-- Record one access at `block`/`off`/`len` by the current thread (`ZigLean/Mem/Thread.lean`),
checking it against every earlier overlapping access from a concurrent thread (`racePair`, via
`raceCheck`). Throws the race's error before recording anything. -/
def recordAccess (block : BlockId) (off len : Nat) (kind : AccessKind) : MemM Unit := do
  let m ← get
  let t := m.current
  let clock := VClock.bump (m.clocks[t]!) t
  match raceCheck m clock block off len kind with
  | some err => throw err
  | none =>
    -- First, while nothing of `m` is updated: a use of `m` after the `push` would make it copy the
    -- whole footprint, at every access.
    let scOff := m.scOffIf (m.writesCompared block off len kind)
    set { m with
      clocks := m.clocks.set! t clock,
      footprint := m.footprint.push { tid := t, clock, block, off, len, kind },
      scOff }

/-- Recording an access always returns or reports a race, including in malformed memories. -/
theorem recordAccess_run_ne_none (block : BlockId) (off len : Nat) (kind : AccessKind) :
    ∀ m, ((recordAccess block off len kind).run m).run ≠ none := by
  unfold recordAccess
  refine M.bind_run_ne_none M.get_run_ne_none fun _ => ?_
  -- Without match reduction, so `split` cases on the race check's result even when it is a
  -- constant: the proof does not depend on what the check computes.
  dsimp -iota only
  split
  · exact M.throw_run_ne_none _
  · exact M.set_run_ne_none _

/-- `e` without its accesses to offsets `≥ S` of block `b`: an entry that starts there gets the
empty clock (it happened before every access, so it races with none and every clock covers it;
its place in the record stays, so `NaScope.seen` keeps pointing at the same entries), and one that
crosses `S` ends there. -/
def FootprintEntry.forgetFrom (b : BlockId) (S : Nat) (e : FootprintEntry) : FootprintEntry :=
  if e.block = b ∧ S ≤ e.off then { e with clock := #[] }
  else if e.block = b ∧ S < e.off + e.len then { e with len := S - e.off }
  else e

/-- **Revived bytes have no access history.** The offsets `≥ S` of block `b` are dead (past its
end); a step that brings them to life (an in-place growth: `Os.mremap`) first
forgets every recorded access to them, so they start as the bytes of a new block do (natively the
growth maps new pages or hands out memory the allocator owned). The accesses to offsets `< S` and
to every other block stay. -/
def Mem.forgetFrom (m : Mem) (b : BlockId) (S : Nat) : Mem :=
  { m with footprint := m.footprint.map (FootprintEntry.forgetFrom b S) }

/-- The atomic location `l` overlaps the bytes `o..o+len` of block `b` (zero bytes overlap
nothing). -/
def ALoc.hits (b o len : Nat) (l : ALoc) : Bool :=
  l.block == b && 0 < len && 0 < l.len && o < l.off + l.len && l.off < o + len

/-- The indices of the atomic locations of `m` that do not overlap the bytes `o..o+len` of block
`b`, in order (`Mem.retire`). -/
def Mem.retireIdx (m : Mem) (b : BlockId) (o len : Nat) : Array Nat :=
  (m.atomics.zipIdx.filter fun (l, _) => !l.hits b o len).map (·.2)

/-- **`m` without the atomic locations over the bytes `o..o+len` of block `b`**: they are
removed with their messages, and the threads' views of the others re-indexed. A mixed-size
atomic access retires the locations it overlaps (`retireAt`, `ZigLean/Mem/Thread.lean`), and a
step that ends live bytes retires the locations over them (`Os.munmap`, `Mem.mremapShrunk`):
bytes that come alive again later (a growth in place) start without an
atomic location, as the bytes of a new block do, so no atomic read of them reads a message from
before they ended. -/
def Mem.retire (m : Mem) (b : BlockId) (o len : Nat) : Mem :=
  { m with
    atomics := (m.retireIdx b o len).map (m.atomics[·]!)
    seen := m.seen.filterMap fun (t, j, id) =>
      ((m.retireIdx b o len).idxOf? j).map fun j' => (t, j', id) }

/-- Record an access of `n` bytes at offset `o` of block `b`, whose state `blk` `Mem.access` just
returned. **A `const` global records nothing**: no step ever records a write to one (a write
access to it throws `.illegal` before recording: `Mem.accessW`, the atomic writes, the claims of
`ZigLean/External.lean`, and this function for a write kind), so a read of one races with
nothing, and nothing else reads its record (`docs/architecture-audit/memory-model.md`, MM-20).
A const read thus changes no state at all, as natively a load of read-only memory does not. -/
def recordAccessIn (b : BlockId) (blk : Block) (o n : Nat) (kind : AccessKind) : MemM Unit :=
  if blk.kind = .constGlobal then
    if kind.isWrite then throw .illegal else pure ()
  else recordAccess b o n kind

def loadBytes (p : Ptr) (n align : Nat) (kind : AccessKind := .read) : MemM (Array Byte) := do
  let (b, blk, o) ← (← get).access p n align
  recordAccessIn b blk o n kind
  pure (blk.bytes.extract o (o + n))

/-- A genuinely unused AIR load still reads its entire byte range, checking provenance,
bounds, alignment and races. Its bytes are not decoded into an unused typed value. -/
def loadDiscardBytes (n align : Nat) (p : Ptr) : MemM Unit := do
  let (b, blk, o) ← (← get).access p n align
  recordAccessIn b blk o n .read
  pure ()

def storeBytes (p : Ptr) (align : Nat) (bs : Array Byte) (kind : AccessKind := .write) : MemM Unit := do
  let m ← get
  let (b, blk, o) ← m.accessW p bs.size align
  recordAccess b o bs.size kind
  let m ← get
  set { m with blocks := m.blocks.set! b { blk with bytes := writeBytes blk.bytes o bs } }

/-- The compiled `storeBytes`: the same steps, but the block is changed where the memory holds
it (`Array.modify`), so no other reference shares its bytes and `writeBytes` writes them in
place. `storeBytes` above copies the whole block on every store, which makes a loop of stores
into one block quadratic in the block's size. -/
private def storeBytesImpl (p : Ptr) (align : Nat) (bs : Array Byte) (kind : AccessKind := .write) :
    MemM Unit := do
  let (b, _, o) ← (← get).accessW p bs.size align
  recordAccess b o bs.size kind
  modify fun m => { m with blocks := m.blocks.modify b fun blk => { blk with bytes := writeBytes blk.bytes o bs } }

private theorem storeBytes_run_eq_impl (p : Ptr) (align : Nat) (bs : Array Byte) (kind : AccessKind)
    (m : Mem) : (storeBytes p align bs kind).run m = (storeBytesImpl p align bs kind).run m := by
  have hblk : ∀ b blk o, m.access p bs.size align = pure (b, blk, o) → m.blocks[b]? = some blk := by
    intro b blk o h
    unfold Mem.access at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; assumption
        · cases h
  have hset : ∀ (xs : Array Block) b blk (f : Block → Block), xs[b]? = some blk →
      xs.set! b (f blk) = xs.modify b f := by
    intro xs b blk f h
    apply Array.ext_getElem?
    intro j
    rw [Array.getElem?_modify, Array.set!, Array.getElem?_setIfInBounds]
    by_cases hj : b = j
    · subst hj
      rcases Nat.lt_or_ge b xs.size with hlt | hge
      · have hx : xs[b] = blk := by simpa [hlt] using h
        simp [hlt, hx]
      · simp [Array.getElem?_eq_none hge] at h
    · simp [hj]
  -- Both sides run the same `Mem.accessW`; the proof uses only that a location it returns is the
  -- block the memory holds, never which accesses it refuses.
  have hw : m.accessW p bs.size align = throw .illegal ∨
      ∃ b blk o, m.accessW p bs.size align = pure (b, blk, o) ∧ m.blocks[b]? = some blk := by
    unfold Mem.accessW
    rcases access_cases m p bs.size align with h | ⟨b, blk, o, h⟩
    · rw [h]; exact .inl rfl
    · rw [h]
      simp only [pure_bind]
      split
      · exact .inl rfl
      · exact .inr ⟨b, blk, o, rfl, hblk b blk o h⟩
  simp only [storeBytes, storeBytesImpl, StateT.run_bind, StateT.run_get, pure_bind,
    liftM, monadLift, MonadLift.monadLift]
  rcases hw with h | ⟨b, blk, o, h, hb⟩
  · rw [h]; rfl
  · rw [h, show (StateT.lift (pure (b, blk, o)) : MemM _).run m = pure ((b, blk, o), m) from rfl]
    unfold recordAccess
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · rfl
    · have := hset m.blocks b blk (fun blk => { blk with bytes := writeBytes blk.bytes o bs }) hb
      simp only [StateT.run_set, StateT.run_modify, pure_bind, this]

/-- The compiler runs `storeBytesImpl`; the kernel and every proof keep `storeBytes` (the
lemmas that unfold it, e.g. `storeBytes_ok`, stay as they are). A change to `storeBytes` that
`storeBytesImpl` does not mirror fails this theorem, so the two cannot drift apart. -/
@[csimp] private theorem storeBytes_eq_impl : @storeBytes = @storeBytesImpl := by
  funext p align bs kind
  exact StateT.ext fun m => storeBytes_run_eq_impl p align bs kind m

/-- `blk` does not constrain a range `[A, A + n)`: it is dead, one of the two ranges is empty, or
they are disjoint. Zig guarantees disjoint storage for live objects, nothing else (no gap, no
order, no separation for a zero-size object). A block occupies its live bytes
`[addr + lo, addr + size)`, `lo` its first live offset (`BlockKind.liveLo`, 0 but for an OS
mapping): the pages below `lo` of a mapping were unmapped or are a thread's stack (MM-19,
`Os.Linux.clone`), and other blocks may lie there. -/
def Block.clearOf (blk : Block) (A n : Nat) : Bool :=
  !blk.live || n == 0 || decide (blk.bytes.size ≤ blk.kind.liveLo) ||
    decide (A + n ≤ blk.addr + blk.kind.liveLo) || decide (blk.addr + blk.bytes.size ≤ A)

/-- No live block's address range meets `[A, A + n)` (`Block.clearOf`). -/
def Mem.addrFree (m : Mem) (A n : Nat) : Bool :=
  m.blocks.all (·.clearOf A n)

/-- One past the end of a native stack. -/
def NativeStack.stop (ns : NativeStack) : Nat := ns.start + (ns.hi - ns.lo)

/-- The native stack `ns` does not meet `[A, A + n)`. -/
def NativeStack.clearOf (ns : NativeStack) (A n : Nat) : Bool :=
  n == 0 || decide (A + n ≤ ns.start) || decide (ns.stop ≤ A)

/-- `[A, A + n)` lies inside the native stack `ns`. -/
def NativeStack.holds (ns : NativeStack) (A n : Nat) : Bool :=
  decide (ns.start ≤ A) && decide (A + n ≤ ns.stop)

/-- The reserves of `s` (`[base, base + S)` with a budget `S`, and its native stack, MM-19) do not
meet `[A, A + n)`. -/
def StackState.reserveClear (s : StackState) (A n : Nat) : Bool :=
  (match s.budget with
   | none => true
   | some S => n == 0 || S == 0 || decide (A + n ≤ s.base) || decide (s.base + S ≤ A)) &&
  (match s.native with
   | none => true
   | some ns => ns.clearOf A n)

/-- No thread's stack reserve meets `[A, A + n)` (MM-18, MM-19). -/
def Mem.reservesFree (m : Mem) (A n : Nat) : Bool :=
  m.stacks.all (·.reserveClear A n)

/-- `A` is an address for a new block of `size` bytes with alignment `align` that the live blocks
allow: not 0, a multiple of the alignment, the block inside the address space
(`Placement.addrLimit`), and disjoint from every live block (`Mem.addrFree`). -/
def Mem.fitOk (m : Mem) (A size align : Nat) : Bool :=
  decide (0 < A) && decide (A % align = 0) && decide (A + size ≤ m.place.addrLimit) &&
    m.addrFree A size

/-- `A` is a valid address for a new block of `size` bytes with alignment `align`: exactly what
Zig guarantees about the address of an object (`Mem.fitOk`), outside every thread's stack reserve
(`Mem.reservesFree`, MM-18: a native run never maps a reserve, premise STK-02). It may be the
address of a dead block (reuse) and it may be adjacent to a live one. -/
def Mem.placeOk (m : Mem) (A size align : Nat) : Bool :=
  m.fitOk A size align && m.reservesFree A size

/-- The placement's address for the next block, if it is valid (`Mem.placeOk`). -/
def Mem.placed? (m : Mem) (size align : Nat) : Option Nat :=
  match m.place.propose m.blocks.size with
  | some A => if m.placeOk A size align then some A else none
  | none => none

/-- One past the end of a thread's stack reserves (0 without a budget or a native stack). -/
def StackState.reserveEnd (s : StackState) : Nat :=
  Nat.max
    (match s.budget with
     | some S => s.base + S + 1
     | none => 0)
    (match s.native with
     | some ns => ns.stop + 1
     | none => 0)

/-- One past the end of every block, dead or live, and of every stack reserve, plus a gap byte;
at least 4096. The fallback address of a new block (`Mem.newAddr`) starts here, so it is clear of
every block and every reserve. -/
def Mem.top (m : Mem) : Nat :=
  m.stacks.foldl (fun t s => Nat.max t s.reserveEnd)
    (m.blocks.foldl (fun t blk => Nat.max t (blk.addr + blk.bytes.size + 1)) 4096)

/-- The address of a new block: the placement's (`Mem.placed?`), or `Mem.top` rounded up to
`align`. -/
def Mem.newAddr (m : Mem) (size align : Nat) : Nat :=
  match m.placed? size align with
  | some A => A
  | none => alignUp m.top align

/-- The new block fits inside the address space (`Placement.addrLimit`): always for a placed
address (`Mem.placeOk`), and for the fallback after `Mem.top` while that ends inside it. -/
def Mem.roomFor (m : Mem) (size align : Nat) : Bool :=
  decide (m.newAddr size align + size ≤ m.place.addrLimit)

/-! ## Stack regions (MM-18, `docs/architecture-audit/memory-model.md`)

A thread with a stack budget `S` owns the reserve `[base, base + S)`, which every other placement
avoids (`Mem.placeOk`, `Mem.top`, `Mem.mappingRoom`). Its stack blocks
(`alloc .stack`) and the frames of its recursive calls (`enterFrame`) are charged LIFO: a new entry
charges `stackCharge size align` (`frameBase` for a frame) and overflows when the depth would pass
`S`. The addresses stay the placement's (native code reorders and shares stack slots, MM-18 E1,
E1', E2); a block that the placement does not place goes to the LIFO fallback inside the reserve,
just below the held entries. An entry pops when it and every entry above it are dead (lazily,
`StackState.held`), so a `free` of the top block gives its charge back and an out-of-order `free`
gives it back late, never early. -/

/-- Thread `t`'s stack state (none recorded: no budget). -/
def Mem.stackOf (m : Mem) (t : ThreadId) : StackState := m.stacks.getD t default

/-- `ss` with thread `t`'s stack state `s` (padded with states without a budget). -/
def setStackAt (ss : Array StackState) (t : ThreadId) (s : StackState) : Array StackState :=
  if t < ss.size then ss.set! t s else (ss ++ Array.replicate (t - ss.size) default).push s

/-- The entry is live: its block is live, or its frame is not closed. -/
def StackEntry.liveIn (blocks : Array Block) (e : StackEntry) : Bool :=
  match e.block with
  | some b => (blocks[b]?.map (·.live)).getD false
  | none => !e.closed

/-- The entries up to the topmost live one; the dead ones above it are popped. -/
def StackState.held (s : StackState) (blocks : Array Block) : Array StackEntry :=
  s.entries.popWhile (!·.liveIn blocks)

/-- The charge of entries `h`: the end of the topmost one (each entry starts where the one below
it ends, `Mem.pushEntry`). -/
def stackEnd (h : Array StackEntry) : Nat :=
  match h.back? with
  | some e => e.base + e.charge
  | none => 0

/-- The charge of the held entries. -/
def StackState.depth (s : StackState) (blocks : Array Block) : Nat := stackEnd (s.held blocks)

/-- Thread `t`'s stack depth: the charge of its held entries. -/
def Mem.stackDepth (m : Mem) (t : ThreadId) : Nat := (m.stackOf t).depth m.blocks

/-- The charge of a stack block: its size plus its alignment (at least 1), which covers the
padding of the LIFO fallback. Not a bound on the native frame (premise STK-01). -/
def stackCharge (size align : Nat) : Nat := size + Nat.max align 1

/-- `n` rounded down to a multiple of `a` (`a > 0`). -/
def alignDown (n a : Nat) : Nat := n / a * a

/-- The current thread's stack budget, for a block of kind `kind`: `none` unless it is a stack
block of a thread with a budget. -/
def Mem.stackBudget? (m : Mem) : BlockKind → Option Nat
  | .stack => (m.stackOf m.current).budget
  | _ => none

/-- The LIFO fallback of a stack block in the current thread's reserve: the highest aligned
address below the held entries' charge from the reserve's end. -/
def Mem.stackFallback (m : Mem) (S size align : Nat) : Nat :=
  alignDown ((m.stackOf m.current).base + S - m.stackDepth m.current - size) (Nat.max align 1)

/-- `A` is a valid address for a new block of kind `kind` in the current thread's native stack
(MM-19): a stack block, inside that native stack, valid apart from it (`Mem.fitOk`, clear of
every other reserve). Only a thread's own stack blocks may lie in its native stack. -/
def Mem.homeOk (m : Mem) : BlockKind → Nat → Nat → Nat → Bool
  | .stack, A, size, align =>
    let s := m.stackOf m.current
    m.fitOk A size align &&
      (match s.native with
       | some ns => ns.holds A size
       | none => false) &&
      (setStackAt m.stacks m.current { s with native := none }).all (·.reserveClear A size)
  | _, _, _, _ => false

/-- The placement's address for the next block, of kind `kind`, if it is valid: in the current
thread's native stack for its own stack block (`Mem.homeOk`), else anywhere valid
(`Mem.placeOk`). For every kind but `.stack` this is `Mem.placed?`. -/
def Mem.placedFor? (m : Mem) (kind : BlockKind) (size align : Nat) : Option Nat :=
  match m.place.propose m.blocks.size with
  | some A => if m.homeOk kind A size align || m.placeOk A size align then some A else none
  | none => none

/-- The address of a new block of kind `kind`: the placement's (`Mem.placedFor?`); else a stack
block of a thread with a budget gets the LIFO fallback in its reserve and every other block
`Mem.top` rounded up (as `Mem.newAddr`). -/
def Mem.allocAddr (m : Mem) (kind : BlockKind) (size align : Nat) : Nat :=
  match m.stackBudget? kind with
  | none =>
    match m.placedFor? kind size align with
    | some A => A
    | none => alignUp m.top align
  | some S => (m.placedFor? kind size align).getD (m.stackFallback S size align)

/-- `alloc` can make the block: room in the address space (as `Mem.roomFor`); for a stack block
of a thread with a budget `S`, its charge fits (depth plus charge at most `S`) and its address is
valid (`Mem.fitOk`; the fallback in the reserve always is in a memory that a run reaches). -/
def Mem.allocOk (m : Mem) (kind : BlockKind) (size align : Nat) : Bool :=
  match m.stackBudget? kind with
  | none => decide (m.allocAddr kind size align + size ≤ m.place.addrLimit)
  | some S => decide (m.stackDepth m.current + stackCharge size align ≤ S) &&
      m.fitOk (m.allocAddr kind size align) size (Nat.max align 1)

/-- The stacks after pushing an entry for `block` with charge `c` on the current thread's held
entries, at their depth. -/
def Mem.pushEntry (m : Mem) (block : Option BlockId) (c : Nat) : Array StackState :=
  let s := m.stackOf m.current
  let h := s.held m.blocks
  setStackAt m.stacks m.current { s with entries := h.push { block, base := stackEnd h, charge := c } }

/-- The stacks after `alloc`: a stack block of a thread with a budget pushes its entry. -/
def Mem.stacksAfterAlloc (m : Mem) (kind : BlockKind) (size align : Nat) : Array StackState :=
  match m.stackBudget? kind with
  | none => m.stacks
  | some _ => m.pushEntry (some m.blocks.size) (stackCharge size align)

/-- The memory after `alloc`: one more block, `m.blocks.size`, of `size` undefined bytes, at
`Mem.allocAddr`, and its stack entry (`Mem.stacksAfterAlloc`). -/
def Mem.afterAlloc (m : Mem) (kind : BlockKind) (size align : Nat) : Mem :=
  { m with
    blocks := m.blocks.push
      { bytes := Array.replicate size .undef, align, kind, live := true,
        addr := m.allocAddr kind size align }
    stacks := m.stacksAfterAlloc kind size align
    scOff := m.scOffIf (m.reusesDirty (m.allocAddr kind size align) size) }

/-- A new block of `size` undefined bytes. Its id is new (`m.blocks.size`); its address is the
placement's (`Mem.allocAddr`). The block is never placed above `Placement.addrLimit` (O-H): without
room (`Mem.allocOk`) the run throws `.stackOverflow`, the outcome of an exhausted stack budget
(MM-5, MM-18, premise STK-01). `alloc` makes the blocks that have no allocator of their own: stack
locals (`allocStack`), thread-local instances and the runtime's cells; every allocator path
checks room first and fails as out of memory (`rawAlloc` returns null, `mmap` fails with
`ENOMEM`). -/
def alloc (kind : BlockKind) (size align : Nat) : MemM Ptr := do
  let m ← get
  if m.allocOk kind size align then
    set (m.afterAlloc kind size align)
    pure ⟨some m.blocks.size, 0⟩
  else throw .stackOverflow

/-- The end of block `b`'s life (`n` bytes; a frame exit, `rawFree`) races with an earlier access
`e` to its bytes by another thread unless `e` happened before it: by `e`'s clock, by the clock of
`e`'s thread now (which is above each access of that thread), or because the current thread joined
`e`'s thread (`ThreadRec.joiner`: the join is after each access of that thread, whoever spawned it;
a join by another thread, a detach or an exit, `ThreadRec.released`, gives no such edge). The end of a
block is a write of all its bytes for the race check (C11: the bytes are reused). A zero-length
access touches no byte, so it races with no end. -/
def Mem.freeRaces (m : Mem) (b : BlockId) (n : Nat) : Bool :=
  let c := VClock.bump (m.clocks[m.current]!) m.current
  m.footprint.any fun e => e.block == b && 0 < e.len && e.off < n && e.tid != m.current &&
    !VClock.le e.clock c && !VClock.le (m.clocks[e.tid]!) c &&
    !(m.threads[e.tid]?.any fun r => r.joiner == some m.current && r.joined && !r.released)

/-- The memory after `free` of block `b` (`blk`): the block is dead, and its addresses are in
`Mem.dirtyFree` if the current thread is off the SC order. -/
@[reducible] def Mem.afterFree (m : Mem) (b : BlockId) (blk : Block) : Mem :=
  { m with
    blocks := m.blocks.set! b { blk with live := false }
    dirtyFree := m.freedRange blk.addr blk.bytes.size }

/-- Free the block that `p` points to the start of. A dead block, an inner pointer or a `const`
global (read-only static storage, which native code cannot free) throws `.illegal`; so does an
end of the block that races with an access by another thread (`Mem.freeRaces`). It records
nothing: a later access to the dead block is `.illegal`. So a `const` global, once live, keeps
its bytes and stays live in every later memory (`docs/sep-full-state.md` §Const globals). -/
def free (p : Ptr) : MemM Unit := do
  let m ← get
  match p.block with
  | none => throw .illegal
  | some b =>
    match m.blocks[b]? with
    | some blk =>
      if blk.live ∧ p.off = 0 ∧ blk.kind ≠ .constGlobal then
        if m.freeRaces b blk.bytes.size then throw .illegal
        else set (m.afterFree b blk)
      else throw .illegal
    | none => throw .illegal

/-! Allocating a block, storing bytes and freeing a block always end. -/

theorem alloc_run_ne_none (kind : BlockKind) (size align : Nat) :
    ∀ m, ((alloc kind size align).run m).run ≠ none := by
  refine M.bind_run_ne_none M.get_run_ne_none fun m => ?_
  split
  · exact M.bind_run_ne_none (M.set_run_ne_none _) fun _ => M.pure_run_ne_none _
  · exact M.throw_run_ne_none _

theorem storeBytes_run_ne_none (p : Ptr) (align : Nat) (bs : Array Byte) (kind : AccessKind) :
    ∀ m, ((storeBytes p align bs kind).run m).run ≠ none :=
  M.bind_run_ne_none M.get_run_ne_none fun m =>
    M.bind_run_ne_none (M.lift_run_ne_none (m.accessW_run_ne_none _ _ _)) fun _ =>
      M.bind_run_ne_none (recordAccess_run_ne_none _ _ _ _) fun _ =>
        M.bind_run_ne_none M.get_run_ne_none fun _ => M.set_run_ne_none _

theorem free_run_ne_none (p : Ptr) : ∀ m, ((free p).run m).run ≠ none := by
  refine M.bind_run_ne_none M.get_run_ne_none fun m => ?_
  repeat' split
  all_goals first | exact M.throw_run_ne_none _ | exact M.set_run_ne_none _

/-- The stack block of a local whose address escapes: made at function entry. -/
@[inline] def allocStack (size align : Nat) : MemM Ptr := alloc .stack size align

/-! ## Frames of recursive calls (MM-5, MM-18)

A function of a recursive call group that uses memory charges its frame when it is entered
(`enterFrame`) and releases it when it returns (`leaveFrame`). The frame charge is `frameBase`;
its escaping locals are charged by their own stack blocks (`alloc .stack`). AIR has no frame
size: native frames also hold spill slots, saved registers and locals that the model keeps as
values, and inlining or tail calls can merge frames. So the charge ties a model overflow to the
depth of the recursion; it is not a bound on the native frame (`docs/premises.md` STK-01). -/

/-- The fixed part of every charged frame: a return address and a saved frame pointer. -/
def frameBase : Nat := 16

/-- Charge a frame of `frameBase` bytes to the current thread's stack: `.stackOverflow` if the
depth would pass its budget. Without a budget nothing is charged. -/
def enterFrame : MemM Unit := do
  let m ← get
  match (m.stackOf m.current).budget with
  | none => pure ()
  | some S =>
    if S < m.stackDepth m.current + frameBase then throw .stackOverflow
    else set { m with stacks := m.pushEntry none frameBase }

/-- `s` with its topmost open frame entry below index `i` closed (a backward scan). -/
def StackState.closeFrame (s : StackState) (i : Nat := s.entries.size) : StackState :=
  match i with
  | 0 => s
  | i + 1 =>
    match s.entries[i]? with
    | some e =>
      if e.block.isNone && !e.closed then { s with entries := s.entries.set! i { e with closed := true } }
      else s.closeFrame i
    | none => s

/-- Release the frame that `enterFrame` charged: close the current thread's topmost open frame
entry (it pops with the dead entries above it). -/
def leaveFrame : MemM Unit :=
  modify fun m =>
    match (m.stackOf m.current).budget with
    | none => m
    | some _ => { m with stacks := setStackAt m.stacks m.current (m.stackOf m.current).closeFrame }

/-! ## Typed access -/

/-- The memory encoding of a Lean type: its size and alignment in bytes (the Zig ABI values),
and the bytes of a value. `decode` throws `.unspecified` if a byte that the value uses is
undefined; padding bytes are ignored. -/
class Enc (α : Type) where
  size : Nat
  align : Nat
  encode : α → Array Byte
  decode : Array Byte → Result α

/-- The address of `p` over the blocks `blocks` (`ptrAddr`), if it has one: its block exists, or
it has no block and its offset, the address, is not negative (`undefPtr`). -/
def addrIn (blocks : Array Block) (p : Ptr) : Option Int :=
  match p.block with
  | none => if 0 ≤ p.off then some p.off else none
  | some b => (blocks[b]?).map fun blk => blk.addr + p.off

/-- `bs` with every pointer byte replaced by the byte of its pointer's address
(little-endian, two's complement in 64 bits): the bytes as an integer read sees them (MM-11). A
pointer byte whose block does not exist stays. -/
def exposeBytes (blocks : Array Block) (bs : Array Byte) : Array Byte :=
  bs.map fun
    | .ptrFrag q i =>
      match addrIn blocks q with
      | some a => .int (BitVec.ofNat 8 ((BitVec.ofInt 64 a).toNat >>> (8 * i.val)))
      | none => .ptrFrag q i
    | b => b

/-- The byte is a pointer byte. -/
def Byte.isPtrFrag : Byte → Bool
  | .ptrFrag .. => true
  | _ => false

/-- The decode of a load (MM-11, PNVI-ae style exposure): `Enc.decode bs`, except that a decode
that is `.unspecified` and meets pointer bytes is retried with the pointer bytes read as their
addresses (`exposeBytes`, over the memory's `blocks`). So the bytes of a pointer read as an
integer (`asBytes(&p)`, a `*usize` cast of `&p`) give its address, as in Zig. A value that mixes
a pointer and integer bytes holding a pointer then decodes its pointer from the address, without
a block. Integer bytes read as a pointer give a pointer without a block (`Enc Ptr`).

The retry exposes every pointer byte of the value, so in a value that is `.unspecified` for
another reason and also holds a genuine pointer field (`extern struct { a: *u8, b: *u8 }` read as
`extern struct { a: *u8, b: usize }`), that field reads integer bytes as a pointer: `.illegal`,
where native code has a value. An over-approximation (a stop, never a wrong value;
docs/architecture-audit/2026-12-17-union-field-write-default.md). -/
def decodeLoad {α : Type} [Enc α] (blocks : Array Block) (bs : Array Byte) : Result α :=
  ExceptT.mk <|
    match (Enc.decode bs : Result α).run with
    | some (.error .unspecified) =>
      if bs.any Byte.isPtrFrag then (Enc.decode (exposeBytes blocks bs) : Result α).run
      else some (.error .unspecified)
    | r => r

/-- `load`/`store` take the alignment of the pointer type (`*align(N) T`), which can differ from
the type's own alignment. -/
def load (α : Type) [Enc α] (align : Nat) (p : Ptr) : MemM α := do
  let bs ← loadBytes p (Enc.size α) align
  decodeLoad (← get).blocks bs

def store {α : Type} [Enc α] (align : Nat) (p : Ptr) (v : α) : MemM Unit :=
  storeBytes p align (Enc.encode v)

/-- `is_non_null_ptr` for `?T`, `T` not a pointer: the flag byte after the payload. -/
def optIsSome (α : Type) [Enc α] (p : Ptr) : MemM Bool := do
  match ((← loadBytes (p.add (Enc.size α)) 1 1)[0]? : Option Byte) with
  | some (.int x) => if x = 0 then pure false else if x = 1 then pure true else throw .illegal
  | _ => throw .unspecified

/-- `optional_payload_ptr_set` for `?T`, `T` not a pointer: set the flag byte; the payload is at
offset 0. -/
def optSetSome (α : Type) [Enc α] (p : Ptr) : MemM Ptr := do
  storeBytes (p.add (Enc.size α)) 1 #[.int 1]
  pure p

/-- A store of `undefined`: every byte of the value becomes undefined. -/
def storeUndef (α : Type) [Enc α] (align : Nat) (p : Ptr) : MemM Unit :=
  storeBytes p align (Array.replicate (Enc.size α) .undef)

/-! ## Values with undefined parts

A local that receives a store of `undefined` holds the bytes of its value (`Enc`), so that its
undefined parts stay undefined bytes: a store writes bytes, a read of a part decodes only the
part's bytes and throws `.unspecified` if one of them is undefined. A copy of the whole value
(a load returned or stored to memory) moves the bytes without decoding them. -/

/-- The bytes of a value of type `α` that can have undefined parts. -/
abbrev Bytes (_α : Type) := Array Byte

/-- Every byte undefined. -/
def Bytes.undef (α : Type) [Enc α] : Bytes α := Array.replicate (Enc.size α) .undef

/-- The bytes at `off` hold `v`. -/
def Bytes.set {α β : Type} [Enc β] (bs : Bytes α) (off : Nat) (v : β) : Bytes α :=
  writeBytes bs off (Enc.encode v)

/-- The bytes of a `β` at `off` become undefined. -/
def Bytes.setUndef {α : Type} (β : Type) [Enc β] (bs : Bytes α) (off : Nat) : Bytes α :=
  writeBytes bs off (Array.replicate (Enc.size β) .undef)

/-- The bytes at `off` become `src`'s (a copy of a value with undefined parts). -/
def Bytes.copy {α β : Type} (bs : Bytes α) (off : Nat) (src : Bytes β) : Bytes α :=
  writeBytes bs off src

/-- The `β` at `off`: throws `.unspecified` if one of its bytes is undefined. -/
def Bytes.get (β : Type) [Enc β] {α : Type} (bs : Bytes α) (off : Nat) : Result β :=
  Enc.decode (bs.extract off (off + Enc.size β))

/-! ## Memory ops

`@memset`, `@memcpy` and `@memmove` do nothing for 0 bytes (0 items or a zero-sized item), also through a pointer
that is not valid (`@memcpy` still checks its counts). For more items, the access is checked
before the bytes are made. -/

/-- `@memset`: each of the `n` items at `p` becomes `v`. `v = none`: `undefined`, every byte of
the items becomes undefined. -/
def memset {α : Type} [Enc α] (align : Nat) (p : Ptr) (n : BitVec 64) (v : Option α) :
    MemM Unit := do
  if n.toNat = 0 ∨ Enc.size α = 0 then return
  let _ ← (← get).access p (n.toNat * Enc.size α) align
  let item := match v with
    | some x => Enc.encode x
    | none => Array.replicate (Enc.size α) .undef
  storeBytes p align (Array.replicate n.toNat item).flatten

/-- `@memmove`: copy `n` items of `size` bytes from `src` to `dst`. All bytes are read before the
first write, so an overlap copies the old bytes. -/
def memmove (size dstAlign srcAlign : Nat) (dst src : Ptr) (n : BitVec 64) : MemM Unit := do
  if n.toNat = 0 ∨ size = 0 then return
  let _ ← (← get).access dst (n.toNat * size) dstAlign
  let bs ← loadBytes src (n.toNat * size) srcAlign
  storeBytes dst dstAlign bs

/-- The `len` bytes at `p` and at `q` overlap: the same block (or both raw addresses) and
intersecting offset ranges. -/
def Ptr.overlaps (p q : Ptr) (len : Nat) : Bool :=
  len ≠ 0 && p.block == q.block && p.off < q.off + len && q.off < p.off + len

/-- `@memcpy` (AIR `memcpy`): `@memmove` of `n` items, where `m` is the item count of `src` (`n`
if `src` has no length). Unequal counts and overlapping ranges are illegal behaviour that only
Sema's safety checks (`copyLenMismatch`, `memcpyAlias`) catch, so the model checks them itself:
`.illegal` (`docs/illegal-behavior.md`). With the checks the panic comes first. -/
def memcpy (size dstAlign srcAlign : Nat) (dst src : Ptr) (n m : BitVec 64) : MemM Unit :=
  if n ≠ m || dst.overlaps src (n.toNat * size) then throw .illegal
  else memmove size dstAlign srcAlign dst src n

/-- The item counts `n` of the destination and `m` of the source of `@memmove` (AIR `memmove`),
`usize`s of the profile's width: unequal counts are illegal behaviour that only Sema's safety
check (`copyLenMismatch`) catches, so the model checks them itself: `.illegal`
(`docs/illegal-behavior.md` row 25; `memcpy` checks them as part of its own check). -/
def checkCopyLen {w : Nat} (n m : BitVec w) : MemM Unit :=
  if n = m then pure () else throw .illegal

/-- Item `i` of an operand with `len` items: a slice's length, or the count of the array or
vector that a pointer points to (`slice_elem_val`, `slice_elem_ptr`, `ptr_elem_val`,
`ptr_elem_ptr`). An index at or past the length is illegal behaviour that only Sema's bounds
check (`outOfBounds`) catches, so the model checks it itself: `.illegal`. Forming the pointer
`&s[i]` is already illegal; the item does not need to be read. A many-item pointer has no
length and no check. -/
def checkIndex {n : Nat} (len i : BitVec n) : MemM Unit :=
  if i.toNat < len.toNat then pure () else throw .illegal

/-- Slicing `[start..start + len]` of an operand with `srcLen` items: an end past the length is
illegal behaviour that only Sema's bounds check (`outOfBounds`) catches: `.illegal`. `extra` is
`1` for a sentinel slicing whose sentinel item must also be an item of the operand. The counts
are `usize`s of the profile's width (`n`: 64, or 32 on wasm32). -/
def checkSliceEnd {n : Nat} (srcLen start len : BitVec n) (extra : Nat) : MemM Unit :=
  if start.toNat + len.toNat + extra ≤ srcLen.toNat then pure () else throw .illegal

/-- `@fieldParentPtr` to a struct with no defined layout: the parent pointer `q` must address a
live, aligned object of the parent's `size` bytes. A field pointer that is not into such an
object is illegal behaviour that nothing checks: `.illegal`. -/
def checkParent (size align : Nat) (q : Ptr) : MemM Unit := do
  let _ ← (← get).access q size align

/-- `checkIndex` for an operand with a sentinel (`[:s]T`, `*[n:s]T`): its sentinel item, at the
length, is an item too (Sema's bounds check is `i ≤ len`). -/
def checkSentinelIndex {n : Nat} (len i : BitVec n) : MemM Unit :=
  if i.toNat ≤ len.toNat then pure () else throw .illegal

/-- The items of `s`, for a call to a pure function with a `[]const T` parameter. An undefined
byte in any item throws `.unspecified`, also in an item that the function does not read.
Zero-sized items are decoded from empty bytes without accessing the slice pointer. -/
def readSlice (α : Type) [Enc α] (align : Nat) (s : Slice) : MemM (Array α) := do
  if s.len.toNat = 0 then return #[]
  let bs ← if Enc.size α = 0 then pure #[] else
    loadBytes s.ptr (s.len.toNat * Enc.size α) align
  (Array.range s.len.toNat).mapM fun i =>
    (Enc.decode (bs.extract (i * Enc.size α) ((i + 1) * Enc.size α)) : Result α)

/-- The address of `p`: the address of its block plus the offset. A pointer without a block has
the address `p.off`; an `undefined` one has none (`Ptr.isUndef`): `.unspecified`, since native code
that computes with the address and never branches on it goes on with some value. -/
def ptrAddr (p : Ptr) : MemM Int := do
  match p.block with
  | none => if 0 ≤ p.off then pure p.off else throw .unspecified
  | some b =>
    match (← get).blocks[b]? with
    | some blk => pure (blk.addr + p.off)
    | none => throw .illegal

/-- The address that the kernel receives for a pointer with numeric address `a`: its `usize`. -/
def futexAddr (a : Int) : Nat := (a % 2 ^ 64).toNat

/-- The futex key of `p` in the domain `shared` (`FutexKey`): the `usize` of its address
(`addrIn`, `ptrAddr` without the state monad); `none` if `p`'s block does not exist (`ptrAddr`
throws). -/
def Mem.keyAt (m : Mem) (p : Ptr) (shared : Bool) : Option FutexKey :=
  (addrIn m.blocks p).map fun a => ⟨shared, futexAddr a⟩

/-- The futex key of the word at offset `o` of `blk` in the domain `shared` (`Mem.keyAt` of a
pointer into the block, `Mem.keyAt_of_access`). -/
def Block.key (blk : Block) (o : Nat) (shared : Bool) : FutexKey :=
  ⟨shared, futexAddr (blk.addr + (o : Int))⟩

/-- An operation that depends on the address of `p`: `.unspecified` for an `undefined` pointer
(`Ptr.isUndef`), before a step that has no error of its own. -/
def ptrObserve (p : Ptr) : Result Unit :=
  if p.isUndef then throw .unspecified else pure ()

/-- `Mem.keyAt` in the state monad: `.illegal` if `p`'s block does not exist, `.unspecified` for an
`undefined` pointer. -/
def futexKeyOf (p : Ptr) (shared : Bool) : MemM FutexKey := do
  ptrObserve p
  let some k := (← get).keyAt p shared | throw .illegal
  pure k

/-- The futex key of the word at offset `o` of block `b` in the domain `shared`, as a total
function of the memory: `Mem.keyAt` of `⟨some b, o⟩` where block `b` exists
(`Mem.keyAt_wordKey`). A protocol's queue invariant names its word's waiters by this key; it
reads only the block's address, so it stays while the block does (`Mem.wordKey_of_addr`). -/
def Mem.wordKey (m : Mem) (b : BlockId) (o : Nat) (shared : Bool := false) : FutexKey :=
  ⟨shared, futexAddr (((m.blocks[b]?).map (·.addr)).getD 0 + (o : Int))⟩

/-- The pointer to address `n`: inside or one past the block whose address range covers `n`, at
the matching offset, or `⟨none, n⟩` if no block covers it (`@ptrFromInt`). A dead block still
counts (its `addr` does not change on `free`), so the pointer this returns can still be a
dangling one; the existing liveness check in `Mem.access` catches a later access through it.
Round-trips with `ptrAddr`: `ptrFromAddr (← ptrAddr p) = p` for `p` inside or one past its
block's bytes, if no other block covers the address.

More than one block covers `n` when a freed block and a later block share addresses (reuse), or
when `n` is one past the end of a block and the start of an adjacent one: the integer does not
say which one it came from. Then the policy's `provenance` decides: `.strict` (the default)
gives no provenance; the address-sensitive contract `.liveBlock` takes the live block that
contains `n` among its live bytes (`Block.clearOf`: not below an OS mapping's first live offset,
where a thread's stack block may lie, MM-19), else a live block that ends at `n`, and gives no provenance if none of the
covering blocks is live (`docs/address-reuse.md`).

**No provenance** is `⟨none, n⟩`, as when no block covers `n`: its address is `n` (`ptrAddr`, so
`@intFromPtr` round-trips and `==` compares addresses), and every load, store, atomic op, `free`
or `munmap` through it is `.illegal` (`Mem.access` needs a block). This is a conservative
over-approximation: native code may dereference the address; the model claims nothing about such
an access. A program that only passes the address on (`std.heap.PageAllocator`'s `mmap` hint) is
unaffected. -/
def ptrFromAddr (n : Nat) : MemM Ptr := do
  let m ← get
  let hits := m.blocks.zipIdx.filterMap fun (blk, b) =>
    if blk.addr ≤ n ∧ n ≤ blk.addr + blk.bytes.size then some (b, blk) else none
  match hits.toList with
  | [] => pure ⟨none, n⟩
  | [(b, blk)] => pure ⟨some b, (n : Int) - (blk.addr : Int)⟩
  | _ =>
    match m.allocPolicy.provenance with
    | .strict => pure ⟨none, n⟩
    | .liveBlock =>
      match (hits.find? fun (_, blk) =>
            blk.live ∧ blk.addr + blk.kind.liveLo ≤ n ∧ n < blk.addr + blk.bytes.size) <|>
          hits.find? (·.2.live) with
      | some (b, blk) => pure ⟨some b, (n : Int) - (blk.addr : Int)⟩
      | none => pure ⟨none, n⟩

/-- `<`, `<=`, `>`, `>=` on pointers compare the addresses. The order of two blocks is the
placement's (`Mem.place`): nothing fixes it. -/
def ptrLt (a b : Ptr) : MemM Bool := do pure (decide ((← ptrAddr a) < (← ptrAddr b)))
def ptrLe (a b : Ptr) : MemM Bool := do pure (decide ((← ptrAddr a) ≤ (← ptrAddr b)))

/-- `==` and `!=` on pointers of every kind compare the addresses (MM-4), as LLVM's `icmp` does:
two pointers with different provenance but the same address are equal. Block identity is only
for liveness and provenance checks. -/
def ptrEqAddr (p q : Ptr) : MemM Bool := do
  pure (decide ((← ptrAddr p) = (← ptrAddr q)))

/-- `==` on optional pointers `?*T`: `null` is address 0, so two nulls are equal, null and a
pointer are not, and two pointers compare by address (`ptrEqAddr`). An `undefined` pointer may or may
not be null: `.unspecified`. -/
def optPtrEqAddr : Option Ptr → Option Ptr → MemM Bool
  | none, none => pure true
  | some p, some q => ptrEqAddr p q
  | some p, none | none, some p => do ptrObserve p; pure false

/-- `is_non_null` of an optional pointer `?*T`, whose null is address 0: an `undefined` pointer may
or may not be null (`.unspecified`). An `?*allowzero T` has a flag byte instead, so its test does
not depend on the address (`Option.isSome`). -/
def optPtrIsSome : Option Ptr → Result Bool
  | none => pure false
  | some p => do ptrObserve p; pure true

/-- `is_null` of an optional pointer `?*T` (`optPtrIsSome`). -/
def optPtrIsNull (o : Option Ptr) : Result Bool := do pure (!(← optPtrIsSome o))

/-- The null test of an optional pointer that is not `undefined` is the test of the option. -/
theorem optPtrIsSome_of {o : Option Ptr} (hu : o.any Ptr.isUndef = false) :
    optPtrIsSome o = pure o.isSome := by
  cases o with
  | none => rfl
  | some p => simp only [Option.any_some] at hu; simp [optPtrIsSome, ptrObserve, hu]

theorem optPtrIsNull_of {o : Option Ptr} (hu : o.any Ptr.isUndef = false) :
    optPtrIsNull o = pure (!o.isSome) := by
  simp [optPtrIsNull, optPtrIsSome_of hu]

/-! ## Pointer formation -/

/-- `p` is in bounds of its block in `m`: a byte of it or one past its end. The block may be
dead (LLVM: being in bounds of a deallocated object is enough). A pointer without a block is in
bounds of nothing. -/
def Mem.inBounds (m : Mem) (p : Ptr) : Bool :=
  match p.block with
  | none => false
  | some b =>
    match m.blocks[b]? with
    | none => false
    | some blk => decide (0 ≤ p.off ∧ p.off ≤ blk.bytes.size)

/-- A derived pointer: `project p`, an offset of `p` in its block (`struct_field_ptr`,
`ptr_add`, `ptr_sub`, `ptr_elem_ptr`, `slice_elem_ptr`, `@fieldParentPtr`, a slice's length
field, an error union's payload). Zig's LLVM backend (0.14.1, 0.15.2, 0.16.0) lowers all but
`@fieldParentPtr` to `getelementptr inbounds`, which is poison unless the base and the result
are in bounds of the base's allocation (`Mem.inBounds`, one past the end included), and to no
instruction for a constant offset 0. `@fieldParentPtr` (`ptrtoint`/`sub nuw`/`inttoptr`) is
illegal behaviour unless its operand is that field of a parent; the same rule rejects the
out-of-allocation part of that, not a wrong field of an in-bounds parent. So the same pointer is always allowed, also without a block (address zero, a
`@ptrFromInt` address); any other result throws `.illegal` unless both lie in `[0, size]` of
`p`'s block (`docs/architecture-audit/memory-model.md`, MM-3). The address is not observed. An offset
of an `undefined` pointer is the `undefined` pointer (`Ptr.isUndef`): native code goes on with some
pointer, and no access through it is allowed. -/
def ptrProject (p : Ptr) (project : Ptr → Ptr) : MemM Ptr := fun m =>
  let q := project p
  if q = p ∨ (q.block = p.block ∧ m.inBounds p ∧ m.inBounds q) then pure (q, m)
  else if p.isUndef then pure (p, m)
  else throw .illegal

/-! ## Globals -/

/-- First fit from `A`: while `[A, A + size)` meets a live block, move `A` past that block
(rounded up to `align`), at most `fuel` times. -/
def Mem.fitFrom (m : Mem) (size align : Nat) : Nat → Nat → Nat
  | 0, A => A
  | fuel + 1, A =>
    match m.blocks.find? (fun blk => !blk.clearOf A size) with
    | none => A
    | some blk => m.fitFrom size align fuel (alignUp (blk.addr + blk.bytes.size) align)

/-- The lowest aligned address from 4096 up that the first-fit walk finds clear of every live
block (`Mem.fitFrom`). One step per block suffices (`Mem.firstFit_spec`). -/
def Mem.firstFit (m : Mem) (size align : Nat) : Nat :=
  m.fitFrom size align (m.blocks.size + 1) (alignUp 4096 align)

/-- The bits of a byte whose native value the model knows, and their values: all of an `.int`, the defined
ones of a `.part` or a `.mask`. Of the others the target's value is open: an undefined byte has any, and a byte of a
pointer, of an error's code or of a model handle has one that depends on addresses or on the compilation. -/
def Byte.knownBits : Byte → BitVec 8 × BitVec 8
  | .int b => (BitVec.allOnes 8, b)
  | .part m b => (BitVec.ofNat 8 (2 ^ m - 1), b)
  | .mask d b => (d, b)
  | .undef | .ptrFrag .. | .handle .. | .errFrag .. => (0, 0)

/-- The two bytes can be one byte of a native object: no bit that is known in both differs. -/
def Byte.mayAgree (x y : Byte) : Bool :=
  x.knownBits.1 &&& y.knownBits.1 &&& (x.knownBits.2 ^^^ y.knownBits.2) == 0

/-- `blk` allows a read-only global of the bytes `bytes` at `A`: it does not constrain the range
(`Block.clearOf`), or it is a read-only global too and the bytes that overlap may agree. Zig does not say
that two constants are two objects, and LLVM and the linker put equal ones, or one and a part of
another, at one address (`docs/architecture-audit/2027-01-01-constant-addresses.md`). -/
def Block.admitsConst (blk : Block) (A : Nat) (bytes : Array Byte) : Bool :=
  blk.clearOf A bytes.size || (decide (blk.kind = .constGlobal) &&
    (List.range (Nat.min (A + bytes.size) (blk.addr + blk.bytes.size) - Nat.max A blk.addr)).all fun i =>
      (bytes.getD (Nat.max A blk.addr + i - A) .undef).mayAgree
        (blk.bytes.getD (Nat.max A blk.addr + i - blk.addr) .undef))

/-- The placement's address for the next block, a read-only global of the bytes `bytes`, if it is valid: as
`Mem.placeOk`, but the block may lie on other read-only globals that agree with it
(`Block.admitsConst`). Only globals at program start are placed so: every other block, a writable global
too, is clear of every live block (`Mem.addrFree`), and no step changes, ends or moves a read-only
global, so the bytes agree during the whole run. -/
def Mem.sharedPlace? (m : Mem) (bytes : Array Byte) (align : Nat) : BlockKind → Option Nat
  | .constGlobal =>
    match m.place.propose m.blocks.size with
    | some A =>
      if decide (0 < A) && decide (A % align = 0) && decide (A + bytes.size ≤ m.place.addrLimit) &&
          m.blocks.all (·.admitsConst A bytes) && m.reservesFree A bytes.size then some A
      else none
    | none => none
  | _ => none

/-- The address of a global at program start: the placement's, for a read-only one also on others that agree
with it (`Mem.sharedPlace?`), else `Mem.newAddr`'s while it fits in
the address space (`Mem.roomFor`), else the first fit (`Mem.firstFit`). The first fit packs the
globals into the gaps the placement left, so the globals of every program whose globals fit
(`Mem.GlobalsFit`) end below `2 ^ 63` under every placement (`Mem.ofGlobals_liveBounded`). -/
def Mem.globalPlace (m : Mem) (bytes : Array Byte) (align : Nat) (kind : BlockKind) : Nat :=
  match m.sharedPlace? bytes align kind with
  | some A => A
  | none => if m.roomFor bytes.size align then m.newAddr bytes.size align else m.firstFit bytes.size align

/-- The globals fit in the address space with room to spare: `4096 + (n + 1) * T ≤ 2 ^ 63`, `T`
the sum of their sizes and alignments. The translator rejects a program whose globals do not. -/
def Mem.GlobalsFit (gs : List (Array Byte × Nat × BlockKind)) : Prop :=
  4096 + (gs.length + 1) * (gs.map fun g => g.1.size + g.2.1).sum ≤ 2 ^ 63

instance (gs : List (Array Byte × Nat × BlockKind)) : Decidable (Mem.GlobalsFit gs) := by
  unfold Mem.GlobalsFit; infer_instance

/-- `m` with one more global block, `m.blocks.size`: `bytes`, at `Mem.globalPlace`. `kind`:
`.global` for a `var`, `.constGlobal` for anything else. -/
def Mem.addGlobal (m : Mem) (bytes : Array Byte) (align : Nat) (kind : BlockKind) : Mem :=
  { m with
    blocks := m.blocks.push
      { bytes, align, kind, live := true, addr := m.globalPlace bytes align kind } }

/-- The memory at program start under the placement `σ`: block `k` is global `k`, with its
initial bytes, alignment and kind, at the address that `σ` gives it. -/
def Mem.ofGlobals (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) : Mem :=
  gs.foldl (fun m (bs, a, k) => m.addGlobal bs a k) { place := σ }

/-- The start of a stack reserve of `S` bytes for thread `t` (MM-18): the placement's
(`Placement.reserve`) if it is a valid place for it (`Mem.placeOk`, 16-aligned), else the first
fit (`Mem.firstFit`) if that is valid; none if no place is found. -/
-- The first fit walks past live blocks only; a fit that meets another thread's reserve is
-- rejected (fail closed: no budget). Child reserves (MM-18 step 5) need a walk past reserves too.
def Mem.reserveAt? (m : Mem) (t : ThreadId) (S : Nat) : Option Nat :=
  match m.place.reserve t with
  | some A => if m.placeOk A S 16 then some A else fit
  | none => fit
where
  fit := let A := m.firstFit S 16; if m.placeOk A S 16 then some A else none

/-- `m` where the main thread has the stack budget `S` (MM-18): its reserve is placed
(`Mem.reserveAt?`) and its stack starts empty. Without a place for the reserve, `m` (no budget). -/
def Mem.withStack (m : Mem) (S : Nat) : Mem :=
  match m.reserveAt? 0 S with
  | some base => { m with stacks := setStackAt m.stacks 0 { budget := some S, base } }
  | none => m

/-- A block of external storage (L12, `docs/generated-code.md` §Globals): static storage that
another object defines, which the initial value of a pointer-bearing `extern` global can point
into. A generated `mem0` adds these blocks after the program's globals, in order, so block
`gs.length + i` is `ext.storage[i]`. It is never freed; a `const` one is read-only. -/
structure ExternBlock where
  bytes : Array Byte
  align : Nat
  writable : Bool

/-- The global block of `b`. -/
def ExternBlock.global (b : ExternBlock) : Array Byte × Nat × BlockKind :=
  (b.bytes, b.align, if b.writable then .global else .constGlobal)

/-! ## Calls -/

/-- A call from a function that uses memory to another one. -/
@[inline] def callM {σ α : Type} (r : MemM α) : MM σ α := StateT.lift r

/-- A call from a function that uses memory to a pure function. -/
@[inline] def callR {σ α : Type} (r : Result α) : MM σ α := StateT.lift (StateT.lift r)

section Monotone
open Lean.Order

/-- `callM` for `partial_fixpoint`, as `monotone_call` for `call` (`ZigLean/Basic.lean`). -/
@[partial_fixpoint_monotone]
theorem monotone_callM {σ α γ : Type} [PartialOrder γ]
    (f : γ → MemM α) (hmono : monotone f) :
    monotone (fun (x : γ) => (callM (f x) : MM σ α)) := by
  apply monotone_of_monotone_apply
  intro s
  show monotone (fun x => (f x) >>= fun a => pure (a, s))
  exact monotone_bind _ _ _ hmono (monotone_const _)

/-- `monotone_run'` (`ZigLean/Basic.lean`) for a function that uses memory. -/
@[partial_fixpoint_monotone]
theorem monotone_runMM' {σ α γ : Type} [PartialOrder γ]
    (f : γ → MM σ α) (hmono : monotone f) (s : σ) :
    monotone (fun (x : γ) => (f x).run' s) := by
  have h := Functor.monotone_map (fun x => StateT.run (f x) s) (·.1) (monotone_stateTRun f hmono s)
  simpa [StateT.run', StateT.run] using h

/-- `monotone_loop` (`ZigLean/Basic.lean`) for a function that uses memory. -/
@[partial_fixpoint_monotone]
theorem monotone_loopMM {σ ε γ : Type} [PartialOrder γ] (f : γ → MM σ ε) (again : ε → Bool)
    (hmono : monotone f) : monotone (fun (x : γ) => loop (f x) again) := by
  intro x1 x2 hx
  have hle : f x1 ⊑ f x2 := hmono x1 x2 hx
  apply loop.fixpoint_induct (f x1) again (motive := fun v => v ⊑ loop (f x2) again)
  · exact fun _ hc h => csup_le hc h
  · intro l hl
    rw [loop.eq_1 (f x2) again]
    apply PartialOrder.rel_trans (MonoBind.bind_mono_left hle)
    apply MonoBind.bind_mono_right
    intro e
    split
    · exact hl
    · exact PartialOrder.rel_refl

end Monotone

end Zig
