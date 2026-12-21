import ZigLean.Mem.Enc
import ZigLean.Packed

/-!
# Atomics and threads

The `MemM` part of the thread model (`docs/std-models.md` §Thread model): the AIR atomic ops
(`atomic_load`, `atomic_store_*`, `atomic_rmw`, `cmpxchg_weak`/`cmpxchg_strong`), and the
bookkeeping of a spawn and a join (`Thread.fork`, `Thread.join`, `checkJoinedByChild`). The
scheduler (`ZigLean/Conc/Sched.lean`) calls the bookkeeping at a sync op; a concurrent function
calls an atomic op after a `pick` (`ZigLean/Conc/Call.lean`).

The ordering argument decodes through `parseOrder` (`Air2Lean/Air/Normalize.lean`): relaxed
operations do not synchronize; release writes publish their clocks and acquire reads adopt
them; `seq_cst` loads, stores and RMWs follow the scheduler's order of SC ops (the SC floors
below). Integer, enum, bool and packed-struct
pointees use integer operations on their bits (`Air2Lean/Check.lean`, `Zig.Packed`).
-/

namespace Zig

/-- `std.Thread`: an opaque 8-byte handle (matching the real ABI size, `Air2Lean.Ty.thread`'s
`modelLayout`), held as the model handle `.thread tid` (`Byte.handle`). The target's bytes are a
`pthread_t` or a pointer that the model does not have, so no other type reads them. -/
instance : Enc ThreadId where
  size := 8
  align := 8
  encode tid := handleBytes (.thread tid) 8
  decode bs := do
    match ← handleOfBytes 8 bs with
    | .thread tid => pure tid
    | _ => throw .unspecified

/-! ## Atomics (RC11)

The memory model approximates RC11's operational form without promises. Its unfloored
`cmpxchg` and missing read-view transfer can permit extra outcomes
(`docs/std-models.md` §Thread model). An atomic location (`ALoc`) keeps its writes (`Msg`) in
modification order; the block's
bytes are those of the last one. At each atomic op the oracle picks (`SyncOp.pick`, the options
from `*Count`):

- A read reads any message that is not older than a message that happened before it (its clock
  is `≤` the reader's) and not older than a message the thread read or wrote before
  (`Mem.seen`). Option 0 is the newest.
- A write goes to any place after those messages, but not between an RMW and the message it
  read. Option 0 is the end.
- An RMW reads a message that has no RMW after it yet, and goes right after it.
- A `seq_cst` op has the clock rule of `acq_rel`, and the SC order is the order in which the
  scheduler runs the `seq_cst` ops (C10, `docs/research/C10.md`): a `seq_cst` store or RMW marks
  its message (`Msg.sc`); a `seq_cst` load or RMW reads at or after the newest marked message of
  the location (`ALoc.lastSc`, `scReads`), and a `seq_cst` store goes after it (`scSlots`). No
  happens-before edge is added, so the race check is unchanged. A `cmpxchg` is not floored yet
  (its counts do not take the failure order; premise ORD-03): its success still marks its message
  when `succ` is `seq_cst`, which is sound because a run that follows an RC11 execution meets the
  floors at that message anyway.
- An acquire read adopts the message's release clock (`Msg.relClock`): the writer's clock for a
  release write, joined along the RMWs after it. That is the only happens-before edge of atomics.

Modification order holds write events, not values: every atomic write is a new message with a
fresh id, so repeated equal values stay distinct messages with their own clocks, release clocks
and RMW edges. A plain write to an atomic location (the value before the first atomic op, or a
write after a join) becomes a message at the next atomic op (`locIdx`) whenever it did not happen
before the newest message (`plainSince`), even if it wrote the bytes the location already had; a
race with it is `.illegal`, so it happened before that op. Two atomic accesses never race
(`racePair`).

**Mixed-size policy**: an atomic location is one `(block, offset, size)`. An atomic access that
overlaps existing atomic locations with another offset or size is a mixed-size access
(`retireAt`). If every recorded access to the bytes that the access shares with those locations
happened before it (`ALoc.overAt`; the locations' accesses to these bytes are over, as when
memory is reused for another object), the locations are retired and the access starts a new
location with the block's bytes: the object that used them is gone. Accesses to the other bytes
of a retired location do not matter: LLVM's memory model is per byte (LangRef, "Memory Model
for Concurrent Operations": a read's byte sees the writes to that byte), and after reuse those
bytes belong to other objects (MM-21, `docs/architecture-audit/memory-model.md`). Otherwise (an
access to a shared byte is concurrent with it) it is rejected with `.unspecified`, before any
message is read or written: LLVM gives racing mixed-size atomics no meaning. A retired
location's messages, and the threads' views of it, are dropped; the newest value of the
access's bytes is the block's bytes, which the new location starts with. Plain accesses of any
size are unaffected; a plain write that overlaps the location becomes a message as above.

**Trusted assumption** (`docs/std-models.md` §Thread model, premise ORD-02): the compiled code
has no load buffering (RC11); LLVM does not promise that for relaxed atomics. The translator
rejects the straight-line load-buffering shape (a relaxed read, then a relaxed write to another
address) unless `--assume-no-lb` (`checkLoadBuffering`,
`Air2Lean/Check.lean`).
-/

/-- The footprint entry `e` is a plain write to a byte of `o..o+len` of block `b`. A zero-length
write touches no byte (as in `raceAt`). -/
def plainHit (b : BlockId) (o len : Nat) (e : FootprintEntry) : Bool :=
  e.block == b && e.kind == .write && 0 < len && 0 < e.len && o < e.off + e.len && e.off < o + len

/-- The join of the clocks of the plain writes to the bytes `o..o+len` of block `b` (`#[]`: none,
the value from before every thread). Without a race these writes are ordered, so it is the clock
of the last one. -/
def plainClock (m : Mem) (b : BlockId) (o len : Nat) : VClock :=
  (m.footprint.filter (plainHit b o len)).foldl (fun c e => VClock.merge c e.clock) #[]

/-- A plain write to the bytes `o..o+len` of block `b` did not happen before the clock `c` (of
the newest message): it is a write event after that message. -/
def plainSince (m : Mem) (b : BlockId) (o len : Nat) (c : VClock) : Bool :=
  m.footprint.any fun e => plainHit b o len e && !VClock.le e.clock c

/-- The clock of the newest message of `l`. -/
def ALoc.lastClock (l : ALoc) : VClock := (l.msgs.back?.map (·.clock)).getD #[]

/-- Every recorded access to the bytes of `l` happened before the clock `c` (a zero-length access
touches none of them). -/
def ALoc.over (m : Mem) (c : VClock) (l : ALoc) : Bool :=
  m.footprint.all fun e =>
    !(e.block == l.block && 0 < e.len && l.off < e.off + e.len && e.off < l.off + l.len) ||
      VClock.le e.clock c

/-- Every recorded access to a byte that the location `l` and the bytes `o..o+len` of block `b`
share happened before the clock `c` (module doc, mixed-size policy: LLVM reads and writes byte
by byte, so an access to another byte of `l` does not bear on an access to these). -/
def ALoc.overAt (m : Mem) (c : VClock) (b : BlockId) (o len : Nat) (l : ALoc) : Bool :=
  m.footprint.all fun e =>
    !(e.block == l.block && e.block == b && 0 < e.len &&
      Nat.max e.off (Nat.max l.off o) < Nat.min (e.off + e.len) (Nat.min (l.off + l.len) (o + len))) ||
      VClock.le e.clock c

/-- A mixed-size atomic access at `(b, o)` of `len` bytes (module doc, mixed-size policy): if
every access to the bytes it shares with an overlapping location happened before it
(`ALoc.overAt`), the overlapping locations are retired (`Mem.retire`: removed, the threads' views
of the others re-indexed) and the access starts a new location with the block's bytes; otherwise
`.unspecified`. -/
def retireAt (b : BlockId) (o len : Nat) : MemM Nat := do
  let m ← get
  let c := m.clocks[m.current]!
  if !(m.atomics.all fun l => !l.hits b o len || l.overAt m c b o len) then throw .unspecified
  let r := m.retire b o len
  let cur := ((m.blocks[b]?.map (·.bytes)).getD #[]).extract o (o + len)
  let first : Msg := { id := m.nextMsg, bytes := cur, clock := plainClock m b o len, relClock := #[] }
  set { r with atomics := r.atomics.push { block := b, off := o, len, msgs := #[first] },
               nextMsg := m.nextMsg + 1 }
  pure r.atomics.size

/-- Retiring an atomic location always returns its index or an error, in every memory. -/
theorem retireAt_run_ne_none (b : BlockId) (o len : Nat) :
    ∀ m, ((retireAt b o len).run m).run ≠ none := by
  unfold retireAt
  refine M.bind_run_ne_none M.get_run_ne_none fun _ => ?_
  dsimp only
  split
  · exact M.throw_run_ne_none _
  · exact M.bind_run_ne_none (M.set_run_ne_none _) fun _ => M.pure_run_ne_none _

/-- The atomic location at `(b, o)` of `len` bytes: created at the first atomic op, with the
bytes as its first message; a plain write since the last message (a write event, whatever its
value) becomes a message. An overlapping location of another offset or size is a mixed-size
access (`retireAt`). -/
def locIdx (b : BlockId) (o len : Nat) : MemM Nat := do
  let m ← get
  let cur := ((m.blocks[b]?.map (·.bytes)).getD #[]).extract o (o + len)
  match m.atomics.findIdx? (fun l => l.block == b && l.off == o) with
  | some i =>
    let l := m.atomics[i]!
    if l.len != len then retireAt b o len else
    let last := (l.msgs.back?.map (·.bytes)).getD #[]
    let (msgs, next) := if last == cur && !plainSince m b o len l.lastClock then (l.msgs, m.nextMsg) else
      (l.msgs.push { id := m.nextMsg, bytes := cur, clock := plainClock m b o len, relClock := #[] },
       m.nextMsg + 1)
    set { m with atomics := m.atomics.set! i { l with msgs }, nextMsg := next }
    pure i
  | none =>
    if m.atomics.any (fun l => l.block == b && o < l.off + l.len && l.off < o + len) then
      retireAt b o len else
    let first : Msg := { id := m.nextMsg, bytes := cur, clock := plainClock m b o len, relClock := #[] }
    set { m with atomics := m.atomics.push { block := b, off := o, len, msgs := #[first] },
                 nextMsg := m.nextMsg + 1 }
    pure m.atomics.size

/-- Finding or creating an atomic location never gives `none`; invalid histories may error. -/
theorem locIdx_run_ne_none (b : BlockId) (o len : Nat) :
    ∀ m, ((locIdx b o len).run m).run ≠ none := by
  unfold locIdx
  refine M.bind_run_ne_none M.get_run_ne_none fun _ => ?_
  dsimp only
  split <;> (
    split
    · exact retireAt_run_ne_none _ _ _
    · exact M.bind_run_ne_none (M.set_run_ne_none _) fun _ => M.pure_run_ne_none _)

/-- The position of message `id` of `l`. -/
def ALoc.pos (l : ALoc) (id : Nat) : Option Nat := l.msgs.findIdx? (·.id == id)

/-- Message `p` of `l` has an RMW right after it that read it. -/
def ALoc.hasRmwAfter (l : ALoc) (p : Nat) : Bool :=
  match l.msgs[p + 1]?, l.msgs[p]? with
  | some x, some y => x.rmwOf == some y.id
  | _, _ => false

/-- The oldest position that the current thread can read at location `li`: the newest message
that happened before it, or that it read or wrote before. -/
def floorPos (m : Mem) (li : Nat) : Nat :=
  let l := m.atomics[li]!
  let c := m.clocks[m.current]!
  let hb := l.msgs.zipIdx.foldl (fun a (x, i) => if VClock.le x.clock c then Nat.max a i else a) 0
  let own := match m.seen.find? (fun (t, j, _) => t == m.current && j == li) with
    | some (_, _, id) => (l.pos id).getD 0
    | none => 0
  Nat.max hb own

/-- The positions that a read can read, newest first. `rmw`: only a message without an RMW after
it. -/
def readOpts (m : Mem) (li : Nat) (rmw : Bool) : Array Nat :=
  let l := m.atomics[li]!
  let n := l.msgs.size
  let f := floorPos m li
  ((Array.range (n - f)).map fun k => n - 1 - k).filter fun p => !rmw || !l.hasRmwAfter p

/-- The places (the index of the new message) that a write can take, the end first. -/
def writeSlots (m : Mem) (li : Nat) : Array Nat :=
  let l := m.atomics[li]!
  let n := l.msgs.size
  let f := floorPos m li
  ((Array.range (n - f)).map fun k => n - k).filter fun p => p == n || !l.hasRmwAfter (p - 1)

/-- The position of the newest `seq_cst` message of `l` (`Msg.sc`; `0` if there is none, which
bounds no read and no slot). Derived from the messages, no state of its own. -/
def ALoc.lastSc (l : ALoc) : Nat :=
  l.msgs.zipIdx.foldl (fun a (x, i) => if x.sc then Nat.max a i else a) 0

/-- The SC read floor (C10): a `seq_cst` read (a load, or the read of an RMW) reads at or after
`lastSc`. The positions (`readOpts`) are newest first, so these are their leading positions
`≥ lastSc`: option `c` of the floored read is option `c` of the unfloored one. -/
def scReads (sc : Bool) (l : ALoc) (opts : Array Nat) : Array Nat :=
  if sc then let f := l.lastSc; opts.takeWhile (f ≤ ·) else opts

/-- The SC write floor (C10): a `seq_cst` store goes after `lastSc` in modification order. The
slots (`writeSlots`) are the end first, so these are their leading slots `> lastSc`. -/
def scSlots (sc : Bool) (l : ALoc) (slots : Array Nat) : Array Nat :=
  if sc then let f := l.lastSc; slots.takeWhile (f < ·) else slots

/-- The current thread has read or written message `id` of location `li`. -/
def observe (li id : Nat) : MemM Unit := modify fun m =>
  { m with seen := (m.seen.filter fun (t, j, _) => !(t == m.current && j == li)).push (m.current, li, id) }

/-- An acquire: the current thread adopts the clock `c`. -/
def acquireClock (c : VClock) : MemM Unit := modify fun m =>
  { m with clocks := m.clocks.set! m.current (VClock.merge (m.clocks[m.current]!) c) }

/-- Put `msg` at place `p` of location `li`; at the end it is also the block's bytes. -/
def insertMsg (li p : Nat) (msg : Msg) : MemM Unit := modify fun m =>
  let l := m.atomics[li]!
  let m := { m with atomics := m.atomics.set! li { l with msgs := l.msgs.insertIdxIfInBounds p msg },
                    nextMsg := m.nextMsg + 1 }
  if p == l.msgs.size then
    match m.blocks[l.block]? with
    | some blk => { m with blocks := m.blocks.set! l.block { blk with bytes := writeBytes blk.bytes l.off msg.bytes } }
    | none => m
  else m

/-- The options of an op at `p` (`MemM` run on a copy): `1` if the op throws first. -/
def optCount {α : Type} (x : MemM (Array α)) (m : Mem) : Nat :=
  match (x.run m).run with
  | some (.ok (a, _)) => a.size
  | _ => 1

/-- An atomic read of `n` bits at `p`: the access, the race record, the location, the options
(`readOpts`, under the SC read floor for a `seq_cst` op; an RMW writes right after the message it
reads, so for it the read floor is also the write floor). -/
def loadPrep (n : Nat) (ord : AtomicOrder) (align : Nat) (p : Ptr) (rmw : Bool) :
    MemM (Nat × Array Nat) := do
  let m ← get
  let (b, _, o) ← (if rmw then m.accessW p (intSize n) align else m.access p (intSize n) align)
  recordAccess b o (intSize n) (if rmw then .atomicWrite else .atomicRead)
  let li ← locIdx b o (intSize n)
  let m ← get
  pure (li, scReads (ord.isSc && !rmw) m.atomics[li]! (readOpts m li rmw))

/-- Atomic read preparation returns options or an error for every input and memory. -/
theorem loadPrep_run_ne_none (n : Nat) (ord : AtomicOrder) (align : Nat) (p : Ptr) (rmw : Bool) :
    ∀ m, ((loadPrep n ord align p rmw).run m).run ≠ none := by
  unfold loadPrep
  refine M.bind_run_ne_none M.get_run_ne_none fun m => ?_
  refine M.bind_run_ne_none ?_ fun r => ?_
  · split
    · exact M.lift_run_ne_none (m.accessW_run_ne_none _ _ _)
    · exact M.lift_run_ne_none (m.access_run_ne_none _ _ _)
  · obtain ⟨b, _, o⟩ := r
    refine M.bind_run_ne_none (recordAccess_run_ne_none _ _ _ _) fun _ =>
      M.bind_run_ne_none (locIdx_run_ne_none _ _ _) fun _ => ?_
    exact M.bind_run_ne_none M.get_run_ne_none fun _ => M.pure_run_ne_none _

def loadCount (n : Nat) (ord : AtomicOrder) (align : Nat) (p : Ptr) : Mem → Nat :=
  optCount ((·.2) <$> loadPrep n ord align p false)

/-- `atomic_load`: option `c` of `loadCount`. -/
def atomicLoadAt {n : Nat} (c : Nat) (ord : AtomicOrder) (align : Nat) (p : Ptr) :
    MemM (BitVec n) := do
  let (li, opts) ← loadPrep n ord align p false
  let some pos := opts[c]? | throw .illegal
  let msg := (← get).atomics[li]!.msgs[pos]!
  observe li msg.id
  if ord.isAcq then acquireClock msg.relClock
  intOfBytes n msg.bytes

/-- An atomic load returns a value or an error, even for an invalid pointer or oracle choice. -/
theorem atomicLoadAt_run_ne_none {n : Nat} (c : Nat) (ord : AtomicOrder) (align : Nat) (p : Ptr) :
    ∀ m, ((atomicLoadAt (n := n) c ord align p).run m).run ≠ none := by
  unfold atomicLoadAt
  refine M.bind_run_ne_none (loadPrep_run_ne_none _ _ _ _ _) fun r => ?_
  obtain ⟨li, opts⟩ := r
  dsimp only
  split
  · refine M.bind_run_ne_none M.get_run_ne_none fun _ =>
      M.bind_run_ne_none (M.modify_run_ne_none _) fun _ => ?_
    split
    · exact M.bind_run_ne_none (M.modify_run_ne_none _) fun _ =>
        M.lift_run_ne_none (intOfBytes_run_ne_none _ _ _)
    · exact M.lift_run_ne_none (intOfBytes_run_ne_none _ _ _)
  · exact M.throw_run_ne_none _

/-- An atomic write of `n` bits at `p`: the access, the race record, the location, the slots
(`writeSlots`, under the SC write floor for a `seq_cst` store). -/
def storePrep (n : Nat) (ord : AtomicOrder) (align : Nat) (p : Ptr) : MemM (Nat × Array Nat) := do
  let (b, _, o) ← (← get).accessW p (intSize n) align
  recordAccess b o (intSize n) .atomicWrite
  let li ← locIdx b o (intSize n)
  let m ← get
  pure (li, scSlots ord.isSc m.atomics[li]! (writeSlots m li))

/-- Atomic write preparation returns slots or an error for every input and memory. -/
theorem storePrep_run_ne_none (n : Nat) (ord : AtomicOrder) (align : Nat) (p : Ptr) :
    ∀ m, ((storePrep n ord align p).run m).run ≠ none := by
  unfold storePrep
  refine M.bind_run_ne_none M.get_run_ne_none fun m => ?_
  refine M.bind_run_ne_none (M.lift_run_ne_none (m.accessW_run_ne_none _ _ _)) fun r => ?_
  obtain ⟨b, _, o⟩ := r
  refine M.bind_run_ne_none (recordAccess_run_ne_none _ _ _ _) fun _ =>
    M.bind_run_ne_none (locIdx_run_ne_none _ _ _) fun _ => ?_
  exact M.bind_run_ne_none M.get_run_ne_none fun _ => M.pure_run_ne_none _

def storeCount (n : Nat) (ord : AtomicOrder) (align : Nat) (p : Ptr) : Mem → Nat :=
  optCount ((·.2) <$> storePrep n ord align p)

/-- `atomic_store_*`: place `c` of `storeCount`. -/
def atomicStoreAt {n : Nat} (c : Nat) (ord : AtomicOrder) (align : Nat) (p : Ptr) (v : BitVec n) :
    MemM Unit := do
  let (li, slots) ← storePrep n ord align p
  let some slot := slots[c]? | throw .illegal
  let m ← get
  let cl := m.clocks[m.current]!
  let id := m.nextMsg
  let msg : Msg :=
    { id := id, bytes := padTo (intSize n) (intBytes v), clock := cl,
      relClock := (if ord.isRel then cl else #[]), writer := some m.current, sc := ord.isSc }
  insertMsg li slot msg
  observe li id

/-- An atomic store returns or errors for every memory, pointer, value and oracle choice. -/
theorem atomicStoreAt_run_ne_none {n : Nat} (c : Nat) (ord : AtomicOrder) (align : Nat) (p : Ptr)
    (v : BitVec n) : ∀ m, ((atomicStoreAt c ord align p v).run m).run ≠ none := by
  unfold atomicStoreAt
  refine M.bind_run_ne_none (storePrep_run_ne_none _ _ _ _) fun r => ?_
  obtain ⟨li, slots⟩ := r
  dsimp only
  split
  · exact M.bind_run_ne_none M.get_run_ne_none fun _ =>
      M.bind_run_ne_none (M.modify_run_ne_none _) fun _ => M.modify_run_ne_none _
  · exact M.throw_run_ne_none _

/-- `std.builtin.AtomicRmwOp`, restricted to the integer subset (`docs/std-models.md` §Thread
model: no float or `bool` RMW). -/
inductive RmwOp where
  | xchg | add | sub | and | nand | or | xor | max | min
  deriving BEq, Repr, Inhabited

/-- The value at the pointee after `op` on the old value `old` with operand `v`: integers of `n`
bits, signedness `signed` (`Min`/`Max` only — the model already wraps plain `+`/`-` on
`BitVec n`, which is what an integer RMW `Add`/`Sub` needs). -/
def RmwOp.apply (op : RmwOp) (signed : Bool) {n : Nat} (old v : BitVec n) : BitVec n :=
  match op with
  | .xchg => v
  | .add => old + v
  | .sub => old - v
  | .and => old &&& v
  | .nand => ~~~(old &&& v)
  | .or => old ||| v
  | .xor => old ^^^ v
  | .max => Zig.max signed old v
  | .min => Zig.min signed old v

def rmwCount (n : Nat) (ord : AtomicOrder) (align : Nat) (p : Ptr) : Mem → Nat :=
  optCount ((·.2) <$> loadPrep n ord align p true)

/-- An RMW that read message `pos` of location `li` and writes `bytes`: the new message right
after it, in the release sequence of the message it read, by the current thread (`Msg.writer`). -/
def rmwWriteOf (li pos : Nat) (ord : AtomicOrder) (rd : Msg) (bytes : Array Byte) : MemM Unit := do
  if ord.isAcq then acquireClock rd.relClock
  let m ← get
  let cl := m.clocks[m.current]!
  let id := m.nextMsg
  let msg : Msg :=
    { id := id, bytes := bytes, clock := cl,
      relClock := (if ord.isRel then VClock.merge rd.relClock cl else rd.relClock), rmwOf := some rd.id,
      writer := some m.current, sc := ord.isSc }
  insertMsg li (pos + 1) msg
  observe li id

/-- An RMW that read message `pos` of location `li` and writes the value `new` (`rmwWriteOf`). -/
def rmwWrite {n : Nat} (li pos : Nat) (ord : AtomicOrder) (rd : Msg) (new : BitVec n) : MemM Unit :=
  rmwWriteOf li pos ord rd (padTo (intSize n) (intBytes new))

/-- `atomic_rmw`: option `c` of `rmwCount`. Returns the value before the op. -/
def atomicRmwAt {n : Nat} (c : Nat) (op : RmwOp) (signed : Bool) (ord : AtomicOrder) (align : Nat)
    (p : Ptr) (v : BitVec n) : MemM (BitVec n) := do
  let (li, opts) ← loadPrep n ord align p true
  let some pos := opts[c]? | throw .illegal
  let rd := (← get).atomics[li]!.msgs[pos]!
  let old ← intOfBytes n rd.bytes
  rmwWrite li pos ord rd (op.apply signed old v)
  pure old

/-- `atomicRmwAt` with any update `f` of the old value (`atomicRmwAt_eq_fn`): a big-endian RMW is
the op under a byte swap (`ZigLean/Conc/Endian.lean`). -/
def atomicRmwFnAt {n : Nat} (c : Nat) (f : BitVec n → BitVec n) (ord : AtomicOrder) (align : Nat)
    (p : Ptr) : MemM (BitVec n) := do
  let (li, opts) ← loadPrep n ord align p true
  let some pos := opts[c]? | throw .illegal
  let rd := (← get).atomics[li]!.msgs[pos]!
  let old ← intOfBytes n rd.bytes
  rmwWrite li pos ord rd (f old)
  pure old

theorem atomicRmwAt_eq_fn {n : Nat} (c : Nat) (op : RmwOp) (signed : Bool) (ord : AtomicOrder)
    (align : Nat) (p : Ptr) (v : BitVec n) :
    atomicRmwAt c op signed ord align p v = atomicRmwFnAt c (op.apply signed · v) ord align p := rfl

/-- Shared CAS preparation: writable access, exactly one atomic-read footprint, the location,
and its complete readable positions. Strong and weak operations filter this same array. -/
def casReadPrep (n align : Nat) (p : Ptr) : MemM (Nat × Array Nat) := do
  let (b, _, o) ← (← get).accessW p (intSize n) align
  recordAccess b o (intSize n) .atomicRead
  let li ← locIdx b o (intSize n)
  pure (li, readOpts (← get) li false)

/-- Success-capable strong choices from a prepared readable array. -/
def casStrongOpts {n : Nat} (m : Mem) (li : Nat) (expected : BitVec n)
    (readable : Array Nat) : Array Nat :=
  readable.filter fun pos =>
    !((m.atomics[li]!).hasRmwAfter pos &&
      match (intOfBytes n (m.atomics[li]!).msgs[pos]!.bytes).run with
      | some (.ok v) => v == expected
      | _ => false)

/-- A strong `cmpxchg` reads a message; one with the value `expected` must be one without an RMW
after it (the write goes right after it). -/
def casPrep (n : Nat) (align : Nat) (p : Ptr) (expected : BitVec n) :
    MemM (Nat × Array Nat) := do
  let (li, readable) ← casReadPrep n align p
  pure (li, casStrongOpts (← get) li expected readable)

/-- A successful CAS also writes. The scheduler cannot run another thread between its read
preparation and this write access; both footprints belong to the same atomic operation. -/
def casMarkWrite (n align : Nat) (p : Ptr) : MemM Unit := do
  let (b, _, o) ← (← get).accessW p (intSize n) align
  recordAccess b o (intSize n) .atomicWrite

def casCount (n : Nat) (succ : AtomicOrder) (align : Nat) (p : Ptr) (expected : BitVec n) : Mem → Nat :=
  optCount ((·.2) <$> casPrep n align p expected)

/-- `cmpxchg_strong`: option `c` of `casCount`. It never fails
spuriously. `none` on success (the store happened), `some` of the value read on failure. -/
def cmpxchgAt {n : Nat} (c : Nat) (succ fail : AtomicOrder) (align : Nat) (p : Ptr)
    (expected new : BitVec n) : MemM (Option (BitVec n)) := do
  let (li, opts) ← casPrep n align p expected
  let some pos := opts[c]? | throw .illegal
  let rd := (← get).atomics[li]!.msgs[pos]!
  let old ← intOfBytes n rd.bytes
  if old = expected then
    casMarkWrite n align p
    rmwWrite li pos succ rd new
    pure none
  else
    observe li rd.id
    if fail.isAcq then acquireClock rd.relClock
    pure (some old)

/-- Internal builder. The operation supplies the array returned by `casReadPrep` on this same
prepared memory; arbitrary caller-supplied positions are not a model operation. -/
private def weakCasOptsFromReads {n : Nat} (m : Mem) (li : Nat) (expected : BitVec n)
    (strong readable : Array Nat) : Array (Nat × Bool) :=
  strong.map (fun pos => (pos, false)) ++
    (readable.filter fun pos =>
      match (intOfBytes n m.atomics[li]!.msgs[pos]!.bytes).run with
      | some (.ok v) => v == expected
      | _ => false).map (fun pos => (pos, true))

/-- Weak choices keep the strong choices first, then add a forced failure for every
readable message equal to `expected`. A failed read may observe a predecessor already consumed
by an RMW: the restriction on successful RMW insertion does not apply to that read. -/
def weakCasOpts {n : Nat} (m : Mem) (li : Nat) (expected : BitVec n)
    (strong : Array Nat) : Array (Nat × Bool) :=
  weakCasOptsFromReads m li expected strong (readOpts m li false)

theorem weakCasOpts_eq {n : Nat} (m : Mem) (li : Nat) (expected : BitVec n)
    (strong : Array Nat) :
    weakCasOpts m li expected strong = strong.map (fun pos => (pos, false)) ++
      ((readOpts m li false).filter fun pos =>
        match (intOfBytes n m.atomics[li]!.msgs[pos]!.bytes).run with
        | some (.ok v) => v == expected
        | _ => false).map (fun pos => (pos, true)) := rfl

/-- Prepare exactly one atomic-read footprint. Reuse every prepared readable position for
both the ordinary strong choices and the additional forced read-only matching failures. -/
def weakCasPrep (n align : Nat) (p : Ptr) (expected : BitVec n) :
    MemM (Nat × Array (Nat × Bool)) := do
  let (li, readable) ← casReadPrep n align p
  let m ← get
  pure (li, weakCasOptsFromReads m li expected (casStrongOpts m li expected readable) readable)

def weakCasCount (n : Nat) (succ : AtomicOrder) (align : Nat) (p : Ptr)
    (expected : BitVec n) : Mem → Nat :=
  optCount ((·.2) <$> weakCasPrep n align p expected)

/-- `cmpxchg_weak`: `some expected` is a permitted spurious failure. Failure observes the
read message using only `fail`, without an atomic-write footprint, new message or RMW edge.
The oracle may always choose failure: no fairness or eventual-success claim is made. -/
def cmpxchgWeakAt {n : Nat} (c : Nat) (succ fail : AtomicOrder) (align : Nat) (p : Ptr)
    (expected new : BitVec n) : MemM (Option (BitVec n)) := do
  let (li, opts) ← weakCasPrep n align p expected
  let some (pos, spurious) := opts[c]? | throw .illegal
  let rd := (← get).atomics[li]!.msgs[pos]!
  let old ← intOfBytes n rd.bytes
  if old = expected ∧ spurious = false then
    casMarkWrite n align p
    rmwWrite li pos succ rd new
    pure none
  else
    observe li rd.id
    if fail.isAcq then acquireClock rd.relClock
    pure (some old)

/-! ### Atomics on an enum or a `bool`

The integer op on the value's bits (`Zig.Packed`: an enum is its tag integer). A load decodes
with `Packed.ofBits?`: a tag value without a name of an exhaustive enum is `.illegal`, as for any
enum load. Zig allows only `Xchg` of the RMW ops on these types. -/

def atomicLoadAs (α : Type) {n : Nat} [Packed α n] (c : Nat) (ord : AtomicOrder) (align : Nat)
    (p : Ptr) : MemM α := do
  let b ← atomicLoadAt (n := n) c ord align p
  StateT.lift (Packed.ofBits? b)

def atomicStoreAs {α : Type} {n : Nat} [Packed α n] (c : Nat) (ord : AtomicOrder) (align : Nat)
    (p : Ptr) (v : α) : MemM Unit :=
  atomicStoreAt c ord align p (Packed.toBits v)

def atomicRmwAs {α : Type} {n : Nat} [Packed α n] (c : Nat) (op : RmwOp) (ord : AtomicOrder)
    (align : Nat) (p : Ptr) (v : α) : MemM α := do
  let b ← atomicRmwAt c op false ord align p (Packed.toBits v)
  StateT.lift (Packed.ofBits? b)

def cmpxchgAs {α : Type} {n : Nat} [Packed α n] (c : Nat) (succ fail : AtomicOrder) (align : Nat)
    (p : Ptr) (expected new : α) : MemM (Option α) := do
  match ← cmpxchgAt c succ fail align p (Packed.toBits expected) (Packed.toBits new) with
  | none => pure none
  | some b => some <$> StateT.lift (Packed.ofBits? b)

def cmpxchgWeakAs {α : Type} {n : Nat} [Packed α n] (c : Nat) (succ fail : AtomicOrder)
    (align : Nat) (p : Ptr) (expected new : α) : MemM (Option α) := do
  match ← cmpxchgWeakAt c succ fail align p (Packed.toBits expected) (Packed.toBits new) with
  | none => pure none
  | some b => some <$> StateT.lift (Packed.ofBits? b)

/-! ## Fork-join threads -/

namespace Thread

/-- `.illegal`: thread `t` finished without consuming (joining or detaching) every handle that
it owns: every thread that `t` itself spawned, or whose handle was transferred to it.
`spawn` checks it for each spawned thread; for the main thread (`t = 0`), the caller of the
top-level function checks it when the main thread ends (`ZigLean/Conc/Sched.lean`, `docs/std-models.md`
§Thread model). -/
def checkJoinedByChild (t : ThreadId) : MemM Unit := do
  let m ← get
  if m.threads.any (fun r => r.spawner == t && !r.joined) then throw .illegal

/-- The bookkeeping of a spawn: a new thread, spawned by the current one, whose clock is the
spawner's clock after a bump (the fork edge of the happens-before order). The current thread
does not change. `gated`: the record of a deferred task (`forkGated`). -/
def forkWith (gated : Bool) : MemM ThreadId := do
  let m ← get
  let parent := m.current
  let parentClock := VClock.bump (m.clocks[parent]!) parent
  let child := m.threads.size
  set { m with
    clocks := (m.clocks.set! parent parentClock).push parentClock
    threads := m.threads.push { spawner := parent, joined := false, gated } }
  pure child

/-- `Thread.spawn`'s bookkeeping (`forkWith`). -/
def fork : MemM ThreadId := forkWith false

/-- A spawn whose thread does not start yet (`SyncOp.spawnGated`, a deferred `Io.Group.async`
task): `fork`, with a gated record. Once its group records it, it waits until the group's
`groupTake` (`Mem.isGated`). -/
def forkGated : MemM ThreadId := forkWith true

/-- A join handle exists, was spawned by the caller, has not already been joined and is not a
deferred task that its group has not released (`Mem.isGated`). The scheduler uses the same
validation to reject invalid handles before waiting. -/
def joinValid (m : Mem) (caller tid : ThreadId) : Bool :=
  match m.threads[tid]? with
  | some rec => rec.spawner == caller && !rec.joined && !m.isGated tid
  | none => false

/-- `std.Thread.join`: the thread running this join must own the handle `tid` (its spawner, or
the thread it was transferred to, `transferHandle`), and the handle must not be consumed yet — a
handle joined by anyone else, joined twice or joined after `detach` throws `.illegal`. Merges the
joined thread's clock into the caller's (the join edge of the happens-before order) and bumps
the caller's own clock. -/
def join (tid : ThreadId) : MemM Unit := do
  let m ← get
  let some rec := m.threads[tid]?
    | throw .illegal
  if rec.spawner != m.current || rec.joined || m.isGated tid then throw .illegal
  let callerClock := VClock.bump (m.clocks[m.current]!) m.current
  let merged := VClock.merge callerClock (m.clocks[tid]!)
  set { m with
    clocks := m.clocks.set! m.current merged
    threads := m.threads.set! tid { rec with joined := true } }

/-- `std.Thread.detach` (C07): the owner of the handle `tid` releases its obligation to join
it. The thread goes on running independently of its parent; the parent may end, and its stack
frame die, while the thread runs (`ZigLean/Conc/Detach.lean`). The handle is consumed: the record
is marked `joined` (so `checkJoinedByChild` no longer asks for a join) and `released` (no join
edge, so `Mem.freeRaces` does not exempt the thread's accesses), and a later `join` or
`detach` of it throws `.illegal`, as `std` makes it undefined behavior ("Once called, this
consumes the Thread object"). No happens-before edge: the clocks do not change. A detach by a
thread that does not own the handle, or of a consumed, unknown or gated (`Mem.isGated`) handle,
throws `.illegal` (`joinValid`). -/
def detach (tid : ThreadId) : MemM Unit := do
  let m ← get
  let some rec := m.threads[tid]?
    | throw .illegal
  if rec.spawner != m.current || rec.joined || m.isGated tid then throw .illegal
  set { m with threads := m.threads.set! tid { rec with joined := true, released := true } }

/-- An explicit transfer of the join handle `tid` to the thread `owner` (C07): a model step that
a proof or a hand-written client inserts where a handle is passed to another thread (a spawn
argument or a store). `std.Thread` has no such call; the translator does not emit it, so a
translated thread that joins a handle it did not spawn is `.illegal` (conservative). The caller
must own the unconsumed handle; `owner` must be an existing thread other than `tid` itself.
Afterwards exactly `owner` may join or detach `tid`, and `owner` must do so before it ends
(`checkJoinedByChild owner`); the caller lost the right. No happens-before edge. Known limit:
the model does not know whether `owner` has already ended; a transfer to a thread that ended
leaves the handle with an owner that never consumes it, and no end check reports that (the
handle's thread is then neither joined nor waited for; no memory access is affected). -/
def transferHandle (tid owner : ThreadId) : MemM Unit := do
  let m ← get
  let some rec := m.threads[tid]?
    | throw .illegal
  if rec.spawner != m.current || rec.joined || m.isGated tid || owner == tid ||
      m.threads.size ≤ owner then
    throw .illegal
  set { m with threads := m.threads.set! tid { rec with spawner := owner } }

/-- The 32-bit value of the bytes `bs` is `0` (`false` if they hold no value). -/
def _root_.Zig.word0 (bs : Array Byte) : Bool :=
  match (intOfBytes 32 bs).run with
  | some (.ok v) => v == 0
  | _ => false

/-- The holder of a mutex word, from its writes newest first (bytes and `Msg.writer`): the writer
of the oldest write of the newest run of writes that are not `0`, that is, of the most recent
successful acquire (a write that is not `0` over a `0`). A write that is not `0` over a value
that is not `0` (a waiter's `xchg` of the contended value, an `or 1` on a held lock) keeps the
holder; a write of `0` (an unlock) clears it. A first write that is not `0` names its writer (a
plain write: `none`). -/
def _root_.Zig.holderRev : List (Array Byte × Option ThreadId) → Option ThreadId
  | [] => none
  | x :: rest =>
    if word0 x.1 then none else
    match rest with
    | [] => x.2
    | y :: _ => if word0 y.1 then x.2 else holderRev rest

/-- The holder of the mutex word whose atomic location is `l` (`holderRev`). -/
def _root_.Zig.ALoc.holder (l : ALoc) : Option ThreadId :=
  holderRev (l.msgs.toList.reverse.map fun x => (x.bytes, x.writer))

/-- The current thread holds the mutex word at `(b, o)` (`ALoc.holder`). -/
def _root_.Zig.Mem.mutexHeld (m : Mem) (b o : Nat) : Bool :=
  match m.atomics.findIdx? (fun l => l.block == b && l.off == o) with
  | none => false
  | some i => (m.atomics[i]?.bind ALoc.holder) == some m.current

/-- The owner check of a mutex unlock at the 4-byte word `p`: the current thread made the most
recent successful acquire of the word (`Mem.mutexHeld`), else `.illegal`: an unlock by another
thread, a double unlock, an unlock of a lock that was never locked. It changes nothing. It runs
before `os_unfair_lock_unlock` (macOS terminates the process on a foreign unlock) and before
the translated `Thread.Mutex.FutexImpl.unlock` (0.14.1, 0.15.2: a foreign unlock is undefined
behavior). Not before `Io.Mutex.unlock`: it has no owner (`docs/std-models.md`).
It keys on the acquire, not on the newest write: a waiter's write to the word does not make the
holder's unlock fail. -/
def mutexOwnerCheck (p : Ptr) : MemM Unit := do
  let m ← get
  let (b, _, o) ← m.access p 4 4
  if m.mutexHeld b o then pure () else throw .illegal

/-! ### `os_unfair_lock` (macOS; premise OSL-01)

The C library's lock on four bytes. OSL-01 promises their value only for a free lock (`0`,
`OS_UNFAIR_LOCK_INIT`); a held or contended lock has an opaque encoding (natively the owner's Mach
port name, without its no-waiters bit while a thread waits). So the model writes the bytes of the
model handle `.unfairLock` (`unfairHeld`) while the lock is in use: only these operations read
them, and every other view (a load, an RMW, a futex compare, a field of a copy) throws
`.unspecified`, as it does for every model handle (`handleOfBytes`). The lock's owner is the
writer of its most recent acquire (`ALoc.holder`). -/

/-- The four bytes of an `os_unfair_lock` that a thread holds or waits for: the model handle
`.unfairLock`. -/
def _root_.Zig.unfairHeld : Array Byte := handleBytes .unfairLock 4

theorem _root_.Zig.unfairHeld_eq : unfairHeld = #[.handle .unfairLock 0, .handle .unfairLock 1,
    .handle .unfairLock 2, .handle .unfairLock 3] := by
  refine Array.ext (handleBytes_size _ (by decide)) fun i h1 h2 => ?_
  simp only [List.size_toArray, List.length_cons, List.length_nil] at h2
  simp only [unfairHeld, handleBytes, Array.getElem_map, Array.getElem_extract]
  rcases i with _ | _ | _ | _ | i
  · simp
  · simp
  · simp
  · simp
  · omega

/-- The handle bytes of a lock in use are no integer. -/
theorem _root_.Zig.unfairHeld_int : (intOfBytes 32 unfairHeld).run = some (.error .unspecified) := by
  rw [unfairHeld_eq]; rfl

/-- One try of `os_unfair_lock_lock`/`trylock` at the word `p`, option `c` of
`casCount 32 .acquire 4 p 0` (the messages a strong `cmpxchg` from `0` may read): on a free word
(`0`), an acquire RMW that writes `unfairHeld` (`true`); on a held one, a relaxed read (`false`).
Other bytes are no lock that OSL-01 covers (storage the program wrote while the lock was in use):
`.illegal`. -/
def unfairTryAt (c : Nat) (p : Ptr) : MemM Bool := do
  let (li, opts) ← casPrep 32 4 p 0
  let some pos := opts[c]? | throw .illegal
  let rd := (← get).atomics[li]!.msgs[pos]!
  if word0 rd.bytes then
    casMarkWrite 32 4 p
    rmwWriteOf li pos .acquire rd unfairHeld
    pure true
  else if rd.bytes == unfairHeld then
    observe li rd.id
    pure false
  else throw .illegal

/-- The recursion check of `os_unfair_lock_lock` after a failed try: a thread that holds the lock
(`Mem.mutexHeld`) and locks it again is `.illegal` (the C library ends the process; OSL-01 puts
recursive locking outside the contract). -/
def unfairRecursionCheck (p : Ptr) : MemM Unit := do
  let m ← get
  let (b, _, o) ← m.access p 4 4
  if m.mutexHeld b o then throw .illegal else pure ()

/-- The release of `os_unfair_lock_unlock` at the word `p`, option `c` of `rmwCount 32 .release 4 p`:
a release RMW of the held bytes (`unfairHeld`) to `0`. Other bytes (the program wrote the word
while the lock was in use) are outside OSL-01: `.illegal`. -/
def unfairReleaseAt (c : Nat) (p : Ptr) : MemM Unit := do
  let (li, opts) ← loadPrep 32 .release 4 p true
  let some pos := opts[c]? | throw .illegal
  let rd := (← get).atomics[li]!.msgs[pos]!
  unless rd.bytes == unfairHeld do throw .illegal
  rmwWrite li pos .release rd (0 : BitVec 32)

/-- The sleep of `os_unfair_lock_lock` at the word `p` (`SyncOp.unfairWait`): `true` if the
current thread sleeps (it joins `waiters` at the word's private key). A woken thread goes on.
Else the kernel compares the word's newest bytes (an atomic read, `recordAccess … .atomicRead`):
the thread sleeps while the lock is in use (`unfairHeld`), else it goes on. As `futexWait`, but
the compare is with the lock's own bytes, which no program value equals. -/
def unfairWait (p : Ptr) : MemM Bool := do
  let m ← get
  if m.woken.contains m.current then
    set { m with woken := m.woken.erase m.current }
    pure false
  else
    let (b, blk, o) ← m.access p 4 4
    recordAccess b o 4 .atomicRead
    let m ← get
    if blk.bytes.extract o (o + 4) == unfairHeld then
      set { m with waiters := m.waiters.push (m.current, blk.key o false) }
      pure true
    else pure false

/-- `Io.Group`: the task `tid` belongs to the group at `g`. -/
def groupAdd (g : Ptr) (tid : ThreadId) : MemM Unit := modify fun m =>
  { m with groups := m.groups.push (g, tid) }

/-- `Io.Group`: the tasks of the group at `g`, in the order of their spawn; they leave the group,
which releases its deferred tasks (`forkGated`, `Mem.isGated`): they can start now. -/
def groupTake (g : Ptr) : MemM (Array ThreadId) := do
  let m ← get
  set { m with groups := m.groups.filter (·.1 != g) }
  pure ((m.groups.filter (·.1 == g)).map (·.2))

/-! ## Cancelation (`Io.Group.cancel`, 0.16.0; `docs/std-models.md` §Cancelation)

A cancelation request of an `Io` task stays in `Mem.cancels` until a cancelation point of the task
delivers it (`error.Canceled`). Thread 0 (`main`) is not an `Io` task: std's threaded `Io`
cancels only its worker threads (`Thread.current` is null elsewhere, `Io/Threaded.zig:1348`), so a
request is never pending for it. -/

/-- The current thread is an `Io` task (not `main`), so it can be canceled. -/
def isTask : MemM Bool := do
  pure ((← get).current != 0)

/-- The current thread has a cancelation request that no cancelation point delivered. -/
def cancelPending : MemM Bool := do
  let m ← get
  pure (m.current != 0 && m.cancels.contains m.current)

/-- A cancelation point delivers the current thread's request: `error.Canceled`. -/
def takeCancel : MemM Unit := modify fun m => { m with cancels := m.cancels.erase m.current }

/-- `Io.Group.cancel`: a cancelation request for each task in `tids`. A task that sleeps at a
futex wakes: a cancelable wait is interrupted (std signals the blocked syscall); for an
uncancelable wait this is a spurious return, which the futex API permits. -/
def requestCancel (tids : Array ThreadId) : MemM Unit := modify fun m =>
  { m with cancels := m.cancels ++ tids.filter (· != 0),
           waiters := m.waiters.filter (fun w => !tids.contains w.1),
           woken := m.woken ++ (m.waiters.filter (fun w => tids.contains w.1)).map (·.1) }

/-- The requests of the joined tasks `tids` end with them. -/
def dropCancels (tids : Array ThreadId) : MemM Unit := modify fun m =>
  { m with cancels := m.cancels.filter (fun u => !tids.contains u) }

/-! ## Futex (the kernel's part of `Io.futexWait`/`futexWake`)

The scheduler (`ZigLean/Conc/Sched.lean`) calls these at a `wait`/`wake` sync op. The queue is in
`Mem` (`Mem.waiters`, `Mem.woken`), as the thread table is: so the invariant of a proof over all
schedules (`ZigLean/Conc/Logic.lean`) can name it. -/

/-- A futex wait of the current thread at `p` for the value `e`: `true` if the thread sleeps
(it is added to `waiters` at the word's key in the domain `shared`, `Block.key`). A woken thread
goes on. Else the kernel compares the `u32` at `p`, the newest write (the block's bytes): the
thread sleeps if it is `e`, else it goes on. The kernel's compare is an atomic read of the word
(`recordAccess … .atomicRead`): a plain write that races with it is `.illegal`. -/
def futexWait (p : Ptr) (e : BitVec 32) (shared : Bool) : MemM Bool := do
  let m ← get
  if m.woken.contains m.current then
    set { m with woken := m.woken.erase m.current }
    pure false
  else
    let (b, blk, o) ← m.access p 4 4
    recordAccess b o 4 .atomicRead
    let m ← get
    let v ← intOfBytes 32 (blk.bytes.extract o (o + 4))
    if v = e then
      set { m with waiters := m.waiters.push (m.current, blk.key o shared) }
      pure true
    else pure false

/-- `n` of the threads `ws` (the waiters at one futex, in queue order) that a wake wakes: each
choice of `cs` picks one of those not picked yet (`c % count`; a missing choice picks the first).
No order is promised by Linux or darwin, so the choices are the oracle's (`Sched`). -/
def wakePick : Nat → List ThreadId → List Nat → List ThreadId
  | 0, _, _ => []
  | _, [], _ => []
  | n + 1, w :: ws, cs =>
    let i := cs.headD 0 % (ws.length + 1)
    (w :: ws)[i]'(Nat.mod_lt _ (Nat.succ_pos _)) :: wakePick n ((w :: ws).eraseIdx i) cs.tail

/-- The waiters that a wake of up to `n` waiters at the key `p` wakes, picked by the choices
`cs`. -/
def wakeSet (ws : Array (ThreadId × FutexKey)) (p : FutexKey) (n : Nat) (cs : List Nat) :
    Array ThreadId :=
  (wakePick n ((ws.filter (·.2 == p)).toList.map (·.1)) cs).toArray

/-- A futex wake at the key `k`: up to `n` of the waiters at `k` are woken, the ones that the
choices `cs` pick (`wakeSet`; the scheduler takes them from the oracle). No happens-before edge
(the std code reads the value again with an acquire). -/
def futexWake (k : FutexKey) (n : Nat) (cs : List Nat) : MemM Unit := modify fun m =>
  let woke := wakeSet m.waiters k n cs
  { m with waiters := m.waiters.filter (fun w => !woke.contains w.1), woken := m.woken ++ woke }

/-- A futex wake at `p` (`Io.futexWake`, `Thread.Futex.wake`): `futexWake` at `p`'s private key
(`Mem.keyAt`), resolved in the step that wakes, as the kernel resolves it in the syscall. A
protocol's invariant then reads its word's key in the memory of the wake (`Mem.wordKey`): no key
resolved earlier has to stay valid across other threads' steps. A pointer into a block id that
does not exist has no key and wakes no thread; a pointer with no block (`⟨none, off⟩`) has the
private key of its address `off`, as a raw address has in the kernel. -/
def futexWakePtr (p : Ptr) (n : Nat) (cs : List Nat) : MemM Unit := modify fun m =>
  match m.keyAt p false with
  | some k =>
    let woke := wakeSet m.waiters k n cs
    { m with waiters := m.waiters.filter (fun w => !woke.contains w.1), woken := m.woken ++ woke }
  | none => m

/-- The wake at a pointer with a key is the wake at the key. -/
theorem futexWakePtr_eq {p : Ptr} {k : FutexKey} {m : Mem} (h : m.keyAt p false = some k)
    (n : Nat) (cs : List Nat) : (futexWakePtr p n cs).run m = (futexWake k n cs).run m := by
  simp only [futexWakePtr, futexWake, StateT.run_modify, h]

/-- The wake at a pointer without a key changes nothing. -/
theorem futexWakePtr_none {p : Ptr} {m : Mem} (h : m.keyAt p false = none) (n : Nat)
    (cs : List Nat) : ((futexWakePtr p n cs).run m).run = some (.ok ((), m)) := by
  simp only [futexWakePtr, StateT.run_modify, h]; rfl

/-- The number of waiters at the key `p`. -/
def waitersAt (ws : Array (ThreadId × FutexKey)) (p : FutexKey) : Nat := (ws.filter (·.2 == p)).size

theorem wakePick_mem : ∀ {n : Nat} {l : List ThreadId} {cs : List Nat} {u : ThreadId},
    u ∈ wakePick n l cs → u ∈ l
  | 0, _, _, _, h => by simp [wakePick] at h
  | _ + 1, [], _, _, h => by simp [wakePick] at h
  | n + 1, w :: ws, cs, u, h => by
    simp only [wakePick, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.getElem_mem _
    · exact List.mem_of_mem_eraseIdx (wakePick_mem h)

/-- A request covering the queue selects every member, for every choice list,
including empty choice lists and lists containing duplicate thread IDs. -/
theorem mem_wakePick_of_length_le :
    ∀ {n : Nat} {l : List ThreadId} {cs : List Nat} {u : ThreadId},
      l.length ≤ n → u ∈ l → u ∈ wakePick n l cs
  | 0, l, _, _, hn, hu => by
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hl] at hu
    cases hu
  | _ + 1, [], _, _, _, hu => by cases hu
  | n + 1, w :: ws, cs, u, hn, hu => by
    let i := cs.headD 0 % (ws.length + 1)
    have hi : i < (w :: ws).length := Nat.mod_lt _ (Nat.succ_pos _)
    change u ∈ (w :: ws)[i] :: wakePick n ((w :: ws).eraseIdx i) cs.tail
    by_cases he : (w :: ws)[i] = u
    · exact List.mem_cons.mpr (.inl he.symm)
    · apply List.mem_cons.mpr
      right
      apply mem_wakePick_of_length_le
      · rw [List.length_eraseIdx_of_lt hi]
        simp only [List.length_cons] at hn ⊢
        omega
      · obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp hu
        apply List.mem_eraseIdx_iff_getElem.mpr
        refine ⟨j, hj, ?_, hju⟩
        intro hji
        subst hji
        exact he hju

/-- A request covering the actual queue at `p` selects each of its entries' IDs.
No singleton-waiter or distinct-thread-ID premise is required. -/
theorem mem_wakeSet_of_count {ws : Array (ThreadId × FutexKey)} {p : FutexKey}
    {n : Nat} {cs : List Nat} {w : ThreadId × FutexKey}
    (hn : waitersAt ws p ≤ n) (hw : w ∈ ws) (hp : w.2 = p) :
    w.1 ∈ wakeSet ws p n cs := by
  have hl : ((ws.filter (·.2 == p)).toList.map (·.1)).length ≤ n := by
    simpa only [waitersAt, List.length_map, Array.length_toList] using hn
  have hu : w.1 ∈ (ws.filter (·.2 == p)).toList.map (·.1) :=
    List.mem_map.mpr ⟨w, by simp [hw, hp], rfl⟩
  unfold wakeSet
  exact List.mem_toArray.mpr (mem_wakePick_of_length_le hl hu)

theorem wakePick_ne_nil {n : Nat} {l : List ThreadId} {cs : List Nat} (hn : 0 < n)
    (hl : l ≠ []) : wakePick n l cs ≠ [] := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  obtain ⟨w, ws, rfl⟩ := List.exists_cons_of_ne_nil hl
  simp [wakePick]

/-- A woken thread waited at `p`. -/
theorem mem_wakeSet {ws : Array (ThreadId × FutexKey)} {p : FutexKey} {n : Nat} {cs : List Nat}
    {u : ThreadId} (h : u ∈ wakeSet ws p n cs) : ∃ w ∈ ws, w.2 = p ∧ w.1 = u := by
  unfold wakeSet at h
  have := wakePick_mem (List.mem_toArray.mp h)
  simp only [List.mem_map, Array.mem_toList_iff, Array.mem_filter, beq_iff_eq] at this
  obtain ⟨w, ⟨hw, hp⟩, rfl⟩ := this
  exact ⟨w, hw, hp, rfl⟩

/-- A wake of at least one waiter at `p`, where one waits, wakes one. -/
theorem wakeSet_nonempty {ws : Array (ThreadId × FutexKey)} {p : FutexKey} {n : Nat} {cs : List Nat}
    (hn : 0 < n) (hw : ∃ w ∈ ws, w.2 = p) : ∃ u, u ∈ wakeSet ws p n cs := by
  have hl : (ws.filter (·.2 == p)).toList.map (·.1) ≠ [] := by
    obtain ⟨w, hw, hp⟩ := hw
    intro h
    have : w.1 ∈ (ws.filter (·.2 == p)).toList.map (·.1) :=
      List.mem_map.mpr ⟨w, by simp [hw, hp], rfl⟩
    rw [h] at this; cases this
  obtain ⟨u, us, he⟩ := List.exists_cons_of_ne_nil (wakePick_ne_nil (cs := cs) hn hl)
  exact ⟨u, by unfold wakeSet; rw [he]; simp⟩

/-- A wake of at least one waiter at `p`, where every waiter at `p` is thread `u` and one waits,
wakes `u`. -/
theorem mem_wakeSet_of_all {ws : Array (ThreadId × FutexKey)} {p : FutexKey} {n : Nat} {cs : List Nat}
    {u : ThreadId} (hn : 0 < n) (hw : ∃ w ∈ ws, w.2 = p) (hall : ∀ w ∈ ws, w.2 = p → w.1 = u) :
    u ∈ wakeSet ws p n cs := by
  obtain ⟨v, hv⟩ := wakeSet_nonempty (cs := cs) hn hw
  obtain ⟨w, hw', hp, rfl⟩ := mem_wakeSet hv
  rw [← hall w hw' hp]; exact hv

end Thread
end Zig


/-! C10: what the model's atomics (`ZigLean/Mem/Thread.lean`) can and cannot separate between
relaxed, release/acquire and `seq_cst` (`docs/research/C10.md`).

`modelOutcomes t` is the model's outcome set of litmus test `t` of `sc.zig`: every interleaving
and, at each operation, every option the model offers (the harness of
`tests/roadmap/weak-ordering/Litmus.lean`). `scOutcomes t` is the outcome set of the sequential
interleavings of the same operations over a plain store: for a test whose operations are all
`seq_cst`, it is RC11's outcome set (every access is in the total SC order, which then agrees
with program order and reads-from).

The `#guard`s record what C10's phase 2 (the SC floors of `ZigLean/Mem/Thread.lean`) gives:

* the model contains every sequentially consistent outcome (it over-approximates);
* it excludes the outcomes that RC11 forbids for the all-`seq_cst` tests (`sb`: both loads 0;
  `2+2w`: both locations end with the first thread's value; `iriw`: the readers disagree on the
  order of the writes), and keeps them where RC11 allows them (release/acquire, mixed); and
* its outcome set for `seq_cst` differs from that for release/acquire.

`lake env lean --run tests/roadmap/sc-order/Sc.lean FILE...` also checks observation files
(`sc.zig`): every observed outcome must be a model outcome, and for an all-`seq_cst` test also an
SC outcome (a hardware outcome outside it would be a miscompilation or a harness error). -/

open Zig

namespace Sc

inductive LOp where
  | st (loc : Nat) (v : Nat) (ord : AtomicOrder)
  | ld (loc : Nat) (reg : Nat) (ord : AtomicOrder)
  /-- A strong `cmpxchg` of `expected` to `new`; `reg` gets the value it read. -/
  | cas (loc : Nat) (reg : Nat) (expected new : Nat) (succ fail : AtomicOrder)
  /-- An `atomic_rmw .Xchg` of `new`; `reg` gets the value it read. -/
  | xchg (loc : Nat) (reg : Nat) (new : Nat) (ord : AtomicOrder)
  deriving Inhabited

structure Test where
  name : String
  variant : String
  regs : Nat
  /-- The outcome is the registers followed by the final values of x and y (the last message of
  each location). -/
  final : Bool := false
  /-- Every operation is `seq_cst`: RC11's outcomes are the SC interleavings. -/
  allSc : Bool := false
  threads : List (List LOp)
  deriving Inhabited

def x : Nat := 0
def y : Nat := 1
open AtomicOrder in
/-- `sc.zig`'s `tests`, in its order. -/
def tests : List Test := [
  { name := "sb", variant := "relaxed", regs := 2, threads :=
      [[.st x 1 relaxed, .ld y 0 relaxed], [.st y 1 relaxed, .ld x 1 relaxed]] },
  { name := "sb", variant := "release_acquire", regs := 2, threads :=
      [[.st x 1 release, .ld y 0 acquire], [.st y 1 release, .ld x 1 acquire]] },
  { name := "sb", variant := "seq_cst", regs := 2, allSc := true, threads :=
      [[.st x 1 seqCst, .ld y 0 seqCst], [.st y 1 seqCst, .ld x 1 seqCst]] },
  { name := "sb", variant := "mixed", regs := 2, threads :=
      [[.st x 1 seqCst, .ld y 0 seqCst], [.st y 1 release, .ld x 1 acquire]] },
  { name := "2+2w", variant := "relaxed", regs := 0, final := true, threads :=
      [[.st x 1 relaxed, .st y 2 relaxed], [.st y 1 relaxed, .st x 2 relaxed]] },
  { name := "2+2w", variant := "release", regs := 0, final := true, threads :=
      [[.st x 1 release, .st y 2 release], [.st y 1 release, .st x 2 release]] },
  { name := "2+2w", variant := "seq_cst", regs := 0, final := true, allSc := true, threads :=
      [[.st x 1 seqCst, .st y 2 seqCst], [.st y 1 seqCst, .st x 2 seqCst]] },
  { name := "iriw", variant := "acquire", regs := 4, threads :=
      [[.st x 1 release], [.st y 1 release], [.ld x 0 acquire, .ld y 1 acquire],
       [.ld y 2 acquire, .ld x 3 acquire]] },
  { name := "iriw", variant := "seq_cst", regs := 4, allSc := true, threads :=
      [[.st x 1 seqCst], [.st y 1 seqCst], [.ld x 0 seqCst, .ld y 1 seqCst],
       [.ld y 2 seqCst, .ld x 3 seqCst]] }]

def cell (loc : Nat) : Ptr := ⟨some loc, 0⟩

def optionCount (m : Mem) (t : ThreadId) : LOp → Nat
  | .st loc _ ord => storeCount 32 ord 4 (cell loc) { m with current := t }
  | .ld loc _ ord => loadCount 32 ord 4 (cell loc) { m with current := t }
  | .cas loc _ e _ succ _ => casCount 32 succ 4 (cell loc) (BitVec.ofNat 32 e) { m with current := t }
  | .xchg loc _ _ ord => rmwCount 32 ord 4 (cell loc) { m with current := t }

def step (m : Mem) (regs : Array Nat) (t : ThreadId) (c : Nat) : LOp → Option (Mem × Array Nat)
  | .st loc v ord =>
    match ((atomicStoreAt (n := 32) c ord 4 (cell loc) (BitVec.ofNat 32 v)).run
        { m with current := t }).run with
    | some (.ok ((), m')) => some (m', regs)
    | _ => none
  | .ld loc reg ord =>
    match ((atomicLoadAt (n := 32) c ord 4 (cell loc)).run { m with current := t }).run with
    | some (.ok (v, m')) => some (m', regs.set! reg v.toNat)
    | _ => none
  | .cas loc reg e new succ fail =>
    match ((cmpxchgAt (n := 32) c succ fail 4 (cell loc) (BitVec.ofNat 32 e)
        (BitVec.ofNat 32 new)).run { m with current := t }).run with
    | some (.ok (none, m')) => some (m', regs.set! reg e)
    | some (.ok (some v, m')) => some (m', regs.set! reg v.toNat)
    | _ => none
  | .xchg loc reg new ord =>
    match ((atomicRmwAt (n := 32) c .xchg false ord 4 (cell loc) (BitVec.ofNat 32 new)).run
        { m with current := t }).run with
    | some (.ok (v, m')) => some (m', regs.set! reg v.toNat)
    | _ => none

/-- The registers `regs` followed by the final reads of x and y: the main thread's option 0 is the
newest message, the last in modification order. -/
def finalRegs (m : Mem) (regs : Array Nat) : Option (Array Nat) := do
  let (m1, vx) ← step m #[0, 0] 0 0 (.ld x 0 .seqCst)
  let (_, vs) ← step m1 vx 0 0 (.ld y 1 .seqCst)
  pure (regs ++ vs)

partial def explore (final : Bool) (m : Mem) (regs : Array Nat) (progs : List (List LOp)) :
    List (Option (Array Nat)) :=
  if progs.all (·.isEmpty) then
    if final then [finalRegs m regs] else [some regs]
  else
  (progs.zipIdx.filterMap fun (ops, k) => ops.head?.map (·, k)).flatMap fun (op, k) =>
    let t := k + 1
    (List.range (optionCount m t op)).flatMap fun c =>
      match step m regs t c op with
      | some (m', regs') => explore final m' regs' (progs.set k (progs[k]!.tail))
      | none => [none]

def digits (rs : Array Nat) : String := String.join (rs.toList.map fun r => toString (Nat.min r 2))

/-- The model's outcomes of `t`, as digit strings (register order), or an error. -/
def modelOutcomes (t : Test) : Except String (List String) := do
  let cells : List (Array Byte × Nat × BlockKind) :=
    [(Array.replicate 4 (.int 0), 4, .global), (Array.replicate 4 (.int 0), 4, .global)]
  let mut m := Mem.ofGlobals .fresh cells
  for _ in t.threads do
    match (Thread.fork.run m).run with
    | some (.ok (_, m')) => m := m'
    | _ => throw s!"{t.name} {t.variant}: fork failed"
  let results := explore t.final m (Array.replicate t.regs 0) t.threads
  if results.any (·.isNone) then throw s!"{t.name} {t.variant}: a model operation threw"
  return (results.filterMap id |>.map digits).eraseDups

/-- Sequentially consistent interleavings over a plain store `(x, y)`. -/
partial def scExplore (final : Bool) (mem : Array Nat) (regs : Array Nat) (progs : List (List LOp)) :
    List (Array Nat) :=
  if progs.all (·.isEmpty) then [if final then regs ++ mem else regs] else
  (progs.zipIdx.filterMap fun (ops, k) => ops.head?.map (·, k)).flatMap fun (op, k) =>
    let rest := progs.set k (progs[k]!.tail)
    match op with
    | .st loc v _ => scExplore final (mem.set! loc v) regs rest
    | .ld loc reg _ => scExplore final mem (regs.set! reg mem[loc]!) rest
    | .cas loc reg e new _ _ =>
      scExplore final (if mem[loc]! == e then mem.set! loc new else mem) (regs.set! reg mem[loc]!) rest
    | .xchg loc reg new _ => scExplore final (mem.set! loc new) (regs.set! reg mem[loc]!) rest

def scOutcomes (t : Test) : List String :=
  (scExplore t.final #[0, 0] (Array.replicate t.regs 0) t.threads |>.map digits).eraseDups

def find (n v : String) : Test :=
  (tests.find? fun t => t.name == n && t.variant == v).getD (tests.head!)

def model (n v : String) : List String := (modelOutcomes (find n v)).toOption.getD []

-- The model over-approximates SC: every interleaving outcome is a model outcome.
#guard tests.all fun t => (scOutcomes t).all fun o => (model t.name t.variant).contains o

-- The SC floors: RC11 forbids these outcomes for the all-`seq_cst` tests (each is absent from the
-- interleavings), and the model excludes them (it produced them before phase 2, premise ORD-03).
#guard [("sb", "00"), ("2+2w", "11"), ("iriw", "1010")].all fun (n, o) =>
  !(scOutcomes (find n "seq_cst")).contains o && !(model n "seq_cst").contains o

-- Release/acquire (release stores for `2+2w`, and `sb` mixed with one non-`seq_cst` thread)
-- genuinely allow them in RC11, and the model keeps them: a non-SC op has no floor.
#guard [("sb", "release_acquire", "00"), ("2+2w", "release", "11"), ("iriw", "acquire", "1010"),
    ("sb", "mixed", "00")].all fun (n, v, o) => (model n v).contains o

-- So a litmus test tells `seq_cst` from release/acquire.
#guard model "sb" "seq_cst" != model "sb" "release_acquire"
#guard model "iriw" "seq_cst" != model "iriw" "acquire"
#guard model "2+2w" "seq_cst" != model "2+2w" "release"

def key (t : Test) : String := s!"{t.name} {t.variant}"

/-! ## The RC11 oracle (C10 phases 1 and 2)

`oracle t` is the outcome set of `t` under RC11 (Lahav, Vafeiadis, Kang, Hur, Dreyer, "Repairing
Sequential Consistency in C/C++11", PLDI 2017), computed axiomatically and independently of the
model: it enumerates every candidate execution (whether each `cmpxchg` succeeds, a reads-from
choice for every read, a modification order for every location, the initial writes first) and
keeps the consistent ones. With no fences and no non-atomic accesses (the family below),
consistency is

* coherence: `hb ; eco?` is irreflexive, `hb = (po ∪ sw)⁺`, `eco = (rf ∪ mo ∪ fr)⁺`;
* atomicity: an RMW (a successful `cmpxchg`) is immediately after the write it read in `mo`;
* no thin air: `po ∪ rf` is acyclic;
* SC: `psc = [E_sc] ; scb ; [E_sc]` is acyclic, with
  `scb = po ∪ po≠loc ; hb ; po≠loc ∪ hb|loc ∪ mo ∪ fr`;

and a `cmpxchg` succeeds exactly when it reads its expected value, with its success order, else
it is a read with its failure order. `sw` is `[W_rel] ; rs ; rf ; [R_acq]` with the release
sequence of C++20 (`rs = [W] ; (rf ; rmw)*`), the one LLVM and so Zig inherit; `rsPoLoc` selects
RC11's original `rs = [W] ; po|loc? ; [W] ; (rf ; rmw)*`, which also lets a later same-thread
write to the location carry the release (`mp+rs` below shows the difference). The initial writes
are `po`-before every event and not `seq_cst`.

This is test evidence, not a judgment and not part of the trusted base: it is an executable
reference that the model's outcome sets are compared with, over a finite family. -/

/-- An event of a candidate execution: an initial write (`thread = none`), a store, a load or a
`cmpxchg` (a read, and a write if it succeeds). -/
structure Ev where
  thread : Option Nat
  idx : Nat
  write : Bool
  read : Bool := false
  loc : Nat
  /-- A write's value. -/
  val : Nat := 0
  /-- A read's register. -/
  reg : Nat := 0
  /-- A `cmpxchg`'s expected value. -/
  exp : Option Nat := none
  ord : AtomicOrder
  deriving Inhabited

/-- Release and acquire as C11 reads the orders (`acq_rel` is both; `seq_cst` is both). -/
def relOrd (o : AtomicOrder) : Bool := o == .release || o == .acqRel || o == .seqCst
def acqOrd (o : AtomicOrder) : Bool := o == .acquire || o == .acqRel || o == .seqCst

def locs : Nat := 2

def LOp.isCas : LOp → Bool
  | .cas .. => true
  | _ => false

def casCountOf (t : Test) : Nat := (t.threads.map fun ops => (ops.filter LOp.isCas).length).sum

/-- The event of operation `i` of thread `k`; a `cmpxchg` succeeds if `ok`. -/
def LOp.event (k i : Nat) (ok : Bool) : LOp → Ev
  | .st loc v ord =>
    { thread := some k, idx := i, write := true, loc, val := v, ord }
  | .ld loc r ord =>
    { thread := some k, idx := i, write := false, read := true, loc, reg := r, ord }
  | .cas loc r e new succ fail =>
    { thread := some k, idx := i, write := ok, read := true, loc, val := new, reg := r,
      exp := some e, ord := if ok then succ else fail }
  | .xchg loc r new ord =>
    { thread := some k, idx := i, write := true, read := true, loc, val := new, reg := r, ord }

/-- The events of `t` when its `cmpxchg`s succeed as `oks` says (in thread, then program order). -/
def events (t : Test) (oks : List Bool) : Array Ev := Id.run do
  let mut evs : Array Ev := (List.range locs).toArray.map fun l =>
    { thread := none, idx := 0, write := true, loc := l, ord := .relaxed }
  let mut oks := oks
  for (ops, k) in t.threads.zipIdx do
    for (op, i) in ops.zipIdx do
      evs := evs.push (op.event k i (oks.headD false))
      if op.isCas then oks := oks.tail
  return evs

/-- A binary relation over the events `0..n-1`, as a matrix. -/
abbrev Rel := Array (Array Bool)

def Rel.of (n : Nat) (f : Nat → Nat → Bool) : Rel :=
  (Array.range n).map fun a => (Array.range n).map fun b => f a b

def Rel.at (r : Rel) (a b : Nat) : Bool := (r[a]?.bind (·[b]?)).getD false

/-- The transitive closure (Warshall). -/
def Rel.plus (r : Rel) : Rel := Id.run do
  let n := r.size
  let mut m := r
  for k in [0:n] do
    for a in [0:n] do
      if m.at a k then
        m := m.set! a ((Array.range n).map fun b => m.at a b || m.at k b)
  return m

def Rel.irreflexive (r : Rel) : Bool := (List.range r.size).all fun a => !r.at a a
def Rel.acyclic (r : Rel) : Bool := r.plus.irreflexive

/-- Every way to pick one element of each list. -/
def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (choices rest).map (x :: ·)

/-- Every way to put `a` into `xs`. -/
def insertions {α : Type} (a : α) : List α → List (List α)
  | [] => [[a]]
  | x :: xs => (a :: x :: xs) :: (insertions a xs).map (x :: ·)

def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertions x)

/-- RC11 consistency of the candidate execution `rf` (the write each read reads, by event index)
and `mo` (per location, the writes in modification order, the initial write first). `rsPoLoc`: RC11's
original release sequence. -/
def consistent (ev : Array Ev) (rf : Nat → Option Nat) (mo : List (List Nat)) (rsPoLoc : Bool) :
    Bool :=
  let n := ev.size
  let e : Nat → Ev := fun a => ev[a]!
  let po := Rel.of n fun a b => match (e a).thread, (e b).thread with
    | none, some _ => true
    | some i, some j => i == j && (e a).idx < (e b).idx
    | _, _ => false
  let rfR := Rel.of n fun a b => (e b).read && rf b == some a
  let moR := Rel.of n fun a b => mo.any fun ws =>
    match ws.idxOf? a, ws.idxOf? b with
    | some i, some j => i < j
    | _, _ => false
  let fr := Rel.of n fun a b => (e a).read && a != b && (List.range n).any fun w => rfR.at w a && moR.at w b
  let sameLoc := fun a b => (e a).loc == (e b).loc
  let rmw := fun a => (e a).read && (e a).write
  -- `w` is in the release sequence headed by the write `a`.
  let rsBase := fun a w => a == w || (rsPoLoc && po.at a w && (e w).write && sameLoc a w)
  let rec rs : Nat → Nat → Nat → Bool
    | 0, a, w => rsBase a w
    | k + 1, a, w => rsBase a w || (rmw w && match rf w with
      | some v => rs k a v
      | none => false)
  let sw := Rel.of n fun a b => (e a).write && relOrd (e a).ord && (e b).read && acqOrd (e b).ord &&
    (List.range n).any fun w => rs n a w && rfR.at w b
  let hb := (Rel.of n fun a b => po.at a b || sw.at a b).plus
  let eco := (Rel.of n fun a b => rfR.at a b || moR.at a b || fr.at a b).plus
  let coherent := (List.range n).all fun a => !hb.at a a &&
    (List.range n).all fun b => !(hb.at a b && eco.at b a)
  let atomic := (List.range n).all fun a => !rmw a || match rf a with
    | some w => moR.at w a && (List.range n).all fun c => !(moR.at w c && moR.at c a)
    | none => false
  let values := (List.range n).all fun a => match (e a).exp, rf a with
    | some x, some w => ((e w).val == x) == (e a).write
    | _, _ => true
  let noThinAir := (Rel.of n fun a b => po.at a b || rfR.at a b).acyclic
  let isSc := fun a => (e a).thread.isSome && (e a).ord == AtomicOrder.seqCst
  let poNl := fun a b => po.at a b && !sameLoc a b
  let scb := fun a b => po.at a b || hb.at a b && sameLoc a b || moR.at a b || fr.at a b ||
    (List.range n).any fun c => poNl a c && (List.range n).any fun d => hb.at c d && poNl d b
  let psc := Rel.of n fun a b => isSc a && isSc b && scb a b
  values && atomic && coherent && noThinAir && psc.acyclic

/-- RC11's outcomes of `t`, as digit strings (registers, then the final x and y for a `final`
test), sorted. -/
def oracleWith (rsPoLoc : Bool) (t : Test) : List String :=
  let outs := (choices (List.replicate (casCountOf t) [true, false])).flatMap fun oks =>
    let ev := events t oks
    let idxs := List.range ev.size
    let reads := idxs.filter fun a => ev[a]!.read
    let writesOf := fun l => idxs.filter fun a => ev[a]!.write && ev[a]!.loc == l
    let rfs := choices (reads.map fun r => (writesOf ev[r]!.loc).filter (· != r))
    let mos := choices ((List.range locs).map fun l =>
      let ws := writesOf l
      (perms (ws.drop 1)).map (ws.take 1 ++ ·))
    rfs.flatMap fun picks =>
      let rf := fun b => (reads.zip picks).lookup b
      mos.filterMap fun mo =>
        if !consistent ev rf mo rsPoLoc then none else
        let regs := reads.foldl (fun rs b => match rf b with
          | some w => rs.set! ev[b]!.reg ev[w]!.val
          | none => rs) (Array.replicate t.regs 0)
        let fin := mo.map fun ws => (ws.getLast?.map fun w => ev[w]!.val).getD 0
        some (digits (if t.final then regs ++ fin.toArray else regs))
  outs.eraseDups.mergeSort

def oracle : Test → List String := oracleWith false

def LOp.isSc : LOp → Bool
  | .st _ _ o | .ld _ _ o => o == .seqCst
  | .cas _ _ _ _ s f => s == .seqCst && f == .seqCst
  | .xchg _ _ _ o => o == .seqCst

/-- The litmus shapes of the family, each a function of the store and the load order. -/
def shapes : List (String × Nat × Bool × (AtomicOrder → AtomicOrder → List (List LOp))) := [
  ("sb", 2, false, fun s l => [[.st x 1 s, .ld y 0 l], [.st y 1 s, .ld x 1 l]]),
  ("mp", 2, false, fun s l => [[.st x 1 s, .st y 1 s], [.ld y 0 l, .ld x 1 l]]),
  ("lb", 2, false, fun s l => [[.ld x 0 l, .st y 1 s], [.ld y 1 l, .st x 1 s]]),
  ("s", 1, true, fun s l => [[.st x 2 s, .st y 1 s], [.ld y 0 l, .st x 1 s]]),
  ("r", 1, true, fun s l => [[.st x 1 s, .st y 1 s], [.st y 2 s, .ld x 0 l]]),
  ("2+2w", 0, true, fun s _ => [[.st x 1 s, .st y 2 s], [.st y 1 s, .st x 2 s]]),
  ("wrc", 3, false, fun s l => [[.st x 1 s], [.ld x 0 l, .st y 1 s], [.ld y 1 l, .ld x 2 l]]),
  ("rwc", 3, false, fun s l => [[.st x 1 s], [.ld x 0 l, .ld y 1 l], [.st y 1 s, .ld x 2 l]]),
  ("iriw", 4, false, fun s l => [[.st x 1 s], [.st y 1 s], [.ld x 0 l, .ld y 1 l],
    [.ld y 2 l, .ld x 3 l]]),
  ("corr", 2, false, fun s l => [[.st x 1 s, .st x 2 s], [.ld x 0 l, .ld x 1 l]]),
  ("cowr", 1, true, fun s l => [[.st x 1 s, .ld x 0 l], [.st x 2 s]])]

open AtomicOrder in
/-- The (store, load) orders of each shape: all relaxed, release/acquire, all `seq_cst`, and the
two mixes in which only the stores or only the loads are `seq_cst`. -/
def variants : List (String × AtomicOrder × AtomicOrder) :=
  [("relaxed", relaxed, relaxed), ("release_acquire", release, acquire), ("seq_cst", seqCst, seqCst),
   ("sc_stores", seqCst, acquire), ("sc_loads", release, seqCst)]

open AtomicOrder in
/-- `cmpxchg` mixed with `seq_cst` loads and stores (phase 2 floors loads, stores and RMWs; a
`cmpxchg` keeps the `acq_rel` reading, ORD-03): `sb+cas` (its first store is a `cmpxchg` that
succeeds: its write must count for the later SC load of x), `sb+cas-r` (the second load is a
`cmpxchg` that may succeed) and `sb+cas-fail` (the second load is a `cmpxchg` that always fails, a
read with the failure order), `cas+cas` (two `cmpxchg`s of the initial value: at most one
succeeds, RMW atomicity), each with the orders `seq_cst`/`seq_cst`, `seq_cst`/`monotonic` and
`acq_rel`/`acquire`. -/
def casShapes : List (String × Nat × (AtomicOrder → AtomicOrder → List (List LOp))) := [
  ("sb+cas", 3, fun s f => [[.cas x 2 0 1 s f, .ld y 0 seqCst], [.st y 1 seqCst, .ld x 1 seqCst]]),
  ("sb+cas-r", 2, fun s f => [[.st x 1 seqCst, .ld y 0 seqCst], [.st y 1 seqCst, .cas x 1 0 2 s f]]),
  ("sb+cas-fail", 2, fun s f =>
    [[.st x 1 seqCst, .ld y 0 seqCst], [.st y 1 seqCst, .cas x 1 5 2 s f]]),
  ("cas+cas", 2, fun s f => [[.cas x 0 0 1 s f], [.cas x 1 0 2 s f]])]

open AtomicOrder in
def casVariants : List (String × AtomicOrder × AtomicOrder) :=
  [("seq_cst", seqCst, seqCst), ("seq_cst_relaxed", seqCst, relaxed), ("acq_rel", acqRel, acquire)]

open AtomicOrder in
/-- An exchange (an RMW that always writes) mixed with `seq_cst` loads and stores: `sb+xchg` (the
first store is an exchange: its write must count for the later SC load of x) and `sb+xchg-r` (the
second load is an exchange: its read is floored), with the exchange `seq_cst` or `acq_rel`. -/
def xchgShapes : List (String × Nat × (AtomicOrder → List (List LOp))) := [
  ("sb+xchg", 3, fun o => [[.xchg x 2 1 o, .ld y 0 seqCst], [.st y 1 seqCst, .ld x 1 seqCst]]),
  ("sb+xchg-r", 2, fun o => [[.st x 1 seqCst, .ld y 0 seqCst], [.st y 1 seqCst, .xchg x 1 2 o]])]

open AtomicOrder in
/-- The family: every shape in every variant, the tests of `sc.zig` (whose mixes are per thread),
`mp+rs`, the release sequence case, and the `cmpxchg` rows. -/
def family : List Test :=
  (shapes.flatMap fun (name, regs, final, th) => variants.map fun (v, s, l) =>
    { name, variant := v, regs, final, allSc := (th s l).all (·.all LOp.isSc), threads := th s l }) ++
  (tests.filter fun t => t.variant == "mixed") ++
  [{ name := "mp+rs", variant := "release_acquire", regs := 2, threads :=
      [[.st x 1 relaxed, .st y 1 release, .st y 2 relaxed], [.ld y 0 acquire, .ld x 1 relaxed]] }] ++
  (casShapes.flatMap fun (name, regs, th) => casVariants.map fun (v, s, f) =>
    { name, variant := v, regs, allSc := (th s f).all (·.all LOp.isSc), threads := th s f }) ++
  (xchgShapes.flatMap fun (name, regs, th) => [("seq_cst", seqCst), ("acq_rel", acqRel)].map
    fun (v, o) => { name, variant := v, regs, allSc := (th o).all (·.all LOp.isSc), threads := th o })

def sameSet (a b : List String) : Bool := a.all b.contains && b.all a.contains

/-- One row of the comparison: the test, the model's outcomes and RC11's. -/
structure Row where
  test : Test
  model : List String
  rc11 : List String
  deriving Inhabited

def rows : List Row := family.map fun t =>
  { test := t, model := ((modelOutcomes t).toOption.getD []).mergeSort, rc11 := oracle t }

-- Every load writes a register of its test (the outcome has a digit for each).
#guard family.all fun t => t.threads.all (·.all fun
  | .ld _ r _ | .cas _ r _ _ _ _ | .xchg _ r _ _ => r < t.regs
  | .st .. => true)

/-- The model's outcomes that RC11 forbids, per test. -/
def divergence : List (String × List String) := rows.filterMap fun r =>
  match r.model.filter (!r.rc11.contains ·) with
  | [] => none
  | extra => some (key r.test, extra)

-- The oracle against the independent interleaving oracle: for an all-`seq_cst` test RC11's
-- outcomes are the sequentially consistent interleavings.
#guard rows.all fun r => !r.test.allSc || sameSet r.rc11 (scOutcomes r.test)
-- The model never misses an RC11 outcome (the soundness direction), for every test, the
-- `cmpxchg` rows included: a `cmpxchg` whose write marks its message (`Msg.sc`) while its read is
-- not floored excludes no RC11 outcome.
#guard rows.all fun r => !r.model.isEmpty && r.rc11.all r.model.contains
-- With the SC floors the model is RC11 (equal outcome sets) on every other test, those without a
-- `cmpxchg` included. What is left is the unfloored `cmpxchg` (its counts take no failure order;
-- ORD-03): a `seq_cst` `cmpxchg` may read below the newest SC write. The divergence is exactly that.
#guard divergence == [("sb+cas-r seq_cst", ["00"]), ("sb+cas-r seq_cst_relaxed", ["00"]),
  ("sb+cas-fail seq_cst", ["00"])]
-- `mp+rs`: RC11's original release sequence forbids `20` (the acquire load read the relaxed
-- same-thread store after the release store, then x = 0); C++20's, the model's, allows it.
#guard let r := rows.find? (·.test.name == "mp+rs") |>.get!; !(oracleWith true r.test).contains "20" &&
  r.rc11.contains "20"

def parseLine (line : String) : Option (String × List (String × Nat)) :=
  match line.trimAscii.toString.splitOn " " with
  | "litmus" :: name :: variant :: "rounds" :: _ :: rest =>
    let pairs := rest.filterMap fun p => match p.splitOn ":" with
      | [o, c] => c.toNat?.map (o, ·)
      | _ => none
    if pairs.length == rest.length then some (s!"{name} {variant}", pairs) else none
  | _ => none

def main (files : List String) : IO UInt32 := do
  if files.isEmpty then
    IO.eprintln "usage: Sc.lean FILE..."
    return 2
  let mut bad : List String := []
  for file in files do
    let lines := ((← IO.FS.readFile file).splitOn "\n").filter (·.startsWith "litmus ")
    for t in tests do
      match modelOutcomes t with
      | .error e => bad := bad ++ [e]
      | .ok os =>
        match lines.filterMap parseLine |>.filter (·.1 == key t) with
        | [(_, obs)] =>
          for (o, c) in obs do
            let sc := (scOutcomes t).contains o
            if !os.contains o then
              bad := bad ++ [s!"{file}: {key t}: outcome {o} ({c} rounds) is not a model outcome {os}"]
            else if t.allSc && !sc then
              bad := bad ++ [s!"{file}: {key t}: outcome {o} ({c} rounds) is not sequentially \
                consistent"]
            else
              IO.println s!"match {file}: {key t} {o} ({c} rounds){if sc then "" else " [not SC]"}"
        | [] => bad := bad ++ [s!"{file}: no line for {key t}"]
        | _ => bad := bad ++ [s!"{file}: more than one line for {key t}"]
  for t in tests do
    IO.println s!"{key t}: model {(modelOutcomes t).toOption.getD []} sc {scOutcomes t}"
  for r in rows do
    let extra := r.model.filter (!r.rc11.contains ·)
    IO.println s!"oracle {key r.test}: {if extra.isEmpty then "agree" else s!"diverge {extra}"}"
  if bad.isEmpty then
    IO.println s!"sc order: {files.length} file(s) pass"
    return 0
  for b in bad do IO.eprintln s!"error: {b}"
  return 1

end Sc

def main (args : List String) : IO UInt32 := Sc.main args
