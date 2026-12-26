import ZigLean.Mem.Enc
import ZigLean.Packed

/-!
# Atomics and threads

The `MemM` part of the thread model (`docs/std-models.md` §Thread model): the AIR atomic ops
(`atomic_load`, `atomic_store_*`, `atomic_rmw`, `cmpxchg_weak`/`cmpxchg_strong`), and the
bookkeeping of a spawn, a join and a detach (`Thread.fork`, `Thread.claim`, `Thread.join`,
`Thread.detach`). The
scheduler (`ZigLean/Conc/Sched.lean`) calls the bookkeeping at a sync op; a concurrent function
calls an atomic op after a `pick` (`ZigLean/Conc/Call.lean`).

The ordering argument decodes through `parseOrder` (`Air2Lean/Air/Normalize.lean`): relaxed
operations do not synchronize; release writes publish their clocks and acquire reads adopt
them. There is no global sequentially consistent order. Integer, enum, bool and packed-struct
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

The memory model approximates RC11's operational form without promises. A thread off the SC order
and the missing read-view transfer can permit extra outcomes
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
- A `seq_cst` op has the rule of `acq_rel` and, while its thread is on the SC order, the floors of
  §SC order (premise ORD-07). A thread that is off it has no floor, so the model allows more results
  than RC11 there.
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

/-! ### SC order

The order in which the scheduler runs the `seq_cst` operations is RC11's SC order as long as every
edge between two threads is one that the SC order respects too. A thread is *off* the SC order
(`Mem.scOff`) once it depends on another thread by any other edge; it stays off. The floors
(`Mem.scReadOk`, `Mem.scSlotOk`) hold for the operations of a thread that is not off. -/

/-- `Mem.leaveSc` as a step. -/
def leaveScIf (b : Bool) : MemM Unit := modify fun m => m.leaveSc b

/-- A read of `msg` with the order `ord` by the current thread depends on another thread by an edge
that is not in the SC order: the message is another thread's, and not both are `seq_cst`, or its
writer was off the SC order. -/
def _root_.Zig.Mem.weakRead (m : Mem) (ord : AtomicOrder) (msg : Msg) : Bool :=
  match msg.writer with
  | some w => w != m.current && !(ord.isSc && msg.sc && !msg.dirty)
  | none => false

/-- The position of the newest `seq_cst` message of `l`. -/
def _root_.Zig.ALoc.lastSc (l : ALoc) : Option Nat :=
  l.msgs.zipIdx.foldl (fun a (x, i) => if x.sc then some i else a) none

/-- The read floor: a `seq_cst` read of a thread on the SC order reads the newest `seq_cst` message,
a later one, or an older one that takes the thread off the SC order. -/
def _root_.Zig.Mem.scReadOk (m : Mem) (li : Nat) (ord : AtomicOrder) (p : Nat) : Bool :=
  let l := m.atomics[li]!
  !(ord.isSc && m.onSc m.current) || l.lastSc.all (· ≤ p) || m.weakRead ord l.msgs[p]!

/-- The write floor: a `seq_cst` store of a thread on the SC order goes after the newest `seq_cst`
message. -/
def _root_.Zig.Mem.scSlotOk (m : Mem) (li : Nat) (ord : AtomicOrder) (p : Nat) : Bool :=
  !(ord.isSc && m.onSc m.current) || (m.atomics[li]!).lastSc.all (· < p)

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

/-- The options of a load or an RMW with the order `ord`: the positions within its read floor. -/
def loadOpts (m : Mem) (li : Nat) (ord : AtomicOrder) (rmw : Bool) : Array Nat :=
  (readOpts m li rmw).filter (m.scReadOk li ord)

/-- The places of a store with the order `ord`: the ones within its write floor. -/
def storeSlots (m : Mem) (li : Nat) (ord : AtomicOrder) : Array Nat :=
  (writeSlots m li).filter (m.scSlotOk li ord)

/-- The current thread has read or written message `id` of location `li`. -/
def observe (li id : Nat) : MemM Unit := modify fun m =>
  { m with seen := (m.seen.filter fun (t, j, _) => !(t == m.current && j == li)).push (m.current, li, id) }

/-- An acquire: the current thread adopts the clock `c`. -/
def acquireClock (c : VClock) : MemM Unit := modify fun m =>
  { m with clocks := m.clocks.set! m.current (VClock.merge (m.clocks[m.current]!) c) }

/-- The current thread reads message `rd` of location `li` with the order `ord`: it has seen the
message, leaves the SC order if the read is an edge outside it (`Mem.weakRead`), and an acquire
adopts the message's release clock. Every atomic read that does not write goes through it; an RMW's
read is in `rmwWriteOf`. -/
def readMsg (li : Nat) (ord : AtomicOrder) (rd : Msg) : MemM Unit := do
  observe li rd.id
  leaveScIf ((← get).weakRead ord rd)
  if ord.isAcq then acquireClock rd.relClock

theorem readMsg_run_ne_none (li : Nat) (ord : AtomicOrder) (rd : Msg) :
    ∀ m, ((readMsg li ord rd).run m).run ≠ none := by
  unfold readMsg
  refine M.bind_run_ne_none (M.modify_run_ne_none _) fun _ =>
    M.bind_run_ne_none M.get_run_ne_none fun _ =>
      M.bind_run_ne_none (M.modify_run_ne_none _) fun _ => ?_
  split
  · exact M.modify_run_ne_none _
  · exact M.pure_run_ne_none _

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

/-- An atomic read of `n` bits at `p`: the access, the race record, the location, the options. -/
def loadPrep (n : Nat) (ord : AtomicOrder) (align : Nat) (p : Ptr) (rmw : Bool) :
    MemM (Nat × Array Nat) := do
  let m ← get
  let (b, _, o) ← (if rmw then m.accessW p (intSize n) align else m.access p (intSize n) align)
  recordAccess b o (intSize n) (if rmw then .atomicWrite else .atomicRead)
  let li ← locIdx b o (intSize n)
  let m ← get
  pure (li, loadOpts m li ord rmw)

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
  readMsg li ord msg
  intOfBytes n msg.bytes

/-- An atomic load returns a value or an error, even for an invalid pointer or oracle choice. -/
theorem atomicLoadAt_run_ne_none {n : Nat} (c : Nat) (ord : AtomicOrder) (align : Nat) (p : Ptr) :
    ∀ m, ((atomicLoadAt (n := n) c ord align p).run m).run ≠ none := by
  unfold atomicLoadAt
  refine M.bind_run_ne_none (loadPrep_run_ne_none _ _ _ _ _) fun r => ?_
  obtain ⟨li, opts⟩ := r
  dsimp only
  split
  · exact M.bind_run_ne_none M.get_run_ne_none fun _ =>
      M.bind_run_ne_none (readMsg_run_ne_none _ _ _) fun _ =>
        M.lift_run_ne_none (intOfBytes_run_ne_none _ _ _)
  · exact M.throw_run_ne_none _

/-- An atomic write of `n` bits at `p`: the access, the race record, the location, the slots. -/
def storePrep (n : Nat) (ord : AtomicOrder) (align : Nat) (p : Ptr) : MemM (Nat × Array Nat) := do
  let (b, _, o) ← (← get).accessW p (intSize n) align
  recordAccess b o (intSize n) .atomicWrite
  let li ← locIdx b o (intSize n)
  let m ← get
  pure (li, storeSlots m li ord)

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
      relClock := (if ord.isRel then cl else #[]), writer := some m.current, sc := ord.isSc,
      dirty := !m.onSc m.current }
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
  leaveScIf ((← get).weakRead ord rd)
  if ord.isAcq then acquireClock rd.relClock
  let m ← get
  let cl := m.clocks[m.current]!
  let id := m.nextMsg
  let msg : Msg :=
    { id := id, bytes := bytes, clock := cl,
      relClock := (if ord.isRel then VClock.merge rd.relClock cl else rd.relClock), rmwOf := some rd.id,
      writer := some m.current, sc := ord.isSc, dirty := !m.onSc m.current }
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

/-- Message `pos` of location `li` holds the value `expected`. -/
def casMsgEq {n : Nat} (m : Mem) (li : Nat) (expected : BitVec n) (pos : Nat) : Bool :=
  match (intOfBytes n (m.atomics[li]!).msgs[pos]!.bytes).run with
  | some (.ok v) => v == expected
  | _ => false

/-- The strong choices from a prepared readable array: a message with the value `expected` has no
RMW after it. The read has the success order if the value matches, else the failure order, and that
order's floor (`Mem.scReadOk`). -/
def casStrongOpts {n : Nat} (m : Mem) (li : Nat) (succ fail : AtomicOrder) (expected : BitVec n)
    (readable : Array Nat) : Array Nat :=
  readable.filter fun pos =>
    !((m.atomics[li]!).hasRmwAfter pos && casMsgEq m li expected pos) &&
      m.scReadOk li (if casMsgEq m li expected pos then succ else fail) pos

/-- A strong `cmpxchg` reads a message; one with the value `expected` must be one without an RMW
after it (the write goes right after it). -/
def casPrep (n : Nat) (succ fail : AtomicOrder) (align : Nat) (p : Ptr) (expected : BitVec n) :
    MemM (Nat × Array Nat) := do
  let (li, readable) ← casReadPrep n align p
  pure (li, casStrongOpts (← get) li succ fail expected readable)

/-- A successful CAS also writes. The scheduler cannot run another thread between its read
preparation and this write access; both footprints belong to the same atomic operation. -/
def casMarkWrite (n align : Nat) (p : Ptr) : MemM Unit := do
  let (b, _, o) ← (← get).accessW p (intSize n) align
  recordAccess b o (intSize n) .atomicWrite

def casCount (n : Nat) (succ fail : AtomicOrder) (align : Nat) (p : Ptr) (expected : BitVec n) :
    Mem → Nat :=
  optCount ((·.2) <$> casPrep n succ fail align p expected)

/-- `cmpxchg_strong`: option `c` of `casCount`. It never fails
spuriously. `none` on success (the store happened), `some` of the value read on failure. -/
def cmpxchgAt {n : Nat} (c : Nat) (succ fail : AtomicOrder) (align : Nat) (p : Ptr)
    (expected new : BitVec n) : MemM (Option (BitVec n)) := do
  let (li, opts) ← casPrep n succ fail align p expected
  let some pos := opts[c]? | throw .illegal
  let rd := (← get).atomics[li]!.msgs[pos]!
  let old ← intOfBytes n rd.bytes
  if old = expected then
    casMarkWrite n align p
    rmwWrite li pos succ rd new
    pure none
  else
    readMsg li fail rd
    pure (some old)

/-- Internal builder. The operation supplies the array returned by `casReadPrep` on this same
prepared memory; arbitrary caller-supplied positions are not a model operation. -/
private def weakCasOptsFromReads {n : Nat} (m : Mem) (li : Nat) (fail : AtomicOrder)
    (expected : BitVec n) (strong readable : Array Nat) : Array (Nat × Bool) :=
  strong.map (fun pos => (pos, false)) ++
    (readable.filter fun pos => casMsgEq m li expected pos && m.scReadOk li fail pos).map
      (fun pos => (pos, true))

/-- Weak choices keep the strong choices first, then add a forced failure for every
readable message equal to `expected`. A failed read may observe a predecessor already consumed
by an RMW: the restriction on successful RMW insertion does not apply to that read. -/
def weakCasOpts {n : Nat} (m : Mem) (li : Nat) (fail : AtomicOrder) (expected : BitVec n)
    (strong : Array Nat) : Array (Nat × Bool) :=
  weakCasOptsFromReads m li fail expected strong (readOpts m li false)

theorem weakCasOpts_eq {n : Nat} (m : Mem) (li : Nat) (fail : AtomicOrder) (expected : BitVec n)
    (strong : Array Nat) :
    weakCasOpts m li fail expected strong = strong.map (fun pos => (pos, false)) ++
      ((readOpts m li false).filter fun pos =>
        casMsgEq m li expected pos && m.scReadOk li fail pos).map (fun pos => (pos, true)) := rfl

/-- Prepare exactly one atomic-read footprint. Reuse every prepared readable position for
both the ordinary strong choices and the additional forced read-only matching failures. -/
def weakCasPrep (n : Nat) (succ fail : AtomicOrder) (align : Nat) (p : Ptr) (expected : BitVec n) :
    MemM (Nat × Array (Nat × Bool)) := do
  let (li, readable) ← casReadPrep n align p
  let m ← get
  pure (li, weakCasOptsFromReads m li fail expected (casStrongOpts m li succ fail expected readable)
    readable)

def weakCasCount (n : Nat) (succ fail : AtomicOrder) (align : Nat) (p : Ptr)
    (expected : BitVec n) : Mem → Nat :=
  optCount ((·.2) <$> weakCasPrep n succ fail align p expected)

/-- `cmpxchg_weak`: `some expected` is a permitted spurious failure. Failure observes the
read message using only `fail`, without an atomic-write footprint, new message or RMW edge.
The oracle may always choose failure: no fairness or eventual-success claim is made. -/
def cmpxchgWeakAt {n : Nat} (c : Nat) (succ fail : AtomicOrder) (align : Nat) (p : Ptr)
    (expected new : BitVec n) : MemM (Option (BitVec n)) := do
  let (li, opts) ← weakCasPrep n succ fail align p expected
  let some (pos, spurious) := opts[c]? | throw .illegal
  let rd := (← get).atomics[li]!.msgs[pos]!
  let old ← intOfBytes n rd.bytes
  if old = expected ∧ spurious = false then
    casMarkWrite n align p
    rmwWrite li pos succ rd new
    pure none
  else
    readMsg li fail rd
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

/-- The bookkeeping of a spawn: a new thread, spawned by the current one, whose clock is the
spawner's clock after a bump (the fork edge of the happens-before order; `Mem.born` keeps it for the
consumer of the handle). The current thread does not change. `gated`: the record of a deferred task
(`forkGated`). The child is on the SC order if the parent is; a deferred task is not, as its start
waits for the group's `groupTake`, an edge that the C11 model does not have (ORD-07). -/
def forkWith (gated : Bool) : MemM ThreadId := do
  let m ← get
  let parent := m.current
  let parentClock := VClock.bump (m.clocks[parent]!) parent
  let child := m.threads.size
  set { m with
    clocks := (m.clocks.set! parent parentClock).push parentClock
    threads := m.threads.push { spawner := parent, joined := false, gated }
    born := m.born.push parentClock
    scOff := if !gated && m.onSc parent then m.scOff else m.scOff.push child }
  pure child

/-- `Thread.spawn`'s bookkeeping (`forkWith`). -/
def fork : MemM ThreadId := forkWith false

/-- A spawn whose thread does not start yet (`SyncOp.spawnGated`, a deferred `Io.Group.async`
task): `fork`, with a gated record. Once its group records it, it waits until the group's
`groupTake` (`Mem.isGated`). -/
def forkGated : MemM ThreadId := forkWith true

/-- A thread is neither joined nor detached (nor exited, `Os.markExited`): its handle is open, or a
join of it is not done. `main`'s end checks it (`Sched.State.leaks`). -/
def _root_.Zig.Mem.unjoined (m : Mem) : Bool := m.threads.any fun r => !r.joined

/-- The current thread may consume the handle of `tid` (C07), by a join or a detach: the thread
exists, nobody joined, detached or started to join it, it is not a deferred task that its group still
records (`Mem.isGated`), and the spawn happened before (`Mem.born`). The spawner's own later steps are
after the spawn in program order, so its clock covers `born` in each memory that the steps of
`Conc.Detach.ThreadStep` reach; there the first disjunct changes no answer and only saves a proof that
fact (`Conc.Detach.handleOpen_iff`). -/
def handleOpen (m : Mem) (tid : ThreadId) : Bool :=
  match m.threads[tid]? with
  | some rec =>
    !rec.joined && rec.joiner.isNone && !m.isGated tid &&
      (rec.spawner == m.current || m.born[tid]?.any (VClock.le · (m.clocks[m.current]!)))
  | none => false

/-- `std.Thread.join`, at the call (C07): the current thread consumes the handle. No stop: a second
join or a detach, by any thread and at any later time, finds the handle consumed and throws
`.illegal`, also while this thread still waits. A thread that joins itself throws `.illegal`
(`EDEADLK`). -/
def claim (tid : ThreadId) : MemM Unit := do
  let m ← get
  let some rec := m.threads[tid]?
    | throw .illegal
  if !handleOpen m tid || tid == m.current then throw .illegal
  set { m with threads := m.threads.set! tid { rec with joiner := some m.current } }

/-- The thread that `t` waits to join: it consumed that handle and the join is not done. -/
def joinTarget (ts : Array ThreadRec) (t : ThreadId) : Option ThreadId :=
  ts.findIdx? fun r => r.joiner == some t && !r.joined

/-- Up to `n` joins from the thread `x` lead to `t`. -/
def joinReaches (ts : Array ThreadRec) (t : ThreadId) : Nat → Option ThreadId → Bool
  | n + 1, some x => x == t || joinReaches ts t n (joinTarget ts x)
  | _, _ => false

/-- `t` waits, over any number of joins, for itself. -/
def joinCycle (m : Mem) (t : ThreadId) : Bool :=
  joinReaches m.threads t m.threads.size (joinTarget m.threads t)

/-- `caller` may wait for `tid`: its `join` call consumed the handle (`claim`), the join is not
done, nobody detached the thread, and the joins do not wait for each other in a circle. The scheduler uses the same check, so
an invalid join is reported at once. -/
def joinValid (m : Mem) (caller tid : ThreadId) : Bool :=
  match m.threads[tid]? with
  | some rec => rec.joiner == some caller && !rec.joined && !rec.released && !m.isGated tid &&
    !joinCycle m caller
  | none => false

/-- The end of a `join` that `claim` started: thread `tid` ended. Merges the joined thread's clock
into the caller's (the join edge of the happens-before order) and bumps the caller's own clock. A
join that `claim` did not start throws `.illegal` (`joinValid`). -/
def join (tid : ThreadId) : MemM Unit := do
  let m ← get
  let some rec := m.threads[tid]?
    | throw .illegal
  if !joinValid m m.current tid then throw .illegal
  let callerClock := VClock.bump (m.clocks[m.current]!) m.current
  let merged := VClock.merge callerClock (m.clocks[tid]!)
  set { m with
    scOff := m.scOffIf (!m.onSc tid),
    clocks := m.clocks.set! m.current merged
    threads := m.threads.set! tid { rec with joined := true } }

/-- `std.Thread.detach` (C07): the current thread consumes the handle `tid` (`handleOpen`: any thread
that the spawn happened before, also `tid` itself). The thread goes on running independently; its
creator may end, and its creator's stack frame die, while it runs (`ZigLean/Conc/Detach.lean`). The
record is marked `joined` (consumed) and `released` (no join edge, so `Mem.freeRaces` does not exempt
the thread's accesses), and a later `join` or `detach` of it throws `.illegal`, as `std` makes it
undefined behavior ("Once called, this consumes the Thread object"). No happens-before edge: the
clocks do not change. -/
def detach (tid : ThreadId) : MemM Unit := do
  let m ← get
  let some rec := m.threads[tid]?
    | throw .illegal
  if !handleOpen m tid then throw .illegal
  set { m with threads := m.threads.set! tid { rec with joined := true, released := true } }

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
`casCount 32 .acquire .relaxed 4 p 0` (the messages a strong `cmpxchg` from `0` may read): on a free word
(`0`), an acquire RMW that writes `unfairHeld` (`true`); on a held one, a relaxed read (`false`).
Other bytes are no lock that OSL-01 covers (storage the program wrote while the lock was in use):
`.illegal`. -/
def unfairTryAt (c : Nat) (p : Ptr) : MemM Bool := do
  let (li, opts) ← casPrep 32 .acquire .relaxed 4 p 0
  let some pos := opts[c]? | throw .illegal
  let rd := (← get).atomics[li]!.msgs[pos]!
  if word0 rd.bytes then
    casMarkWrite 32 4 p
    rmwWriteOf li pos .acquire rd unfairHeld
    pure true
  else if rd.bytes == unfairHeld then
    readMsg li .relaxed rd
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

/-- The kernel's compare of the futex word at offset `o` of block `b` reads the newest value. That
orders the current thread after its writer and before every later write of the word by another
thread (`Mem.writesCompared`), and neither edge is in the SC order: the current thread leaves
it here, a writer when it writes. -/
def _root_.Zig.Mem.kernelCompare (m : Mem) (b : BlockId) (o : Nat) : Mem :=
  { m with scOff := m.scOffIf true, compared := m.compared.push (m.current, b, o) }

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
    let m := (← get).kernelCompare b o
    set m
    if blk.bytes.extract o (o + 4) == unfairHeld then
      set { m with waiters := m.waiters.push (m.current, blk.key o false) }
      pure true
    else pure false

/-! ### `Io.Group`

`Io.Threaded` keeps a group in the two words of `Io.Group`, `token` and `state`. It mixes atomic
and plain accesses, the same in 0.16.0 and 0.17.1 (`Io.zig`, `Io/Threaded.zig`):

| Who | `token` | `state` |
|---|---|---|
| `async`, `concurrent` with a task | `fetchAdd` | |
| a task, at its start and its end | load, `fetchSub` | the last one: read, write |
| `await`, `cancel` without a task | load | |
| `await`, `cancel` with tasks, before they wait | load, `fetchOr` | write |
| the same, once all tasks have ended | plain write | |

The operations below make these accesses in the thread that makes them natively, with the loads and
stores of every other access (`loadBytes`, `storeBytes`). So a conflicting access without a
happens-before edge is the usual data race, and a group that is dead, too small or read-only is the
usual bad access. A task makes its own two (`groupEnter`, `groupLeave`; its dispatcher runs them,
`ConcM.groupTask`), also in a group that nobody awaits. An operation that runs its task in the
caller, or gets no thread, makes no access. The last task's accesses to `state` are left out: they
lie between the awaiter's write of `state` and its write of `token` in the happens-before order, and
nobody else can learn of the first without the second.

**The value.** The count and the awaiter's address in the two words stay opaque (`ModelHandle`), but
the token says whether the group has tasks: `ioGroup` is the null token (`Io.Group.init`, or a
finished group), `ioGroupBusy u` the token of a group with tasks, of which `u` was added last. So each
new task changes the token, as natively. (Natively a task that ends changes it too; but no thread knows
of that before the group is finished, so a program that uses it has a race.) Each operation reads
the token. Bytes that are no token (`undefined`, an integer) give `.unspecified`, and a token that does not
fit the group's record is `.illegal`: the program copied a group with tasks, or wrote over one. -/

/-- The bytes of a group's `token`: null, or a count of tasks, of which `u` was added last. -/
def _root_.Zig.groupTokenBytes : Option ThreadId → Array Byte
  | none => handleBytes .ioGroup 8
  | some u => handleBytes (.ioGroupBusy u) 8

/-- The bytes of a group's `state`: the implementation's, so no view of them gives a value. -/
def _root_.Zig.groupStateBytes : Array Byte := (handleBytes .ioGroup 16).extract 8 16

/-- An atomic load of the token of the group at `g` by the current thread: `none` for the null token,
else the group's last task. -/
def groupToken (g : Ptr) : MemM (Option ThreadId) := do
  match ← StateT.lift (handleOfBytes 8 (← loadBytes g 8 8 .atomicRead)) with
  | .ioGroup => pure none
  | .ioGroupBusy u => pure (some u)
  | _ => throw .unspecified

/-- The token of the group at `g`, which must fit the tasks that the group records
(`Mem.groupTasks`). -/
def groupTokenOk (g : Ptr) : MemM (Option ThreadId) := do
  let t ← groupToken g
  if t != ((← get).groupTasks g).back? then throw .illegal
  pure t

/-- `Io.Group`: the task `tid` belongs to the group at `g`; the current thread counts it.

`.illegal` while a thread awaits or cancels the group. In std a new task is undefined then once all
other tasks of the group have ended (`Io.Group.await`): the awaiter is about to clear the group's
count. The memory does not record that a task has ended, so the model rejects the new task also
while another one still runs, which std allows (conservative). -/
def groupAdd (g : Ptr) (tid : ThreadId) : MemM Unit := do
  if (← get).groupAwaited g then throw .illegal
  let _ ← groupTokenOk g
  storeBytes g 8 (groupTokenBytes (some tid)) .atomicWrite
  modify fun m => { m with scOff := m.scOffIf true, groups := m.groups.push (g, .task tid) }

/-- The start of a task of the group at `g`, in the task: it reads the group's status. -/
def groupEnter (g : Ptr) : MemM Unit := discard (groupToken g)

/-- The end of a task of the group at `g`, in the task: it leaves the count. std asserts that the
count was not 0 (`Task.start`), so a group that the program reset is `.illegal`. -/
def groupLeave (g : Ptr) : MemM Unit := do
  let t ← groupToken g
  if t.isNone then throw .illegal
  storeBytes g 8 (groupTokenBytes t) .atomicWrite

/-- The start of an await or a cancel of the group at `g` (`Io.Group`): its tasks, in the order of
their spawn. They leave the group, which releases its deferred tasks (`forkGated`, `Mem.isGated`):
they can start now. The current thread is the group's awaiter from here to `groupDone`. It sets its
flag in the token and stores its futex word in `state`.

`.illegal` if the group has an awaiter: std sets `have_awaiter` and asserts that it was clear
(`groupAwait`, `groupCancel`, `Io/Threaded.zig`). A group without tasks gets no awaiter: its token is
null, and `Io.Group.await` and `cancel` return before they call the implementation. -/
def groupTake (g : Ptr) : MemM (Array ThreadId) := do
  if (← get).groupAwaited g then throw .illegal
  let t ← groupTokenOk g
  if t.isSome then
    storeBytes g 8 (groupTokenBytes t) .atomicWrite
    storeBytes (g.add 8) 8 groupStateBytes .write
  let m ← get
  let tids := m.groupTasks g
  let awaiter : Array (Ptr × GroupEntry) := if tids.isEmpty then #[] else #[(g, .awaiter m.current)]
  set { m with
    scOff := m.scOffIf true, groups := m.groups.filter (fun e : Ptr × GroupEntry => e.1 != g) ++ awaiter }
  pure tids

/-- The end of an await or a cancel of the group at `g`, whose take returned `tids`, after the last
join, which saw each task leave: the current thread clears the token with a plain write and is no
longer the group's awaiter (std clears the flags before it returns). Nothing changes if it was not, as
in the await of a group without tasks: another thread may be the awaiter by now. The thread is off the
SC order since its `groupTake`. -/
def groupDone (g : Ptr) (tids : Array ThreadId) : MemM Unit := do
  if !tids.isEmpty then storeBytes g 8 (groupTokenBytes none)
  modify fun m => { m with groups := m.groups.filter (· != (g, .awaiter m.current)) }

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
def takeCancel : MemM Unit := modify fun m =>
  { m with scOff := m.scOffIf true, cancels := m.cancels.erase m.current }

/-- `Io.Group.cancel`: a cancelation request for each task in `tids`. A task that sleeps at a
futex wakes: a cancelable wait is interrupted (std signals the blocked syscall); for an
uncancelable wait this is a spurious return, which the futex API permits. -/
def requestCancel (tids : Array ThreadId) : MemM Unit := modify fun m =>
  { m with
    scOff := m.scOffIf true,
    cancels := m.cancels ++ tids.filter (· != 0)
    waiters := m.waiters.filter (fun w => !tids.contains w.1)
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
    let m := (← get).kernelCompare b o
    set m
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
  { m with
    scOff := m.scOffIf (!woke.isEmpty),
    waiters := m.waiters.filter (fun w => !woke.contains w.1), woken := m.woken ++ woke }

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
    { m with
      scOff := m.scOffIf (!woke.isEmpty),
      waiters := m.waiters.filter (fun w => !woke.contains w.1), woken := m.woken ++ woke }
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
