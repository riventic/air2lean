import ZigLean.Conc.Future
import ZigLean.Env.Import
import ZigLean.Env.Linux
import ZigLean.Mem.Device
import ZigLean.Os.Clock
import ZigLean.Os.Mmap

/-! C10: the edges between threads that are no memory access (ORD-07, `Mem.scOff`).

The scheduler runs one operation at a time, so everything that threads share orders them: the host,
the device, a clock, the kernel's futex queue, a group's task list, a cancelation request, the
address of a freed block. RC11's SC order need not respect these edges. The floors of the `seq_cst`
accesses follow the scheduler's order, so they hold only for a thread that no such edge has reached.

Each channel is one litmus test. Thread 1 stores 1 to x (`seq_cst`) and uses the channel; then the
reader uses it and loads x (`seq_cst`). RC11 allows the load to read 0: the store does not happen
before it, and may follow it in the SC order. So the model must offer both messages (`leaves`).
Without the two uses of the channel the scheduler's order is an SC order of RC11, and only the newest
message is left (`keeps`). `mutations.py` removes each taint from the model. -/

open Zig

namespace ScKernel

def x : Ptr := ⟨some 0, 0⟩
/-- A futex word, an `os_unfair_lock`, a group, a buffer. -/
def word : Ptr := ⟨some 1, 0⟩
def lock : Ptr := ⟨some 2, 0⟩
def group : Ptr := ⟨some 3, 0⟩
def buf : Ptr := ⟨some 4, 0⟩

/-- Every handle is open, a read gets one byte and a write takes all of them. -/
def ops : Env.Ops Env.Hist where
  clock h _ := (0, h)
  isOpen _ _ := true
  read h _ _ := (.ok [1], h)
  write h _ bs := (.ok bs.length, h)
  close h _ := h
  call h _ := (true, h)

def device : Device := { name := "uart", regs := [⟨"data", 0x1000, 32, .readWrite⟩], asms := ["dsb"] }
def data : Ptr := ⟨none, 0x1000⟩

/-- The group's block holds `Io.Group.init`, the others zeros. -/
def bytes (b : Nat) : Array Byte :=
  if some b == group.block then Enc.encode IoGroup.init else Array.replicate 16 (.int 0)

def start : Mem := { Mem.ofGlobals .fresh ((List.range 5).map fun b => (bytes b, 8, .global)) with
  host := { ops }
  dev := { oracle := fun _ _ _ => some 0, asmOracle := fun _ _ _ _ => some 0 } }

/-- `act` as thread `t`. -/
def as (t : ThreadId) (act : MemM Unit) : MemM Unit := do
  modify ({ · with current := t })
  act

structure Channel where
  name : String
  /-- What the main thread does first; it starts the threads 1 and 2. -/
  setup : MemM Unit := do discard Thread.fork; discard Thread.fork
  /-- Thread 1, after its store. -/
  first : MemM Unit
  /-- The reader, before its load. -/
  second : MemM Unit
  reader : ThreadId := 2

/-- The messages of x that the reader's load may read; with `use = false`, without the channel. -/
def Channel.count (c : Channel) (use : Bool := true) : Option Nat :=
  let run : MemM Unit := do
    c.setup
    as 1 (atomicStoreAt (n := 32) 0 .seqCst 4 x 1)
    if use then
      c.first
      as c.reader c.second
    modify ({ · with current := c.reader })
  match (run.run start).run with
  | some (.ok ((), m)) => some (loadCount 32 .seqCst 4 x m)
  | _ => none

/-- A use of the channel by both threads. -/
def both (name : String) {α : Type} (act : MemM α) : Channel :=
  { name, first := discard act, second := discard act }

def env : Os.Env := Os.Env.example
def fork2 : MemM Unit := do discard Thread.fork; discard Thread.fork

/-! An allocation that gets the address of a freed block runs after the free (C11 7.22.3), so a free
by a thread off the SC order takes the allocating thread off it. The blocks from 5 on lie at
`place`, a page each; `off` says whether thread 1 is off the order when it frees. -/

def page : Nat := 0x10000
/-- The page at offset `off` of the mapping `b`. -/
def mapped (b : BlockId) (off : Int := 0) : Slice := ⟨⟨some b, off⟩, 4096⟩
/-- `mremap` may move, and does. -/
def moves : MemM Unit := modify ({ · with allocPolicy.os.mremapMoves := fun _ _ => true })
def map (n : BitVec 64) : MemM Unit := do
  discard (Os.mmap .linux none n Os.Target.linux.protReadWrite Os.Target.linux.mapPrivateAnonymous Os.noFd 0)
def remap (b : BlockId) (old new : BitVec 64) (flags : BitVec 32) : MemM Unit := do
  match ← Os.mremap .linux (some ⟨some b, 0⟩) old new flags none with
  | .ok _ => pure ()
  | .error _ => throw .illegal

/-- The main thread runs `own` and starts the threads; thread 1 runs `free`, the reader `alloc`.
Block `5 + i` lies on page `page + place[i]`. -/
def reuse (name : String) (place : List Nat) (own free alloc : MemM Unit) (off : Bool := true) : Channel :=
  { name := if off then name else name ++ "-on-order"
    setup := do
      modify ({ · with place :=
        { propose := fun b => if b < 5 then none else place[b - 5]?.map fun i => page + 4096 * i } })
      own; fork2
    first := do modify (·.leaveSc off); free
    second := alloc }

def heapPage : MemM Unit := discard (alloc .heap 4096 4096)

def reuses (off : Bool) : List Channel := [
  reuse "free-alloc" [0, 0] heapPage (free ⟨some 5, 0⟩) heapPage off,
  reuse "munmap-mmap" [0, 0] (map 4096) (Os.munmap .linux (mapped 5)) (map 4096) off,
  reuse "munmap-tail-mmap" [0, 1] (map 8192) (Os.munmap .linux (mapped 5 4096)) (map 4096) off,
  reuse "shrink-mmap" [0, 1] (map 8192) (remap 5 8192 4096 0) (map 4096) off,
  -- Thread 1 moves its mapping away.
  reuse "move-mmap" [0, 2, 0] (map 4096)
    (do moves; remap 5 4096 8192 Os.mremapMayMove) (map 4096) off,
  -- The reader grows its mapping over the freed page, and moves it there.
  reuse "munmap-grow" [0, 1] (do map 4096; map 4096) (Os.munmap .linux (mapped 6)) (remap 5 4096 8192 0) off,
  reuse "munmap-move" [0, 1, 0] (do map 4096; map 4000) (Os.munmap .linux (mapped 5))
    (do moves; remap 6 4000 4096 Os.mremapMayMove) off]

def channels : List Channel := reuses true ++ [
  -- The host (E03) and the device (DEV-01), also a call that transfers nothing.
  both "host-write" (Env.Linux.write (1, buf, 1)),
  { name := "host-read", first := discard (Env.Linux.read (0, buf, 1))
    second := discard (Env.Linux.read (0, buf.add 4, 1)) },
  both "host-close" (Env.Linux.close 3),
  both "host-write-zero" (Env.Linux.write (1, buf, 0)),
  both "host-read-zero" (Env.Linux.read (0, buf, 0)),
  both "host-call" (Env.Import.importCall "log" [1] buf 1),
  both "host-writev-zero" (Env.Linux.writev (1, buf, 0)),
  both "host-readv-zero" (Env.Linux.readv (0, buf, 0)),
  both "device-load" (vload device 32 4 data),
  both "device-store" (vstore device 32 4 data 1),
  both "device-asm" (vasm device "dsb" [] 32),
  both "device-asm-effect" (vasmEffect device "dsb" []),
  both "clock" (Os.readClock env .awake),
  -- The groups and the cancelation requests.
  { name := "group-add", first := discard (Thread.groupTake group), second := Thread.groupAdd group 1 },
  -- Thread 2 takes its own task, which thread 1 recorded.
  { name := "group-take", setup := do fork2; as 2 (discard Thread.fork)
    first := Thread.groupAdd group 3, second := discard (Thread.groupTake group) },
  -- A deferred task of thread 1 starts when that takes the group, not when it is spawned.
  { name := "deferred-task", setup := do discard Thread.fork; as 1 (do Thread.groupAdd group (← Thread.forkGated))
    first := discard (Thread.groupTake group), second := pure () },
  { name := "cancel-request", setup := do fork2; Thread.requestCancel #[1]
    first := Thread.takeCancel, second := Thread.requestCancel #[1] },
  { name := "cancel-take", first := Thread.requestCancel #[2], second := Thread.takeCancel },
  { name := "future-cancel-again", first := Future.requestCancel 1, second := Future.requestCancel 1 },
  { name := "future-cancel-request", setup := do fork2; Future.requestCancel 1
    first := discard Future.takeCancel, second := Future.requestCancel 1 },
  { name := "future-cancel-take", first := Future.requestCancel 2, second := discard Future.takeCancel },
  -- The futex queue: the wake sees that thread 1 sleeps, the interrupt that it sent one.
  { name := "wake", first := discard (Thread.futexWait word 0 false), second := Thread.futexWakePtr word 1 [] },
  { name := "wake-key", first := discard (Thread.futexWait word 0 false)
    second := do match (← get).keyAt word false with
      | some k => Thread.futexWake k 1 []
      | none => throw .illegal },
  { name := "wake-os", first := discard (Thread.futexWait word 0 false), second := Os.wakeThreads [1] },
  { name := "interrupt", first := Os.interrupt 2, second := discard Os.takeInterrupt },
  -- The kernel's compare reads the newest value, and so does the C library's on a held lock.
  { name := "compare", first := pure (), second := discard (Thread.futexWait word 0 false) },
  { name := "unfair-wait", first := pure (), second := discard (Thread.unfairWait lock) },
  { name := "unfair-try", first := discard (Thread.unfairTryAt 0 lock)
    second := do if ← Thread.unfairTryAt 0 lock then throw .illegal },
  -- A thread that is alive has not been joined yet, and one that is not has.
  { name := "tgkill", first := Os.markExited
    second := discard (Os.Linux.tgkill env env.pid (env.tid 1) Os.Linux.SIG_IO) },
  { name := "pthread-kill", first := Os.markExited, second := discard (Os.Darwin.pthread_kill 1 Os.Darwin.SIG_IO) },
  { name := "threadid", first := Os.markExited
    second := discard (Os.Darwin.pthread_threadid_np env (some 1) buf) },
  -- Thread 1 finds no thread 3, so it is spawned later: the spawned thread is after thread 1.
  { name := "liveness-before-spawn"
    first := discard (Os.Linux.tgkill env env.pid (env.tid 3) Os.Linux.SIG_IO)
    second := do modify ({ · with current := 0 }); discard Thread.fork; modify ({ · with current := 3 })
    reader := 3 }]

/-- Uses that order nothing, so the reader stays on the SC order. -/
def quiet : List Channel := reuses false ++ [
  reuse "free-alloc-elsewhere" [0, 1] heapPage (free ⟨some 5, 0⟩) heapPage,
  { name := "wake-of-nobody", first := pure (), second := Thread.futexWakePtr word 1 [] },
  { name := "no-interrupt", first := pure (), second := discard Os.takeInterrupt },
  { name := "own-thread-id", first := Os.markExited
    second := discard (Os.Darwin.pthread_threadid_np env none buf) },
  { name := "gettid", first := discard (Os.Linux.gettid env), second := discard (Os.Linux.gettid env) },
  { name := "plain-access", first := discard (load (BitVec 32) 4 word), second := discard (load (BitVec 32) 4 word) }]

/-- By name; `mutations.py` names the one that kills a mutant. -/
def checks : List (String × Bool) :=
  channels.map (fun c => (c.name, c.count == some 2)) ++
  quiet.map (fun c => (c.name, c.count == some 1)) ++
  -- Without the two uses. A deferred task is off the SC order from its spawn on, and thread 3 does
  -- not exist without them.
  [("control", (channels.filter fun c => !["deferred-task", "liveness-before-spawn"].contains c.name).all
    fun c => c.count false == some 1)]

#eval show IO Unit from do
  let failed := (checks.filter (!·.2)).map (·.1)
  unless failed.isEmpty do throw (.userError s!"failed checks: {failed}")

end ScKernel
