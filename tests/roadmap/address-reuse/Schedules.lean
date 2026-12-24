import ZigLean.Conc.Call
import ZigLean.Conc.Outcomes
import ZigLean.Mem.Alloc
import ZigLean.Mem.Device
import ZigLean.Os.Malloc
import ZigLean.Os.Mmap
import ZigLean.Os.Thread

/-!
# Scheduling points of the steps on shared state: exhaustive outcome sets

`docs/architecture-audit/2026-12-24-shared-state-scheduling-points.md`. An allocation, a mapping, a
device event and a signal read or change state that other threads change, and no race check covers
them. A concurrent function therefore runs them after a stop (`ConcM.shared`,
`Zig.callSharedC`). Each client below is run under **every** schedule, and its set of results is
compared with the exact expected set, with the stop (the model) and without it (`callMC`, the model
before, and the mutant of that operation): each mutant loses a result.

In every client one thread sets the flag `x` and then does the operation; the other thread does its
own part only if it has seen `x`. Without the stop, the store and the operation are one turn.

`native.zig` has the client `reuse` for `mmap` and `malloc` as Zig code.

Run with `lake env lean --run tests/roadmap/address-reuse/Schedules.lean`.
-/

open Zig

namespace SharedState.Schedules

/-! ## The operations -/

/-- A step on shared state, with the stop before it (the model) or without. -/
def step {Tgt σ α : Type} (stop : Bool) (x : MemM α) : CM Tgt σ α :=
  if stop then callSharedC x else callMC x

/-- A pair of an allocation and its free. -/
structure Heap where
  alloc : MemM (Option Ptr)
  free : Ptr → MemM Unit
  /-- The bytes that one block takes of a budget. -/
  size : Nat

/-- The allocator model that `std.mem.Allocator` calls run on (`ZigLean/Mem/Alloc.lean`). -/
def heap : Heap := ⟨rawAlloc 8 8, fun p => rawFree p 8, 8⟩

/-- macOS `malloc` and `free`. -/
def malloc : Heap := ⟨Os.Darwin.malloc Os.Env.example 8, fun p => Os.Darwin.free (some p), 8⟩

def mmapPage : MemM (Option Ptr) := do
  match ← Os.mmap .linux none 4096 3 0x22 Os.noFd 0 with
  | .ok s => pure (some s.ptr)
  | .error _ => pure none

/-- `mmap` and `munmap` of one page. -/
def mmap : Heap := ⟨mmapPage, fun p => Os.munmap .linux ⟨p, 4096⟩, 4096⟩

/-- `mremap` in place from one page to two. -/
def grow (p : Ptr) : MemM Bool := do
  match ← Os.mremap .linux (some p) 4096 8192 0 none with
  | .ok _ => pure true
  | .error _ => pure false

/-- A declared `asm volatile`; the device answers with the number of events before it. -/
def event : MemM (BitVec 32) := vasm { name := "counter", regs := [], asms := ["tick"] } "tick" [] 32

/-! ## The clients

`r` is a plain result word that the worker writes, `x` the flag. -/

inductive Task where
  /-- Sets `x`, then allocates: `r` is 1 if the block is at the address of `q`, 2 on failure. -/
  | allocate (x r q : Ptr)
  /-- Sets `x`, then frees `q`. -/
  | release (x q : Ptr)
  /-- Sets `x`, then grows `p`: `r` is 1 if that worked. -/
  | grow (x r p : Ptr)
  /-- Sets `x`, then stores `malloc_size(q)` in `r`. -/
  | size (x r q : Ptr)
  /-- Sets `x`, then stores the answer of a device event in `r`. -/
  | event (x r : Ptr)
  /-- Sets `x`, then signals thread `t`: `r` is 1 if there is no such thread any more. -/
  | signal (x r : Ptr) (t : ThreadId)
  /-- Ends at once. -/
  | nothing

abbrev M := CM Task Unit

def word : M Ptr := do
  let p ← callMC (Zig.alloc .global 4 4)
  callMC (store 4 p (0 : BitVec 32))
  pure p

def set (x : Ptr) : M Unit := atomicStoreC .release 4 x (1 : BitVec 32)

def isSet (x : Ptr) : M Bool := do
  pure ((← atomicLoadC (n := 32) .acquire 4 x) == 1)

def put (r : Ptr) (v : BitVec 32) : M Unit := callMC (store 4 r v)
def result (r : Ptr) : M (BitVec 32) := callMC (load (BitVec 32) 4 r)

/-- The worker's part; `stop`: the operation under test has its stop. -/
def body (h : Heap) (stop : Bool) : Task → M Unit
  | .allocate x r q => do
    set x
    match ← step stop h.alloc with
    | none => put r 2
    | some p => if ← callMC (ptrEqAddr p q) then put r 1
  | .release x q => do
    set x
    step stop (h.free q)
  | .grow x r p => do
    set x
    if ← step stop (grow p) then put r 1
  | .size x r q => do
    set x
    put r ((← step stop (Os.Darwin.malloc_size (some q))).setWidth 32)
  | .event x r => do
    set x
    put r (← step stop event)
  | .signal x r t => do
    set x
    if (← step stop (Os.Darwin.pthread_kill t Os.Darwin.SIG_IO)) != 0 then put r 1
  | .nothing => pure ()

def spawn (t : Task) : M ThreadId := do
  match ← spawnC t with
  | .ok u => pure u
  | .error _ => throw .panic

def get (p : Option Ptr) : M Ptr := do
  match p with
  | some p => pure p
  | none => throw .panic

/-- `main` frees `q` once it has seen `x`; 1: the worker's block has the address of `q`. -/
def reuse (h : Heap) : M (BitVec 32) := do
  let q ← get (← callSharedC h.alloc)
  let r ← word
  let x ← word
  let u ← spawn (.allocate x r q)
  if ← isSet x then
    callSharedC (h.free q)
    joinC u
  else
    joinC u
  result r

/-- Both threads allocate, `main` once it has seen `x`, and one attempt fails: 1 if it is the
second attempt of the worker's and `main`'s, so `main`'s, 2 if it is the worker's. 0: `main` did not
see `x`. -/
def attempts (h : Heap) : M (BitVec 32) := do
  let r ← word
  let x ← word
  let u ← spawn (.allocate x r x)
  let seen ← isSet x
  let failed ← if seen then do pure (← callSharedC h.alloc).isNone else pure false
  joinC u
  if !seen then return 0
  if failed then return 1
  result r

/-- There is room for one block. `main` allocates once it has seen `x`; 1: no room, so it was
before the worker's free of `q`. 2: it was after. 0: `main` did not see `x`. -/
def budget (h : Heap) : M (BitVec 32) := do
  let q ← get (← callSharedC h.alloc)
  let x ← word
  let u ← spawn (.release x q)
  let v ← if ← isSet x then do pure (if (← callSharedC h.alloc).isNone then 1 else 2) else pure 0
  joinC u
  pure v

/-- `main` unmaps the page after `p` once it has seen `x`; 1: the worker's `mremap` had room. -/
def growAfterUnmap (h : Heap) : M (BitVec 32) := do
  let p ← get (← callSharedC h.alloc)
  let q ← get (← callSharedC h.alloc)
  let r ← word
  let x ← word
  let u ← spawn (.grow x r p)
  if ← isSet x then callSharedC (h.free q)
  joinC u
  result r

/-- `main` frees `q` once it has seen `x`: a use after free in the worker's `malloc_size`. -/
def sizeOfFreed (h : Heap) : M (BitVec 32) := do
  let q ← get (← callSharedC h.alloc)
  let r ← word
  let x ← word
  let u ← spawn (.size x r q)
  if ← isSet x then callSharedC (h.free q)
  joinC u
  result r

/-- `main` does a device event once it has seen `x`; 1: the worker's event was after it. -/
def events (_ : Heap) : M (BitVec 32) := do
  let r ← word
  let x ← word
  let u ← spawn (.event x r)
  if ← isSet x then discard (callSharedC event)
  joinC u
  result r

/-- `main` joins a second thread once it has seen `x`; 1: the worker's signal to it came later. -/
def signalJoined (_ : Heap) : M (BitVec 32) := do
  let r ← word
  let x ← word
  let t ← spawn .nothing
  let u ← spawn (.signal x r t)
  if ← isSet x then
    joinC t
    joinC u
  else
    joinC u
    joinC t
  result r

/-! ## The sets -/

/-- Every block of heap memory is proposed the same address. -/
def samePlace : Mem := { place := { propose := fun _ => some 65536 } }

/-- The blocks 0 and 1 are proposed neighbouring pages. -/
def neighbours : Mem :=
  { place := { propose := fun b => if b < 2 then some (65536 + 4096 * b) else none } }

def counter : Mem := { dev := { asmOracle := fun es _ _ bits => some (BitVec.ofNat bits es.length) } }

structure Case where
  /-- The operation whose stop the mutant drops. -/
  op : String
  client : String
  main : M (BitVec 32)
  heap : Heap := Schedules.heap
  mem : Mem := {}
  /-- The results with the stop. -/
  all : List String
  /-- The results without it. -/
  before : List String

def illegal : String := reprStr Error.illegal

def cases : List Case := Id.run do
  let mut cs := []
  for (h, a, f) in [(heap, "alloc", "free"), (malloc, "malloc", "c-free"),
      (mmap, "mmap", "munmap")] do
    cs := cs ++ [
      { op := a, client := "reuse", main := reuse h, heap := h, mem := samePlace,
        all := ["0", "1"], before := ["0"] },
      { op := a, client := "attempts", main := attempts h, heap := h,
        mem := { failAt := some 0 }, all := ["0", "1", "2"], before := ["0", "2"] },
      { op := f, client := "budget", main := budget h, heap := h,
        mem := { allocPolicy := { budget := some h.size } },
        all := ["0", "1", "2"], before := ["0", "2"] }]
  return cs ++ [
    { op := "mremap", client := "growAfterUnmap", main := growAfterUnmap mmap,
      heap := mmap, mem := neighbours, all := ["0", "1"], before := ["0"] },
    { op := "malloc-size", client := "sizeOfFreed", main := sizeOfFreed malloc,
      heap := malloc, all := ["8", illegal], before := ["8"] },
    { op := "device", client := "events", main := events heap, mem := counter,
      all := ["0", "1"], before := ["0"] },
    { op := "pthread-kill", client := "signalJoined", main := signalJoined heap,
      all := ["0", "1"], before := ["0"] }]

def expect (name : String) (c : Case) (stop : Bool) (want : List String) : IO Unit := do
  let (got, runs) ← Sched.outcomes ⟨.any, .available⟩ (fun t => (body c.heap stop t).run' ())
    (toString ·.toNat) (c.main.run' ()) c.mem
  IO.println s!"{name}: {got} ({runs} schedules)"
  unless got == want do throw (IO.userError s!"{name}: expected {want}")

def main : IO Unit := do
  for c in cases do
    expect s!"{c.op}: {c.client}" c true c.all
    expect s!"{c.op}-no-stop" c false c.before
  IO.println "scheduling point mutants: each lost a result"

end SharedState.Schedules

def main : IO Unit := SharedState.Schedules.main
