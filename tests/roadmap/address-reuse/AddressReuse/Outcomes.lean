import AddressReuse.Release
import ZigLean.Conc.Outcomes
import ZigLean.Sep.Core.Conc

/-!
# A free in a function without a sync op: exhaustive outcome sets

`release.zig`, translated: the worker frees through a function that has no sync op of its own, by
a direct call, through a function pointer and through the vtable of `std.heap.page_allocator`, and
once the spawn target itself has none. Concurrent code reaches each of these functions, so they
are concurrent (`concFunctions`, Air2Lean/Memory.lean) and stop before each `munmap`
(`docs/architecture-audit/2026-12-24-shared-state-scheduling-points.md`).

Each client runs under **every** schedule, and its set of results is compared with the exact
expected set. The mutant `release-in-one-step` runs the same workers with the freeing function in
one turn, as its `Zig.MemM` translation did before: each client loses the result 1, in which `main`
moved between the worker's earlier step and its `munmap`.

`check.sh` runs `run`.
-/

open Zig

namespace AddressReuse.Outcomes

/-- The start memory of the program, with room for `pages` pages. -/
def start (pages : Nat) : Mem :=
  { Release.mem0 .fresh #[] with allocPolicy := { budget := some (4096 * pages) } }

/-- `x` in one turn: its stops are answered at once. -/
def oneStep (x : ConcM Release.Tgt Unit) : ConcM Release.Tgt Unit := ConcM.liftMem (Sched.soloRun 16 x)

/-- A worker that sets the flag `x` and then runs `free` in one step. -/
def flagThen (x : Ptr) (free : ConcM Release.Tgt Unit) : ConcM Release.Tgt Unit := do
  (atomicStoreC .release 4 x (1 : BitVec 32) : CM Release.Tgt Unit Unit).run' ()
  oneStep free

/-- The workers of `release.zig` with the freeing function in one step. -/
def inOneStep : Release.Tgt → ConcM Release.Tgt Unit
  | .direct (x, q) | .indirect (x, q, _) => flagThen x (Release.unmap q)
  | .allocator (x, q) => flagThen x (Release.heap_PageAllocator_free ⟨none, 0⟩ q ⟨12⟩ 0)
  | .both (p, q) => oneStep (Release.both p q)

structure Client where
  name : String
  main : ConcM Release.Tgt (BitVec 32)
  pages : Nat := 1
  /-- The results of the translation. -/
  all : List String := ["0", "1", "2"]
  /-- The results of the mutant. -/
  before : List String := ["0", "2"]

def clients : List Client := [
  { name := "direct", main := Release.release_direct },
  { name := "indirect", main := Release.release_indirect },
  { name := "allocator", main := Release.release_allocator },
  { name := "both", main := Release.release_both, pages := 2,
    all := ["0", "1", "2", "3"], before := ["0", "2", "3"] }]

def expect (c : Client) (what : String) (dispatch : Release.Tgt → ConcM Release.Tgt Unit)
    (want : List String) : IO Unit := do
  let (got, runs) ← Sched.outcomes ⟨.any, .available⟩ dispatch (toString ·.toNat) c.main
    (start c.pages)
  IO.println s!"{c.name}{what}: {got} ({runs} schedules)"
  unless got == want do throw (IO.userError s!"{c.name}{what}: expected {want}")

def run : IO Unit := do
  for c in clients do
    expect c "" Release.dispatch c.all
    expect c ", release-in-one-step" inOneStep c.before
  IO.println "release-in-one-step: each client lost a result"

end AddressReuse.Outcomes
