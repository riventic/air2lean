import ByteSentinel.Gen
import TestAllocator

/-! The observations of `native.zig` and `overflow.zig` over the open translation of `source.zig`
(`ByteSentinel/Gen.lean`): the same cases, with the translated `TestAllocator` as the environment
(tests/diff/TestAllocator.lean). `check.sh` compares the lines with `expected.txt`. -/

namespace ByteSentinel.Observations

open Zig ByteSentinel.Gen DiffTest

/-- The environment: the translated `TestAllocator`. -/
@[reducible] def environment : Ext where
  call0 f ctx len a ra := TestAllocator.alloc f ctx len a.bits ra
  call1 f ctx s a ra := TestAllocator.free f ctx s a.bits ra

/-- `throw .illegal` unless `ok`: a check that `native.zig` ends with an error. -/
def require (ok : Bool) : ConcM Tgt Unit := unless ok do throw .illegal

section
attribute [local instance] environment

/-- One request of `n` payload bytes with the sentinel 0 (`zero`) or 42, and the release: whether it
succeeded. -/
def attempt (zero : Bool) (a : mem_Allocator) (n : Nat) : ConcM Tgt Bool := do
  let sentinel : BitVec 8 := if zero then 0 else 42
  match ← if zero then makeZero a (BitVec.ofNat 64 n) else makeByte a (BitVec.ofNat 64 n) with
  | .error e =>
    require (e == "OutOfMemory")
    pure false
  | .ok s =>
    require (s.len.toNat == n && (← TestAllocator.liveSizes a.ptr) == [n + 1])
    require ((← load (BitVec 8) 1 (s.ptr.add n)) == sentinel)
    for j in [:n] do store 1 (s.ptr.add j) (BitVec.ofNat 8 (j + 7))
    for j in [:n] do require ((← load (BitVec 8) 1 (s.ptr.add j)) == BitVec.ofNat 8 (j + 7))
    require ((← load (BitVec 8) 1 (s.ptr.add n)) == sentinel)
    if zero then releaseZero a s else releaseByte a s
    pure true

/-- `sizes` requested in turn from one `TestAllocator`: a line for each. -/
def scenario (zero : Bool) (name : String) (policy : TestAllocator.Policy) (sizes : List Nat)
    (expected : List Bool) : ConcM Tgt (List String) := do
  let ta ← TestAllocator.new policy
  (sizes.zip expected).zipIdx.mapM fun ((n, want), i) => do
    let ok ← attempt zero ⟨ta.ptr, ta.vtable⟩ n
    let attempts ← TestAllocator.attempts ta.ptr
    require (ok == want && (← TestAllocator.live ta.ptr) == 0 && attempts == i + 1)
    return s!"{name} {i} {if ok then 1 else 0} {attempts} 0"

def observe (zero : Bool) (name : String) (cap : Nat) (failures : Array Nat) (sizes : List Nat)
    (expected : List Bool) : IO Unit := do
  match ((TestAllocator.run dispatch
      (scenario zero name { requestCap := cap, failures } sizes expected)).run
      (TestAllocator.mem0 globals0)).run with
  | some (.ok (lines, _)) => lines.forM IO.println
  | some (.error e) => throw (IO.userError s!"byte sentinel scenario {name}: {repr e}")
  | none => throw (IO.userError s!"byte sentinel scenario {name}: no result")

end

/-- `overflow.zig`: `n + 1` overflows and the program panics ("integer overflow") before it calls
its allocator. The environment is the closed one, in which every call through a vtable is
`.illegal`, not an overflow. -/
def overflow : IO Unit := do
  letI : Ext := Ext.closed
  match ((TestAllocator.run dispatch
      (makeByte ⟨⟨none, 8⟩, ⟨none, 8⟩⟩ (BitVec.allOnes 64))).run (TestAllocator.mem0 globals0)).run with
  | some (.error .overflow) => IO.println "overflow-before-allocation"
  | _ => throw (IO.userError "maximum usize must overflow before allocation")

def main : IO Unit := do
  observe true "zero-sentinel" 64 #[] [0, 1, 8] [true, true, true]
  observe false "nonzero-sentinel" 64 #[] [0, 1, 8] [true, true, true]
  observe false "repeated-failure" 64 #[0, 2] [0, 8, 0, 8] [false, true, false, true]
  observe false "extra-byte-cap" 8 #[] [7, 8] [true, false]
  observe true "empty-can-fail" 0 #[] [0] [false]
  overflow

end ByteSentinel.Observations
