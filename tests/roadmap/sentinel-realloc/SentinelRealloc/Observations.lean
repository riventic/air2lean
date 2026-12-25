import Interfaces.Sentinel
import TestAllocator

/-! The observations of `native.zig` over the open translation of `source.zig`
(`Interfaces/Sentinel.lean`, whose every function `Interfaces.SentinelSpec` proves for every
allocator): the same cases, with the translated `TestAllocator` as the environment
(tests/diff/TestAllocator.lean). `check.sh` compares the lines with `expected.txt`. `memory` checks
what `native.zig` does not read: the bytes of the whole grant, the end of the old block, and a slice
that is not the whole buffer. -/

namespace SentinelRealloc.Observations

open Zig Interfaces.Sentinel DiffTest

instance : Ext where
  call0 f ctx len a ra := TestAllocator.alloc f ctx len a.bits ra
  call1 f ctx s a len ra := TestAllocator.remap f ctx s a.bits len ra
  call2 f ctx s a ra := TestAllocator.free f ctx s a.bits ra

inductive Op where
  | append (c : Nat)
  | resize (n : Nat)

def hex2 (v : BitVec 8) : String :=
  let d := Nat.toDigits 16 v.toNat
  String.ofList (if d.length < 2 then '0' :: d else d)

/-- The bytes `0..n` of `s` in hex; `-` for none. -/
def hex (s : Slice) (n : Nat) : MemM String := do
  let bytes ← (List.range n).mapM fun (i : Nat) => load (BitVec 8) 1 (s.ptr.add i)
  pure (if n = 0 then "-" else String.join (bytes.map hex2))

/-- A buffer of the `n` payload bytes `a, b, ...`, from a new `TestAllocator` (`ptr`). -/
def buffer (policy : TestAllocator.Policy) (n : Nat) : ConcM Tgt (mem_Allocator × Slice) := do
  let ta ← TestAllocator.new policy
  let a : mem_Allocator := ⟨ta.ptr, ta.vtable⟩
  let .ok s ← make a (BitVec.ofNat 64 n) | throw .illegal
  for i in [:n] do store 1 (s.ptr.add i) (BitVec.ofNat 8 (0x61 + i))
  pure (a, s)

/-- Make a `buffer` of `n` bytes, apply `op`, read only defined bytes, release: the
outcome, the length, the defined payload prefix, the terminator, the attempts and the live blocks
after `op`, the live blocks after the release. -/
def scenario (policy : TestAllocator.Policy) (n : Nat) (op : Op) : ConcM Tgt String := do
  let (a, s0) ← buffer policy n
  let r ← match op with
    | .append c => append a s0 (BitVec.ofNat 8 c)
    | .resize k => resize a s0 (BitVec.ofNat 64 k)
  let (ok, s) ← match r with
    | .ok g => pure (true, g)
    | .error e => if e == "OutOfMemory" then pure (false, s0) else throw .illegal
  let len := s.len.toNat
  let defined := match op with
    | .append _ => if ok then len else n
    | .resize _ => Nat.min n len
  let payload ← hex s defined
  let term ← load (BitVec 8) 1 (s.ptr.add len)
  let attempts ← TestAllocator.attempts a.ptr
  let live ← TestAllocator.live a.ptr
  release a s
  return s!"{if ok then "ok" else "oom"} {len} {payload} {hex2 term} {attempts} {live} {← TestAllocator.live a.ptr}"

/-- The outcome of a run from the start memory. -/
def outcome {α : Type} (x : ConcM Tgt α) : Option (Except Error (α × Mem)) :=
  ((TestAllocator.run dispatch x).run (TestAllocator.mem0 globals0)).run

def observe (name : String) (cap : Nat) (failures : Array Nat) (n : Nat) (op : Op) : IO Unit := do
  match outcome (scenario { requestCap := cap, failures } n op) with
  | some (.ok (line, _)) => IO.println s!"{name} {line}"
  | some (.error e) => throw (IO.userError s!"sentinel realloc scenario {name}: {repr e}")
  | none => throw (IO.userError s!"sentinel realloc scenario {name}: no result")

/-- The bytes at `p` that `x` returns are `want`. -/
def bytes (what : String) (want : Array Byte) (x : ConcM Tgt (Array Byte)) : IO Unit := do
  match outcome x with
  | some (.ok (got, _)) =>
    unless got == want do throw (IO.userError s!"{what}: {reprStr got}, expected {reprStr want}")
  | some (.error e) => throw (IO.userError s!"{what}: {repr e}")
  | none => throw (IO.userError s!"{what}: no result")

/-- `x` ends with the error `want`. -/
def stops (what : String) (want : Error) (x : ConcM Tgt Unit) : IO Unit := do
  match outcome x with
  | some (.error e) =>
    unless e == want do throw (IO.userError s!"{what}: {repr e}, expected {repr want}")
  | _ => throw (IO.userError s!"{what}: no error, expected {repr want}")

/-- The memory after a growth from 2 to 4 items, and calls with one byte less than the grant. -/
def memory : IO Unit := do
  let grown : ConcM Tgt (Slice × Slice) := do
    let (a, s) ← buffer {} 2
    let .ok g ← resize a s 4 | throw .illegal
    pure (s, g)
  -- `realloc` writes nothing to the item that the program has not set yet: it is the new page's.
  bytes "growth: the old items and sentinel, a byte of the fresh page, the new sentinel"
    #[.int 0x61, .int 0x62, .int 0, .int 0, .int 0] do loadBytes (← grown).2.ptr 5 1
  stops "growth: a read of the old block" .illegal do discard (loadBytes (← grown).1.ptr 1 1)
  bytes "failed growth: the old buffer" #[.int 0x61, .int 0x62, .int 0] do
    let (a, s) ← buffer { failures := #[1] } 2
    let .error _ ← resize a s 4 | throw .illegal
    loadBytes s.ptr 3 1
  -- The `TestAllocator` panics on a free of another length than the allocation's.
  let short (s : Slice) : Slice := ⟨s.ptr, s.len - 1⟩
  stops "a release that omits an item" .panic do
    let (a, s) ← buffer {} 2
    release a (short s)
  stops "a growth of a buffer without its last item" .panic do
    let (a, s) ← buffer {} 2
    discard (resize a (short s) 4)

def main : IO Unit := do
  observe "append" 64 #[] 3 (.append 0x64)
  observe "append-empty" 64 #[] 0 (.append 0x78)
  observe "append-fail" 64 #[1] 3 (.append 0x64)
  observe "append-cap" 4 #[] 3 (.append 0x64)
  observe "shrink" 64 #[] 4 (.resize 2)
  observe "shrink-empty" 64 #[] 3 (.resize 0)
  observe "grow" 64 #[] 2 (.resize 4)
  observe "same" 64 #[] 2 (.resize 2)
  observe "resize-fail" 64 #[1] 4 (.resize 2)
  memory

end SentinelRealloc.Observations
