import Interfaces.Sentinel
import TestAllocator

/-! The observations of `native.zig` over the open translation of `source.zig`
(`Interfaces/Sentinel.lean`, whose every function `Interfaces.SentinelSpec` proves for every
allocator): the same cases, with the translated `TestAllocator` as the environment
(tests/diff/TestAllocator.lean). `check.sh` compares the lines with `expected.txt`. -/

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

/-- Fill `n` payload bytes with `a, b, ...`, apply `op`, read only defined bytes, release: the
outcome, the length, the defined payload prefix, the terminator, the attempts and the live blocks
after `op`, the live blocks after the release. -/
def scenario (policy : TestAllocator.Policy) (n : Nat) (op : Op) : ConcM Tgt String := do
  let ta ← TestAllocator.new policy
  let a : mem_Allocator := ⟨ta.ptr, ta.vtable⟩
  let .ok s0 ← make a (BitVec.ofNat 64 n) | throw .illegal
  for i in [:n] do store 1 (s0.ptr.add i) (BitVec.ofNat 8 (0x61 + i))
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
  let attempts ← TestAllocator.attempts ta.ptr
  let live ← TestAllocator.live ta.ptr
  release a s
  return s!"{if ok then "ok" else "oom"} {len} {payload} {hex2 term} {attempts} {live} {← TestAllocator.live ta.ptr}"

def observe (name : String) (cap : Nat) (failures : Array Nat) (n : Nat) (op : Op) : IO Unit := do
  match ((TestAllocator.run dispatch (scenario { requestCap := cap, failures } n op)).run
      (TestAllocator.mem0 globals0)).run with
  | some (.ok (line, _)) => IO.println s!"{name} {line}"
  | some (.error e) => throw (IO.userError s!"sentinel realloc scenario {name}: {repr e}")
  | none => throw (IO.userError s!"sentinel realloc scenario {name}: no result")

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

end SentinelRealloc.Observations
