import ListsEnvironment
import ZigLean.Conc.Retarget

/-!
# The translated `TestAllocator` as the environment of an open translation

A program that takes a `std.mem.Allocator` is translated open (`--allocator-model translated` with
a registry of `mem.Allocator`): its vtable calls are the fields of its class `Ext`, and it runs
over an environment. This is the one environment of the harnesses that compare a program with its
native run: the same Zig file is the allocator on both sides (`tests/diff/lists/test_allocator.zig`,
which the native harness compiles and `ListsEnvironment.lean` translates, with the page allocator
behind it). Its users are the lists differential (`Diff.lean`) and the fixtures of `tests/roadmap`
(library `TestAllocator` there).

A program `P` needs one instance of `P.Ext`, whose fields are `alloc`, `remap` and `free` below
(the types leave one choice), a start memory from `mem0 P.globals0`, and the allocator that `new`
makes of a policy.
-/

namespace DiffTest.TestAllocator

open Zig ListsEnvironment

/-- One rule of a failure oracle over (attempt index, request bytes); it matches when every bound
holds. -/
abbrev OracleRule := test_allocator_TestAllocator_OracleRule

/-- The decisions of a `TestAllocator`: the fields of the Zig struct that a harness sets, with its
defaults. -/
structure Policy where
  failAt : Option Nat := none
  failures : Array Nat := #[]
  requestCap : Nat := 1 <<< 20
  oracle : Array OracleRule := #[]
  budget : Option Nat := none

/-! ## The entries of a vtable (`tests/diff/lists/environment.zig`)

They spawn nothing, so they run in a program with any spawn targets. An alignment is its bits: each
translation has its own type `mem_Alignment`. -/

variable {T : Type}

def alloc (f ctx : Ptr) (len : BitVec 64) (alignment : BitVec 6) (ra : BitVec 64) :
    ConcM T (Option Ptr) :=
  (ListsEnvironment.alloc f ctx len ⟨alignment⟩ ra).retarget nofun

def remap (f ctx : Ptr) (s : Slice) (alignment : BitVec 6) (len ra : BitVec 64) :
    ConcM T (Option Ptr) :=
  (ListsEnvironment.remap f ctx s ⟨alignment⟩ len ra).retarget nofun

def free (f ctx : Ptr) (s : Slice) (alignment : BitVec 6) (ra : BitVec 64) : ConcM T Unit :=
  (ListsEnvironment.free f ctx s ⟨alignment⟩ ra).retarget nofun

/-! ## The start memory -/

/-- No global of the program (its `globals0`) holds a byte. -/
def noGlobalBytes (globals0 : List (Array Byte × Nat × BlockKind)) : Bool :=
  globals0.all fun (bytes, _, _) => bytes.isEmpty

/-- The memory at the start of the program with the globals `globals0` over this environment: the
environment's globals. The two are translated apart, and each numbers its globals from block 0, so
this is right only while no byte of a global of the program is read; a program with one that holds
a byte is rejected here (the kernel evaluates the bytes: a global may be an `Enc.encode`). -/
def mem0 (globals0 : List (Array Byte × Nat × BlockKind))
    (_ : noGlobalBytes globals0 = true := by decide +kernel) : Mem :=
  ListsEnvironment.mem0 .fresh #[]

-- A global without a byte (0.15.2's `&[_]u8{}`) is accepted, one with a byte is not.
example : noGlobalBytes [(Enc.encode (#v[] : Vector (BitVec 8) 0), 1, .constGlobal)] = true := by
  decide +kernel
example : noGlobalBytes [(Enc.encode (#v[0] : Vector (BitVec 8) 1), 1, .constGlobal)] = false := by
  decide +kernel

/-! ## The allocator -/

/-- A new block that holds `vs`. -/
def itemsOf {α : Type} [Enc α] (vs : Array α) : MemM Slice := do
  let size := Enc.size α
  let p ← Zig.alloc .stack (size * vs.size) 8
  for h : i in [0:vs.size] do store 8 (p.add (size * i)) vs[i]
  pure ⟨p, BitVec.ofNat 64 vs.size⟩

/-- `TestAllocator.allocator` of a new `TestAllocator` with the policy `policy`: the `ptr` (the
`TestAllocator`, in the first block that this allocates) and the `vtable` of the `Allocator`. -/
def new (policy : Policy) : MemM mem_Allocator := do
  let state ← Zig.alloc .stack (Enc.size test_allocator_TestAllocator) 8
  init state (policy.failAt.map (BitVec.ofNat 64))
    (← itemsOf (policy.failures.map (BitVec.ofNat 64))) (BitVec.ofNat 64 policy.requestCap)
    (← itemsOf policy.oracle) (policy.budget.map (BitVec.ofNat 64))

/-- `count`: the attempts so far of the `TestAllocator` at `state`. -/
def attempts (state : Ptr) : MemM Nat := do
  return (← load test_allocator_TestAllocator 8 state).count.toNat

/-- `live.items.len`: its live allocations. -/
def live (state : Ptr) : MemM Nat := do
  return (← ListsEnvironment.live state).toNat

/-- The lengths of its live allocations, oldest first (`live.items[i].len`). -/
def liveSizes (state : Ptr) : MemM (List Nat) := do
  let items := (← load test_allocator_TestAllocator 8 state).live.items
  (List.range items.len.toNat).mapM fun i => do
    return (← load Slice 8 (items.ptr.add (Enc.size Slice * i : Nat))).len.toNat

/-- One run of `main`, a call of the program with the spawn targets' `dispatch`, on one schedule:
at most `fuel` turns, and every wait and pick takes its first choice. -/
def run (dispatch : T → ConcM T Unit) (main : ConcM T α)
    (fuel : Nat := 100000) : MemM α :=
  Sched.run ⟨.any, .available⟩ dispatch fuel (fun _ => 0) main

end DiffTest.TestAllocator
