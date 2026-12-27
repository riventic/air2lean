import PtrBytes.Gen

-- Over the `PtrBytes` translation (x86_64-linux; PtrBytes/Gen.lean is 0.17.1's, and check.sh runs this
-- file over the fresh one of each version): the audit note's two counterexamples (docs/architecture-audit/2026-12-08-pointer-from-int-bytes.md)
-- decided by the kernel on the real translation. Block 0 holds one `usize` of integer bytes, and
-- `probe`/`probeAlign` read it as a `*u8`/`*u32`.
namespace PtrBytes.Kernel
open Zig

/-- Block 0: the 8 integer bytes of `x`. A closed `Mem.ofGlobals` term rather than Runner.lean's
`alloc`/`store`, so that `decide +kernel` reduces it cheaply and the block index is fixed. -/
def memWith (x : Nat) : Mem := Mem.ofGlobals .fresh [((Enc.encode (BitVec.ofNat 64 x) : Array Byte), 8, .global)]

def runAt {α : Type} (f : Ptr → MemM α) (x : Nat) : Option (Except Error α) :=
  ((f ⟨some 0, 0⟩).run (memWith x)).run.map fun r => r.map (·.1)

/-- A `*u8` at address 0 is illegal behaviour: the model says so (native ReleaseSafe folds the
test to `false`, Debug gives `true`). -/
theorem probe_null_illegal : runAt PtrBytes.probe 0 = some (.error .illegal) := by decide +kernel

/-- A `*u32` at an odd address is illegal behaviour (native ReleaseSafe: `0`, Debug: `1`). -/
theorem probeAlign_odd_illegal : runAt PtrBytes.probeAlign 0x1001 = some (.error .illegal) := by
  decide +kernel

/-- The over-approximation: integer bytes are no pointer value at any address, also at a
nonzero aligned one (natively the pointer to `0x1000`). -/
theorem probe_nonzero_illegal : runAt PtrBytes.probe 0x1000 = some (.error .illegal) := by
  decide +kernel

/-- The over-approximation on a valid address: `punned` writes the address of block 0 as a
`usize` and reads it back as a `*u32` (natively `true` in every build mode). -/
theorem punned_illegal : runAt PtrBytes.punned 0 = some (.error .illegal) := by decide +kernel

end PtrBytes.Kernel
