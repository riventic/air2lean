import ZigLean

/-! MM-11 regression: pointer bytes and integer bytes reinterpret as in Zig.

A load of an integer from the bytes of a pointer gives the pointer's address (`decodeLoad`,
PNVI-ae style exposure); a load of a pointer from integer bytes is `.illegal` (zero bytes are
the null of a nullable pointer type). A pointer still round-trips through its own bytes with its
block. -/

open Zig

/-- Block 0: 8 bytes; block 1: 16 bytes, where the test stores. -/
def m0 : Mem := Mem.ofGlobals .fresh [(Array.replicate 8 .undef, 8, .global), (Array.replicate 16 .undef, 8, .global)]

def target : Ptr := ⟨some 0, 3⟩
def slot : Ptr := ⟨some 1, 0⟩

/-- The address of `target` in `m0`. -/
def targetAddr : Nat := ((m0.blocks[0]?.map (·.addr)).getD 0) + 3

def outcome {α : Type} (x : MemM α) : Option (Except Error α) :=
  ((x.run m0).run).map fun r => r.map (·.1)

-- The bytes of a pointer read as a `usize`: its address.
#guard outcome (do store 8 slot target; load (BitVec 64) 8 slot) == some (.ok (BitVec.ofNat 64 targetAddr))
-- One byte of a pointer read as a `u8` (`std.mem.asBytes(&p)[1]`): that byte of the address.
#guard outcome (do store 8 slot target; load (BitVec 8) 1 (slot.add 1)) ==
  some (.ok (BitVec.ofNat 8 (targetAddr / 256)))
-- A pointer still loads back with its block.
#guard outcome (do store 8 slot target; load Ptr 8 slot) == some (.ok target)
-- Integer bytes are no pointer value: `.illegal`, at every address (a conservative
-- over-approximation: natively only address 0 of a non-`allowzero` type and a misaligned address
-- are illegal behaviour; docs/architecture-audit/2026-12-08-pointer-from-int-bytes.md).
#guard outcome (do store 8 slot (BitVec.ofNat 64 targetAddr); load Ptr 8 slot) == some (.error .illegal)
#guard outcome (do store 8 slot (0 : BitVec 64); load Ptr 8 slot) == some (.error .illegal)
#guard outcome (do store 8 slot (BitVec.ofNat 64 targetAddr); load (Option Ptr) 8 slot) == some (.error .illegal)
#guard outcome (do store 8 slot (BitVec.ofNat 64 targetAddr); letI := nullablePtrEnc; load Ptr 8 slot) ==
  some (.error .illegal)
-- A pointer's bytes with one byte overwritten by an integer: no pointer either.
#guard outcome (do store 8 slot target; store 1 (slot.add 1) (0 : BitVec 8); load Ptr 8 slot) ==
  some (.error .illegal)
-- A C/allowzero pointer's zero bytes are its null; `?*T`'s are `none`.
#guard outcome (do store 8 slot (0 : BitVec 64); letI := nullablePtrEnc; load Ptr 8 slot) == some (.ok Ptr.null)
#guard outcome (do store 8 slot (0 : BitVec 64); load (Option Ptr) 8 slot) == some (.ok none)
-- A pointer's own bytes read back as `?*T` too.
#guard outcome (do store 8 slot target; load (Option Ptr) 8 slot) == some (.ok (some target))
-- Undefined bytes stay undefined for both readings.
#guard outcome (load (BitVec 64) 8 slot) == some (.error .unspecified)
#guard outcome (load Ptr 8 slot) == some (.error .unspecified)
#guard targetAddr > 3
