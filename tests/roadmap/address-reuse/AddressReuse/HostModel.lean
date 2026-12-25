import ZigLean.Env.Linux

/-!
# The host of `host.zig`

`counting` is a host whose descriptors send the bytes 1, 2, 3, …. `reads` models the extern
function `ext_reads`: it answers how many requests the host has served. Its binding says
`effects: preserves`, and it does change nothing. But it reads state that other threads change.
-/

open Zig Zig.External

namespace AddressReuse.HostModel

/-- Every descriptor is open, and read number `n` returns the byte `n`. -/
def counting : Env.Host where
  ops :=
    { Env.Ops.closedAll with
      isOpen := fun _ _ => true
      read := fun hist h max => (.ok [UInt8.ofNat (hist.length + 1)], .read h max :: hist) }

/-- `ext_reads(fd)`: the number of requests that the host has served. -/
def reads (_ : BitVec 32) : MemM (BitVec 32) := fun m =>
  pure (BitVec.ofNat 32 m.host.env.length, m)

def contract : Contract (BitVec 32) (BitVec 32) where
  pre := fun _ _ => True
  post := fun _ m r _ => r = BitVec.ofNat 32 m.host.env.length
  frame := fun _ m m' => m' = m
  access := fun _ _ _ => False
  failure := fun _ _ _ => False
  divergence := fun _ _ => False

theorem evidence : contract.Holds .total [] .preserves reads ∧
    contract.Respects { reads := fun _ => [], writes := fun _ => [] } :=
  ⟨fun _ _ _ => ⟨rfl, rfl, ⟨#[], by simp, by simp⟩, fun _ => rfl⟩,
    fun _ _ _ h => h.elim, fun _ _ _ _ h _ _ => by rw [h]⟩

end AddressReuse.HostModel
