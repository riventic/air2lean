import Proofs.Lists.Append
import Proofs.Lists.AppendCases

open Zig

-- Check the complete constructor of each `Append` instance's header. In particular, a new field
-- must fail this check, even if it also accepts an unlocked state.

-- The public instance (Proofs/Lists/Open.lean, the 0.17.1 translation).
example (ptr : Ptr) (len cap : BitVec 64) :
    Lists.Append.hdrVal ptr len cap = ⟨⟨ptr, len⟩, cap, ⟨.unlocked⟩⟩ := rfl

-- The golden Linux Open cases (Proofs/Lists/AppendCases.lean), each with its own header type.
example (ptr : Ptr) (len cap : BitVec 64) :
    Lists.OpenContracts.V0_14_1.H_6c696e7578.Append.hdrVal ptr len cap = ⟨⟨ptr, len⟩, cap⟩ := rfl

example (ptr : Ptr) (len cap : BitVec 64) :
    Lists.OpenContracts.V0_15_2.H_6c696e7578.Append.hdrVal ptr len cap = ⟨⟨ptr, len⟩, cap⟩ := rfl

example (ptr : Ptr) (len cap : BitVec 64) :
    Lists.OpenContracts.V0_16_0.H_6c696e7578.Append.hdrVal ptr len cap = ⟨⟨ptr, len⟩, cap⟩ := rfl

example (ptr : Ptr) (len cap : BitVec 64) :
    Lists.OpenContracts.V0_17_1.H_6c696e7578.Append.hdrVal ptr len cap =
      ⟨⟨ptr, len⟩, cap, ⟨.unlocked⟩⟩ := rfl
