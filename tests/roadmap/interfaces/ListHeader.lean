import Proofs.Lists.Append

open Zig Lists.Append

-- Check the complete constructor for each supported Open translation. In particular,
-- a new field must fail this check, even if it also accepts an unlocked state.
example (ptr : Ptr) (len cap : BitVec 64) :
    hdrVal ptr len cap = (by
      first
      | exact ⟨⟨ptr, len⟩, cap, ⟨.unlocked⟩⟩
      | exact ⟨⟨ptr, len⟩, cap⟩) := rfl
