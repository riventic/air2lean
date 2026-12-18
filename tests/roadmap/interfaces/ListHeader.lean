import Proofs.Lists.Append

open Zig Lists.Append

-- Zig 0.15.2 and 0.16.0. No other header fields may be silently defaulted.
example (ptr : Ptr) (len cap : BitVec 64) :
    hdrVal ptr len cap = ⟨⟨ptr, len⟩, cap⟩ := rfl
