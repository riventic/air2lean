import Proofs.Lists.Append

open Zig Lists.Open Lists.Append

-- Zig 0.17.1. Pin both the complete header and the meaning of the generated lock default.
example (ptr : Ptr) (len cap : BitVec 64) :
    hdrVal ptr len cap = ⟨⟨ptr, len⟩, cap, ⟨debug_SafetyLock_State__enum_1.unlocked⟩⟩ := rfl
