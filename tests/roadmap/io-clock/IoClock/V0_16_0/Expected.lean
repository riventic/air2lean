import ZigLean

/-!
# Addresses of the Zig 0.16.0 translation

The globals that the proofs name: the vtable of `Io.Threaded.io`, the function in its slot `now`, and
the wrong clock. Each version's export numbers them.
-/

namespace IoClock.V0_16_0

/-- The vtable that `Io.Threaded.io` puts in the `Io`. -/
abbrev threadedVt : Zig.Ptr := ⟨some 219, 0⟩
/-- `Io.Threaded.now`. -/
abbrev threadedNow : Zig.Ptr := ⟨some 88, 0⟩
/-- `wallNow`. -/
abbrev wallFn : Zig.Ptr := ⟨some 198, 0⟩

end IoClock.V0_16_0
