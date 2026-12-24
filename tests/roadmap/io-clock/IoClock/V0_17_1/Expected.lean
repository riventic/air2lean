import ZigLean

/-!
# Addresses of the Zig 0.17.1 translation

The globals that the proofs name: the vtable of `Io.Threaded.io`, the function in its slot `now`, and
the vtable and the function of the wrong clock. Each version's export numbers them.
-/

namespace IoClock.V0_17_1

/-- The vtable that `Io.Threaded.io` puts in the `Io`. -/
abbrev threadedVt : Zig.Ptr := ⟨some 213, 0⟩
/-- `Io.Threaded.now`. -/
abbrev threadedNow : Zig.Ptr := ⟨some 88, 0⟩
/-- `wall_vtable`. -/
abbrev wallVt : Zig.Ptr := ⟨some 106, 0⟩
/-- `wallNow`. -/
abbrev wallFn : Zig.Ptr := ⟨some 195, 0⟩

end IoClock.V0_17_1
