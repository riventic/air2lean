import Air2Lean.Sem

/-!
# Checked shift counts, in certificates

A shift of an integer whose width is not a power of two checks its count (`Zig.shlChk`, `Zig.shrChk`). Where Sema's own
check of the count comes first, the generated code shifts without one (`Air2Lean.shiftCountCheck?`), and the semantics
checks on every path. In the branch in which Sema's check holds, the semantics' check holds too.
-/

namespace Air2Lean.Sem

theorem shiftCountOk_lt {n m : Nat} {b c : BitVec m} (h : Zig.lt false b c = true) (hc : c.toNat ≤ n) :
    Zig.shiftCountOk n b = true := by
  have : b.toNat < c.toNat := by simpa [Zig.lt, BitVec.ult] using h
  simp only [Zig.shiftCountOk, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem shlChk_lt {n m : Nat} {b c : BitVec m} (h : Zig.lt false b c = true) (hc : c.toNat ≤ n) (a : BitVec n) :
    Zig.shlChk a b = pure (Zig.shl a b) := by simp [Zig.shlChk, shiftCountOk_lt h hc]

theorem shrChk_lt {n m : Nat} {b c : BitVec m} (h : Zig.lt false b c = true) (hc : c.toNat ≤ n) (s : Bool)
    (a : BitVec n) : Zig.shrChk s a b = pure (Zig.shr s a b) := by simp [Zig.shrChk, shiftCountOk_lt h hc]

end Air2Lean.Sem
