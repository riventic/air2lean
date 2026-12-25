import ZigLean.Sep.Fsym.AutoAll

/-!
# The global `counter` of `examples/slices/slices.zig`, for every translation

`counter` is the global of `bump`, which a start memory owns (`counter_first`): the part of the Slices
proofs that names no translation.
-/

open Zig FAssn

/-- The global `counter` is block 0 of `mem0 σ`. -/
abbrev counter : Ptr := ⟨some 0, 0⟩

/-- A start memory whose first global is a `u32` 0 owns it at `counter`, for every placement `σ`
and whatever globals follow: its address is only known to be 4-aligned. A translation's `mem0` is
such a memory. -/
theorem counter_first (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    ∃ h hF, Heap.Disjoint h hF ∧
      (Mem.ofGlobals σ ((Enc.encode (0 : BitVec 32), 4, .global) :: gs)).heap = h ∪ hF ∧
      pts counter 4 (0 : BitVec 32) h := by
  obtain ⟨A, hb⟩ : ∃ A, (Mem.ofGlobals σ ((Enc.encode (0 : BitVec 32), 4, .global) :: gs)).blocks[0]? =
      some ⟨Enc.encode (0 : BitVec 32), 4, .global, true, A⟩ :=
    ⟨_, by simp [Mem.ofGlobals_getElem?]; rfl⟩
  have hA : A % 4 = 0 := by simpa using Mem.ofGlobals_addr_mod hb (by simp)
  obtain ⟨h, hF, hd, hm, hbytes⟩ := Mem.heap_split hb rfl
  refine ⟨h, hF, hd, hm, A, _, _, _, by simpa using hA, LawfulEnc.size_encode _,
    LawfulEnc.decode_encode _, hbytes, by simp⟩
