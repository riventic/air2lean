import ZigLean.Sep.Core.Const
import ZigLean.Sep.Core.Disjoint
import ZigLean.Sep.Fsym.AutoAttr

/-!
# The userdata of a slot function

A slot function of a vtable gets its implementation back with `@ptrCast(@alignCast(userdata))`, which
checks that the address is not 0 and is a multiple of the alignment. It loads nothing. So all that a
slot needs of its `userdata` for the check is `ptrAligned`: the persistent knowledge of an aligned
address. Every slot of std's `Io.Threaded` asks for `ptrAligned t 8`.
-/

namespace Zig

open FAssn

/-- The address of `p` is known: a multiple of `a`, not 0, and a machine word. -/
@[fsym_atom] def ptrAligned (p : Ptr) (a : Nat) : FAssn := FAssn.ex fun (bA : BlockId × Nat) =>
  ⟪p.block = some bA.1 ∧ 0 < (bA.2 : Int) + p.off ∧ ((bA.2 : Int) + p.off) % (a : Int) = 0 ∧
    (bA.2 : Int) + p.off < 2 ^ 64⟫ ⋆ known bA.1 bA.2

theorem ptrAligned_persistent (p : Ptr) (a : Nat) : Persistent (ptrAligned p a) :=
  .ex fun _ => Persistent.lift.sep .known

/-- The address that the memory knows; the pointer is not `undefined`. -/
theorem ptrAligned.run {p : Ptr} {a : Nat} {m : Mem} (h : m.Knows (ptrAligned p a)) :
    p.isUndef = false ∧
    ∃ x : Int, 0 < x ∧ x % (a : Int) = 0 ∧ x < 2 ^ 64 ∧ (ptrAddr p).run m = pure (x, m) := by
  obtain ⟨r, ⟨⟨b, A⟩, h⟩, hk⟩ := h
  obtain ⟨⟨hb, h0, ha, hl⟩, -, hkn, -⟩ := sep_lift.mp h
  obtain ⟨blk, hblk, rfl⟩ := hk (.addr b A) (by rw [hkn]; rfl)
  obtain ⟨_, off⟩ := p
  cases hb
  exact ⟨rfl, _, h0, ha, hl, ptrAddr_run hblk off⟩

/-- The address of a program's global is known from the start. -/
theorem ptrAligned.of_global {σ : Placement} {gs : List (Array Byte × Nat × BlockKind)} {j a : Nat}
    {bs : Array Byte} {k : BlockKind} (hfit : Mem.GlobalsFit gs) (hj : gs[j]? = some (bs, a, k))
    (ha : 0 < a) : (Mem.ofGlobals σ gs).Knows (ptrAligned ⟨some j, 0⟩ a) := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨A, h0, hA, hb⟩ := Mem.ofGlobals_block σ gs j hlt
  have hl := Mem.ofGlobals_liveBounded σ gs hfit j _ hb rfl
  rw [he] at hA
  have hA := hA ha
  have hk : (Mem.ofGlobals σ gs).Knows (known j A) :=
    ⟨⟨_, _, _⟩, ⟨rfl, rfl, rfl⟩, Know.sub_single ⟨_, hb, rfl⟩⟩
  refine hk.mono fun r h => ⟨(j, A), sep_lift.mpr ⟨⟨rfl, ?_, ?_, ?_⟩, h⟩⟩
  · simpa using h0
  · simp only [Int.add_zero]; exact_mod_cast hA
  · simp only at hl ⊢; omega

end Zig
