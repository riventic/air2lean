import ExternAbi.Order
import ZigLean.Sep.Fsym.AutoAll

/-! `qsort`'s comparator call in the full-state framework, on the translation of Zig 0.17.1's libc
(`order.c`): the definition calls `*const fn (*const anyopaque, *const anyopaque) callconv(.c) c_int`
(`wrap`, the comparator of `qsort_r`), and the program's comparators take
`?*const anyopaque`. `fsym` selects the arm of the comparator's address, converts each argument
(`Zig.abiPtrOpt`) and applies the comparator's own specification. -/

namespace ExternAbi.Order.Proofs

open Zig Zig.FAssn

variable {p q : Ptr} {b A : Nat} {x y : BitVec 32}

/-- The C result of comparing two `int`s: -1, 0 or 1. -/
def order (x y : BitVec 32) : BitVec 32 :=
  if x.slt y then -1 else if y.slt x then 1 else 0

/-- The address of `p`, whose block is at `A`, is a multiple of 4 (translate-c's `@alignCast`). -/
abbrev Aligned (A : Nat) (p : Ptr) : Prop := BitVec.ofInt 64 (A + p.off) &&& 3#64 = 0#64

/-- `up(p, q)` compares the `int`s that `p` and `q` point to. -/
@[fsym] theorem up_spec (hp : p.block = some b) (hq : q.block = some b) (hA : 0 < A)
    (ap : Aligned A p) (aq : Aligned A q) :
    FTotalTriple (known b A ⋆ FAssn.up (pts p 4 x) ⋆ FAssn.up (pts q 4 y)) (up (some p) (some q))
      (fun r => ⟪r = order x y⟫ ⋆ (known b A ⋆ FAssn.up (pts p 4 x) ⋆ FAssn.up (pts q 4 y))) := by
  unfold up
  fsym
  -- The null tests of the comparator, then its two results.
  all_goals simp only [ptrOfOptional] at *
  all_goals try first | contradiction | omega
  · simp_all [order, Zig.lt]
  · rename_i r hr
    simp_all only [order, Zig.lt, Zig.gt, Bool.not_eq_true, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [hr]
    split <;> rfl

/-- `down(p, q)` is `up(q, p)`. -/
@[fsym] theorem down_spec (hp : p.block = some b) (hq : q.block = some b) (hA : 0 < A)
    (ap : Aligned A p) (aq : Aligned A q) :
    FTotalTriple (known b A ⋆ FAssn.up (pts p 4 x) ⋆ FAssn.up (pts q 4 y)) (down (some p) (some q))
      (fun r => ⟪r = order y x⟫ ⋆ (known b A ⋆ FAssn.up (pts p 4 x) ⋆ FAssn.up (pts q 4 y))) := by
  unfold down
  fsym

/-- `qsort`'s call of a comparator that is the address of `up`. -/
theorem compare_up (hp : p.block = some b) (hq : q.block = some b) (hA : 0 < A)
    (ap : Aligned A p) (aq : Aligned A q) :
    FTotalTriple (known b A ⋆ FAssn.up (pts p 4 x) ⋆ FAssn.up (pts q 4 y))
      (zigc_c_stdlib_qsort__struct_1_wrap p q (some ⟨some 1, 0⟩))
      (fun r => ⟪r = order x y⟫ ⋆ (known b A ⋆ FAssn.up (pts p 4 x) ⋆ FAssn.up (pts q 4 y))) := by
  unfold zigc_c_stdlib_qsort__struct_1_wrap
  fsym

/-- `qsort`'s call of a comparator that is the address of `down`. -/
theorem compare_down (hp : p.block = some b) (hq : q.block = some b) (hA : 0 < A)
    (ap : Aligned A p) (aq : Aligned A q) :
    FTotalTriple (known b A ⋆ FAssn.up (pts p 4 x) ⋆ FAssn.up (pts q 4 y))
      (zigc_c_stdlib_qsort__struct_1_wrap p q (some ⟨some 2, 0⟩))
      (fun r => ⟪r = order y x⟫ ⋆ (known b A ⋆ FAssn.up (pts p 4 x) ⋆ FAssn.up (pts q 4 y))) := by
  unfold zigc_c_stdlib_qsort__struct_1_wrap
  fsym

end ExternAbi.Order.Proofs
