import ZigLean.Sep.Full.AutoAll
import CPtrArith.Gen

/-!
# C pointer arithmetic, proved by `fsym` (X01, `docs/c-frontend.md`)

The functions of `cursor.c` through `zig translate-c`: an index before the pointer (`p[-1]`), an
index of either sign (`p[d]`) and a pointer difference (`q - p`). Each statement is about a pointer
into an owned array, at any item, and each proof is `fsym` alone. The item `d` items away is
`k + d` in the integers (`Zig.Ptr.elemSigned`): the precondition `0 ≤ k + d < vs.length` is C's
rule that the pointer stays in the array.

`known b A` with `0 < A` is what a null test of a C pointer reads (the engine-ledger row
`alloc-addr-nonzero`).
-/

namespace CPtrArith

open Zig Zig.Full Zig.Full.FAssn

variable {v : Ptr} {b A : Nat} {vs : List (BitVec 32)}

/-- `item_at(p, d)` for `p = v + k` reads item `k + d`, for `d` of either sign. -/
theorem item_at_spec {k : Nat} {d : BitVec 64} (h0 : 0 ≤ (k : Int) + d.toInt)
    (hk : (k : Int) + d.toInt < vs.length) :
    FTotalTriple (up (arr v vs)) (item_at (v.add (4 * k)) d)
      (fun r => ⟪r = vs[((k : Int) + d.toInt).toNat]⟫ ⋆ up (arr v vs)) := by
  unfold item_at
  fsym

/-- `swap_prev(v + k)` exchanges the items `k` and `k - 1`. -/
theorem swap_prev_spec {k : Nat} (hb : v.block = some b) (hA : 0 < A) (h0 : 0 < k)
    (hk : k < vs.length) :
    FTotalTriple (known b A ⋆ up (arr v vs)) (swap_prev (v.add (4 * k)))
      (fun _ => known b A ⋆ up (arr v ((vs.set (k - 1) vs[k]).set k vs[k - 1]))) := by
  unfold swap_prev
  fsym

/-- `span(v + i, v + j)` is `j - i`, for `i` and `j` in either order, one past the end included. -/
theorem span_spec {i j : Nat} (hb : v.block = some b) (hi : i ≤ vs.length) (hj : j ≤ vs.length)
    (hsz : 4 * vs.length < 2 ^ 63) :
    FTotalTriple (known b A ⋆ up (arr v vs)) (span (v.add (4 * i)) (v.add (4 * j)))
      (fun r => ⟪r.toInt = (j : Int) - i⟫ ⋆ (known b A ⋆ up (arr v vs))) := by
  unfold span
  fsym

end CPtrArith
