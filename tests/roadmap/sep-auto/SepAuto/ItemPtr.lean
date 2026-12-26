import ZigLean.Sep.Fsym.AutoAll

/-!
# Item pointers however they were computed (`docs/proof-automation.md`)

A moving pointer, an index before it and a C pointer's signed index (`Ptr.elemSigned`) are items of
the owned array by their offset (`FTotalTriple.arr_loadAt`/`arr_storeAt`), at every index width and
item size. The items `vs[i]` and `vs[j]` of equal indices are equal although their bounds are other
proofs (`congrArgs`). A run of `n` items loads as one `[n]T` (`FTotalTriple.arr_loadVecAt`).
-/

namespace SepAuto.ItemPtr

open Zig Zig.FAssn

variable {p : Ptr} {b A : Nat}

/-- The item before a moving pointer, 32-bit index (wasm32), 8-byte items. -/
theorem load_before {vs : List (BitVec 64)} {k : Nat} (h0 : 0 < k) (hk : k < vs.length) :
    FTotalTriple (up (arr p vs))
      (Zig.load (BitVec 64) 8 ((p.add (8 * k)).elemSigned 8 (4294967295 : BitVec 32)))
      (fun r => ⟪r = vs[k - 1]⟫ ⋆ up (arr p vs)) := by
  fsym

/-- The items before and after a moving pointer by `ptr_sub`, unsigned and signed. -/
theorem store_around {vs : List (BitVec 16)} {k : Nat} (h0 : 0 < k) (hk : k + 1 < vs.length) :
    FTotalTriple (up (arr p vs))
      (do let x ← Zig.load (BitVec 16) 2 ((p.add (2 * k)).elemSub 2 (1 : BitVec 64))
          Zig.store 2 ((p.add (2 * k)).elemSubSigned 2 (4294967295 : BitVec 32)) x)
      (fun _ => up (arr p (vs.set (k + 1) vs[k - 1]))) := by
  fsym

/-- Four items as one `[4]T` from a moving pointer (`buf[k..][0..4].*`); the array stays whole. -/
theorem load_vector {vs : List (BitVec 16)} {k : Nat} (hk : k + 4 ≤ vs.length) :
    FTotalTriple (up (arr p vs)) (Zig.load (Vector (BitVec 16) 4) 2 (p.add (2 * k)))
      (fun v => ⟪v = itemsAt vs k 4 hk⟫ ⋆ up (arr p vs)) := by
  fsym

/-- Forming the pointer one past the end, by a signed offset. -/
theorem project_end {vs : List (BitVec 32)} {k : Nat} {i : BitVec 64} (hb : p.block = some b)
    (hi : (k : Int) + i.toInt = vs.length) (hk : k < vs.length) :
    FTotalTriple (known b A ⋆ up (arr p vs)) (Zig.ptrProject (p.add (4 * k)) (·.elemSigned 4 i))
      (fun r => ⟪r.off = p.off + 4 * vs.length⟫ ⋆ (known b A ⋆ up (arr p vs))) := by
  fsym

/-- Items of equal indices, the bounds other proofs. -/
theorem items_eq {vs : List (BitVec 32)} {i j k : Nat} (hi : i < vs.length) (hj : j + k < vs.length)
    (h : i = k + j) : vs[i] = vs[j + k] := by
  fsym_arith

/-- The same in an owned array. -/
theorem owned_items_eq {vs : List (BitVec 32)} {i j k : Nat} (hi : i < vs.length)
    (hj : j + k < vs.length) (h : i = k + j) :
    EUpd (up (arr p (vs.set 0 vs[i]))) (up (arr p (vs.set 0 vs[j + k]))) := by
  fsym_entail

include p in
set_option linter.unusedVariables false in
/-- Rejected: a run of items that ends past the array. -/
example {vs : List (BitVec 16)} {k : Nat} (hk : k + 3 ≤ vs.length) : True := by
  fail_if_success
    have : FTotalTriple (up (arr p vs)) (Zig.load (Vector (BitVec 16) 4) 2 (p.add (2 * k)))
        (fun _ => up (arr p vs)) := by fsym; done
  trivial

include p in
set_option linter.unusedVariables false in
/-- Rejected: the item before the first one. -/
example {vs : List (BitVec 64)} (hk : 0 < vs.length) : True := by
  fail_if_success
    have : FTotalTriple (up (arr p vs))
        (Zig.load (BitVec 64) 8 (p.elemSigned 8 (4294967295 : BitVec 32)))
        (fun _ => up (arr p vs)) := by fsym; done
  trivial

include p in
set_option linter.unusedVariables false in
/-- Rejected: a pointer between two items. -/
example {vs : List (BitVec 64)} {k : Nat} (hk : k + 1 < vs.length) : True := by
  fail_if_success
    have : FTotalTriple (up (arr p vs)) (Zig.load (BitVec 64) 8 (p.add (8 * k + 4)))
        (fun _ => up (arr p vs)) := by fsym; done
  trivial

set_option linter.unusedVariables false in
/-- Rejected: another item. -/
example {vs : List (BitVec 32)} {i j : Nat} (hi : i < vs.length) (hj : j + 1 < vs.length)
    (h : i = j) : True := by
  fail_if_success
    have : vs[i] = vs[j + 1] := by fsym_arith; done
  trivial

end SepAuto.ItemPtr
