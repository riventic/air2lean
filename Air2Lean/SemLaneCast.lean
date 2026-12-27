import Air2Lean.SemArray
import Air2Lean.SemVec

/-!
# Casts between an array and a vector of its items, in certificates

`array_to_vector`, and the `bitcast`s between `[n]T` and `@Vector(n, T)` of Zig 0.16.0 and before (`Sem.laneCast`): lane
`i` is item `i`, and a sentinel of the array is no lane. One rule per direction, for every item type and count.
-/

namespace Air2Lean.Sem

open Zig

namespace Cert

variable {f : Func} {s t c : TyId} {n : Nat} {α : Type} (enc : α → Value)

theorem laneCast_arr (hs : tyOf f s = .array n c false) (ht : tyOf f t = .vector n c) (hc : vecLane f c = true)
    (v : Vector α n) : laneCast f s t (.ofArr enc v) = pure (.ofVec enc ⟨v⟩) := by
  have hi := items?_ofArr enc v
  simp only [laneCast, hs, ht, hc, and_self, ↓reduceIte, Value.lanes, hi, List.length_map, Vector.length_toList,
    Bool.false_eq_true, Nat.add_zero, pure_bind, Value.ofVec]
  rw [List.take_of_length_le (by simp)]

/-- The items before the sentinel. -/
theorem laneCast_sentinel (hs : tyOf f s = .array n c true) (ht : tyOf f t = .vector n c) (hc : vecLane f c = true)
    (v : Vector α (n + 1)) : laneCast f s t (.ofArr enc v) = pure (.ofVec enc ⟨v.pop⟩) := by
  have hi := items?_ofArr enc v
  simp only [laneCast, hs, ht, hc, and_self, ↓reduceIte, Value.lanes, hi, List.length_map, Vector.length_toList,
    pure_bind, Value.ofVec]
  congr 2
  rw [← List.map_take]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

theorem laneCast_vec (hs : tyOf f s = .vector n c) (ht : tyOf f t = .array n c false) (hc : vecLane f c = true)
    (v : Vec α n) : laneCast f s t (.ofVec enc v) = pure (.ofArr enc v.lanes) := by
  simp only [laneCast, hs, ht, hc, and_self, ↓reduceIte, lanes_ofVec, pure_bind, Value.ofArr]

@[air_sem] theorem vec_eta (v : Vec α n) : (⟨v.lanes⟩ : Vec α n) = v := rfl

end Cert

end Air2Lean.Sem
