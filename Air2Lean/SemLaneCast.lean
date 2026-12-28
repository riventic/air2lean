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

/-- Types with different heads are not the same. -/
theorem sameTyUpToIds_head {L : Type} [BEq L] {types : Array Ty} {layouts : Array L} {a b : TyId} {x y : Ty}
    (hab : a ≠ b) (ha : types[a]? = some x) (hb : types[b]? = some y) (h : (x.head == y.head) = false) (k : Nat) :
    sameTyUpToIds types layouts a b (k + 1) = false := by
  simp [sameTyUpToIds, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range'_succ, hab, ha, hb, h]

/-- A cast between an array and a vector is no coercion in memory, which a `bitcast` asks first. -/
theorem coerces_arr {d : TyId} {m : Nat} {z : Bool} (hs : f.types[s]? = some (.array n c z))
    (ht : f.types[t]? = some (.vector m d)) : coerces f s t = false := by
  have hne : s ≠ t := by rintro rfl; rw [hs] at ht; cases ht
  have h : coercesIn f.noBody (f.types.size + 1) s t = false := by
    simp only [coercesIn, noBody_types, noBody_layouts, sameTyUpToIds_head hne hs ht rfl 4095, hs, ht, Bool.false_or]
    split
    · simp
    · rfl
  simp only [coerces, h, Bool.and_false]

theorem coerces_vec (hs : f.types[s]? = some (.vector n c)) : coerces f s t = false := by
  simp only [coerces, hs, Bool.false_and]

@[air_sem] theorem vec_eta (v : Vec α n) : (⟨v.lanes⟩ : Vec α n) = v := rfl

end Cert

end Air2Lean.Sem
