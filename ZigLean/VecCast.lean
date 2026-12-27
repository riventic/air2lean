import ZigLean.VecMem
import ZigLean.ReprCast
import ZigLean.BitCast

/-!
# Zig ≤0.16 `@bitCast` with a vector side (proof-only, L09)

Up to Zig 0.16.0 a `@bitCast` reinterprets memory (`Zig.reprCast`, `docs/aggregate-casts.md`).
A vector's memory image is the integer of its lane bits (`Vec.packedEnc`: lane `i` at bits
`[i * w, (i + 1) * w)`), so a cast between `@Vector(n, uW)` and the integer of its `n * W` bits
is that integer, for every lane width, whole-byte or not (the LLVM backend's `bitcast`, which
`Check.lean` admits through `modelLayout`). `[n]T` ↔ `@Vector(n, T)` is translated lane-wise
(`Air2Lean/Check.lean`'s `vectorLaneCast?`), not through these lemmas.

* `reprCast_vec_int`: vector → integer is `Vec.packBits`.
* `reprCast_array_int`: array → integer, both without padding, is Zig 0.17's `BitCast.ofLanes`.
* `reprCast_int_array`: integer → array, the same way back (`BitCast.toLanes`).
* `reprCast_int_vec`: integer → vector splits the integer into lanes (`laneOf`).
* `reprCast_int_vec_int`: the round trip integer → vector → integer is the identity.
-/

namespace Zig

private theorem extract_padTo_padTo (a b : Nat) (xs : Array Byte) :
    (padTo a (padTo b xs)).extract 0 xs.size = xs := by
  simp [padTo, Array.extract_append]

theorem reprCast_vec_int {n w : Nat} (v : Vec (BitVec w) n) :
    reprCast (BitVec (n * w)) v = pure (v.packBits w id) := by
  unfold reprCast
  apply intOfBytes_of_extract
  have hs : (intBytes (v.packBits w id)).size = (n * w + 7) / 8 := by simp [intBytes]
  rw [← hs]
  exact extract_padTo_padTo _ _ _

theorem reprCast_int_vec {n w : Nat} (x : BitVec (n * w)) :
    reprCast (Vec (BitVec w) n) x = pure ⟨Vector.ofFn fun i => laneOf w x.toNat i⟩ := by
  unfold reprCast
  have hs : (intBytes x).size = (n * w + 7) / 8 := by simp [intBytes]
  have hx : intOfBytes (n * w) (padTo (packedVecLayout n w) (padTo (intSize (n * w)) (intBytes x))) =
      pure x := by
    apply intOfBytes_of_extract
    rw [← hs]
    exact extract_padTo_padTo _ _ _
  simp only [Enc.decode, Enc.size, Enc.encode, hx]
  rfl

/-- Splitting `x < 2 ^ (n * w)` into `n` lanes and packing them again gives `x`. -/
theorem packLanes_range_laneOf (w : Nat) :
    ∀ (n x : Nat), x < 2 ^ (n * w) → packLanes ((List.range n).map (laneOf w x)) = x
  | 0, x, h => by simp at h; simp [packLanes, h]
  | n + 1, x, h => by
    have hlane : ∀ i, laneOf w x (i + 1) = laneOf w (x >>> w) i := by
      intro i
      simp only [laneOf]
      rw [Nat.succ_mul, Nat.add_comm (i * w) w, Nat.shiftRight_add]
    have hrest : x >>> w < 2 ^ (n * w) := by
      rw [Nat.shiftRight_eq_div_pow]
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add, Nat.add_comm, ← Nat.succ_mul]; exact h
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [packLanes, Function.comp_def, hlane]
    rw [packLanes_range_laneOf w n (x >>> w) hrest]
    simp only [laneOf, Nat.zero_mul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.pow_zero, Nat.div_one]
    exact Nat.mod_add_div x (2 ^ w)

/-- `@bitCast(@as(@Vector(n, uW), @bitCast(x)))` is `x`. -/
theorem reprCast_int_vec_int {n w : Nat} (x : BitVec (n * w)) :
    (reprCast (Vec (BitVec w) n) x >>= reprCast (BitVec (n * w))) = pure x := by
  rw [reprCast_int_vec, pure_bind, reprCast_vec_int]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [Vec.packBits_toNat]
  have hl : (Vector.ofFn fun i : Fin n => laneOf w x.toNat i).toList.map id =
      (List.range n).map (laneOf w x.toNat) := by
    apply List.ext_getElem <;> simp
  rw [hl]
  exact packLanes_range_laneOf w n x.toNat x.isLt

/-- **Array → integer** where neither has padding: the integer that Zig 0.17's `@bitCast` gives. A proof
about the 0.17 translation then holds for the ≤0.16 one. -/
theorem reprCast_array_int (k n : Nat) (hsize : intSize (8 * k) = k) (hint : intSize (n * (8 * k)) = n * k)
    (v : Vector (BitVec (8 * k)) n) : reprCast (BitVec (n * (8 * k))) v = pure (BitCast.ofLanes v) :=
  have := lawfulEnc_bitVec (n * (8 * k))
  reprCast_of_encode_eq (BitCast.encode_ofLanes_eq_encode_array k n hsize hint v)

/-- **Integer → array**, the same way back (`BitCast.toLanes`). -/
theorem reprCast_int_array (k n : Nat) (hsize : intSize (8 * k) = k) (hint : intSize (n * (8 * k)) = n * k)
    (x : BitVec (n * (8 * k))) : reprCast (Vector (BitVec (8 * k)) n) x = pure (BitCast.toLanes x) :=
  have := lawfulEnc_bitVec (8 * k)
  have := lawfulEnc_vector (α := BitVec (8 * k)) n
  reprCast_of_encode_eq (by rw [← BitCast.encode_ofLanes_eq_encode_array k n hsize hint, BitCast.ofLanes_toLanes])

/-! **A word and its bytes** (`std.mem.readInt`, `writeInt`), at every width of an integer without padding: the walks
read the ≤0.16 cast as the 0.17 one (`fsym_norm`), and so does the invariant generator (`Air2Lean/InvGenValue.lean`). -/

@[fsym_norm] theorem reprCast_bytes_16 (v : Vector (BitVec 8) 2) : reprCast (BitVec 16) v = pure (BitCast.ofLanes v) :=
  reprCast_array_int 1 2 rfl rfl v
@[fsym_norm] theorem reprCast_bytes_32 (v : Vector (BitVec 8) 4) : reprCast (BitVec 32) v = pure (BitCast.ofLanes v) :=
  reprCast_array_int 1 4 rfl rfl v
@[fsym_norm] theorem reprCast_bytes_64 (v : Vector (BitVec 8) 8) : reprCast (BitVec 64) v = pure (BitCast.ofLanes v) :=
  reprCast_array_int 1 8 rfl rfl v
@[fsym_norm] theorem reprCast_bytes_128 (v : Vector (BitVec 8) 16) : reprCast (BitVec 128) v = pure (BitCast.ofLanes v) :=
  reprCast_array_int 1 16 rfl rfl v
@[fsym_norm] theorem reprCast_16_bytes (x : BitVec 16) : reprCast (Vector (BitVec 8) 2) x = pure (BitCast.toLanes x) :=
  reprCast_int_array 1 2 rfl rfl x
@[fsym_norm] theorem reprCast_32_bytes (x : BitVec 32) : reprCast (Vector (BitVec 8) 4) x = pure (BitCast.toLanes x) :=
  reprCast_int_array 1 4 rfl rfl x
@[fsym_norm] theorem reprCast_64_bytes (x : BitVec 64) : reprCast (Vector (BitVec 8) 8) x = pure (BitCast.toLanes x) :=
  reprCast_int_array 1 8 rfl rfl x
@[fsym_norm] theorem reprCast_128_bytes (x : BitVec 128) : reprCast (Vector (BitVec 8) 16) x = pure (BitCast.toLanes x) :=
  reprCast_int_array 1 16 rfl rfl x

end Zig
