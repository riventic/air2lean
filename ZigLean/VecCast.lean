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

/-! **An integer and its lanes** (`std.mem.readInt`, `writeInt`): the walks read the ≤0.16 cast between an integer and
an array of integers, neither with padding, as the 0.17 one (`fsym_norm`), and so does the invariant generator
(`Air2Lean/InvGenValue.lean`). -/

open Lean Meta in
/-- `e`, a `reprCast` between an array of `n` integers of `8 * k` bits and an integer, where neither has padding: the
command `pure v` that it is, with the proof (`reprCast_array_int`, `reprCast_int_array`). The widths are computed, and the
two size hypotheses hold by `rfl`; `none` for any other term, and where a side has padding. -/
def reprCastLanes? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOfArity ``Zig.reprCast 5 do return none
  let width? (ty : Expr) : MetaM (Option Nat) := do
    let ty ← whnfR ty
    unless ty.isAppOfArity ``BitVec 1 do return none
    getNatValue? (← instantiateMVars ty.appArg!)
  let lanes? (ty : Expr) : MetaM (Option (Nat × Nat)) := do
    let ty ← whnfR ty
    unless ty.isAppOfArity ``Vector 2 do return none
    let some w ← width? (ty.getArg! 0) | return none
    let some n ← getNatValue? (← instantiateMVars (ty.getArg! 1)) | return none
    return some (w, n)
  let (β, α, x) := (e.getArg! 0, e.getArg! 1, e.getArg! 4)
  let (w, n, m, lanes, lemma) ← match ← lanes? α, ← width? β with
    | some (w, n), some m => pure (w, n, m, ``BitCast.ofLanes, ``reprCast_array_int)
    | _, _ => match ← lanes? β, ← width? α with
      | some (w, n), some m => pure (w, n, m, ``BitCast.toLanes, ``reprCast_int_array)
      | _, _ => return none
  let k := w / 8
  unless w == 8 * k && m == n * w && intSize w == k && intSize m == n * k do return none
  let ty ← inferType e
  let rhs ← mkAppOptM ``Pure.pure #[ty.appFn!, none, β, mkApp3 (mkConst lanes) (mkNatLit w) (mkNatLit n) x]
  let eq ← mkEq e rhs
  let proof := mkAppN (mkConst lemma) #[mkNatLit k, mkNatLit n, ← mkEqRefl (mkNatLit k), ← mkEqRefl (mkNatLit (n * k)), x]
  -- (an encoding that is not the types' own is no such cast)
  unless ← withNewMCtxDepth (isDefEq (← inferType proof) eq) do return none
  return some (rhs, ← mkExpectedTypeHint proof eq)

open Lean Meta Simp in
/-- A ≤0.16 cast between an integer and its lanes is the 0.17 one (`reprCastLanes?`). -/
simproc [fsym_norm] reprCastLanes (Zig.reprCast _ _) := fun e => do
  let some (rhs, proof) ← reprCastLanes? e | return .continue
  return .visit { expr := rhs, proof? := some proof }

end Zig
