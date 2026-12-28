import Air2Lean.CertPacked

/-!
# `==` of packed structs in certificates

The interpreter compares two packed structs by the bits of their dictionary (`packedEq`), and so does the generated
code where bits can be undetermined (`packedEq_via`). Where every bit is determined it compares the structures
(`packedEq_det`): their bits give the value back (`PackedDict.Reads`), so equal bits are equal values.
-/

namespace Air2Lean.Sem

open Zig (Result Packed)

/-- The bits of a value of `d` give it back. -/
def PackedDict.Reads (d : PackedDict) : Prop := ∀ v, d.ok v = true → d.inst.ofBits (d.inst.toBits v) = v

/-- `PackedDict.Reads` of each field. -/
inductive ReadsAll : List PackedDict → Prop
  | nil : ReadsAll []
  | cons {d : PackedDict} {ds : List PackedDict} : d.Reads → ReadsAll ds → ReadsAll (d :: ds)

namespace Cert

theorem reads_int (s : Bool) (w : Nat) : (intPacked s w).Reads := by
  intro v h
  cases v with
  | int s' w' x =>
    simp only [intPacked, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact congrArg (Value.int s' w') (dif_pos rfl)
  | _ => cases (h : false = true)

theorem reads_bool : boolPacked.Reads := by
  intro v h
  cases v with
  | bool b => cases b <;> rfl
  | _ => cases (h : false = true)

theorem reads_enum (s : Bool) (w : Nat) (ex : Bool) (fields : Array (String × Int)) :
    (enumPacked s w ex fields).Reads := by
  intro v h
  cases v with
  | int s' w' x =>
    have h' : (s' == s && w' == w && (!ex || (Value.int s' w' x).named fields)) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    obtain ⟨⟨rfl, rfl⟩, _⟩ := h'
    exact congrArg (Value.int s' w') (dif_pos rfl)
  | _ => cases (h : false = true)

/-! ## The fields of a packed struct -/

private abbrev bitsOf (d : PackedDict) (x : Value) : BitVec d.bits := @Packed.toBits Value d.bits d.inst x

private theorem foldParts_cons {N : Nat} (d : PackedDict) (ds : List PackedDict) (v : Value) (vs : List Value) (o : Nat)
    (acc : BitVec N) : foldParts N (packedOffsets (d :: ds) o) bitsOf (v :: vs) acc =
      foldParts N (packedOffsets ds (o + d.bits)) bitsOf vs (acc ||| (bitsOf d v).setWidth N <<< o) := rfl

/-- The fields from the bit `o` on leave the bits before it. -/
private theorem foldParts_low {N : Nat} : ∀ (ds : List PackedDict) (vs : List Value) (o : Nat) (acc : BitVec N)
    (j : Nat), j < o → (foldParts N (packedOffsets ds o) bitsOf vs acc).getLsbD j = acc.getLsbD j
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | d :: ds, v :: vs, o, acc, j, h => by
    rw [foldParts_cons, foldParts_low ds vs (o + d.bits) _ j (by omega), BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    simp [h]

/-- Each field, read at its first bit, is the value whose bits were put there. -/
private theorem foldParts_get {N : Nat} : ∀ {ds : List PackedDict} (_ : ReadsAll ds) (vs : List Value) (o : Nat)
    (acc : BitVec N), vs.length = ds.length → o + (ds.map (·.bits)).sum ≤ N →
    (∀ j, o ≤ j → acc.getLsbD j = false) → ((ds.zip vs).all fun (d, x) => d.ok x) = true →
    ((packedOffsets ds o).map fun (d, k) =>
      @Packed.get Value d.bits N d.inst (foldParts N (packedOffsets ds o) bitsOf vs acc) k) = vs
  | _, .nil, [], _, _, _, _, _, _ => rfl
  | _, .nil, _ :: _, _, _, h, _, _, _ => nomatch h
  | _, .cons _ _, [], _, _, h, _, _, _ => nomatch h
  | _, .cons (d := d) (ds := ds) hr hrs, v :: vs, o, acc, hl, hN, hacc, hok => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hok
    simp only [List.map_cons, List.sum_cons] at hN
    have hnext : ∀ j, o + d.bits ≤ j → (acc ||| (bitsOf d v).setWidth N <<< o).getLsbD j = false := by
      intro j hj
      rw [BitVec.getLsbD_or, hacc j (by omega), BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_of_ge (bitsOf d v) (j - o) (by omega)]
      simp
    have hbits : BitVec.extractLsb' o d.bits (foldParts N (packedOffsets ds (o + d.bits)) bitsOf vs
        (acc ||| (bitsOf d v).setWidth N <<< o)) = bitsOf d v := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      have h1 : o + k < N := by omega
      have h2 : k < N := by omega
      rw [BitVec.getLsbD_extractLsb', foldParts_low _ _ _ _ _ (by omega), BitVec.getLsbD_or, hacc (o + k) (by omega),
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
      simp [hk, h1, h2]
    rw [foldParts_cons]
    refine congr (congrArg List.cons ?_)
      (foldParts_get hrs vs (o + d.bits) _ (Nat.succ.inj hl) (by omega) hnext hok.2)
    exact (congrArg d.inst.ofBits hbits).trans (hr v hok.1)

theorem reads_struct {ds : List PackedDict} (h : ReadsAll ds) : (structPacked ds).Reads := by
  intro v hv
  replace hv : (match v.items? with
    | some xs => xs.length == ds.length && (ds.zip xs).all fun (d, x) => d.ok x
    | none => false) = true := hv
  cases hi : v.items? with
  | none => rw [hi] at hv; cases hv
  | some vs =>
    rw [hi] at hv
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    obtain rfl := ofList_of_items? hi
    have hb : (structPacked ds).inst.toBits (.ofList vs) =
        foldParts (structPacked ds).bits (packedOffsets ds 0) bitsOf vs 0 := by
      show ((List.map _ (List.zip _ ((Value.ofList vs).items?.getD []))).foldl _ _) = _
      rw [Value.items?_ofList]; rfl
    rw [hb]
    exact congrArg Value.ofList (foldParts_get h vs 0 0 hv.1 (by simp) (by simp) hv.2)

/-! ## The generated comparisons -/

variable {E : Type} {d : PackedDict} {i : Packed E d.bits} {enc : E → Value} {dec : Value → E} {w w' : Value}

/-- With bits that can be undetermined: `Zig.Packed.eq?`. -/
theorem packedEq_via (h : PackedVia d i enc) (hw : Encodes enc dec w) (hw' : Encodes enc dec w') :
    packedEq d w w' = @Packed.eq? E d.bits i (dec w) (dec w') := by
  have e : enc (dec w) = w := hw
  have e' : enc (dec w') = w' := hw'
  clear hw hw'
  generalize dec w = a at e ⊢
  generalize dec w' = a' at e' ⊢
  subst e e'
  simp only [packedEq, h.ok, Bool.and_self, ↓reduceIte, Packed.eq?, Packed.toBits?, Packed.defBits?, h.mask, h.toBits]

/-- Without: the derived equality of the structure. -/
theorem packedEq_det [DecidableEq E] (h : PackedVia d i enc) (hr : d.Reads) (hm : ∀ a, i.mask a = BitVec.allOnes d.bits)
    (hw : Encodes enc dec w) (hw' : Encodes enc dec w') : packedEq d w w' = pure (dec w == dec w') := by
  rw [packedEq_via h hw hw', @Packed.eq?_of_mask E d.bits i _ _ (hm _) (hm _)]
  refine congrArg pure ?_
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  refine ⟨fun e => ?_, fun e => congrArg i.toBits e⟩
  have hb : d.inst.toBits (enc (dec w)) = d.inst.toBits (enc (dec w')) :=
    (h.toBits _).trans (e.trans (h.toBits _).symm)
  have he : enc (dec w) = enc (dec w') :=
    (hr _ (h.ok _)).symm.trans ((congrArg d.inst.ofBits hb).trans (hr _ (h.ok _)))
  exact congrArg dec ((show enc (dec w) = w from hw).symm.trans (he.trans hw'))

/-- The generated `!=` of two structures. -/
theorem not_beq [BEq E] (a b : E) : (!(a == b)) = (a != b) := rfl

end Cert

end Air2Lean.Sem
