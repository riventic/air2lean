import Air2Lean.CertPackedCast
import Air2Lean.SemArray
import Air2Lean.SemVec

/-!
# `@bitCast` of arrays and vectors through their logical bits, in certificates

Zig 0.17's `@bitCast` of an array or a vector goes through the bits of its items, item 0 lowest. The interpreter has
them as the packed struct of `n` equal fields (`structPacked`), the generated code as `Zig.BitCast.ofLanes` and
`toLanes` (the instances of `ZigLean/PackedRepr.lean`). `PackedLaw.arr` and `PackedLaw.vec` relate the two for every
count and every item type with a relation, at any nesting. The lemmas `bits_…` and `make_…` say which text of the
translator (`FCtx.logicalBitCastExpr?`) each side of a generated cast is, and `cast_both` joins two of them.
-/

namespace Air2Lean.Sem

open Zig (Result Packed Vec)
open Zig.BitCast (packNat ofLanes toLanes ofBools toBools)

namespace Cert

/-! ## The bits of `n` equal fields -/

/-- The first bits of `n` equal fields. -/
theorem packedOffsets_replicate (d : PackedDict) : ∀ (n o : Nat),
    packedOffsets (List.replicate n d) o = (List.range n).map fun i => (d, o + d.bits * i)
  | 0, _ => rfl
  | n + 1, o => by
    simp only [List.replicate_succ, packedOffsets, packedOffsets_replicate d n, List.range_succ_eq_map, List.map_cons,
      Nat.mul_zero, Nat.add_zero, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Nat.mul_succ, Prod.mk.injEq, true_and]
    omega

theorem bits_replicate (d : PackedDict) (n : Nat) : (structPacked (List.replicate n d)).bits = n * d.bits := by
  show ((List.replicate n d).map (·.bits)).sum = _
  simp

private theorem ofNat_lane (N w o x P : Nat) (hx : x < 2 ^ w) :
    BitVec.ofNat N (x + 2 ^ w * P) <<< o = (BitVec.ofNat N x <<< o) ||| (BitVec.ofNat N P <<< (o + w)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.add_comm x,
    Nat.testBit_two_pow_mul_add _ hx, hk, decide_true, Bool.true_and]
  by_cases h1 : k < o
  · simp [h1, show k < o + w by omega]
  · by_cases h2 : k - o < w
    · simp [h1, h2, show k < o + w by omega]
    · have h3 : x.testBit (k - o) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, h2, h3, show ¬ k < o + w by omega, show k - o < N by omega, show k - (o + w) < N by omega,
        show k - o - w = k - (o + w) by omega]

/-- The items' bits joined one by one are the lanes' bits as one number. -/
theorem foldParts_replicate {N : Nat} (d : PackedDict) (part : (d : PackedDict) → Value → BitVec d.bits) :
    ∀ (vs : List Value) (o : Nat) (acc : BitVec N),
      foldParts N (packedOffsets (List.replicate vs.length d) o) part vs acc =
        acc ||| (BitVec.ofNat N (packNat d.bits (vs.map fun v => (part d v).toNat)) <<< o)
  | [], o, acc => by simp [foldParts, packNat, packedOffsets]
  | v :: vs, o, acc => by
    have ih := foldParts_replicate d part vs (o + d.bits) (acc ||| ((part d v).setWidth N <<< o))
    simp only [foldParts, List.length_cons, List.replicate_succ, packedOffsets, List.zip_cons_cons, List.map_cons,
      List.foldl_cons] at ih ⊢
    rw [ih, BitVec.or_assoc, packNat, ofNat_lane _ _ _ _ _ (part d v).isLt]
    congr 2
    exact congrArg (fun y : BitVec N => y <<< o) (BitVec.ofNat_toNat N (part d v)).symm

/-- The bits of a field of `n` equal ones are the lane's. -/
theorem lane_extract {n w N : Nat} (hN : N = n * w) (b : BitVec N) (i : Nat) (hi : i < n) :
    (toLanes (n := n) (w := w) (b.cast hN))[i] = b.extractLsb' (0 + w * i) w := by
  apply BitVec.eq_of_toNat_eq
  simp [toLanes, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

/-- Lanes of ones are ones. -/
theorem ofLanes_ones {n w : Nat} (v : Vector (BitVec w) n) (h : ∀ i (hi : i < n), v[i] = BitVec.allOnes w) :
    ofLanes v = BitVec.allOnes (n * w) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hw : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  have hi : k / w < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hj := Nat.mod_lt k hw
  have := Zig.BitCast.getLsbD_ofLanes v (k / w) (k % w) hi hj
  rw [Nat.div_add_mod] at this
  rw [this, h _ hi]
  simp [hj, hk]

/-! ## The relation of an array and of a vector -/

section
variable {E : Type} {d : PackedDict} {i : Packed E d.bits} {enc : E → Value} {dec : Value → E} {n : Nat}

/-- The instance of an array, at the interpreter's way to write the number of its bits. -/
@[instance_reducible] def arrInst (n : Nat) (i : Packed E d.bits) :
    Packed (Vector E n) (structPacked (List.replicate n d)).bits :=
  (bits_replicate d n).symm ▸ (inferInstance : Packed (Vector E n) (n * d.bits))

/-- The same for a vector. -/
@[instance_reducible] def vecInst (n : Nat) (i : Packed E d.bits) :
    Packed (Vec E n) (structPacked (List.replicate n d)).bits :=
  (bits_replicate d n).symm ▸ (inferInstance : Packed (Vec E n) (n * d.bits))

private theorem inst_cast {A : Type} {N M : Nat} (h : M = N) (j : Packed A M) :
    (∀ a, (h ▸ j : Packed A N).toBits a = (j.toBits a).cast h) ∧
      (∀ a, (h ▸ j : Packed A N).mask a = (j.mask a).cast h) ∧
      (∀ b, (h ▸ j : Packed A N).valid b = j.valid (b.cast h.symm)) ∧
      ∀ b, (h ▸ j : Packed A N).ofBits b = j.ofBits (b.cast h.symm) := by
  subst h
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem fold_lanes (part : (d : PackedDict) → Value → BitVec d.bits) (g : E → BitVec d.bits)
    (hg : ∀ a, part d (enc a) = g a) (v : Vector E n) :
    partBits (structPacked (List.replicate n d)).bits (packedOffsets (List.replicate n d) 0) part (Value.ofArr enc v) =
      (ofLanes (v.map g)).cast (bits_replicate d n).symm := by
  have h := foldParts_replicate (N := (structPacked (List.replicate n d)).bits) d part (v.toList.map enc) 0 0
  simp only [List.length_map, Vector.length_toList] at h
  simp only [partBits, items?_ofArr, Option.getD_some]
  refine Eq.trans h ?_
  apply BitVec.eq_of_toNat_eq
  have hl : (v.toList.map enc).map (fun v => (part d v).toNat) = (v.map g).toList.map BitVec.toNat := by
    rw [Vector.toList_map, List.map_map, List.map_map]
    exact List.map_congr_left fun a _ => congrArg BitVec.toNat (hg a)
  rw [hl]
  simp only [BitVec.zero_or, BitVec.shiftLeft_zero, BitVec.toNat_ofNat, BitVec.toNat_cast, ofLanes, bits_replicate,
    BitVec.ofNat_eq_ofNat]

/-- An array of `n` items with a relation. `hd`: where the interpreter takes every bit as determined, the generated
instance of the item has no undetermined one. -/
theorem PackedLaw.arr (h : PackedLaw d i enc dec) (hd : d.det = true → ∀ a, i.mask a = BitVec.allOnes d.bits)
    {i' : Packed (Vector E n) (structPacked (List.replicate n d)).bits} (hi : i' = arrInst n i) :
    PackedLaw (structPacked (List.replicate n d)) i' (Value.ofArr enc) (Value.toArr n dec) := by
  subst hi
  obtain ⟨hb, hm, hv, ho⟩ := inst_cast (bits_replicate d n).symm (inferInstance : Packed (Vector E n) (n * d.bits))
  have hvalid : ∀ b, (structPacked (List.replicate n d)).inst.valid b = (arrInst n i).valid b := fun b => by
    refine Eq.trans ?_ (hv b).symm
    show ((packedOffsets (List.replicate n d) 0).all fun (d, o) => @Packed.validAt Value d.bits _ d.inst b o) =
      (toLanes (n := n) (b.cast (bits_replicate d n))).all i.valid
    rw [packedOffsets_replicate, Bool.eq_iff_iff]
    simp only [List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply, Packed.validAt, h.via.valid_eq,
      Vector.all_eq_true]
    exact forall_congr' fun k => forall_congr' fun hk => by rw [lane_extract (bits_replicate d n) b k hk]
  refine ⟨⟨fun a => ?_, fun a => ?_, fun a => ?_, fun b => ?_⟩, fun v hok => ?_, fun a => ?_⟩
  · show (match (Value.ofArr enc a).items? with
      | some xs => xs.length == (List.replicate n d).length && ((List.replicate n d).zip xs).all fun (d, x) => d.ok x
      | none => false) = true
    simp only [items?_ofArr, List.length_map, Vector.length_toList, List.length_replicate, BEq.rfl, Bool.true_and,
      List.all_eq_true]
    rintro ⟨d', x'⟩ hp
    obtain ⟨h1, h2⟩ := List.of_mem_zip hp
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 h2
    obtain rfl := (List.mem_replicate.1 h1).2
    exact h.via.ok x
  · exact (fold_lanes (fun d x => @Packed.toBits Value d.bits d.inst x) i.toBits h.via.toBits a).trans (hb a).symm
  · refine Eq.trans ?_ (hm a).symm
    have hl := fold_lanes (fun d x => @Packed.mask Value d.bits d.inst x) i.mask h.via.mask a
    show (if (List.replicate n d).all (·.det) then BitVec.allOnes (structPacked (List.replicate n d)).bits
      else partBits _ _ _ _) = _
    split
    · next hdet =>
      show _ = (ofLanes (a.map i.mask)).cast _
      rw [ofLanes_ones _ fun k hk => by
        rw [Vector.getElem_map]
        exact hd (List.all_eq_true.1 hdet d (List.mem_replicate.2 ⟨by omega, rfl⟩)) _]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_allOnes, BitVec.toNat_cast, bits_replicate]
    · exact hl
  · refine pure_or_illegal (hvalid b) fun hvb => ?_
    show Value.ofList ((packedOffsets (List.replicate n d) 0).map fun (d, o) =>
      @Packed.get Value d.bits _ d.inst b o) = _
    replace hvb : (toLanes (n := n) (b.cast (bits_replicate d n))).all i.valid = true :=
      (hv b).symm.trans ((hvalid b).symm.trans hvb)
    rw [show (arrInst n i).ofBits b = (toLanes (n := n) (b.cast (bits_replicate d n))).map i.ofBits from ho b]
    simp only [Vector.all_eq_true] at hvb
    simp only [Value.ofArr, packedOffsets_replicate, List.map_map]
    congr 1
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      have hk : k < n := by simpa using h1
      have hx := hvb k hk
      rw [lane_extract (bits_replicate d n) b k hk] at hx
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, Packed.get, Vector.getElem_toList,
        Vector.getElem_map, lane_extract (bits_replicate d n) b k hk, h.via.ofBits_eq _ hx]
  · replace hok : (match v.items? with
      | some xs => xs.length == (List.replicate n d).length && ((List.replicate n d).zip xs).all fun (d, x) => d.ok x
      | none => false) = true := hok
    cases hi : v.items? with
    | none => rw [hi] at hok; cases hok
    | some vs =>
      rw [hi] at hok
      simp only [Bool.and_eq_true, beq_iff_eq, List.length_replicate, List.all_eq_true] at hok
      obtain ⟨hn, hok⟩ := hok
      obtain rfl := ofList_of_items? hi
      simp only [Value.ofArr, Value.toArr, hi, Option.getD_some]
      congr 1
      apply List.ext_getElem
      · simp [hn]
      · intro k h1 h2
        have hz : k < ((List.replicate n d).zip vs).length := by simp [hn] at h1 ⊢; omega
        have hm := hok _ (List.getElem_mem hz)
        simp only [List.getElem_zip, List.getElem_replicate] at hm
        simpa [List.getD, h1] using h.inv _ hm
  · exact noCell_ofList fun v hv => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
      exact h.cell x

/-- A vector of `n` lanes: the array of its lanes. -/
theorem PackedLaw.vec (h : PackedLaw d i enc dec) (hd : d.det = true → ∀ a, i.mask a = BitVec.allOnes d.bits)
    {i' : Packed (Vec E n) (structPacked (List.replicate n d)).bits} (hi : i' = vecInst n i) :
    PackedLaw (structPacked (List.replicate n d)) i' (Value.ofVec enc) (Value.toVec n dec) := by
  subst hi
  have ha := h.arr (n := n) hd rfl
  obtain ⟨hb, hm, hv, ho⟩ := inst_cast (bits_replicate d n).symm (inferInstance : Packed (Vector E n) (n * d.bits))
  obtain ⟨hb', hm', hv', ho'⟩ := inst_cast (bits_replicate d n).symm (inferInstance : Packed (Vec E n) (n * d.bits))
  exact {
    via := {
      ok := fun a => ha.via.ok a.lanes
      toBits := fun a => (ha.via.toBits a.lanes).trans ((hb a.lanes).trans (hb' a).symm)
      mask := fun a => (ha.via.mask a.lanes).trans ((hm a.lanes).trans (hm' a).symm)
      ofBits := fun b => by
        refine pure_or_illegal ((ha.via.valid_eq b).trans ((hv b).trans (hv' b).symm)) fun hvb => ?_
        rw [ha.via.ofBits_eq b ((ha.via.valid_eq b).symm.trans hvb)]
        exact (congrArg (Value.ofArr enc) (ho b)).trans (congrArg (Value.ofVec enc) (ho' b)).symm }
    inv := fun v hok => ha.inv v hok
    cell := fun a => ha.cell a.lanes }

end

/-! ## The generated text of each side -/

section
variable {n w : Nat}

/-- An array has no undetermined bits if its items have none. -/
theorem mask_arr {E : Type} [Packed E w] (h : ∀ a : E, Packed.mask a = BitVec.allOnes w) (v : Vector E n) :
    Packed.mask v = BitVec.allOnes (n * w) :=
  ofLanes_ones _ fun k hk => by rw [Vector.getElem_map]; exact h _

theorem mask_vec {E : Type} [Packed E w] (h : ∀ a : E, Packed.mask a = BitVec.allOnes w) (v : Vec E n) :
    Packed.mask v = BitVec.allOnes (n * w) := mask_arr h v.lanes

private theorem map_self {α : Type} {g : α → α} (h : ∀ a, g a = a) (v : Vector α n) : v.map g = v := by
  ext k hk
  simp [h]

theorem bits_lanes (v : Vector (BitVec w) n) : Packed.toBits? v = pure (ofLanes v) :=
  (toBits?_det (mask_arr fun _ => rfl) v).trans (congrArg (pure <| ofLanes ·) (map_self (fun _ => rfl) v))

theorem bits_vlanes (v : Vec (BitVec w) n) : Packed.toBits? v = pure (ofLanes v.lanes) :=
  (toBits?_det (mask_vec fun _ => rfl) v).trans (congrArg (pure <| ofLanes ·) (map_self (fun _ => rfl) v.lanes))

private theorem ofLanes_bools (v : Vector Bool n) :
    ofLanes (v.map Packed.toBits) = (ofBools v).cast (Nat.mul_one n).symm := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hk' : k < n := by omega
  have := Zig.BitCast.getLsbD_ofLanes (v.map Packed.toBits) k 0 hk' Nat.one_pos
  rw [Nat.one_mul, Nat.add_zero] at this
  rw [this, BitVec.getLsbD_cast, Zig.BitCast.getLsbD_ofBools v k hk', Vector.getElem_map]
  cases v[k] <;> rfl

theorem bits_bools (v : Vector Bool n) : Packed.toBits? v = pure ((ofBools v).cast (Nat.mul_one n).symm) :=
  (toBits?_det (mask_arr fun _ => rfl) v).trans (congrArg pure (ofLanes_bools v))

theorem bits_vbools (v : Vec Bool n) : Packed.toBits? v = pure ((ofBools v.lanes).cast (Nat.mul_one n).symm) :=
  (toBits?_det (mask_vec fun _ => rfl) v).trans (congrArg pure (ofLanes_bools v.lanes))

private theorem ofBits?_valid {E : Type} [Packed E w] (h : ∀ b, Packed.valid (α := E) b = true) (b : BitVec w) :
    Packed.ofBits? (α := E) b = pure (Packed.ofBits b) := by simp only [Packed.ofBits?, h, ↓reduceIte]

private theorem valid_arr {E : Type} [Packed E w] (h : ∀ b, Packed.valid (α := E) b = true) (b : BitVec (n * w)) :
    Packed.valid (α := Vector E n) b = true := by
  show Vector.all _ _ = true
  simp [h]

/-- Every bit pattern is a vector of lanes of which every one is a value: a vector as a field of a packed struct. -/
theorem valid_vec {E : Type} [Packed E w] (h : ∀ b, Packed.valid (α := E) b = true) (b : BitVec (n * w)) :
    Packed.valid (α := Vec E n) b = true := valid_arr h b

theorem make_lanes (b : BitVec (n * w)) : Packed.ofBits? (α := Vector (BitVec w) n) b = pure (toLanes b) :=
  (ofBits?_valid (valid_arr fun _ => rfl) b).trans (congrArg pure (map_self (fun _ => rfl) _))

theorem make_vlanes (b : BitVec (n * w)) : Packed.ofBits? (α := Vec (BitVec w) n) b = pure ⟨toLanes b⟩ :=
  (ofBits?_valid (E := Vec (BitVec w) n) (valid_arr (E := BitVec w) fun _ => rfl) b).trans
    (congrArg (pure <| Vec.mk ·) (map_self (fun _ => rfl) _))

private theorem toLanes_bools (b : BitVec n) :
    (toLanes (n := n) (w := 1) (b.cast (Nat.mul_one n).symm)).map (Packed.ofBits (α := Bool)) = toBools b := by
  ext k hk
  simp only [Vector.getElem_map, toLanes, toBools, Vector.getElem_ofFn, BitVec.toNat_cast, Nat.one_mul]
  show (BitVec.ofNat 1 (b.toNat / 2 ^ k) == 1#1) = b.getLsbD k
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff]
  simp [← BitVec.toNat_inj]

theorem make_bools (b : BitVec n) :
    Packed.ofBits? (α := Vector Bool n) (b.cast (Nat.mul_one n).symm) = pure (toBools b) :=
  (ofBits?_valid (valid_arr fun _ => rfl) _).trans (congrArg pure (toLanes_bools b))

theorem make_vbools (b : BitVec n) :
    Packed.ofBits? (α := Vec Bool n) (b.cast (Nat.mul_one n).symm) = pure ⟨toBools b⟩ :=
  (ofBits?_valid (E := Vec Bool n) (valid_arr (E := Bool) fun _ => rfl) _).trans
    (congrArg (pure <| Vec.mk ·) (toLanes_bools b))

theorem bits_float {fmt : Zig.FloatFmt} (x : Zig.Float fmt) : Packed.toBits? x = Zig.Float.toBits? x := by
  have hw : fmt.width ≠ 0 := by cases fmt <;> decide
  simp only [Packed.toBits?, Packed.defBits?, Packed.mask, Packed.toBits, Zig.Float.detMask, Zig.Float.toBits?]
  by_cases h : x.isNaN = true <;> simp [h, hw]

/-- `StateT.run_lift`, but with a proof term. By `rfl` the kernel compares the two sides by evaluating `x`, and the bits
of a constant lane beside an unknown one are a number that it counts up to. -/
theorem run_lift {σ α : Type} (x : Result α) (s : σ) :
    (StateT.lift x : StateT σ Result α).run s = (fun a => (a, s)) <$> x := by
  rw [StateT.run_lift, bind_pure_comp]

/-- A cast by the text of its two sides. -/
theorem cast_both {A B : Type} [Packed A n] [Packed B n] {G : A → Result (BitVec n)} {F : BitVec n → Result B}
    (hG : ∀ a : A, Packed.toBits? a = G a) (hF : ∀ b, Packed.ofBits? (α := B) b = F b) (h : n = n) (a : A) :
    Packed.bitCast B a h = G a >>= F := by
  simp only [Packed.bitCast, hG, BitVec.cast_eq, hF]

/-- A cast from an integer. -/
theorem cast_make {B : Type} [Packed B n] {F : BitVec n → Result B} (hF : ∀ b, Packed.ofBits? (α := B) b = F b)
    (h : n = n) (a : BitVec n) : Packed.bitCast B a h = F a := (cast_ofDet (fun _ => rfl) h a).trans (hF a)

/-- A cast to an integer. -/
theorem cast_bits {A : Type} [Packed A n] {G : A → Result (BitVec n)} (hG : ∀ a : A, Packed.toBits? a = G a)
    (h : n = n) (a : A) : Packed.bitCast (BitVec n) a h = G a := (cast_toInt h a).trans (hG a)

end

end Cert

end Air2Lean.Sem
