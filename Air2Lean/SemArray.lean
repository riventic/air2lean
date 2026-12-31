import Air2Lean.SemStruct

/-!
# Arrays, bulk memory and slicing in certificates

The generated code holds a Zig array `[n]T` (`[n:s]T`: `n + 1` items, the sentinel last) in a `Vector T n`,
the AIR semantics (`Air2Lean/Sem.lean`) in the aggregate of its items' values. This file relates the two for
every length and every item type with an encoding (`Typed`, `Stored`):

* `Typed.array`, `Stored.array`: the values of the type and its memory dictionary, from those of the items.
* `item_ofArr`: `array_elem_val` is the generated `Zig.vindex`; `evalPure_arrayInit`: `aggregate_init`.
* `Stored.memset`: `@memset` through the interpreter's dictionary is the generated `Zig.memset`.
* `checkSliceEnd_of`, `add_ok`, `sub_ok`: the bounds check that the generated code does at a slicing, and
  Sema's check before it, which the AIR has as an instruction of its own.
-/

namespace Air2Lean.Sem

open Zig

/-! ## Values -/

/-- The value of an array whose items `enc` encodes. -/
def Value.ofArr {α : Type} {n : Nat} (enc : α → Value) (v : Vector α n) : Value :=
  .ofList (v.toList.map enc)

/-- The array of `n` items that a value holds; a missing item is that of `.void`. -/
def Value.toArr {α : Type} (n : Nat) (dec : Value → α) (v : Value) : Vector α n :=
  Vector.ofFn fun i => dec (((v.items?).getD []).getD i .void)

theorem items?_ofArr {α : Type} {n : Nat} (enc : α → Value) (v : Vector α n) :
    (Value.ofArr enc v).items? = some (v.toList.map enc) := Value.items?_ofList _

variable {f : Func} {m n : Nat} {t c : TyId} {α : Type} {enc : α → Value} {dec : Value → α}

/-- An array that is the encoding of its own decoding has `n` items, each the encoding of its own decoding. -/
theorem Typed.items_ok (hc : Typed f m c enc dec) {v : Value} (h : Value.ofArr enc (v.toArr n dec) = v) :
    (v.hasCount n && (v.items?.getD []).all fun x => valOkIn f m c x) = true := by
  have hi : v.items? = some ((v.toArr n dec).toList.map enc) := by
    conv => lhs; rw [← h]
    exact items?_ofArr _ _
  generalize hw : v.toArr n dec = w at hi
  simp only [Value.hasCount, hi, Option.map_some, List.length_map, Vector.length_toList, BEq.rfl, Bool.true_and,
    Option.getD_some, List.all_eq_true]
  intro x hx
  obtain ⟨i, hn, rfl⟩ := List.getElem_of_mem hx
  refine hc.ok_of ?_
  simp only [List.length_map, Vector.length_toList] at hn
  have hd : (v.toArr n dec)[i] = dec ((w.toList.map enc)[i]'(by simpa)) := by simp [Value.toArr, hi, List.getD]
  rw [hw] at hd
  simpa using congrArg enc hd.symm

/-- Conversely, `n` items of the type are the encoding of their decoding. -/
theorem Typed.items_inv (hc : Typed f m c enc dec) {v : Value}
    (h : (v.hasCount n && (v.items?.getD []).all fun x => valOkIn f m c x) = true) :
    v = Value.ofArr enc (v.toArr n dec) := by
  obtain ⟨hn, hl⟩ := Bool.and_eq_true_iff.1 h
  unfold Value.hasCount at hn
  cases hi : v.items? with
  | none => simp [hi] at hn
  | some ws =>
    have hw : ws.length = n := by simpa [hi] using hn
    have hv : v = .ofList ws := ofList_of_items? hi
    subst hw
    rw [hi] at hl
    conv => lhs; rw [hv]
    simp only [Value.ofArr, Value.toArr, hi, Option.getD_some]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      have := hc.inv ws[i] (by simpa using List.all_eq_true.1 hl _ (List.getElem_mem h₁))
      simp [List.getD, ← this]

/-- An array type: the aggregate of its items, the sentinel counted. -/
theorem Typed.array {len : Nat} {s : Bool} (h : f.types[t]? = some (.array len c s))
    (hn : (len + if s then 1 else 0) = n) (hc : Typed f m c enc dec) :
    Typed f (m + 1) t (Value.ofArr enc : Vector α n → Value) (Value.toArr n dec) where
  ok_of hv := by simp only [valOkIn, h, hn]; exact hc.items_ok hv
  inv v hv := by simp only [valOkIn, h, hn] at hv; exact hc.items_inv hv

theorem toArr_ofArr (h : ∀ a, dec (enc a) = a) (v : Vector α n) : (Value.ofArr enc v).toArr n dec = v := by
  simp only [Value.toArr, items?_ofArr, Option.getD_some]
  ext i hi
  simp [List.getD, h]

/-- The number of parts of an array's value (`Value.hasCount`). -/
theorem count_ofArr (v : Vector α n) : (Value.ofArr enc v).items?.map (·.length) = some n := by
  simp only [items?_ofArr, Option.map_some, List.length_map, Vector.length_toList]

/-- `p` of every item. The predicates of an array's value are stated as one of its items (as for an
optional, `noCell_ofOpt`), not under a hypothesis about each item: `simp` proves one that holds by
unfolding alone and then rejects its own proof (`Encodes`). -/
def arrAll (p : α → Bool) (v : Vector α n) : Bool := v.toList.all p

theorem arrAll_true (v : Vector α n) : arrAll (fun _ => true) v = true := by simp [arrAll]

theorem noCell_ofArr (enc : α → Value) (v : Vector α n) :
    (Value.ofArr enc v).noCell = arrAll (fun x => (enc x).noCell) v := by
  simp only [Value.ofArr, arrAll]
  induction v.toList with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, Value.ofList, Value.noCell, List.all_cons, ih]

theorem noPtr_ofArr (enc : α → Value) (v : Vector α n) :
    (Value.ofArr enc v).noPtr = arrAll (fun x => (enc x).noPtr) v := by
  simp only [Value.ofArr, arrAll]
  induction v.toList with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, Value.ofList, Value.noPtr, List.all_cons, ih]

/-! ## Memory -/

theorem mapM_map_enc {β : Type} (enc : α → Value) (g : β → Zig.Result α) :
    ∀ l : List β, (l.mapM fun i => enc <$> g i) = (·.map enc) <$> l.mapM g
  | [] => by simp
  | x :: l => by simp only [List.mapM_cons, bind_map_left, map_bind, mapM_map_enc enc g l, map_pure, List.map_cons]

/-- The dictionary of an array, item by item. -/
theorem EncVia.array {ok : Value → Prop} {d : Zig.Enc Value} {e : Zig.Enc α} (h : EncVia ok enc d e) :
    EncVia (fun w => ∀ x ∈ w.items?.getD [], ok x) (Value.ofArr enc) (arrayEnc n d) (Zig.Enc.vectorWith n e) where
  size := congrArg (n * ·) h.size
  align := h.align
  encode v hv := by
    have hl : (v.toList.map enc).length = n := by simp
    have hp : (arrayEnc n d).encode (Value.ofArr enc v) =
        (Zig.Enc.vectorWith n d).encode ⟨(v.toList.map enc).toArray, by simp⟩ :=
      (EncVia.of_via (ok := fun _ => True) (e := Zig.Enc.vectorWith n d) (inj := fun v => Value.ofList v.toList)
        fun a => by simp [Value.items?_ofList]; rfl).encode ⟨(v.toList.map enc).toArray, by simp⟩ trivial
    rw [hp]
    show ((v.toList.map enc).toArray.map d.encode).flatten = (v.toArray.map e.encode).flatten
    refine congrArg Array.flatten (Array.ext (by simp) fun i h₁ h₂ => ?_)
    rw [items?_ofArr, Option.getD_some] at hv
    have hi : i < n := by simpa using h₂
    simpa using h.encode v[i] (hv _ (List.mem_map_of_mem (by simp)))
  decode bs := by
    show (fun v : Vector Value n => Value.ofList v.toList) <$> (do
        let xs ← (Array.range n).mapM fun i => d.decode (bs.extract (i * d.size) ((i + 1) * d.size))
        if h : xs.size = n then pure ⟨xs, h⟩ else throw .unspecified : Zig.Result (Vector Value n)) =
      Value.ofArr enc <$> (do
        let xs ← (Array.range n).mapM fun i => e.decode (bs.extract (i * e.size) ((i + 1) * e.size))
        if h : xs.size = n then pure ⟨xs, h⟩ else throw .unspecified : Zig.Result (Vector α n))
    have hm : ((Array.range n).mapM fun i => (d.decode (bs.extract (i * d.size) ((i + 1) * d.size)) : Zig.Result Value)) =
        (fun xs => xs.map enc) <$> (Array.range n).mapM fun i =>
          (e.decode (bs.extract (i * e.size) ((i + 1) * e.size)) : Zig.Result α) := by
      simp only [h.decode, h.size, Array.mapM_eq_mapM_toList, mapM_map_enc, Functor.map_map, List.map_toArray]
    rw [hm, map_bind, map_bind, bind_map_left]
    refine bind_congr fun xs => ?_
    by_cases hx : xs.size = n
    · simp [hx, Value.ofArr]
    · simp [hx]

theorem Stored.array {len : Nat} {s : Bool} {e : Zig.Enc α} (h : f.types[t]? = some (.array len c s))
    (hn : (len + if s then 1 else 0) = n) (hc : Stored f m c enc e) :
    Stored f (m + 1) t (Value.ofArr enc : Vector α n → Value) (Zig.Enc.vectorWith n e) := by
  obtain ⟨d, hd, he⟩ := hc
  have ha := he.array (n := n)
  refine ⟨arrayEnc n d, by simp only [encOf, h, hd, Option.map_some, hn], ha.size, ha.align, fun a hv => ?_, ha.decode⟩
  simp only [valOkIn, h, Bool.and_eq_true, List.all_eq_true] at hv
  exact ha.encode a hv.2

/-! ## Bulk memory -/

/-- `@Zig.memset` through the interpreter's dictionary. -/
theorem EncVia.memset {ok : Value → Prop} {d : Zig.Enc Value} {e : Zig.Enc α} (h : EncVia ok enc d e) (al : Nat)
    (p : Zig.Ptr) (k : BitVec 64) (x : Option α) (hx : ∀ a ∈ x, ok (enc a)) :
    @Zig.memset Value d al p k (x.map enc) = @Zig.memset α e al p k x := by
  unfold Zig.memset
  cases x with
  | none => simp only [h.size, Option.map_none]
  | some a => simp only [h.size, h.encode a (hx a rfl), Option.map_some]

/-- `@memset` of the items of the type `t` to `x`, a value of the operand (`memsetAs`). -/
def memsetItem (f : Func) (t : TyId) (p : Zig.Ptr) (k : BitVec 64) (al : Nat) (x : Option Value) : MemM Unit :=
  match itemEnc? f t with
  | some e => if x.all (valOkIn f.noBody (f.types.size + 1) t) then @Zig.memset Value e al p k x
    else StateT.lift stuck
  | none => StateT.lift stuck

/-- The item of a `@memset` is read before its type's dictionary, which there is. -/
theorem memsetAs_item (h : (itemEnc? f t).isSome = true) (env : Env) (p : Zig.Ptr) (k : BitVec 64) (al : Nat)
    (v : Val) : memsetAs f env t p k al v = (do memsetItem f t p k al (← StateT.lift (cellVal f env v))) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h
  simp only [memsetAs, memsetItem, he]

/-- The dictionary of the items of a bulk memory operation. -/
theorem Stored.itemEnc {e : Zig.Enc α} (h : Stored f.noBody (f.types.size + 1) t enc e) (hd : hasDicts f = true) :
    ∃ d, itemEnc? f t = some d ∧ EncVia (valOkIn f.noBody (f.types.size + 1) t · = true) enc d e := by
  obtain ⟨d, hs, he⟩ := h
  exact ⟨d, by simp only [itemEnc?, hd, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte], he⟩

theorem Stored.itemEnc_isSome {e : Zig.Enc α} (h : Stored f.noBody (f.types.size + 1) t enc e)
    (hd : hasDicts f = true) : (itemEnc? f t).isSome = true := by
  obtain ⟨d, hs, _⟩ := h.itemEnc hd
  rw [hs]; rfl

/-- `@memset` to a value. -/
theorem Stored.memset {e : Zig.Enc α} (h : Stored f.noBody (f.types.size + 1) t enc e) (hd : hasDicts f = true)
    (ht : Typed f (f.types.size + 1) t enc dec) (p : Zig.Ptr) (k : BitVec 64) (al : Nat) {w : Value}
    (hw : enc (dec w) = w) : memsetItem f t p k al (some w) = @Zig.memset α e al p k (some (dec w)) := by
  obtain ⟨d, hs, he⟩ := h.itemEnc hd
  have hk := ht.ok_of hw
  simp only [memsetItem, hs, Option.all_some, valOkIn_noBody, hk, ↓reduceIte]
  rw [← he.memset _ _ _ _ (fun a ha => by cases ha; rw [hw, valOkIn_noBody, hk]), Option.map_some, hw]

/-- `@memset` to `undefined`. -/
theorem Stored.memset_undef {e : Zig.Enc α} (h : Stored f.noBody (f.types.size + 1) t enc e)
    (hd : hasDicts f = true) (p : Zig.Ptr) (k : BitVec 64) (al : Nat) :
    memsetItem f t p k al none = @Zig.memset α e al p k none := by
  obtain ⟨d, hs, he⟩ := h.itemEnc hd
  simp only [memsetItem, hs, Option.all_none, ↓reduceIte]
  exact he.memset al p k none (fun _ ha => by cases ha)

/-- The generated code of a 32-bit target counts the items in a `BitVec 32` (`Zig.memsetOf`), the interpreter
in 64 bits. The other operations with a count or an index in a `usize` (`Zig.memcpyOf`, `Ptr.elemOf`, `readSliceOf`,
`indexOf`) are outside the certificate fragment there (`ptr64`, `slice64`). -/
@[air_sem] theorem memsetOf_32 {e : Zig.Enc α} (al : Nat) (p : Zig.Ptr) (k : BitVec 32) (v : Option α) :
    @Zig.memsetOf α e 32 al p k v = @Zig.memset α e al p (.ofNat 64 k.toNat) v := by
  have h : (BitVec.ofNat 64 k.toNat).toNat = k.toNat := by simp only [BitVec.toNat_ofNat]; omega
  unfold Zig.memsetOf Zig.memset
  rw [h]
  rfl

/-! ## Operations

A certificate keeps an array in the form `Value.ofArr enc v`: a constant and an `aggregate_init` become one
by a rule for each such instruction (`Certificate.arrayFacts`), `simp` opens neither. -/

/-- Item `k` (`array_elem_val`): both sides check the index against the length. -/
theorem item_ofArr (v : Vector α n) (k : BitVec 64) : (Value.ofArr enc v).item k = enc <$> Zig.vindex v k := by
  have h : (v.toList.map enc).toArray = v.toArray.map enc := Array.ext' (by simp; rfl)
  simp only [Value.item, items?_ofArr, h, index_map]
  unfold Zig.index Zig.vindex
  by_cases hk : k.toNat < n
  · rw [dite_eq_left (by simpa using hk), dite_eq_left hk]; simp
  · rw [dite_eq_right (by simpa using hk), dite_eq_right hk]

/-- The aggregate of the values `vs`, the items of an array of `n` items with the encoding `enc`. -/
def Value.arrOf {α : Type} (_n : Nat) (_enc : α → Value) (_dec : Value → α) (vs : List Value) : Value := .ofList vs

/-- `aggregate_init` of an array: its operands, and the sentinel `s` that follows them. -/
theorem evalPure_arrayInit {env : Env} {id : InstId} {elems : List Val} (n : Nat) (enc : α → Value) (dec : Value → α)
    (s : List Value) (hn : (initCount? f t == some elems.length) = true) (hs : (sentinelValue? f t).toList = s) :
    evalPure f env ⟨id, t, .aggregateInit ⟨elems⟩⟩ =
      (do pure (.arrOf n enc dec ((← elems.mapM (operand f env)) ++ s))) := by
  simp only [evalPure, List.size_toArray, hn, hs, ↓reduceIte, Value.arrOf]

theorem arrOf_eq {vs : List Value} (h : (vs.map fun w => enc (dec w)) = vs)
    (hn : (vs.map dec).toArray.size = n) :
    Value.arrOf n enc dec vs = Value.ofArr enc (⟨(vs.map dec).toArray, hn⟩ : Vector α n) := by
  conv => lhs; rw [Value.arrOf, ← h]
  simp [Value.ofArr, Function.comp_def]

/-- An array has an arm of its own in no match on a kind of value (`storeAs`). -/
theorem storeAs_ofArr {motive : Type} (v : Vector α n)
    (int : ∀ (_ : Bool) (w : Nat), BitVec w → motive) (bool : Bool → motive) (ptr : Zig.Ptr → motive)
    (other : Value → motive) :
    storeAs.match_1 (motive := fun _ => motive) (Value.ofArr enc v) int bool ptr other =
      other (Value.ofArr enc v) := by
  unfold Value.ofArr
  cases v.toList.map enc <;> rfl

attribute [air_sem] toArr_ofArr count_ofArr item_ofArr noCell_ofArr noPtr_ofArr arrAll_true arrOf_eq storeAs_ofArr arrayTy itemsOperand itemsTy? countedTy
  List.map_cons List.map_nil Option.or_some Option.or_none Option.none_or

/-! ## Slicing

The generated code checks the bounds of each slicing itself (`Zig.checkSliceEnd`), the AIR has Sema's check
as a branch before it. So the two are equal below that branch: `checkSliceEnd_of` removes the check where it
holds, from the branch's condition and from what the checked arithmetic of its operands says (`add_ok`,
`sub_ok`: an unsigned `+` or `-` that returns did not wrap). -/

theorem checkSliceEnd_of {w e : Nat} {len start k : BitVec w} (h : start.toNat + k.toNat + e ≤ len.toNat) :
    Zig.checkSliceEnd len start k e = pure () := by simp only [Zig.checkSliceEnd, h, ↓reduceIte]

theorem checkCopyLen_of {w : Nat} {a b : BitVec w} (h : a.toNat = b.toNat) : Zig.checkCopyLen a b = pure () := by
  simp only [Zig.checkCopyLen, BitVec.eq_of_toNat_eq h, ↓reduceIte]

@[air_sem] theorem checkCopyLen_self {w : Nat} (a : BitVec w) : Zig.checkCopyLen a a = pure () := checkCopyLen_of rfl

/-- `@memcpy` with the destination's count for the source's, which are equal. -/
theorem memcpy_count {β : Type} {k l : BitVec 64} (h : k.toNat = l.toNat) (size da sa : Nat) (d s : Zig.Ptr)
    (μ : Zig.Mem) (rest : Unit × Zig.Mem → Result β) :
    (Zig.memcpy size da sa d s k k).run μ >>= rest = (Zig.memcpy size da sa d s k l).run μ >>= rest := by
  rw [BitVec.eq_of_toNat_eq h]

/-- The rest of a run after a step, for the results of the step. -/
theorem bind_congr_result {α β : Type} {x : Result α} {k₁ k₂ : α → Result β}
    (h : ∀ r, x.run = some (.ok r) → k₁ r = k₂ r) : x >>= k₁ = x >>= k₂ :=
  bind_congr_ok x _ (fun _ hr => hr) h

/-- `bind_congr_result` in a concurrent body. -/
theorem bind_congr_liftMem {Tgt α β : Type} {x : Result α} {k₁ k₂ : α → Zig.ConcM Tgt β}
    (h : ∀ r, x.run = some (.ok r) → k₁ r = k₂ r) :
    (Zig.ConcM.liftMem (StateT.lift x) : Zig.ConcM Tgt α) >>= k₁ = Zig.ConcM.liftMem (StateT.lift x) >>= k₂ := by
  suffices ∀ y : Option (Except Zig.Error α), (∀ r, y = some (.ok r) → k₁ r = k₂ r) →
      (Zig.ConcM.liftMem (StateT.lift (ExceptT.mk y)) : Zig.ConcM Tgt α) >>= k₁ =
        Zig.ConcM.liftMem (StateT.lift (ExceptT.mk y)) >>= k₂ from this x.run h
  rintro (_ | _ | r) h <;> funext n m
  · rfl
  · rfl
  · exact congrFun (congrFun (h r rfl) n) m

/-- A check that is gone, in a concurrent body. -/
theorem liftMem_pure_bind {Tgt α β : Type} (a : α) (k : α → Zig.ConcM Tgt β) :
    (Zig.ConcM.liftMem (pure a) : Zig.ConcM Tgt α) >>= k = k a := pure_bind a k

theorem add_ok {w : Nat} {safe : Bool} {a b r : BitVec w} (h : (Zig.add false a b safe).run = some (.ok r)) :
    r.toNat = a.toNat + b.toNat := by
  simp only [Zig.add, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · next ho =>
    cases h
    simp only [BitVec.uaddOverflow, ge_iff_le, decide_eq_true_eq, Nat.not_le] at ho
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt ho]

theorem sub_ok {w : Nat} {safe : Bool} {a b r : BitVec w} (h : (Zig.sub false a b safe).run = some (.ok r)) :
    r.toNat + b.toNat = a.toNat := by
  simp only [Zig.sub, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · next ho =>
    cases h
    simp only [BitVec.usubOverflow, decide_eq_true_eq, Nat.not_lt] at ho
    have := a.isLt
    rw [BitVec.toNat_sub]
    rw [show 2 ^ w - b.toNat + a.toNat = 2 ^ w + (a.toNat - b.toNat) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- Sema's bounds check as an inequality of numbers. -/
theorem le_toNat {w : Nat} {a b : BitVec w} : Zig.le false a b = true ↔ a.toNat ≤ b.toNat := by
  simp [Zig.le, BitVec.ule]

theorem lt_toNat {w : Nat} {a b : BitVec w} : Zig.lt false a b = true ↔ a.toNat < b.toNat := by
  simp [Zig.lt, BitVec.ult]

theorem eq_toNat {w : Nat} {a b : BitVec w} : (a == b) = true ↔ a.toNat = b.toNat := by
  rw [beq_iff_eq, BitVec.toNat_inj]

end Air2Lean.Sem
