import Air2Lean.CarryRel
import Air2Lean.CarryShape

/-!
# Steps on a value and on its bytes (V02)

A step of the program before `Sem.carryProgram` on a value of a type with a `Shape`, and the step after on its
bytes: a load (`loadAs_held`), a store (`storeAs_inst`, `storeAs_inst_carried`), a read of a field (`field_held`)
and of an item (`item_held`). `HeldAs` relates the two values.
-/

namespace Air2Lean.Sem

open Zig

/-- `w` is what the run after holds for the value `v`: `v` itself, or the bytes of `v`, a value of the shape. -/
def HeldAs : Option Shape → Value → Value → Prop
  | none, v, w => v = w
  | some s, v, w => s.ok v = true ∧ w = .bytes (s.enc.encode v)

/-! ## Decodes that fail are illegal or unspecified -/

/-- An error of `x` is `.illegal` or `.unspecified`. -/
def Errs {α : Type} (x : Result α) : Prop := ∀ e, x.run = some (.error e) → e = .illegal ∨ e = .unspecified

namespace Errs
variable {α β : Type}

theorem pure (a : α) : Errs (Pure.pure a : Result α) := fun _ h => by cases h
theorem illegal : Errs (throw .illegal : Result α) := fun _ h => by cases h; exact .inl rfl
theorem unspecified : Errs (throw .unspecified : Result α) := fun _ h => by cases h; exact .inr rfl

theorem bind {x : Result α} {k : α → Result β} (hx : Errs x) (hk : ∀ a, Errs (k a)) : Errs (x >>= k) := fun e h => by
  rcases Zig.Result.bind_run_error h with h | ⟨a, -, h⟩
  · exact hx e h
  · exact hk a e h

theorem map {x : Result α} (g : α → β) (hx : Errs x) : Errs (g <$> x) := by
  rw [map_eq_pure_bind]
  exact hx.bind fun _ => .pure _

theorem mapM {g : α → Result β} : ∀ {l : List α}, (∀ a ∈ l, Errs (g a)) → Errs (l.mapM g)
  | [], _ => by rw [List.mapM_nil]; exact .pure _
  | a :: l, h => by
    rw [List.mapM_cons]
    exact (h a (by simp)).bind fun _ => (mapM fun b hb => h b (by simp [hb])).bind fun _ => .pure _

theorem intOfBytesOf (o : ByteOrder) (n : Nat) (bs : Array Byte) : Errs (Zig.intOfBytesOf o n bs false) := by
  cases o
  · exact (decodeErrors_int n bs).2
  · exact (decodeErrors_int n _).2

theorem intDict (o : ByteOrder) (ext : Bool) (cap : Option Nat) (s : Bool) (w : Nat) (bs : Array Byte) :
    Errs ((Shape.intDict o ext cap s w).decode bs) := by
  unfold Shape.intDict
  cases ext
  · exact intOfBytesOf o w bs
  · refine (intOfBytesOf o (8 * intSizeAt cap w) bs).bind fun x => ?_
    dsimp only
    split
    · exact .pure _
    · exact unspecified

theorem boolDict (ext : Bool) (bs : Array Byte) : Errs ((Shape.boolDict ext).decode bs) := by
  cases ext
  · show Errs (match (bs[0]? : Option Byte) with
      | some (.int x) => if x = 0 then Pure.pure false else if x = 1 then Pure.pure true else throw .illegal
      | some (.mask d x) =>
        if d ≠ 1 then throw .unspecified
        else if x = 0 then Pure.pure false else if x = 1 then Pure.pure true else throw .illegal
      | _ => throw .unspecified)
    split
    · repeat (first | exact .pure _ | exact illegal | exact unspecified | split)
    · repeat (first | exact .pure _ | exact illegal | exact unspecified | split)
    · exact unspecified
  · show Errs (match (bs[0]? : Option Byte) with
      | some (.int x) => if x = 0 then Pure.pure false else if x = 1 then Pure.pure true else throw .illegal
      | _ => throw .unspecified)
    split
    · repeat (first | exact .pure _ | exact illegal | exact unspecified | split)
    · exact unspecified

end Errs

/-- A decode of a value of a shape ends in the value, stuck, `.illegal` or `.unspecified`. -/
theorem Shape.errs (s : Shape) : (∀ bs, Errs (s.enc.decode bs)) ∧ ∀ p ∈ s.parts, ∀ bs, Errs (p.2.decode bs) := by
  induction s with
  | int o x c s w => exact ⟨fun bs => .map _ (Errs.intDict _ _ _ _ _ bs), fun p hp => by simp [Shape.parts] at hp⟩
  | bool x => exact ⟨fun bs => .map _ (Errs.boolDict _ bs), fun p hp => by simp [Shape.parts] at hp⟩
  | enum o x c s w ex names =>
    refine ⟨fun bs => (Errs.intDict o x c s w bs).bind fun v => ?_, fun p hp => by simp [Shape.parts] at hp⟩
    split
    · exact .pure _
    · exact .illegal
  | items n s ih =>
    refine ⟨fun bs => .map _ (Errs.bind (k := fun xs : Array Value =>
      if h : xs.size = n then Pure.pure (⟨xs, h⟩ : Vector Value n) else throw .unspecified) ?_ fun xs => ?_),
      fun p hp => by simp [Shape.parts] at hp⟩
    · rw [Array.mapM_eq_mapM_toList]
      exact .map _ (.mapM fun i _ => ih.1 _)
    · split
      · exact .pure _
      · exact .unspecified
  | fields size align ps ih =>
    exact ⟨fun bs => Errs.bind (.mapM fun p hp => ih.2 p hp _) fun _ => .pure _, fun p hp => by simp [Shape.parts] at hp⟩
  | nil => exact ⟨fun bs => .map _ (fun e h => by cases h), fun p hp => by simp [Shape.parts] at hp⟩
  | cons o s r ihs ihr =>
    refine ⟨fun bs => .map _ (fun e h => by cases h), fun p hp => ?_⟩
    simp only [Shape.parts, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ihs.1
    · exact ihr.2 p hp

theorem Shape.loadErrs (s : Shape) (blocks : Array Block) (bs : Array Byte) :
    Errs (@decodeLoad Value s.enc blocks bs) := fun e h => by
  unfold decodeLoad at h
  rw [ExceptT.run_mk] at h
  split at h
  · split at h
    · exact s.errs.1 _ e h
    · cases h; exact .inr rfl
  · exact s.errs.1 _ e h

/-! ## The types with a shape -/

/-- What `shape?` says of the type. -/
structure ShapeOf (f : Func) (t : TyId) (s : Shape) : Prop where
  dicts : hasDicts f = true
  shaped : shapeIn f.noBody (f.types.size + 1) t = some s
  wf : s.wf = true

variable {f : Func} {t : TyId} {s : Shape}

theorem shape?_of (h : shape? f t = some s) : ShapeOf f t s := by
  unfold shape? at h
  split at h
  · next hd =>
    obtain ⟨h, hw⟩ := Option.filter_eq_some_iff.1 h
    exact ⟨hd, h, hw⟩
  · cases h

/-- The kinds of types with a shape. -/
inductive ShapeKind (f : Func) (n : Nat) (t : TyId) (s : Shape) : Prop
  | int (sg : Bool) (w : Nat) (x : Bool) (ht : f.types[t]? = some (.int sg w))
      (hs : s = .int (byteOrder f) x (intCap f w) sg w)
      (he : ∀ b, intEnc f b w = some (Shape.intDict (byteOrder f) x (intCap f w) b w))
  | bool (ht : f.types[t]? = some .bool) (hs : s = .bool (f.dialect.intPadding == Dialect.IntPadding.extended))
  | enum (name : String) (tag : TyId) (ex : Bool) (names : Array (String × Int)) (sg : Bool) (w : Nat) (x : Bool)
      (ht : f.types[t]? = some (.enum name tag ex names)) (hg : f.types[tag]? = some (.int sg w))
      (hs : s = .enum (byteOrder f) x (intCap f w) sg w ex names)
      (he : ∀ b, intEnc f b w = some (Shape.intDict (byteOrder f) x (intCap f w) b w))
  | items (len : Nat) (c : TyId) (st : Bool) (r : Shape) (ht : f.types[t]? = some (.array len c st))
      (hc : shapeIn f n c = some r) (hs : s = .items (len + if st then 1 else 0) r)
  | fields (cs : List TyId) (ht : partTys? f t = some cs) (hs : fieldsShape? f t (cs.map (shapeIn f n)) = some s)

theorem shapeKind {n : Nat} (h : shapeIn f (n + 1) t = some s) : ShapeKind f n t s := by
  unfold shapeIn at h
  obtain ⟨h, -⟩ := Option.filter_eq_some_iff.1 h
  split at h
  · next sg w ht =>
    obtain ⟨x, rfl, he⟩ := intShape?_eq h
    exact .int sg w x ht rfl he
  · next ht => cases h; exact .bool ht rfl
  · next name tag ex names ht =>
    split at h
    · next sg w hg =>
      obtain ⟨x, rfl, he⟩ := intShape?_eq h
      exact .enum name tag ex names sg w x ht hg rfl he
    · cases h
  · next len c st ht =>
    obtain ⟨r, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .items len c st r ht hs rfl
  · next layout fields ht =>
    split at h
    · cases h
    · next hp =>
      refine .fields (fields.toList.map (·.2)) (by simp only [partTys?, ht, hp, Bool.false_eq_true, ↓reduceIte]) ?_
      rw [List.map_map]
      exact h
  · next fields ht => exact .fields fields.toList (by simp only [partTys?, ht]) h
  · cases h

namespace ShapeOf

theorem kind (h : ShapeOf f t s) : ShapeKind f.noBody f.types.size t s := shapeKind h.shaped

theorem spec (h : ShapeOf f t s) : ShapedIn f.noBody (f.types.size + 1) t s := shapeIn_spec _ _ _ _ h.shaped

theorem lt (h : ShapeOf f t s) : t < f.types.size := by
  have key : f.types[t]? ≠ none := by
    cases h.kind with
    | int _ _ _ ht | bool ht | enum _ _ _ _ _ _ _ ht | items _ _ _ _ ht =>
      have ht : f.types[t]? = some _ := ht
      rw [ht]; exact Option.some_ne_none _
    | fields cs ht =>
      intro hn
      have hn : f.noBody.types[t]? = none := hn
      simp only [partTys?, hn] at ht
      cases ht
  by_cases ht : t < f.types.size
  · exact ht
  · exact (key (Array.getElem?_eq_none (Nat.le_of_not_lt ht))).elim

theorem itemEnc (h : ShapeOf f t s) : itemEnc? f t = some s.enc := by
  simp only [itemEnc?, h.dicts, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact h.spec.enc

theorem byteSize (h : ShapeOf f t s) : byteSize f t = s.size := h.spec.size

theorem good (h : ShapeOf f t s) : s.Good := Shape.good h.wf

theorem carriable (h : ShapeOf f t s) : carriable f t = true := by
  simp only [Sem.carriable, h.itemEnc, Option.isSome_some, Bool.true_and]
  exact h.spec.free

end ShapeOf

/-! ## The id of a carried type -/

theorem carriedTy?_carriedId (h : t < f.types.size) : carriedTy? f (carriedId f t) = some t := by
  unfold carriedTy? carriedId
  have h : @LT.lt Nat _ t f.types.size := h
  have h1 : f.types.size < f.types.size + 1 + t := by omega
  have h2 : f.types.size + 1 + t ≤ 2 * f.types.size := by omega
  simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte, Option.some.injEq]
  rw [Nat.sub_sub]
  exact Nat.add_sub_cancel_left _ _

theorem types_carriedId : f.types[carriedId f t]? = none := Array.getElem?_eq_none (by unfold carriedId; omega)

theorem carriedTy?_lt (h : t < f.types.size) : carriedTy? f t = none := by
  unfold carriedTy?
  have h1 : ¬f.types.size < t := Nat.not_lt.2 (Nat.le_of_lt h)
  simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem tyOf_none (h : f.types[t]? = none) : tyOf f t = .void := by rw [tyOf, h]; rfl

theorem encFor_none (h : f.types[t]? = none) : encFor f t = none := by
  have h' := tyOf_none h
  simp [encFor, untaggedUnion, aggCount?, optTy, Func.sliceTy, Func.plainSlice, Func.nullSlice, Func.nullPtr, enumTag?,
    floatTy?, unionTy, errTy, handleTy, plainOpt, ptrOpt, h, h']

/-! ## Copies -/

theorem partShapes_copied {f : Func} {n : Nat} (ih : ∀ c s, shapeIn f n c = some s → Sem.byteSize f c = s.size ∧ copyOf f n c = s.copy) :
    ∀ {os : List Nat} {cs : List TyId} {ps : Shape}, partShapes os (cs.map (shapeIn f n)) = some ps →
      CopiedFields f n os cs ps.copies
  | [], [], _, h => by cases h; exact .nil
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h
  | o :: os, c :: cs, _, h => by
    simp only [List.map_cons] at h
    cases hc : shapeIn f n c with
    | none => rw [hc] at h; cases h
    | some s =>
      rw [hc] at h
      obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .cons (ih c s hc).1 (ih c s hc).2 (partShapes_copied ih hp)

/-- The interpreter's copy of a value of the type is its shape's. -/
theorem copyOf_shape {f : Func} (hd : hasDicts f = true) (hn : ∀ t, itemEnc? f t = encOf f (f.types.size + 1) t) :
    ∀ n t s, n ≤ f.types.size + 1 → shapeIn f n t = some s → copyOf f n t = s.copy
  | 0, _, _, _, h => by cases h
  | n + 1, t, s, hle, h => by
    have ih := copyOf_shape hd hn n
    have he : itemEnc? f t = some s.enc := by rw [hn]; exact (shapeIn_spec _ _ _ _ (shapeIn_mono hle h)).enc
    have hi : (itemEnc? f t).isSome = true := by rw [he]; rfl
    have ih' : ∀ c r, shapeIn f n c = some r → Sem.byteSize f c = r.size ∧ copyOf f n c = r.copy := fun c r hc =>
      ⟨(shapeIn_spec _ _ _ _ hc).size, ih c r (by omega) hc⟩
    cases shapeKind h with
    | int sg w x ht hs => rw [copyOf_leafTy (by simp only [leafTy, ht]) he, hs]; rfl
    | bool ht hs => rw [copyOf_leafTy (by simp only [leafTy, ht]) he, hs]; rfl
    | enum _ _ _ _ _ _ _ ht _ hs => rw [copyOf_leafTy (by simp only [leafTy, ht]) he, hs]; rfl
    | items len c st r ht hc hs => rw [copyOf_array ht hi rfl (ih' c r hc).1 (ih' c r hc).2, hs]; rfl
    | fields cs ht hs =>
      obtain ⟨l, size, align, ps, hl, hz, -, hp, rfl⟩ := fieldsShape?_eq hs
      have hsz : Sem.byteSize f t = size := (shapeIn_spec _ _ _ _ h).size
      have hf := partShapes_copied ih' hp
      unfold partTys? at ht
      split at ht
      · next hty =>
        split at ht
        · cases ht
        · next hpk =>
          cases ht
          rw [copyOf_struct hty (by simpa using hpk) hi (by rw [hl]; rfl) hsz hf]
          rfl
      · next hty =>
        cases ht
        rw [copyOf_tuple hty hi (by rw [hl]; rfl) hsz hf]
        rfl
      · cases ht

theorem ShapeOf.copyOf (h : ShapeOf f t s) : copyOf f.noBody (f.types.size + 1) t = s.copy :=
  copyOf_shape (f := f.noBody) h.dicts (fun t => by
    have hd : hasDicts f.noBody = true := h.dicts
    simp only [itemEnc?, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl) _ _ _ (Nat.le_refl _) h.shaped

/-! ## Loads -/

theorem ShapeOf.encFor (h : ShapeOf f t s) (ha : (aggCount? f t).isSome = true ∨ (enumTag? f t).isSome = true)
    (hu : untaggedUnion f t = false) : encFor f t = some s.enc := by
  unfold Sem.encFor
  have hc : ((aggCount? f t).isSome || optTy f t || f.sliceTy t || f.nullPtr t || (enumTag? f t).isSome ||
      (floatTy? f t).isSome || unionTy f t || errTy f t) = true := by
    rcases ha with ha | ha <;> simp [ha]
  simp only [hu, h.dicts, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact h.spec.enc

/-- The struct, tuple, array and enum types are loaded and stored through `loadEnc` and `storeEnc`. -/
structure ByEnc (f : Func) (t : TyId) : Prop where
  agg : (aggCount? f t).isSome = true ∨ (enumTag? f t).isSome = true
  noUnion : untaggedUnion f t = false
  load : ∀ p a, loadAs f t p a = loadEnc f t p a

theorem ShapeOf.byEnc (h : ShapeOf f t s) (hi : ∀ sg w, f.types[t]? ≠ some (.int sg w)) (hb : f.types[t]? ≠ some .bool) :
    ByEnc f t := by
  have of (u : Ty) (ht : f.types[t]? = some u) (hp : ∀ a b c, u ≠ .ptr a b c)
      (hu : ∀ a b c, u ≠ .union a b none c) (ha : (aggCount? f t).isSome = true ∨ (enumTag? f t).isSome = true) : ByEnc f t := by
    have hty : tyOf f t = u := by rw [tyOf, ht]; rfl
    refine ⟨ha, ?_, fun p a => ?_⟩
    · unfold untaggedUnion
      rw [hty]
      split
      · next hx => exact (hu _ _ _ rfl).elim
      · rfl
    · unfold loadAs
      rw [hty]
      split
      · exact (hi _ _ ht).elim
      · exact (hb ht).elim
      · exact (hp _ _ _ rfl).elim
      · rfl
  cases h.kind with
  | int sg w _ ht => exact (hi _ _ ht).elim
  | bool ht => exact (hb ht).elim
  | enum name tag ex names sg w x ht hg =>
    have ht : f.types[t]? = some _ := ht
    have hg : f.types[tag]? = some _ := hg
    exact of _ ht (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (.inr (by simp only [enumTag?, tyOf, ht, Option.getD_some, intTy?, hg, Option.isSome_some]))
  | items len c st r ht =>
    have ht : f.types[t]? = some _ := ht
    exact of _ ht (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      (.inl (by simp only [aggCount?, ht, Option.isSome_some]))
  | fields cs ht =>
    unfold partTys? at ht
    split at ht
    · next hty =>
      have hty : f.types[t]? = some _ := hty
      split at ht
      · cases ht
      · next hp =>
        exact of _ hty (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
          (.inl (by simp [aggCount?, hty, bne, hp]))
    · next hty =>
      have hty : f.types[t]? = some _ := hty
      exact of _ hty (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
        (.inl (by simp only [aggCount?, hty, Option.isSome_some]))
    · cases ht

/-- A load of a value of the type is one through its shape's dictionary. -/
theorem loadAs_shape (h : ShapeOf f t s) (p : Zig.Ptr) (a : Nat) : loadAs f t p a = @Zig.load Value s.enc a p := by
  by_cases hi : ∃ sg w, f.types[t]? = some (.int sg w)
  · obtain ⟨sg, w, ht⟩ := hi
    cases h.kind with
    | int sg' w' x ht' hs he =>
      have ht' : f.types[t]? = some _ := ht'
      rw [ht] at ht'
      cases ht'
      have he : ∀ b, intEnc f b w = some _ := he
      subst hs
      simp only [loadAs, tyOf, ht, Option.getD_some, loadInt, he]
      have hv := EncVia.of_via (ok := fun _ => True) (e := Shape.intDict (byteOrder f.noBody) x (intCap f.noBody w) sg w)
        (inj := Value.int sg w) (proj := intLane w) (fun b => by simp [intLane])
      exact ((hv.load a p).trans (map_eq_pure_bind ..)).symm
    | bool ht' => cases ht.symm.trans ht'
    | enum _ _ _ _ _ _ _ ht' => cases ht.symm.trans ht'
    | items _ _ _ _ ht' => cases ht.symm.trans ht'
    | fields cs ht' => simp only [partTys?, show f.noBody.types[t]? = _ from ht] at ht'; cases ht'
  by_cases hb : f.types[t]? = some .bool
  · cases h.kind with
    | bool ht' hs =>
      subst hs
      simp only [loadAs, tyOf, hb, Option.getD_some]
      have hw : ∀ k : Zig.Enc Bool → MemM Value, withBoolEnc f k = k (boolEnc f) := fun k => by
        unfold boolEnc withBoolEnc; split <;> rfl
      rw [hw, boolDict_eq]
      have hv := EncVia.of_via (ok := fun _ => True) (e := Shape.boolDict (f.dialect.intPadding == Dialect.IntPadding.extended))
        (inj := Value.bool) (proj := boolLane) (fun b => rfl)
      exact ((hv.load a p).trans (map_eq_pure_bind ..)).symm
    | int _ _ _ ht' => cases hb.symm.trans ht'
    | enum _ _ _ _ _ _ _ ht' => cases hb.symm.trans ht'
    | items _ _ _ _ ht' => cases hb.symm.trans ht'
    | fields cs ht' => simp only [partTys?, show f.noBody.types[t]? = _ from hb] at ht'; cases ht'
  have hb := h.byEnc (fun sg w ht => hi ⟨sg, w, ht⟩) hb
  rw [hb.load, loadEnc, h.encFor hb.agg hb.noUnion]

theorem loadAs_carried (h : ShapeOf f t s) (p : Zig.Ptr) (a : Nat) :
    loadAs f (carriedId f t) p a = Value.bytes <$> copyAt s.size a p s.copy := by
  have hl : loadAs f (carriedId f t) p a = loadEnc f (carriedId f t) p a := by
    simp only [loadAs, tyOf_none types_carriedId]
  rw [hl]
  exact loadEnc_carried (encFor_none types_carriedId) (carriedTy?_carriedId h.lt) h.carriable h.byteSize h.copyOf p a

/-- **A load** of a value and of its bytes: a value without an undefined part, and its bytes. -/
theorem loadAs_held (h : ShapeOf f t s) (p : Zig.Ptr) (a : Nat) :
    DefM (HeldAs (some s)) (loadAs f t p a) (loadAs f (carriedId f t) p a) := by
  rw [loadAs_shape h, loadAs_carried h, map_eq_pure_bind]
  unfold Zig.load copyAt Zig.loadCopy
  rw [h.good.2]
  simp only [bind_assoc]
  refine .bind_same fun bs => .bind_same fun m => ?_
  have key : DefR (HeldAs (some s)) (@decodeLoad Value s.enc m.blocks bs)
      (s.copy m.blocks bs >>= fun x => pure (Value.bytes x)) := by
    rcases result_trichotomy (@decodeLoad Value s.enc m.blocks bs) with hd | ⟨e, hd⟩ | ⟨v, hd⟩
    · exact .of_undefined _ (.inl (by rw [hd]; rfl))
    · rcases s.loadErrs m.blocks bs e (by rw [hd]; rfl) with rfl | rfl
      · exact .of_undefined _ (.inr (.inl (by rw [hd]; rfl)))
      · exact .of_undefined _ (.inr (.inr (by rw [hd]; rfl)))
    · obtain ⟨hv, hc⟩ := h.good.1.load hd
      rw [hd, hc]
      exact .pure ⟨hv, rfl⟩
  intro m'
  have := DefM.lift key m'
  rw [StateT.run_lift] at this
  simpa using this

/-! ## Stores -/

/-- A store of a value writes its bytes. -/
theorem storeAs_inst (h : ShapeOf f t s) {E : Env} {x : InstId} {v : Value} (hE : E x = some (t, v)) (hv : s.ok v = true)
    (p : Zig.Ptr) (a : Nat) : storeAs f E p a (.inst x) = Zig.storeBytes p a (s.enc.encode v) := by
  have hs : storeAs f E p a (.inst x) = (match (generalizing := false) v with
      | .int s _ x => storeInt f s x p a
      | .bool b => withBoolEnc f fun e => @Zig.store Bool e a p b
      | .ptr q =>
        if (some t).any f.nullPtr then storeEnc f (some t) p a (.ptr q)
          else withPtrEnc f (StateT.lift stuck) fun e => @Zig.store Zig.Ptr e a p q
      | w => storeEnc f (some t) p a w) := by
    simp only [storeAs, operand, operandTy, hE, undefIn, nanIn, Bool.and_false, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, Option.map_some]
    cases v <;> rfl
  rw [hs]
  have agg (hn : v.items?.isSome = true) (hi : ∀ sg w, f.types[t]? ≠ some (.int sg w)) (hb : f.types[t]? ≠ some .bool) :
      storeEnc f (some t) p a v = Zig.storeBytes p a (s.enc.encode v) := by
    have hb := h.byEnc hi hb
    simp only [storeEnc, h.encFor hb.agg hb.noUnion, h.spec.ok v, hv, ↓reduceIte]
    rfl
  cases h.kind with
  | int sg w x' ht hs he =>
    subst hs
    cases v <;> simp only [Shape.ok, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    have he : ∀ b, intEnc f b _ = some _ := he
    simp only [storeInt, he, Zig.store]
    congr 1
    exact (encVia_encode (by simp [intLane])).symm
  | bool ht hs =>
    subst hs
    cases v <;> simp only [Shape.ok, Bool.false_eq_true] at hv
    have hw : ∀ k : Zig.Enc Bool → MemM Unit, withBoolEnc f k = k (boolEnc f) := fun k => by
      unfold boolEnc withBoolEnc; split <;> rfl
    simp only [hw, Zig.store]
    congr 1
    show (boolEnc f).encode _ = _
    rw [boolDict_eq]
    exact (encVia_encode (inj := Value.bool) (proj := boolLane) rfl).symm
  | enum name tag ex names sg w x' ht hg hs he =>
    subst hs
    cases v <;> simp only [Shape.ok, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
    have he : ∀ b, intEnc f b _ = some _ := he
    simp only [storeInt, he, Zig.store]
    congr 1
    show _ = (if h : _ then _ else _)
    rw [dite_eq_left rfl]
    rfl
  | items len c st r ht hc hs =>
    have ht : f.types[t]? = some _ := ht
    subst hs
    have hn : v.items?.isSome = true := by
      cases hi : v.items? with
      | none => simp [Shape.ok, Value.hasCount, hi] at hv
      | some _ => rfl
    have := agg hn (by rw [ht]; intro _ _ h; cases h) (by rw [ht]; intro h; cases h)
    cases v <;> first | exact this | cases hn
  | fields cs ht hs =>
    obtain ⟨l, size, align, ps, -, -, -, -, rfl⟩ := fieldsShape?_eq hs
    have hn : v.items?.isSome = true := by
      cases hi : v.items? with
      | none => simp [Shape.ok, hi] at hv
      | some _ => rfl
    have ht : partTys? f t = some cs := ht
    have := agg hn (by intro _ _ h; simp [partTys?, h] at ht) (by intro h; simp [partTys?, h] at ht)
    cases v <;> first | exact this | cases hn

/-- A store of a carried value writes the bytes that it is. -/
theorem storeAs_inst_carried (h : t < f.types.size) {E : Env} {x : InstId} {bs : Array Byte}
    (hE : E x = some (carriedId f t, .bytes bs)) (p : Zig.Ptr) (a : Nat) :
    storeAs f E p a (.inst x) = Zig.storeBytes p a bs := by
  simp only [storeAs, operand, operandTy, hE, undefIn, nanIn, Bool.and_false, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, Option.map_some]
  exact storeEnc_carried (encFor_none types_carriedId) (by rw [carriedTy?_carriedId h]; rfl) p a bs

/-! ## Reads of a part -/

/-- The value of a part, carried on or decoded. -/
theorem partVal_held {ty : TyId} {r : Shape} (h : ShapeOf f ty r) {w : Value} (hw : r.ok w = true) (c : Bool) :
    DefR (HeldAs (if c then some r else none)) (pure w)
      (partVal f (if c then carriedId f ty else ty) (.bytes (r.enc.encode w))) := by
  cases c with
  | true =>
    simp only [↓reduceIte]
    rw [partVal_carried (by rw [carriedTy?_carriedId h.lt]; rfl)]
    exact .pure ⟨hw, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, partVal, carriedTy?_lt h.lt, Option.isSome_none, settled, h.itemEnc]
    have hr := h.good.1.rt hw
    have : @Zig.Bytes.get Value r.enc Value (r.enc.encode w) 0 = pure w := by
      show r.enc.decode ((r.enc.encode w).extract 0 (0 + r.enc.size)) = _
      rw [Nat.zero_add, ← hr.size_encode, Array.extract_size]
      exact hr.decode_encode
    rw [this]
    exact .pure rfl

theorem field_run (k : Nat) : ∀ v : Value, v.field k = stuck ∨ ∃ w, v.field k = pure w := by
  induction k with
  | zero => intro v; cases v <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
  | succ k ih => intro v; cases v <;> first | exact .inl rfl | exact ih _

theorem ShapeOf.shell (h : ShapeOf f t s) (hp : (∃ cs, partTys? f t = some cs) ∨ ∃ len c st, f.types[t]? = some (.array len c st)) :
    (shell? f.noBody t).isSome = true := by
  have part : ∀ c r, shapeIn f.noBody f.types.size c = some r →
      (itemEnc? f.noBody c).map (heldEnc (sliceFree f.noBody.noBody (f.noBody.types.size + 1) c)) =
        some (heldEnc (sliceFree f.noBody.noBody (f.noBody.types.size + 1) c) r.enc) := fun c r hc => by
    have hd : hasDicts f.noBody = true := h.dicts
    simp only [itemEnc?, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show encOf f.noBody.noBody (f.noBody.types.size + 1) c = some r.enc from
      (shapeIn_spec _ _ _ _ (shapeIn_succ _ _ _ _ hc)).enc]
    rfl
  cases h.kind with
  | int _ _ _ ht | bool ht | enum _ _ _ _ _ _ _ ht =>
    have ht : f.types[t]? = some _ := ht
    rcases hp with ⟨cs, hp⟩ | ⟨_, _, _, hp⟩
    · simp only [partTys?, ht] at hp; cases hp
    · rw [ht] at hp; cases hp
  | items len c st r ht hc =>
    have ht : f.noBody.types[t]? = some _ := ht
    simp only [shell?, ht, part c r hc, Option.map_some, Option.isSome_some]
  | fields cs ht hs =>
    obtain ⟨l, size, align, ps, hl, hz, ha, hps, -⟩ := fieldsShape?_eq hs
    have ih := shapeIn_spec f.noBody f.types.size
    obtain ⟨hn, -, -, -, hk⟩ := partShapes_spec ih hps
    have hm : ∃ encs, cs.mapM (fun c => (itemEnc? f.noBody c).map
        (heldEnc (sliceFree f.noBody.noBody (f.noBody.types.size + 1) c))) = some encs := by
      have : ∀ c ∈ cs, ∃ r, shapeIn f.noBody f.types.size c = some r := fun c hc => by
        obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.1 hc
        obtain ⟨_, r, -, -, hr⟩ := hk k _ (List.getElem?_eq_getElem hk')
        exact ⟨r, hr⟩
      clear hn hk hps hs ht
      induction cs with
      | nil => exact ⟨[], rfl⟩
      | cons c cs ih =>
        obtain ⟨r, hr⟩ := this c (by simp)
        obtain ⟨es, he⟩ := ih fun d hd => this d (by simp [hd])
        exact ⟨_ :: es, by rw [List.mapM_cons, part c r hr, he]; rfl⟩
    obtain ⟨encs, hm⟩ := hm
    have hn : l.offsets.size = cs.length := by simpa using hn
    have he : (structEncOf f.noBody.layouts[t]? cs.length (some encs)).isSome = true := by
      simp only [structEncOf, hl, hz, ha, hn, beq_self_eq_true, ↓reduceIte, Option.isSome_some]
    unfold partTys? at ht
    split at ht
    · next hty =>
      split at ht
      · cases ht
      · next hpk =>
        cases ht
        rw [List.mapM_map] at hm
        simp only [List.length_map, Array.length_toList] at he
        simp only [shell?, hty, hpk, Bool.false_eq_true, ↓reduceIte]
        rw [← he, ← hm]
        rfl
    · next hty =>
      cases ht
      simp only [Array.length_toList] at he
      simp only [shell?, hty]
      rw [← he, ← hm]
    · cases ht

theorem partShapes_lt {g : TyId → Option Shape} : ∀ {os : List Nat} {cs : List TyId} {ps : Shape} {k : Nat}
    {x : Nat × Shape}, partShapes os (cs.map g) = some ps → ps.get k = some x → k < cs.length
  | [], [], _, k, _, hp, hg => by cases hp; cases k <;> cases hg
  | [], _ :: _, _, _, _, hp, _ | _ :: _, [], _, _, _, hp, _ => by cases hp
  | o :: os, c :: cs, _, k, _, hp, hg => by
    simp only [List.map_cons] at hp
    cases hc : g c with
    | none => rw [hc] at hp; cases hp
    | some s =>
      rw [hc] at hp
      obtain ⟨ps, hr, rfl⟩ := Option.map_eq_some_iff.1 hp
      cases k with
      | zero => simp
      | succ k => simpa using partShapes_lt hr hg

/-- The size of the type of a part is its shape's. -/
theorem dictSize_part (hd : hasDicts f = true) {c : TyId} {r : Shape} (hc : shapeIn f.noBody f.types.size c = some r)
    (hw : r.wf = true) : dictSize f c = r.size := by
  have he : itemEnc? f c = some r.enc := by
    simp only [itemEnc?, hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact (shapeIn_spec _ _ _ _ (shapeIn_succ _ _ _ _ hc)).enc
  rw [dictSize_eq he, (Shape.good hw).2]

/-- **A field** of a value and of its bytes. -/
theorem field_held {ty : TyId} {r : Shape} (h : ShapeOf f t s) (hr : ShapeOf f ty r) {k : Nat} (hk : s.field? k = some r)
    {v : Value} (hv : s.ok v = true) (c : Bool) :
    DefR (HeldAs (if c then some r else none)) (v.field k)
      (carriedPart f (if c then carriedId f ty else ty) (some (carriedId f t)) (pure (.bytes (s.enc.encode v))) (.field k)) := by
  rcases field_run k v with hf | ⟨w, hf⟩
  · exact .of_undefined _ (.inl (by rw [hf]; rfl))
  rw [hf]
  cases h.kind with
  | int _ _ _ _ hs | bool _ hs | enum _ _ _ _ _ _ _ _ _ hs | items _ _ _ _ _ _ hs => subst hs; cases hk
  | fields cs ht hs =>
    have hsp := h.shell (.inl ⟨cs, ht⟩)
    obtain ⟨l, size, align, ps, hl, hz, ha, hps, rfl⟩ := fieldsShape?_eq hs
    obtain ⟨o, r', hg, hw, hx⟩ := Shape.field_value h.wf hv hf
    simp only [Shape.field?, hg, Option.map_some, Option.some.injEq] at hk
    subst hk
    obtain ⟨-, -, -, -, hc⟩ := partShapes_spec (shapeIn_spec f.noBody f.types.size) hps
    have hlt := partShapes_lt hps hg
    obtain ⟨o', r₂, ho, hg', hcs⟩ := hc k _ (List.getElem?_eq_getElem hlt)
    rw [hg] at hg'
    cases hg'
    have hdc := dictSize_part h.dicts hcs (Shape.get_wf (Bool.and_eq_true_iff.1 h.wf).1 hg)
    rw [carriedPart_field (carriedTy?_carriedId h.lt) ht hsp
      (by rw [show f.layouts[t]? = some l from hl]; exact ho) (List.getElem?_eq_getElem hlt) (by rw [hdc]), hx]
    exact partVal_held hr hw c

/-- **An item** of a value and of its bytes. -/
theorem item_held {ty : TyId} {r : Shape} (h : ShapeOf f t s) (hr : ShapeOf f ty r) (hk : s.item? = some r)
    {v : Value} (hv : s.ok v = true) (i : BitVec 64) (c : Bool) :
    DefR (HeldAs (if c then some r else none)) (v.item i)
      (carriedPart f (if c then carriedId f ty else ty) (some (carriedId f t)) (pure (.bytes (s.enc.encode v))) (.item (pure i))) := by
  cases h.kind with
  | int _ _ _ _ hs | bool _ hs | enum _ _ _ _ _ _ _ _ _ hs => subst hs; cases hk
  | fields _ _ hs => obtain ⟨_, _, _, _, -, -, -, -, rfl⟩ := fieldsShape?_eq hs; cases hk
  | items len cty st r' ht hc hs =>
    subst hs
    simp only [Shape.item?, Option.some.injEq] at hk
    subst hk
    have hwf : r'.wf = true := by simpa only [Shape.wf] using h.wf
    have ht : f.types[t]? = some _ := ht
    have hsp := h.shell (.inr ⟨len, cty, st, ht⟩)
    rw [carriedPart_item (carriedTy?_carriedId h.lt) ht rfl hsp (dictSize_part h.dicts hc hwf)]
    have hv' := hv
    simp only [Shape.ok, Value.hasCount, Bool.and_eq_true, beq_iff_eq] at hv'
    obtain ⟨vs, hi, hn⟩ := Option.map_eq_some_iff.1 hv'.1
    by_cases hlt : i.toNat < vs.length
    · have hf : v.item i = pure vs[i.toNat] := by
        simp only [Value.item, hi, Zig.index, List.size_toArray, hlt, ↓reduceDIte, List.getElem_toArray]
      obtain ⟨hin, hw, hx⟩ := Shape.item_value hwf hv hf
      rw [hf]
      have ha : itemAt ((Shape.items (len + if st then 1 else 0) r').enc.encode v) (len + if st then 1 else 0) r'.size i =
          pure (r'.enc.encode vs[i.toNat]) := by
        unfold itemAt Zig.Bytes.item
        rw [ite_eq_left hin, part_extract, hx]
      rw [ha, pure_bind]
      exact partVal_held hr hw c
    · refine .of_undefined _ (.inr (.inl ?_))
      simp only [Value.item, hi, Zig.index, List.size_toArray, hlt, ↓reduceDIte]
      rfl

end Air2Lean.Sem
