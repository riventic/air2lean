import Air2Lean.Sem

/-!
# Predicates on the parts of a value (V01)

A predicate that a generic theorem keeps over a run (no pointer inside:
`Air2Lean/SemView.lean`; no register address inside: `Air2Lean/Renumber.lean`) holds of an
aggregate exactly when it holds of its parts. The aggregate operations of the interpreter
(`Air2Lean/Sem.lean`: constants, `struct_field_val`, `array_elem_val`, `aggregate_init`, a load
through a memory dictionary of `encOf`) keep every such predicate; that is stated once, here, and
each theorem supplies its predicate (`PartWise`).

The lemmas are in a module of their own, not in `Sem.lean`: the interpreter stays a definition
that a mutant can change without a proof of this file failing to build
(tests/roadmap/air-semantics/mutations.py).
-/

namespace Air2Lean.Sem

/-- `P` holds of the scalars that are neither a pointer nor a register address, of an optional
whose payload has it, and of an aggregate exactly when its fields or items have it. -/
structure PartWise (P : Value → Prop) : Prop where
  int : ∀ s w x, P (.int s w x)
  float : ∀ fmt x, P (.float fmt x)
  bool : ∀ b, P (.bool b)
  void : P .void
  optNone : P .optNone
  optSome : ∀ v, P v → P (.optSome v)
  nil : P .aggNil
  cons : ∀ a b, P (.aggCons a b) ↔ P a ∧ P b

/-- The values of a `mapM` have what each step's value has. -/
theorem Result.mapM_ok {α β : Type} {P : β → Prop} (g : α → Zig.Result β) :
    ∀ (l : List α) (rs : List β), (l.mapM g).run = some (.ok rs) →
      (∀ a ∈ l, ∀ r, (g a).run = some (.ok r) → P r) → ∀ r ∈ rs, P r
  | [], rs, hr, _ => by
    simp only [List.mapM_nil] at hr; cases hr; simp
  | a :: l, rs, hr, hg => by
    simp only [List.mapM_cons] at hr
    obtain ⟨x, hx, hr⟩ := Result.bind_ok hr
    obtain ⟨xs, hxs, hr⟩ := Result.bind_ok hr
    cases hr
    intro r hmem
    rcases List.mem_cons.1 hmem with rfl | hmem
    · exact hg a (by simp) _ hx
    · exact Result.mapM_ok g l xs hxs (fun b hb => hg b (by simp [hb])) r hmem

theorem Result.map_ok_inv {α β : Type} {f : α → β} {x : Zig.Result α} {b : β}
    (h : (f <$> x).run = some (.ok b)) : ∃ a, x.run = some (.ok a) ∧ f a = b := by
  rw [← bind_pure_comp] at h
  obtain ⟨a, ha, hb⟩ := Result.bind_ok h
  cases hb
  exact ⟨a, ha, rfl⟩

/-- A bind whose first step is stuck is stuck; one whose first step has a value continues with
it. -/
theorem Result.bind_run {α β : Type} (x : Zig.Result α) (k : α → Zig.Result β) :
    (x.run = none → (x >>= k).run = none) ∧
      ∀ a, x.run = some (.ok a) → (x >>= k).run = (k a).run := by
  constructor
  · intro h; rw [ExceptT.run_bind, h]; rfl
  · intro a h; rw [ExceptT.run_bind, h]; rfl

mutual

/-- A constant never panics: it has a value or is stuck. -/
theorem constAgg_run (f : Func) :
    ∀ v : Val, (constAgg f v).run = none ∨ ∃ w, (constAgg f v).run = some (.ok w)
  | .int t n => by
    simp only [constAgg, packedConst]; repeat' split
    all_goals first | exact .inl rfl | exact .inr ⟨_, rfl⟩
  | .enumTag t n => by
    simp only [constAgg, constVal]; split <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
  | .float t bits => by
    simp only [constAgg, constVal]; split <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
  | .bool _ => by simp only [constAgg]; exact .inr ⟨_, rfl⟩
  | .void => by simp only [constAgg]; exact .inr ⟨_, rfl⟩
  | .optNull t => by
    simp only [constAgg]; split <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
  | .optSome t v => by
    simp only [constAgg]; split
    · rcases constAgg_run f v with h | ⟨w, h⟩
      · exact .inl ((Result.bind_run _ _).1 h)
      · exact .inr ⟨.optSome w, ((Result.bind_run _ _).2 w h).trans rfl⟩
    · exact .inl rfl
  | .agg t ⟨elems⟩ => by
    simp only [constAgg]; split
    · rcases constAggs_run f elems with h | ⟨ws, h⟩
      · exact .inl ((Result.bind_run _ _).1 h)
      · exact .inr ⟨.ofList ws, ((Result.bind_run _ _).2 ws h).trans rfl⟩
    · exact .inl rfl
  | .unionVal t idx v => by
    simp only [constAgg]; split
    · split
      · rcases constAgg_run f v with h | ⟨w, h⟩
        · exact .inl ((Result.bind_run _ _).1 h)
        · exact .inr ⟨_, ((Result.bind_run _ _).2 w h).trans rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  | .inst .. | .undef .. | .func .. | .err .. | .errUnionErr .. | .errUnionOk ..
  | .ptrConst .. | .ptrNull .. | .ptrOther .. | .ptrInt ..
  | .sliceConst .. => by simp only [constAgg]; exact .inl rfl

theorem constAggs_run (f : Func) :
    ∀ l : List Val, (constAggs f l).run = none ∨ ∃ ws, (constAggs f l).run = some (.ok ws)
  | [] => by simp only [constAggs]; exact .inr ⟨_, rfl⟩
  | e :: es => by
    simp only [constAggs]
    rcases constAgg_run f e with h | ⟨w, h⟩
    · exact .inl ((Result.bind_run _ _).1 h)
    · rw [(Result.bind_run _ _).2 w h]
      rcases constAggs_run f es with h' | ⟨ws, h'⟩
      · exact .inl ((Result.bind_run _ _).1 h')
      · exact .inr ⟨w :: ws, ((Result.bind_run _ _).2 ws h').trans rfl⟩

end

/-- The values of a `mapM` in `Option` are values of its steps. -/
theorem Option.mapM_mem {α β : Type} (g : α → Option β) :
    ∀ (l : List α) (rs : List β), l.mapM g = some rs → ∀ r ∈ rs, ∃ a ∈ l, g a = some r
  | [], rs, hr => by
    simp only [List.mapM_nil] at hr; cases hr; simp
  | a :: l, rs, hr => by
    simp only [List.mapM_cons] at hr
    cases hx : g a with
    | none => rw [hx] at hr; cases hr
    | some x =>
      cases hxs : l.mapM g with
      | none => rw [hx, hxs] at hr; cases hr
      | some xs =>
        rw [hx, hxs] at hr; cases hr
        intro r hmem
        rcases List.mem_cons.1 hmem with rfl | hmem
        · exact ⟨a, by simp, hx⟩
        · obtain ⟨b, hb, hgb⟩ := Option.mapM_mem g l xs hxs r hmem
          exact ⟨b, by simp [hb], hgb⟩

/-! ## What a memory dictionary decodes

Each lemma: when every value that the part dictionaries decode has a property, every value that
the built dictionary decodes has the built property. -/

theorem decodes_encVia {α : Type} {P : Value → Prop} {Q : α → Prop} {e : Zig.Enc α}
    (he : ∀ bs a, (e.decode bs).run = some (.ok a) → Q a) (inj : α → Value)
    (proj : Value → Option α) (hinj : ∀ a, Q a → P (inj a)) :
    ∀ bs v, ((encVia e inj proj).decode bs).run = some (.ok v) → P v := by
  intro bs v hv
  obtain ⟨a, ha, rfl⟩ := Result.map_ok_inv hv
  exact hinj a (he bs a ha)

/-- `decodes_encVia` for an injection whose every value has `P`. -/
theorem decodes_encVia_of {α : Type} {P : Value → Prop} (e : Zig.Enc α) (inj : α → Value)
    (proj : Value → Option α) (hinj : ∀ a, P (inj a)) :
    ∀ bs v, ((encVia e inj proj).decode bs).run = some (.ok v) → P v :=
  decodes_encVia (Q := fun _ => True) (fun _ _ _ => trivial) inj proj fun a _ => hinj a

/-- An enum's dictionary decodes an integer, its tag. -/
theorem decodes_enumEnc {P : Value → Prop} (s : Bool) (w : Nat) (e : Zig.Enc (BitVec w))
    (exhaustive : Bool) (fields : Array (String × Int)) (hint : ∀ x, P (.int s w x)) :
    ∀ bs v, ((enumEnc s w e exhaustive fields).decode bs).run = some (.ok v) → P v := by
  intro bs v hv
  have hv' : ((e.decode bs) >>= fun x =>
      if !exhaustive || (Value.int s w x).named fields then (pure (.int s w x) : Zig.Result Value)
      else throw .illegal).run = some (.ok v) := hv
  obtain ⟨x, _, hv'⟩ := Result.bind_ok hv'
  split at hv'
  · cases hv'; exact hint x
  · cases hv'

/-- A decoded optional holds a payload that its payload dictionary decodes. -/
theorem decodes_optionWith {α : Type} {P : α → Prop} {e : Zig.Enc α}
    (he : ∀ bs a, (e.decode bs).run = some (.ok a) → P a) :
    ∀ bs o, ((Zig.Enc.optionWith e).decode bs).run = some (.ok o) → ∀ a, o = some a → P a := by
  intro bs o h
  rw [show (Zig.Enc.optionWith e).decode bs =
    (match (bs[e.size]? : Option Zig.Byte) with
      | some (.int 0) => pure none
      | some (.int 1) => some <$> e.decode bs
      | some (.int _) => throw .illegal
      | _ => throw .unspecified) from rfl] at h
  split at h
  · cases h; intro a ha; cases ha
  · obtain ⟨b, hb, rfl⟩ := Result.map_ok_inv h
    intro a ha; cases ha; exact he bs _ hb
  · cases h
  · cases h

/-- A decoded array holds items that its item dictionary decodes. -/
theorem decodes_vectorWith {α : Type} {P : α → Prop} {e : Zig.Enc α}
    (he : ∀ bs a, (e.decode bs).run = some (.ok a) → P a) (n : Nat) :
    ∀ bs (v : Vector α n), ((Zig.Enc.vectorWith n e).decode bs).run = some (.ok v) →
      ∀ a ∈ v.toList, P a := by
  intro bs v h
  rw [show (Zig.Enc.vectorWith n e).decode bs =
    (do
      let xs ← (Array.range n).mapM fun i =>
        (e.decode (bs.extract (i * e.size) ((i + 1) * e.size)) : Zig.Result α)
      if h : xs.size = n then pure ⟨xs, h⟩ else throw .unspecified) from rfl] at h
  obtain ⟨xs, hxs, h⟩ := Result.bind_ok h
  rw [Array.mapM_eq_mapM_toList] at hxs
  obtain ⟨l, hl, rfl⟩ := Result.map_ok_inv hxs
  split at h
  · cases h
    intro a ha
    exact Result.mapM_ok _ _ l hl (fun _ _ r hr => he _ r hr) a (by simpa using ha)
  · cases h

/-- A load through a dictionary gives a value that the dictionary decodes (`Zig.decodeLoad`: of
the bytes read, or of those bytes with the pointer bytes as addresses). -/
theorem load_decodes {P : Value → Prop} {e : Zig.Enc Value}
    (he : ∀ bs a, (e.decode bs).run = some (.ok a) → P a) (align : Nat) (p : Zig.Ptr) (m : Zig.Mem) :
    ∀ r, ((@Zig.load Value e align p).run m).run = some (.ok r) → P r.1 := by
  intro r hr
  unfold Zig.load at hr
  rw [StateT.run_bind] at hr
  obtain ⟨⟨bs, m'⟩, _, hr⟩ := Result.bind_ok hr
  have hr' : ((get >>= fun s : Zig.Mem =>
      (StateT.lift (@Zig.decodeLoad Value e s.blocks bs) : Zig.MemM Value)).run m').run =
        some (.ok r) := hr
  rw [StateT.run_bind] at hr'
  obtain ⟨⟨s, m''⟩, hs, hr'⟩ := Result.bind_ok hr'
  cases hs
  rw [StateT.run_lift] at hr'
  obtain ⟨a, ha, hk⟩ := Result.bind_ok hr'
  cases hk
  unfold Zig.decodeLoad at ha
  cases hd : (e.decode bs).run with
  | none => rw [hd] at ha; cases ha
  | some x =>
    rw [hd] at ha
    cases x with
    | ok v => cases ha; exact he _ _ hd
    | error err =>
      by_cases hu : err = .unspecified
      · subst hu
        by_cases hb : bs.any Zig.Byte.isPtrFrag = true
        · have hx : (e.decode (Zig.exposeBytes m'.blocks bs)).run = some (.ok a) := by
            simpa [hb] using ha
          exact he _ _ hx
        · simp [hb] at ha
      · cases err <;> first | exact absurd rfl hu | cases ha

/-- A packed struct constant never panics: it has a value or is stuck. -/
theorem packedConst_run (f : Func) (t : TyId) (n : Int) :
    (packedConst f t n).run = none ∨ ∃ w, (packedConst f t n).run = some (.ok w) := by
  unfold packedConst; split <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩

/-- The result dictionary of a packed `@bitCast` is the result type's. -/
theorem packedCast?_snd {f : Func} {src dst : TyId} {d₁ d₂ : PackedDict}
    (hc : packedCast? f src dst = some (d₁, d₂)) : packable? f dst = some d₂ := by
  unfold packedCast? at hc
  split at hc
  · split at hc
    · rename_i h₂
      split at hc
      · cases hc; exact h₂
      · cases hc
    · cases hc
  · cases hc

namespace PartWise

variable {P : Value → Prop} (h : PartWise P)
include h

theorem ofList : ∀ vs : List Value, P (.ofList vs) ↔ ∀ v ∈ vs, P v
  | [] => by simp [Value.ofList, h.nil]
  | v :: vs => by simp [Value.ofList, h.cons, ofList vs]

theorem items {w : Value} : ∀ {vs : List Value}, w.items? = some vs → (P w ↔ ∀ v ∈ vs, P v) := by
  induction w with
  | aggNil => intro vs hv; simp only [Value.items?, Option.some.injEq] at hv; subst hv; simp [h.nil]
  | aggCons a t _ iht =>
    intro vs hv
    simp only [Value.items?, Option.map_eq_map, Option.map_eq_some_iff] at hv
    obtain ⟨ts, hts, rfl⟩ := hv
    simp [h.cons, iht hts]
  | _ => intro vs hv; simp [Value.items?] at hv

/-- `struct_field_val` of a value with `P` has `P`. -/
theorem field : ∀ (idx : Nat) (w : Value), P w → ∀ r, (w.field idx).run = some (.ok r) → P r := by
  intro idx
  induction idx with
  | zero =>
    intro w hw r hr
    cases w <;> simp only [Value.field] at hr <;> cases hr
    exact ((h.cons _ _).1 hw).1
  | succ n ih =>
    intro w hw r hr
    cases w <;> simp only [Value.field] at hr <;> first | (cases hr; done) | skip
    exact ih _ ((h.cons _ _).1 hw).2 r hr

/-- `array_elem_val` of a value with `P` has `P`. -/
theorem item (k : BitVec 64) (w : Value) (hw : P w) :
    ∀ r, (w.item k).run = some (.ok r) → P r := by
  intro r hr
  unfold Value.item at hr
  split at hr
  · rename_i vs hvs
    unfold Zig.index at hr
    split at hr
    · cases hr; exact (h.items hvs).1 hw _ (by simp)
    · cases hr
  · cases hr

/-! ### Tagged unions -/

/-- A tagged union value, its tag and its payload, has `P` when they have. -/
theorem pair {a b : Value} (ha : P a) (hb : P b) : P (.ofList [a, b]) :=
  (h.ofList _).2 fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb

/-- A union's tag value is an integer. -/
theorem unionTagVal {f : Func} {t : TyId} {idx : Nat} {tag : Value}
    (ht : unionTagVal? f t idx = some tag) : P tag := by
  unfold unionTagVal? at ht
  obtain ⟨⟨s, w, v⟩, _, rfl⟩ := Option.map_eq_some_iff.1 ht
  exact h.int _ _ _

/-- `get_union_tag` and `struct_field_val` of a tagged union value with `P` have `P`. -/
theorem unionField (f : Func) (t : TyId) (idx : Nat) (w : Value) (hw : P w) :
    ∀ r, (Sem.unionField f t idx w).run = some (.ok r) → P r := by
  intro r hr
  unfold Sem.unionField at hr
  obtain ⟨tag, _, hr⟩ := Result.bind_ok hr
  split at hr
  · split at hr
    · exact h.field 1 w hw r hr
    · cases hr
  · cases hr

/-- A tagged union's dictionary decodes a tag and a payload that its parts decode. -/
theorem decodes_unionEnc (size align to po : Nat) (te : Zig.Enc Value)
    (parts : List (Value × Zig.Enc Value))
    (hte : ∀ bs v, (te.decode bs).run = some (.ok v) → P v)
    (hparts : ∀ part ∈ parts, ∀ bs v, (part.2.decode bs).run = some (.ok v) → P v) :
    ∀ bs v, ((unionEnc size align to po te parts).decode bs).run = some (.ok v) → P v := by
  intro bs v hv
  have hv' : ((do
      let tag ← @Zig.Enc.decodeAt Value te bs to
      match parts.find? (·.1 == tag) with
      | some (_, e) => do pure (Value.ofList [tag, ← @Zig.Enc.decodeAt Value e bs po])
      | none => throw .illegal : Zig.Result Value)).run = some (.ok v) := hv
  obtain ⟨tag, htag, hv'⟩ := Result.bind_ok hv'
  cases hf : parts.find? (·.1 == tag) with
  | none => rw [hf] at hv'; cases hv'
  | some pe =>
    obtain ⟨k, e⟩ := pe
    rw [hf] at hv'
    dsimp only at hv'
    obtain ⟨x, hx, hv'⟩ := Result.bind_ok hv'
    cases hv'
    exact h.pair (hte _ _ htag) (hparts _ (List.mem_of_find?_eq_some hf) _ _ hx)

theorem decodes_unionEncOf {te : Option (Zig.Enc Value)} {offs l : Option (Nat × Nat)}
    {parts : Option (List (Value × Zig.Enc Value))} {e : Zig.Enc Value}
    (he : unionEncOf te offs l parts = some e)
    (hte : ∀ t', te = some t' → ∀ bs v, (t'.decode bs).run = some (.ok v) → P v)
    (hparts : ∀ ps, parts = some ps → ∀ part ∈ ps, ∀ bs v, (part.2.decode bs).run = some (.ok v) → P v) :
    ∀ bs v, (e.decode bs).run = some (.ok v) → P v := by
  unfold unionEncOf at he
  split at he
  · cases he
    exact h.decodes_unionEnc _ _ _ _ _ _ (hte _ rfl) (hparts _ rfl)
  · cases he

/-! ### Packed structs -/

omit h in
theorem packedOffsets_fst : ∀ (ds : List PackedDict) (o : Nat), (packedOffsets ds o).map (·.1) = ds
  | [], _ => rfl
  | d :: ds, o => by simp only [packedOffsets, List.map_cons, packedOffsets_fst ds]

/-- Every value that a `packedOf` dictionary makes of bits has `P`: integers, `bool`s and
aggregates of these. -/
theorem ofBits_packedOf (f : Func) :
    ∀ n t d, packedOf f n t = some d → ∀ b, P (@Zig.Packed.ofBits Value d.bits d.inst b) := by
  intro n
  induction n with
  | zero => intro t d hd; cases hd
  | succ n ih =>
    intro t d hd b
    rw [packedOf] at hd
    split at hd
    · cases hd; exact h.int _ _ _
    · cases hd; exact h.bool _
    · split at hd
      · cases hd; exact h.int _ _ _
      · cases hd
    · split at hd
      · obtain ⟨ds, hds, rfl⟩ := Option.map_eq_some_iff.1 hd
        refine (h.ofList _).2 fun v hv => ?_
        obtain ⟨⟨d', o⟩, hmem, rfl⟩ := List.mem_map.1 hv
        have hd' : d' ∈ ds := by
          rw [← packedOffsets_fst ds 0]; exact List.mem_map_of_mem hmem
        obtain ⟨ft, _, hft⟩ := Option.mapM_mem _ _ ds hds d' hd'
        exact ih _ _ hft _
      · cases hd
    · cases hd

/-- The value of a packed struct constant has `P`. -/
theorem packedConst_ok (f : Func) (t : TyId) (n : Int) :
    ∀ r, (packedConst f t n).run = some (.ok r) → P r := by
  intro r hr
  unfold packedConst at hr
  split at hr
  · rename_i d hd
    cases hr
    unfold packedStruct? at hd
    split at hd
    · split at hd
      · exact h.ofBits_packedOf _ _ _ _ hd _
      · cases hd
    · cases hd
  · cases hr

/-- The value of a packed `@bitCast` has `P`. -/
theorem packedBitCast_ok {f : Func} {src dst : TyId} {d₁ d₂ : PackedDict}
    (hc : packedCast? f src dst = some (d₁, d₂)) (x : Value) :
    ∀ r, (packedBitCast d₁ d₂ x).run = some (.ok r) → P r := by
  intro r hr
  unfold packedBitCast at hr
  split at hr
  · split at hr
    · obtain ⟨b, _, hr⟩ := Result.bind_ok hr
      unfold Zig.Packed.ofBits? at hr
      split at hr
      · cases hr; exact h.ofBits_packedOf _ _ _ _ (packedCast?_snd hc) _
      · cases hr
    · cases hr
  · cases hr

/-- The pointee dictionary of a bit-pointer makes values with `P` of bits. -/
theorem bitAccess_ofBits {f : Func} {o : Option TyId} {host off : Nat} {d : PackedDict}
    (hb : o.bind (bitAccess? f) = some (host, off, d)) :
    ∀ b, P (@Zig.Packed.ofBits Value d.bits d.inst b) := by
  obtain ⟨t, _, hb⟩ := Option.bind_eq_some_iff.1 hb
  unfold bitAccess? at hb
  split at hb
  · split at hb
    · rename_i h₂
      split at hb
      · cases hb
        obtain ⟨c, _, hc⟩ := Option.bind_eq_some_iff.1 h₂
        exact h.ofBits_packedOf _ _ _ _ hc
      · cases hb
    · cases hb
  · cases hb

/-- A load through a bit-pointer gives a value of its dictionary's bits. -/
theorem loadBits_ok {d : PackedDict} (hd : ∀ b, P (@Zig.Packed.ofBits Value d.bits d.inst b))
    (host align off : Nat) (p : Zig.Ptr) (m : Zig.Mem) :
    ∀ r, ((@Zig.loadBits Value d.bits d.inst host align off p).run m).run = some (.ok r) → P r.1 := by
  intro r hr
  unfold Zig.loadBits at hr
  rw [StateT.run_bind] at hr
  obtain ⟨⟨bs, m'⟩, _, hr⟩ := Result.bind_ok hr
  try dsimp only at hr
  split at hr
  · change ((StateT.lift (@Zig.Packed.ofBits? Value d.bits d.inst _) : Zig.MemM Value).run m').run =
      some (.ok r) at hr
    rw [StateT.run_lift] at hr
    obtain ⟨a, ha, hk⟩ := Result.bind_ok hr
    cases hk
    unfold Zig.Packed.ofBits? at ha
    split at ha
    · cases ha; exact hd _
    · cases ha
  · change ((StateT.lift (throw .unspecified : Zig.Result Value) : Zig.MemM Value).run m').run =
      some (.ok r) at hr
    rw [StateT.run_lift] at hr
    obtain ⟨a, ha, _⟩ := Result.bind_ok hr
    cases ha

/-- A packed struct's dictionary decodes a value of its bits. -/
theorem decodes_packedEnc (size align : Nat) (d : PackedDict)
    (hd : ∀ b, P (@Zig.Packed.ofBits Value d.bits d.inst b)) :
    ∀ bs v, ((packedEnc size align d).decode bs).run = some (.ok v) → P v := by
  intro bs v hv
  have hv' : ((Zig.Enc.decode bs : Zig.Result (BitVec d.bits)) >>= fun b =>
      @Zig.Packed.ofBits? Value d.bits d.inst b).run = some (.ok v) := hv
  obtain ⟨b, _, hv'⟩ := Result.bind_ok hv'
  unfold Zig.Packed.ofBits? at hv'
  split at hv'
  · cases hv'; exact hd b
  · cases hv'

theorem decodes_packedEncOf {k : Bool} {l : Option Layout} {d : Option PackedDict}
    {e : Zig.Enc Value} (he : packedEncOf k l d = some e)
    (hd : ∀ d', d = some d' → ∀ b, P (@Zig.Packed.ofBits Value d'.bits d'.inst b)) :
    ∀ bs v, (e.decode bs).run = some (.ok v) → P v := by
  unfold packedEncOf at he
  split at he
  · split at he
    · split at he
      · cases he
        exact h.decodes_packedEnc _ _ _ (hd _ rfl)
      · cases he
    · cases he
  · cases he

mutual

/-- A constant aggregate has `P`. -/
theorem constAgg_ok (f : Func) :
    ∀ (v : Val) (r : Value), (Sem.constAgg f v).run = some (.ok r) → P r
  | .int t n, r, hr => by
    simp only [Sem.constAgg] at hr; split at hr
    · cases hr; exact h.int ..
    · exact h.packedConst_ok f t n r hr
  | .enumTag t n, r, hr => by
    simp only [Sem.constAgg, Sem.constVal] at hr; split at hr <;> cases hr; exact h.int ..
  | .float t bits, r, hr => by
    simp only [Sem.constAgg, Sem.constVal] at hr; split at hr <;> cases hr; exact h.float ..
  | .bool b, r, hr => by simp only [Sem.constAgg] at hr; cases hr; exact h.bool _
  | .void, r, hr => by simp only [Sem.constAgg] at hr; cases hr; exact h.void
  | .optNull t, r, hr => by
    simp only [Sem.constAgg] at hr; split at hr <;> cases hr; exact h.optNone
  | .optSome t v, r, hr => by
    simp only [Sem.constAgg] at hr; split at hr
    · obtain ⟨a, ha, hr⟩ := Result.bind_ok hr; cases hr; exact h.optSome _ (constAgg_ok f v a ha)
    · cases hr
  | .agg t ⟨elems⟩, r, hr => by
    simp only [Sem.constAgg] at hr; split at hr
    · obtain ⟨vs, hvs, hr⟩ := Result.bind_ok hr; cases hr
      exact (h.ofList vs).2 (constAggs_ok f elems vs hvs)
    · cases hr
  | .unionVal t idx v, r, hr => by
    simp only [Sem.constAgg] at hr; split at hr
    · rename_i tag htag
      split at hr
      · obtain ⟨a, ha, hr⟩ := Result.bind_ok hr; cases hr
        exact h.pair (h.unionTagVal htag) (constAgg_ok f v a ha)
      · cases hr
    · cases hr
  | .inst .., r, hr | .undef .., r, hr | .func .., r, hr | .err .., r, hr
  | .errUnionErr .., r, hr | .errUnionOk .., r, hr
  | .ptrConst .., r, hr | .ptrNull .., r, hr | .ptrOther .., r, hr | .ptrInt .., r, hr
  | .sliceConst .., r, hr => by simp only [Sem.constAgg] at hr; cases hr

theorem constAggs_ok (f : Func) :
    ∀ (l : List Val) (rs : List Value), (Sem.constAggs f l).run = some (.ok rs) → ∀ r ∈ rs, P r
  | [], rs, hr => by simp only [Sem.constAggs] at hr; cases hr; simp
  | e :: es, rs, hr => by
    simp only [Sem.constAggs] at hr
    obtain ⟨a, ha, hr⟩ := Result.bind_ok hr
    obtain ⟨as, has, hr⟩ := Result.bind_ok hr
    cases hr
    intro r hmem
    rcases List.mem_cons.1 hmem with rfl | hmem
    · exact constAgg_ok f e _ ha
    · exact constAggs_ok f es as has r hmem

end

/-- The sentinel of an array type (`sentinelValue?`), a constant aggregate, has `P`. -/
theorem sentinel (f : Func) (t : TyId) : ∀ v ∈ (sentinelValue? f t).toList, P v := by
  intro v hv
  unfold sentinelValue? at hv
  split at hv
  · split at hv
    · rename_i hs; simp only [Option.toList_some, List.mem_singleton] at hv; subst hv
      exact h.constAgg_ok _ _ _ hs
    · simp at hv
  · simp at hv

/-- An `aggregate_init`'s value, its operands' values and then its type's sentinel, has `P` when
they have. -/
theorem ofList_sentinel (f : Func) (t : TyId) (vs : List Value) (hvs : ∀ v ∈ vs, P v) :
    P (.ofList (vs ++ (sentinelValue? f t).toList)) :=
  (h.ofList _).2 fun v hv => (List.mem_append.1 hv).elim (hvs v) (h.sentinel f t v)

theorem decodes_structEnc (size align : Nat) (parts : List (Nat × Zig.Enc Value))
    (hparts : ∀ part ∈ parts, ∀ bs v, (part.2.decode bs).run = some (.ok v) → P v) :
    ∀ bs v, ((structEnc size align parts).decode bs).run = some (.ok v) → P v := by
  intro bs v hv
  have hv' : ((parts.mapM fun part => @Zig.Enc.decodeAt Value part.2 bs part.1) >>= fun vs =>
      (pure (Value.ofList vs) : Zig.Result Value)).run = some (.ok v) := hv
  obtain ⟨vs, hvs, hv'⟩ := Result.bind_ok hv'
  cases hv'
  exact (h.ofList vs).2 (Result.mapM_ok _ parts vs hvs fun part hp r hr => hparts part hp _ r hr)

theorem decodes_structEncOf {l : Option Layout} {n : Nat} {encs : Option (List (Zig.Enc Value))}
    {e : Zig.Enc Value} (he : structEncOf l n encs = some e)
    (hencs : ∀ es, encs = some es → ∀ e' ∈ es, ∀ bs v, (e'.decode bs).run = some (.ok v) → P v) :
    ∀ bs v, (e.decode bs).run = some (.ok v) → P v := by
  unfold structEncOf at he
  split at he
  · split at he
    · split at he
      · cases he
        exact h.decodes_structEnc _ _ _ fun part hp =>
          hencs _ rfl part.2 (List.of_mem_zip (a := part.1) (b := part.2) hp).2
      · cases he
    · cases he
  · cases he

/-- An optional's dictionary (`optEncOf`) decodes `null` or a payload: a pointer or a slice for an
optional pointer or slice, else what the payload's dictionary `e0` decodes. -/
theorem decodes_optEncOf (hp : ∀ p, P (.ptr p)) (hs : ∀ s, P (.slice s)) {f : Func} {t c : TyId}
    {e0 : Option (Zig.Enc Value)} {e : Zig.Enc Value} (he : optEncOf f t c e0 = some e)
    (he0 : ∀ e', e0 = some e' → ∀ bs v, (e'.decode bs).run = some (.ok v) → P v) :
    ∀ bs v, (e.decode bs).run = some (.ok v) → P v := by
  unfold optEncOf at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (cases he
       unfold optPtrEnc
       exact decodes_encVia_of _ _ _ fun o => by
         cases o with
         | none => exact h.optNone
         | some p => exact h.optSome _ (hp p))
    | (cases he
       unfold optSliceEnc
       exact decodes_encVia_of _ _ _ fun o => by
         cases o with
         | none => exact h.optNone
         | some s => exact h.optSome _ (hs s))
    | (obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he
       exact decodes_encVia (decodes_optionWith (he0 _ he')) _ _ fun o ho => by
         cases o with
         | none => exact h.optNone
         | some a => exact h.optSome a (ho a rfl))

/-- A decoded vector is the aggregate of its decoded lanes, each made by `inj`. -/
theorem decodes_vecEnc {α : Type} (n : Nat) (e : Zig.Enc (Zig.Vec α n)) (inj : α → Value)
    (proj : Value → Option α) (hinj : ∀ a, P (inj a)) :
    ∀ bs v, ((vecEnc n e inj proj).decode bs).run = some (.ok v) → P v :=
  decodes_encVia_of _ _ _ fun v => (h.ofList _).2 fun x hx => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    exact hinj a

/-- A vector of integer or `bool` lanes (`vecEncOf`) decodes values with `P`. -/
theorem decodes_vecEncOf {f : Func} {t : TyId} {n : Nat} {c : TyId} {e : Zig.Enc Value}
    (he : vecEncOf f t n c = some e) : ∀ bs v, (e.decode bs).run = some (.ok v) → P v := by
  unfold vecEncOf at he
  have he' := Option.eq_some_of_filter_eq_some he
  unfold vecLaneEnc at he'
  split at he'
  · split at he'
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 he'
      exact h.decodes_vecEnc _ _ _ _ (h.int _ _)
    · split at he'
      · cases he'
        exact h.decodes_vecEnc _ _ _ _ (h.int _ _)
      · cases he'
  · split at he' <;> cases he' <;> exact h.decodes_vecEnc _ _ _ _ h.bool
  · cases he'

/-- A value that a memory dictionary of `encOf` decodes has `P`, when pointers and slices have
it. -/
theorem decodes_encOf (hp : ∀ p, P (.ptr p)) (hs : ∀ s, P (.slice s)) (f : Func) :
    ∀ n t e, encOf f n t = some e → ∀ bs v, (e.decode bs).run = some (.ok v) → P v := by
  intro n
  induction n with
  | zero => intro t e he; cases he
  | succ n ih =>
    intro t e he
    rw [encOf] at he
    split at he
    · obtain ⟨e0, _, rfl⟩ := Option.map_eq_some_iff.1 he
      exact decodes_encVia_of _ _ _ (h.int _ _)
    · obtain ⟨fmt, _, he⟩ := Option.bind_eq_some_iff.1 he
      unfold floatEnc at he
      split at he
      · cases he
        exact decodes_encVia_of _ _ _ (h.float fmt)
      · cases he
    · cases he
      exact decodes_encVia_of _ _ _ h.bool
    · cases he
      exact decodes_encVia_of _ _ _ fun _ => h.void
    · split at he
      · cases he
        exact decodes_encVia_of _ _ _ hp
      · split at he
        · cases he
          exact decodes_encVia_of _ _ _ hs
        · cases he
    · exact h.decodes_optEncOf hp hs he fun e' he' => ih _ _ he'
    · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he
      exact decodes_encVia (decodes_vectorWith (ih _ _ he') _) _ _ fun v hv => (h.ofList _).2 hv
    · exact h.decodes_vecEncOf he
    · split at he
      · exact h.decodes_packedEncOf he fun d hd => h.ofBits_packedOf _ _ _ _ hd
      · exact h.decodes_structEncOf he fun es hes e' he' => by
          obtain ⟨ft, _, hft⟩ := Option.mapM_mem _ _ es hes e' he'
          exact ih _ _ hft
    · exact h.decodes_structEncOf he fun es hes e' he' => by
        obtain ⟨ft, _, hft⟩ := Option.mapM_mem _ _ es hes e' he'
        exact ih _ _ hft
    · split at he
      · obtain ⟨e0, _, rfl⟩ := Option.map_eq_some_iff.1 he
        exact decodes_enumEnc _ _ _ _ _ (h.int _ _)
      · cases he
    · split at he
      · exact h.decodes_unionEncOf he (fun _ hte => ih _ _ hte) fun ps hps part hp => by
          obtain ⟨⟨⟨_, ft⟩, k⟩, _, hft⟩ := Option.mapM_mem _ _ ps hps part hp
          dsimp only at hft
          obtain ⟨tv, _, he'⟩ := Option.bind_eq_some_iff.1 hft
          obtain ⟨e', he'', rfl⟩ := Option.map_eq_some_iff.1 he'
          exact ih _ _ he''
      · cases he
    · cases he

/-- A value loaded through `loadEnc` has `P`, when pointers and slices have it. -/
theorem loadEnc_ok (hp : ∀ p, P (.ptr p)) (hs : ∀ s, P (.slice s)) (f : Func) (t : TyId)
    (p : Zig.Ptr) (align : Nat) (m : Zig.Mem) :
    ∀ r, ((loadEnc f t p align).run m).run = some (.ok r) → P r.1 := by
  intro r hr
  unfold loadEnc at hr
  split at hr
  · rename_i e he
    unfold encFor at he
    split at he
    · cases he
    · split at he
      · exact load_decodes (h.decodes_encOf hp hs _ _ _ _ he) _ _ _ r hr
      · cases he
  · rw [StateT.run_lift] at hr
    obtain ⟨a, ha, _⟩ := Result.bind_ok hr
    cases ha

end PartWise

end Air2Lean.Sem
