import Air2Lean.SemReads
import Air2Lean.SemErrLoad

/-!
# A decode gives a value or an error of a read

A caller of a view function reads the callee's items before the call, and the interpreter's callee reads
them one by one (`RelN.readSlice`, `Air2Lean/SemCallers.lean`). The two may differ only in an error of a read
(`ReadErr`), so the item's dictionary must have no other result (`DecodesUb`). Every dictionary of the
interpreter has this (`encOf_decodesUb`), and so has the generated one of the same type (`Stored.decodesUb`),
whatever the item is: an integer with padding bits, a struct, an optional, an error union.
-/

namespace Air2Lean.Sem

open Zig

/-- Is `x` a value or an error of a read? -/
def readable {α : Type} (x : Result α) : Bool :=
  match x.run with
  | none => false
  | some (.ok _) => true
  | some (.error e) => e matches .illegal | .unspecified

section Readable

variable {α β : Type}

theorem readable_pure (a : α) : readable (pure a : Result α) = true := rfl
theorem readable_illegal : readable (throw .illegal : Result α) = true := rfl
theorem readable_unspecified : readable (throw .unspecified : Result α) = true := rfl

theorem readable_bind {x : Result α} {f : α → Result β} (hx : readable x = true)
    (hf : ∀ a, readable (f a) = true) : readable (x >>= f) = true := by
  unfold readable at hx ⊢
  rw [Result.run_bind']
  generalize x.run = r at hx ⊢
  rcases r with _ | (e | a)
  · exact hx
  · exact hx
  · exact hf a

theorem readable_map {x : Result α} {f : α → β} (hx : readable x = true) : readable (f <$> x) = true := by
  unfold readable at hx ⊢
  rw [ExceptT.run_map]
  generalize x.run = r at hx ⊢
  rcases r with _ | (e | a) <;> exact hx

theorem readable_ite {c : Prop} [Decidable c] {x y : Result α} (hx : readable x = true) (hy : readable y = true) :
    readable (if c then x else y) = true := by
  split <;> assumption

theorem readable_mapM {f : α → Result β} : ∀ {l : List α}, (∀ a ∈ l, readable (f a) = true) →
    readable (l.mapM f) = true
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons]
    exact readable_bind (h a (.head l)) fun _ => readable_bind (readable_mapM fun b hb => h b (.tail a hb)) fun _ => rfl

theorem DecodesUb.of_readable {e : Zig.Enc α} (h : ∀ bs, readable (e.decode bs) = true) : @DecodesUb α e :=
  letI := e
  { defined := fun bs hn => by
      have h : readable (Enc.decode bs : Result α) = true := h bs
      unfold readable at h
      rw [hn] at h
      cases h
    errs := fun bs e' he => by
      have h : readable (Enc.decode bs : Result α) = true := h bs
      unfold readable at h
      rw [he] at h
      cases e' <;> first | exact .inl rfl | exact .inr rfl | cases h }

theorem DecodesUb.readable {e : Zig.Enc α} (h : @DecodesUb α e) (bs : Array Byte) : readable (e.decode bs) = true := by
  have hd := @DecodesUb.defined α e h bs
  have he := @DecodesUb.errs α e h bs
  change (e.decode bs).run ≠ none at hd
  change ∀ e', (e.decode bs).run = some (.error e') → ReadErr e' at he
  unfold Sem.readable
  rcases hx : (e.decode bs).run with _ | (e' | a)
  · exact (hd hx).elim
  · rcases he e' hx with rfl | rfl <;> rfl
  · rfl

end Readable

/-! ## ZigLean's dictionaries -/

theorem readable_intOfBytes (n : Nat) (bs : Array Byte) (t : Bool) : readable (intOfBytes n bs t) = true := by
  unfold readable
  rcases hx : (intOfBytes n bs t).run with _ | (e | a)
  · exact (intOfBytes_run_ne_none n bs t hx).elim
  · rcases intOfBytes_errs n bs t hx with rfl | rfl <;> rfl
  · rfl

theorem readable_intOfBytesOf (o : ByteOrder) (n : Nat) (bs : Array Byte) (t : Bool) :
    readable (intOfBytesOf o n bs t) = true := by
  cases o <;> exact readable_intOfBytes ..

theorem decodesUb_intEncOf (o : ByteOrder) (n : Nat) (c : Option Nat) : @DecodesUb _ (intEncOf o n c) :=
  .of_readable fun _ => readable_intOfBytesOf ..

theorem decodesUb_intEncExt (o : ByteOrder) (s : Bool) (n : Nat) (c : Option Nat) : @DecodesUb _ (intEncExt o s n c) :=
  .of_readable fun _ => readable_bind (readable_intOfBytesOf ..) fun _ => readable_ite rfl rfl

theorem decodesUb_boolEncLoose : @DecodesUb _ boolEncLoose := .of_readable fun bs => by
  change readable (match (bs[0]? : Option Byte) with
    | some (.int x) => if x = 0 then pure false else if x = 1 then pure true else throw .illegal
    | some (.mask d x) =>
      if d ≠ 1 then throw .unspecified
      else if x = 0 then pure false else if x = 1 then pure true else throw .illegal
    | _ => throw .unspecified) = true
  repeat' split
  all_goals rfl

theorem decodesUb_floatEncOf (o : ByteOrder) (fmt : FloatFmt) (c : Option Nat) (ws : List Nat) :
    @DecodesUb _ (floatEncOf o fmt c ws) := by
  cases ws
  · exact .of_readable fun _ => readable_bind (readable_intOfBytesOf ..) fun _ => rfl
  · exact .of_readable fun _ => readable_bind (readable_intOfBytes ..) fun _ => rfl

theorem readable_handleOfBytes (n : Nat) (bs : Array Byte) : readable (handleOfBytes n bs) = true := by
  unfold handleOfBytes
  repeat' split
  all_goals rfl

theorem decodesUb_ptrEnc (w : PtrWidth) : @DecodesUb _ (ptrEnc w) := .of_readable fun bs => by
  change readable (match (bs[0]? : Option Byte) with
    | some (.ptrFrag p _) =>
      if bs.extract 0 w.bytes == ptrFrags w p then pure p else throw .unspecified
    | some (.int _) => throw .illegal
    | _ => throw .unspecified) = true
  repeat' split
  all_goals rfl

theorem decodesUb_sliceEnc (w : PtrWidth) : @DecodesUb _ (sliceEnc w) :=
  .of_readable fun _ => readable_bind ((decodesUb_ptrEnc w).readable _) fun _ =>
    readable_bind (readable_intOfBytes ..) fun _ => rfl

theorem decodesUb_sliceEncOf (o : ByteOrder) : @DecodesUb _ (sliceEncOf o) :=
  .of_readable fun _ => readable_bind ((decodesUb_ptrEnc .w64).readable _) fun _ =>
    readable_bind (readable_intOfBytesOf ..) fun _ => rfl

theorem decodesUb_optPtrEnc (w : PtrWidth) : @DecodesUb _ (Zig.optPtrEnc w) :=
  .of_readable fun _ => readable_ite (readable_pure _) (readable_map ((decodesUb_ptrEnc w).readable _))

theorem decodesUb_optSliceEnc (w : PtrWidth) : @DecodesUb _ (Zig.optSliceEnc w) :=
  .of_readable fun _ => readable_ite (readable_pure _) (readable_map ((decodesUb_sliceEnc w).readable _))

theorem decodesUb_optSliceEncOf (o : ByteOrder) : @DecodesUb _ (optSliceEncOf o) :=
  .of_readable fun _ => readable_ite (readable_pure _) (readable_map ((decodesUb_sliceEncOf o).readable _))

theorem decodesUb_nullablePtrEncOf (w : PtrWidth) : @DecodesUb _ (nullablePtrEncOf w) :=
  .of_readable fun _ => readable_ite (readable_pure _) ((decodesUb_ptrEnc w).readable _)

theorem decodesUb_nullableSliceEncOf (w : PtrWidth) : @DecodesUb _ (nullableSliceEncOf w) :=
  .of_readable fun _ => readable_bind ((decodesUb_nullablePtrEncOf w).readable _) fun _ =>
    readable_bind (readable_intOfBytes ..) fun _ => rfl

theorem decodesUb_nullableSliceEncAt (o : ByteOrder) : @DecodesUb _ (nullableSliceEncAt o) :=
  .of_readable fun _ => readable_bind ((decodesUb_nullablePtrEncOf .w64).readable _) fun _ =>
    readable_bind (readable_intOfBytesOf ..) fun _ => rfl

theorem readable_errOfBytesW (b : Nat) (bs : Array Byte) : readable (errOfBytesW b bs) = true := by
  unfold errOfBytesW
  dsimp only
  repeat' split
  all_goals rfl

theorem decodesUb_errorEncW (b : Nat) (d : ErrorDomain) : @DecodesUb _ (errorEncW b d) :=
  .of_readable fun _ => readable_bind (readable_errOfBytesW ..) fun r => by
    cases r with
    | none => rfl
    | some _ => exact readable_ite rfl rfl

theorem decodesUb_optionalErrorEncW (b : Nat) (d : ErrorDomain) : @DecodesUb _ (optionalErrorEncW b d) :=
  .of_readable fun _ => readable_bind (readable_errOfBytesW ..) fun r => by
    cases r with
    | none => rfl
    | some _ => exact readable_ite rfl rfl

section Containers

variable {α : Type} {e : Zig.Enc α} (h : @DecodesUb α e)
include h

theorem decodesUb_optionWith : @DecodesUb _ (Enc.optionWith e) := .of_readable fun bs => by
  change readable (match (bs[e.size]? : Option Byte) with
    | some (.int 0) => pure none
    | some (.int 1) => some <$> e.decode bs
    | some (.int _) => throw .illegal
    | _ => throw .unspecified) = true
  split
  · rfl
  · exact readable_map (h.readable _)
  · rfl
  · rfl

theorem decodesUb_vectorWith (n : Nat) : @DecodesUb _ (Enc.vectorWith n e) := .of_readable fun bs => by
  change readable (do
    let xs ← (Array.range n).mapM fun i => (e.decode (bs.extract (i * e.size) ((i + 1) * e.size)) : Result α)
    if h : xs.size = n then pure ⟨xs, h⟩ else throw .unspecified : Result (Vector α n)) = true
  refine readable_bind ?_ fun _ => by split <;> rfl
  rw [Array.mapM_eq_mapM_toList]
  exact readable_map (readable_mapM fun _ _ => h.readable _)

theorem decodesUb_stridedEnc (n al : Nat) : @DecodesUb _ (@Vec.stridedEnc α e n al) :=
  .of_readable fun _ => readable_bind ((decodesUb_vectorWith h n).readable _) fun _ => rfl

theorem decodesUb_errorUnionWithW (b : Nat) : @DecodesUb _ (Enc.errorUnionWithW b e) :=
  .of_readable fun _ => readable_bind (readable_errOfBytesW ..) fun r => by
    cases r with
    | none => exact readable_map (h.readable _)
    | some _ => rfl

theorem decodesUb_errorUnionEncW (b : Nat) (d : ErrorDomain) : @DecodesUb _ (errorUnionEncW b d e) :=
  .of_readable fun _ => readable_bind ((decodesUb_errorUnionWithW h b).readable _) fun r => by
    cases r with
    | ok _ => rfl
    | error _ => exact readable_ite rfl rfl

theorem decodesUb_future : @DecodesUb _ (@Zig.Future.instEnc α e) := .of_readable fun bs => by
  refine readable_bind (readable_bind (readable_handleOfBytes ..) fun t => by cases t <;> rfl) fun _ =>
    readable_bind ?_ fun _ => rfl
  unfold Zig.Future.decodeResult
  exact readable_ite rfl (readable_map (h.readable _))

end Containers

/-! ## The dictionaries of the interpreter -/

theorem decodesUb_encVia {α : Type} {e : Zig.Enc α} (h : @DecodesUb α e) (inj : α → Value) (proj : Value → Option α) :
    @DecodesUb _ (encVia e inj proj) :=
  .of_readable fun _ => readable_map (h.readable _)

theorem decodesUb_intEncAt (f : Func) (w : Nat) (c : Option Nat) : @DecodesUb _ (intEncAt f w c) := by
  unfold intEncAt
  cases f.dialect.endian <;> cases c <;>
    first
      | exact decodesUb_intEncOf .little w none
      | exact decodesUb_intEncOf .big w none
      | exact decodesUb_intEncOf (byteOrder f) w _

theorem intEnc_decodesUb {f : Func} {s : Bool} {w : Nat} {e : Zig.Enc (BitVec w)} (he : intEnc f s w = some e) :
    @DecodesUb _ e := by
  have at_ (c : Option Nat) (he : (if w == 8 * intSizeAt c w then some (intEncAt f w c)
      else match f.dialect.intPadding with
        | .extended => some (intEncExt (byteOrder f) s w c)
        | .loose => some (intEncAt f w c)
        | .unknown => none) = some e) : @DecodesUb _ e := by
    split at he
    · cases he; exact decodesUb_intEncAt ..
    · split at he <;> cases he
      · exact decodesUb_intEncExt ..
      · exact decodesUb_intEncAt ..
  unfold intEnc withIntCap at he
  split at he <;> exact at_ _ he

theorem boolEnc_decodesUb (f : Func) : @DecodesUb _ (boolEnc f) := by
  unfold boolEnc withBoolEnc
  cases f.dialect.intPadding <;>
    first | exact decodesUb_boolEncLoose | exact (inferInstance : DecodesUb Bool)

theorem decodesUb_unit : @DecodesUb Unit inferInstance := .of_readable fun _ => rfl

theorem decodesUb_handle {α : Type} {e : Zig.Enc α} {n : Nat} {k : ModelHandle → Result α}
    (he : ∀ bs, e.decode bs = handleOfBytes n bs >>= k) (hk : ∀ h, readable (k h) = true) : @DecodesUb α e :=
  .of_readable fun bs => by rw [he]; exact readable_bind (readable_handleOfBytes ..) hk

theorem vecEncOf_decodesUb {f : Func} {t : TyId} {n : Nat} {c : TyId} {e : Zig.Enc Value} (he : vecEncOf f t n c = some e) :
    @DecodesUb _ e := by
  unfold vecEncOf at he
  have he' := Option.eq_some_of_filter_eq_some he
  have packed {m : Nat} {α : Type} (o : ByteOrder) (bs : Array Byte) (k : BitVec m → α) :
      readable (intOfBytesOf o m bs false >>= fun x => pure (k x)) = true :=
    readable_bind (readable_intOfBytesOf ..) fun _ => rfl
  unfold vecLaneEnc at he'
  dsimp only at he'
  split at he'
  · split at he'
    · obtain ⟨_, hi, rfl⟩ := Option.map_eq_some_iff.1 he'
      exact decodesUb_encVia (decodesUb_stridedEnc (intEnc_decodesUb hi) ..) _ _
    · cases he'
  · split at he' <;> cases he'
    exact decodesUb_encVia (.of_readable fun _ => packed ..) _ _
  · obtain ⟨fmt, _, he'⟩ := Option.bind_eq_some_iff.1 he'
    split at he' <;> split at he' <;> cases he'
    · exact decodesUb_encVia (decodesUb_stridedEnc (decodesUb_floatEncOf ..) ..) _ _
    · exact decodesUb_encVia (.of_readable fun _ => packed ..) _ _
  · split at he'
    · cases he'
    · split at he' <;> cases he'
      · exact decodesUb_encVia (.of_readable fun _ => packed .little ..) _ _
      · exact decodesUb_encVia (decodesUb_stridedEnc inferInstance ..) _ _
      · exact decodesUb_encVia (.of_readable fun _ => packed ..) _ _
  · cases he'

theorem decodesUb_packedEnc (s : PackedStore) (d : PackedDict) : @DecodesUb _ (packedEnc s d) := by
  have hb : @DecodesUb _ (backingEnc s d.bits) := by
    unfold backingEnc
    cases s.padFirst
    · exact decodesUb_intEncOf s.order d.bits s.cap
    · exact .of_readable fun _ => readable_ite (readable_intOfBytes ..) readable_unspecified
  exact .of_readable fun _ => readable_bind (hb.readable _) fun _ => readable_ite rfl rfl

theorem packedEncOf_decodesUb {f : Func} {t : TyId} {d : Option PackedDict} {e : Zig.Enc Value}
    (he : packedEncOf f t d = some e) : @DecodesUb _ e := by
  unfold packedEncOf at he
  split at he
  · dsimp only at he
    split at he <;> cases he
    exact decodesUb_packedEnc ..
  · cases he

theorem decodesUb_structEnc (size al : Nat) {parts : List (Nat × Zig.Enc Value)} (h : ∀ p ∈ parts, @DecodesUb _ p.2) :
    @DecodesUb _ (structEnc size al parts) :=
  .of_readable fun _ => readable_bind (readable_mapM fun p hp => (h p hp).readable _) fun _ => rfl

theorem structEncOf_decodesUb {l : Option Layout} {n : Nat} {encs : Option (List (Zig.Enc Value))} {e : Zig.Enc Value}
    (he : structEncOf l n encs = some e) (h : ∀ es, encs = some es → ∀ e' ∈ es, @DecodesUb _ e') : @DecodesUb _ e := by
  unfold structEncOf at he
  split at he
  · split at he
    · split at he <;> cases he
      exact decodesUb_structEnc _ _ fun ⟨_, _⟩ hp => h _ rfl _ (List.of_mem_zip hp).2
    · cases he
  · cases he

theorem optEncOf_decodesUb {f : Func} {t c : TyId} {e0 : Option (Zig.Enc Value)} {e : Zig.Enc Value}
    (he : optEncOf f t c e0 = some e) (h0 : ∀ e', e0 = some e' → @DecodesUb _ e') : @DecodesUb _ e := by
  unfold optEncOf at he
  obtain he | he := ite_eq_or he
  · obtain ⟨w, rfl⟩ := optPtrEnc_some he
    exact decodesUb_encVia (decodesUb_optPtrEnc w) _ _
  obtain he | he := ite_eq_or he
  · obtain ⟨o, rfl⟩ | rfl := optSliceEnc_some he
    · exact decodesUb_encVia (decodesUb_optSliceEncOf o) _ _
    · exact decodesUb_encVia (decodesUb_optSliceEnc .w32) _ _
  obtain he | he := ite_eq_or he
  · obtain ⟨⟨b, d⟩, _, rfl⟩ := Option.map_eq_some_iff.1 he
    exact decodesUb_encVia (decodesUb_optionalErrorEncW b d) _ _
  obtain he | he := ite_eq_or he
  · split at he
    · cases he
      exact decodesUb_encVia (decodesUb_optionWith (h0 _ rfl)) _ _
    · split at he <;> cases he
      exact decodesUb_encVia (.of_readable fun _ => rfl) _ _
  · cases he

theorem errUnionEncOf_decodesUb {f : Func} {t s : TyId} {e0 : Option (Zig.Enc Value)} {e : Zig.Enc Value}
    (he : errUnionEncOf f t s e0 = some e) (h0 : ∀ e', e0 = some e' → @DecodesUb _ e') : @DecodesUb _ e := by
  unfold errUnionEncOf at he
  split at he
  · next b d e' _ hpe =>
    have hp : @DecodesUb _ e' := (payloadOrNever_some hpe).elim (h0 _) fun h =>
      h ▸ decodesUb_encVia (.of_readable fun _ => rfl) _ _
    split at he <;> cases he
    unfold errUnionEnc
    refine decodesUb_encVia ?_ _ _
    cases d with
    | none => exact decodesUb_errorUnionWithW hp b
    | some d => exact decodesUb_errorUnionEncW hp b d
  · cases he

theorem decodesUb_unionEnc (size al to po : Nat) {te : Zig.Enc Value} {parts : List (Value × Zig.Enc Value)}
    (ht : @DecodesUb _ te) (h : ∀ p ∈ parts, @DecodesUb _ p.2) : @DecodesUb _ (unionEnc size al to po te parts) :=
  .of_readable fun _ => readable_bind (ht.readable _) fun tag => by
    split
    · next hf => exact readable_bind ((h _ (List.mem_of_find?_eq_some hf)).readable _) fun _ => rfl
    · rfl

theorem unionEncOf_decodesUb {te : Option (Zig.Enc Value)} {offs l : Option (Nat × Nat)}
    {parts : Option (List (Value × Zig.Enc Value))} {e : Zig.Enc Value} (he : unionEncOf te offs l parts = some e)
    (ht : ∀ t', te = some t' → @DecodesUb _ t') (h : ∀ ps, parts = some ps → ∀ p ∈ ps, @DecodesUb _ p.2) :
    @DecodesUb _ e := by
  unfold unionEncOf at he
  split at he
  · cases he
    exact decodesUb_unionEnc _ _ _ _ (ht _ rfl) (h _ rfl)
  · split at he <;> cases he
    exact decodesUb_unionEnc _ _ _ _ (decodesUb_encVia decodesUb_unit _ _) (h _ rfl)
  · cases he

theorem untaggedEnc?_decodesUb {f : Func} {t : TyId} {size al : Nat} {e : Zig.Enc Value}
    (he : untaggedEnc? f t size al = some e) : @DecodesUb _ e := by
  have raw : @DecodesUb _ (rawEnc size al) := .of_readable fun _ => rfl
  unfold untaggedEnc? at he
  split at he
  · split at he
    · dsimp only at he
      split at he
      · cases he; exact raw
      · split at he <;> cases he
        refine .of_readable fun _ => readable_ite (readable_bind ?_ fun _ => rfl) rfl
        exact readable_ite rfl rfl
    · cases he
  · cases he; exact raw

/-- **Every memory dictionary of the interpreter gives a value or an error of a read.** -/
theorem encOf_decodesUb (f : Func) : ∀ n t e, encOf f n t = some e → @DecodesUb _ e := by
  intro n
  induction n with
  | zero => intro t e he; cases he
  | succ n ih =>
    intro t e he
    have all {l : List TyId} {es : List (Zig.Enc Value)} (hes : l.mapM (encOf f n) = some es) :
        ∀ e' ∈ es, @DecodesUb _ e' := fun e' he' => by
      obtain ⟨c, _, hc⟩ := Option.mapM_mem _ _ es hes e' he'
      exact ih _ _ hc
    rw [encOf] at he
    split at he
    · obtain ⟨e0, hi, rfl⟩ := Option.map_eq_some_iff.1 he
      exact decodesUb_encVia (intEnc_decodesUb hi) _ _
    · obtain ⟨fmt, _, he⟩ := Option.bind_eq_some_iff.1 he
      unfold floatEnc at he
      dsimp only at he
      split at he <;> cases he
      exact decodesUb_encVia (decodesUb_floatEncOf ..) _ _
    · cases he
      exact decodesUb_encVia (boolEnc_decodesUb f) _ _
    · cases he
      exact decodesUb_encVia decodesUb_unit _ _
    · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.1 he
      exact decodesUb_encVia (decodesUb_handle (fun _ => rfl) fun h => by cases h <;> rfl) _ _
    · split at he <;> cases he
      exact decodesUb_encVia (decodesUb_handle (fun _ => rfl) fun _ => readable_ite rfl rfl) _ _
    · split at he <;> cases he
      exact decodesUb_encVia (decodesUb_handle (fun _ => rfl) fun _ => readable_ite rfl rfl) _ _
    · split at he
      · obtain ⟨w, rfl⟩ := ptrValEnc_some he
        exact decodesUb_encVia (decodesUb_ptrEnc w) _ _
      · split at he
        · obtain ⟨o, rfl⟩ | rfl := sliceEncBy_some he
          · exact decodesUb_encVia (decodesUb_sliceEncOf o) _ _
          · exact decodesUb_encVia (decodesUb_sliceEnc .w32) _ _
        · split at he
          · obtain ⟨w, rfl⟩ := nullPtrEnc_some he
            exact decodesUb_encVia (decodesUb_nullablePtrEncOf w) _ _
          · split at he
            · obtain ⟨o, rfl⟩ | rfl := sliceEncBy_some he
              · exact decodesUb_encVia (decodesUb_nullableSliceEncAt o) _ _
              · exact decodesUb_encVia (decodesUb_nullableSliceEncOf .w32) _ _
            · split at he
              · obtain ⟨w, rfl⟩ := ptrValEnc_some he
                exact decodesUb_encVia (decodesUb_ptrEnc w) _ _
              · cases he
    · exact optEncOf_decodesUb he fun _ => ih _ _
    · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he
      exact decodesUb_encVia (decodesUb_vectorWith (ih _ _ he') _) _ _
    · exact vecEncOf_decodesUb he
    · split at he
      · exact packedEncOf_decodesUb he
      · exact structEncOf_decodesUb he fun es hes e' he' => by
          obtain ⟨_, _, hft⟩ := Option.mapM_mem _ _ es hes e' he'
          exact ih _ _ hft
    · exact structEncOf_decodesUb he fun _ => all
    · split at he
      · obtain ⟨e0, hi, rfl⟩ := Option.map_eq_some_iff.1 he
        exact .of_readable fun _ => readable_bind ((intEnc_decodesUb hi).readable _) fun _ => readable_ite rfl rfl
      · cases he
    · split at he
      · exact unionEncOf_decodesUb he (fun _ => ih _ _) fun ps hps part hp => by
          obtain ⟨⟨⟨_, ft⟩, k⟩, _, hft⟩ := Option.mapM_mem _ _ ps hps part hp
          dsimp only at hft
          obtain ⟨_, _, he'⟩ := Option.bind_eq_some_iff.1 hft
          obtain ⟨_, he'', rfl⟩ := Option.map_eq_some_iff.1 he'
          exact ih _ _ he''
      · cases he
    · split at he
      · obtain ⟨⟨size, al⟩, _, he⟩ := Option.bind_eq_some_iff.1 he
        exact untaggedEnc?_decodesUb he
      · cases he
    · unfold errSetEncOf at he
      repeat' split at he
      all_goals first
        | (cases he; done)
        | (cases he; exact decodesUb_encVia (decodesUb_errorEncW ..) _ _)
    · exact errUnionEncOf_decodesUb he fun _ => ih _ _
    · unfold futureEncOf at he
      split at he
      · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 (Option.eq_some_of_filter_eq_some he)
        exact decodesUb_encVia (decodesUb_future (ih _ _ he')) _ _
      · cases he
    · cases he

/-- The generated dictionary of a type gives a value or an error of a read, as the interpreter's does. -/
theorem Stored.decodesUb {α : Type} {f : Func} {n : Nat} {t : TyId} {enc : α → Value} {e : Zig.Enc α}
    (h : Stored f n t enc e) : @DecodesUb α e := by
  obtain ⟨d, hd, he⟩ := h
  refine .of_readable fun bs => ?_
  have hr := (encOf_decodesUb f n t d hd).readable bs
  rw [he.decode] at hr
  unfold readable at hr ⊢
  rw [ExceptT.run_map] at hr
  generalize (e.decode bs).run = r at hr ⊢
  rcases r with _ | (e' | a) <;> exact hr

end Air2Lean.Sem
