import Air2Lean.SemParts
import Air2Lean.SemStored
import Air2Lean.SemUndo

/-!
# Loads of errors of a declared set

The dictionary of a declared error set reads only the codes of its errors (`Zig.errorEncW`, `Zig.errorUnionEncW`), so
every error in a value that a load gives is one of its set. `encOf_errsIn` says so of the interpreter's dictionaries,
for every kind of type, and `Stored.readErrs` of what the generated code loads through the dictionary of the same
type: the value passes the type's test (`TypedOn`), and is the decoding of its encoding (`Stored.readUndo`).
-/

namespace Air2Lean.Sem

open Zig

variable {f : Func} {n : Nat} {t : TyId}

private theorem all_in (bs : Array Zig.Byte) : BytesIn (fun _ => True) bs := BytesIn.true bs

theorem errDomain?_eq {names : Array String} {d : Zig.ErrorDomain} (h : errDomain? names = some d) : d.names = names := by
  unfold errDomain? at h
  split at h <;> cases h
  rfl

/-- The errors of the codes of a declared set (`errCodes?`) are in the set. -/
theorem errIn_of_codes {s : TyId} {b : Nat} {d : Zig.ErrorDomain} (h : errCodes? f s = some (b, some d))
    {e : Zig.ErrName} (he : d.names.contains e = true) : errIn f s e = true := by
  unfold errCodes? at h
  dsimp only at h
  split at h
  · split at h
    · next ht =>
      split at h
      · obtain ⟨d', hd, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        simp only [errIn, ht]
        rw [← errDomain?_eq hd]
        exact he
      · cases h
    · cases h
    · cases h
  · cases h

theorem errIn_of_any {s : TyId} {b : Nat} (h : errCodes? f s = some (b, none)) (e : Zig.ErrName) : errIn f s e = true := by
  unfold errCodes? at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h; cases h
      · cases h
    · next ht => simp only [errIn, ht]
    · cases h
  · cases h

theorem errorEncW_decode {b : Nat} {d : Zig.ErrorDomain} {bs : Array Zig.Byte} {e : Zig.ErrName}
    (h : ((Zig.errorEncW b d).decode bs).run = some (.ok e)) : d.names.contains e = true := by
  obtain ⟨o, _, h⟩ := Result.bind_ok (x := Zig.errOfBytesW b bs) h
  cases o with
  | none => cases h
  | some e' => dsimp only at h; split at h <;> cases h; assumption

theorem optionalErrorEncW_decode {b : Nat} {d : Zig.ErrorDomain} {bs : Array Zig.Byte} {e : Zig.ErrName}
    (h : ((Zig.optionalErrorEncW b d).decode bs).run = some (.ok (some e))) : d.names.contains e = true := by
  obtain ⟨o, _, h⟩ := Result.bind_ok (x := Zig.errOfBytesW b bs) h
  cases o with
  | none => cases h
  | some e' => dsimp only at h; split at h <;> cases h; assumption

theorem errorUnionEncW_decode {α : Type} {b : Nat} {d : Zig.ErrorDomain} {p : Zig.Enc α} {bs : Array Zig.Byte}
    {e : Zig.ErrName} (h : ((Zig.errorUnionEncW b d p).decode bs).run = some (.ok (.error e))) :
    d.names.contains e = true := by
  obtain ⟨w, _, h⟩ := Result.bind_ok (x := (Zig.Enc.errorUnionWithW b p).decode bs) h
  cases w with
  | ok v => cases h
  | error e' => dsimp only at h; split at h <;> cases h; assumption

/-- The values that the dictionary `e` decodes have `errsIn` at the type `t`. -/
private abbrev Reads (f : Func) (n : Nat) (t : TyId) (e : Zig.Enc Value) : Prop :=
  ∀ bs v, (e.decode bs).run = some (.ok v) → errsIn f n t v = true

/-- A pointer or a slice holds no error. -/
private theorem errsIn_ptr {c : TyId} (h : (f.types[c]? matches some (.ptr ..)) = true) (v : Value) :
    errsIn f n c v = true := by
  cases n with
  | zero => rfl
  | succ n => unfold errsIn; split at h <;> simp_all

private theorem ptr_of_plainPtr {c : TyId} (h : f.plainPtr c = true) : (f.types[c]? matches some (.ptr ..)) = true := by
  unfold Func.plainPtr plainPtrOf at h
  split at h
  · next ht _ => rw [ht]
  · cases h

private theorem ptr_of_plainSlice {c : TyId} (h : f.plainSlice c = true) :
    (f.types[c]? matches some (.ptr ..)) = true := by
  unfold Func.plainSlice at h
  split at h
  · next ht _ => rw [ht]
  · cases h

private theorem errsIn_errName {c : TyId} {e : Zig.ErrName} (h : errIn f c e = true) : errsIn f n c (.errName e) = true := by
  cases n with
  | zero => rfl
  | succ n => unfold errsIn; split <;> simp_all [errIn]

private theorem optEncOf_errsIn {c : TyId} {e0 : Option (Zig.Enc Value)} {e : Zig.Enc Value}
    (ht : f.types[t]? = some (.optional c)) (he : optEncOf f t c e0 = some e) (h0 : ∀ e', e0 = some e' → Reads f n c e') :
    Reads f (n + 1) t e := by
  have some_ok {w : Value} (hw : errsIn f n c w = true) : errsIn f (n + 1) t (.optSome w) = true := by
    simp only [errsIn, ht]; exact hw
  have none_ok : errsIn f (n + 1) t .optNone = true := by simp only [errsIn, ht]
  have opt {α : Type} {inj : α → Value} (o : Option α) (h : ∀ a, o = some a → errsIn f n c (inj a) = true) :
      errsIn f (n + 1) t (Value.ofOpt inj o) = true := by
    cases o with
    | none => exact none_ok
    | some a => exact some_ok (h a rfl)
  intro bs v hv
  unfold optEncOf at he
  split at he
  · next hk =>
    obtain ⟨w, rfl⟩ := optPtrEnc_some he
    obtain ⟨o, _, rfl⟩ := Result.map_ok_inv hv
    exact opt o fun p _ => errsIn_ptr (ptr_of_plainPtr hk) _
  split at he
  · next hk =>
    obtain ⟨_, rfl⟩ | rfl := optSliceEnc_some he <;> obtain ⟨o, _, rfl⟩ := Result.map_ok_inv hv <;>
      exact opt o fun p _ => errsIn_ptr (ptr_of_plainSlice hk) _
  obtain he | he := ite_eq_or he
  · obtain ⟨⟨b, d⟩, hd, rfl⟩ := Option.map_eq_some_iff.1 he
    have hc : errCodes? f c = some (b, some d) := by
      unfold optErr? at hd
      rw [ht] at hd
      dsimp only at hd
      split at hd
      · next hc => split at hd <;> cases hd; exact hc
      · cases hd
    obtain ⟨o, ho, rfl⟩ := Result.map_ok_inv hv
    cases o with
    | none => exact none_ok
    | some e => exact some_ok (errsIn_errName (errIn_of_codes hc (optionalErrorEncW_decode ho)))
  obtain he | he := ite_eq_or he
  · split at he
    · cases he
      obtain ⟨o, ho, rfl⟩ := Result.map_ok_inv hv
      cases o with
      | none => exact none_ok
      | some w =>
        exact some_ok (decodes_optionWith (R := fun _ => True) (fun bs a _ h => h0 _ rfl bs a h) bs _ (all_in bs) ho w rfl)
    · split at he
      · cases he
        obtain ⟨o, _, rfl⟩ := Result.map_ok_inv hv
        exact none_ok
      · cases he
  · cases he

private theorem errUnionEncOf_errsIn {s p : TyId} {e0 : Option (Zig.Enc Value)} {e : Zig.Enc Value}
    (ht : f.types[t]? = some (.errorUnion s p)) (he : errUnionEncOf f t s e0 = some e)
    (h0 : ∀ e', e0 = some e' → Reads f n p e') : Reads f (n + 1) t e := by
  unfold errUnionEncOf at he
  split at he
  · next b d e' hc hpe =>
    have h0 : Reads f n p e' := (payloadOrNever_some hpe).elim (h0 _) fun h bs v hv => by
      subst h
      obtain ⟨a, _, _⟩ := Result.map_ok_inv hv
      exact a.elim
    split at he
    · cases he
      intro bs v hv
      obtain ⟨r, hr, rfl⟩ := Result.map_ok_inv hv
      have base : ∀ bs r, ((Zig.Enc.errorUnionWithW b e').decode bs).run = some (.ok r) →
          ∀ a, r = .ok a → errsIn f n p a = true := fun bs r h =>
        decodes_errorUnionWithW (R := fun _ => True) (fun bs a _ h => h0 bs a h) b bs r (all_in bs) h
      simp only [errsIn, ht]
      cases d with
      | none =>
        cases r with
        | ok a => exact base bs _ hr a rfl
        | error e => exact errIn_of_any hc e
      | some d =>
        cases r with
        | ok a =>
          exact decodes_errorUnionEncW (R := fun _ => True) (fun bs r _ h => base bs r h) bs _ (all_in bs) hr a rfl
        | error e => exact errIn_of_codes hc (errorUnionEncW_decode hr)
    · cases he
  · cases he

private theorem parts_errsIn {ι : Type} (g : ι → TyId) (ih : ∀ t e, encOf f n t = some e → Reads f n t e)
    (bs : Array Zig.Byte) : ∀ (fs : List ι) (es : List (Zig.Enc Value)) (offs : List Nat),
      (fs.mapM fun ft => encOf f n (g ft)) = some es → offs.length = fs.length → ∀ vs : List Value,
      ((offs.zip es).mapM fun part => @Zig.Enc.decodeAt Value part.2 bs part.1).run = some (.ok vs) →
      vs.length = fs.length ∧ ((fs.zip vs).all fun (ft, x) => errsIn f n (g ft) x) = true
  | [], es, offs, _, hl, vs, hv => by
    obtain rfl := List.length_eq_zero_iff.1 hl
    cases hv
    exact ⟨rfl, rfl⟩
  | ft :: fs, es, offs, he, hl, vs, hv => by
    rw [List.mapM_cons] at he
    obtain ⟨e, he1, he⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨es', hes, he⟩ := Option.bind_eq_some_iff.1 he
    cases he
    cases offs with
    | nil => cases hl
    | cons o offs =>
      rw [List.zip_cons_cons, List.mapM_cons] at hv
      obtain ⟨v, hv1, hv⟩ := Result.bind_ok hv
      obtain ⟨vs', hvs, hv⟩ := Result.bind_ok hv
      cases hv
      obtain ⟨hn, ha⟩ := parts_errsIn g ih bs fs es' offs hes (Nat.succ.inj hl) vs' hvs
      refine ⟨congrArg Nat.succ hn, ?_⟩
      rw [List.zip_cons_cons, List.all_cons, ha, Bool.and_true]
      exact ih _ _ he1 _ v hv1

private theorem structEncOf_errsIn {ι : Type} (g : ι → TyId) (ih : ∀ t e, encOf f n t = some e → Reads f n t e)
    {l : Option Layout} {fields : Array ι} {e : Zig.Enc Value}
    (he : structEncOf l fields.size (fields.toList.mapM fun ft => encOf f n (g ft)) = some e) (bs : Array Zig.Byte)
    (v : Value) (hv : (e.decode bs).run = some (.ok v)) :
    (v.hasCount fields.size && (fields.toList.zip (v.items?.getD [])).all fun (ft, x) => errsIn f n (g ft) x) = true := by
  unfold structEncOf at he
  split at he
  · next es hes =>
    split at he
    · split at he
      · next hn =>
        cases he
        obtain ⟨vs, hvs, hv⟩ := Result.bind_ok (x := List.mapM (fun part : Nat × Zig.Enc Value => @Zig.Enc.decodeAt Value part.2 bs part.1) _) hv
        cases hv
        obtain ⟨hl, ha⟩ := parts_errsIn g ih bs fields.toList es _ hes (by simpa using hn) vs hvs
        rw [Value.hasCount, Value.items?_ofList, Option.getD_some, ha, Bool.and_true]
        simpa using hl
      · cases he
    · cases he
  · cases he

/-- An item of a list that `g` maps has its image in the result. -/
private theorem mem_mapM {ι β : Type} {g : ι → Option β} : ∀ {l : List ι} {ys : List β}, l.mapM g = some ys →
    (∀ x ∈ l, ∀ y, g x = some y → y ∈ ys) ∧ ∀ y ∈ ys, ∃ x ∈ l, g x = some y
  | [], ys, h => by cases h; exact ⟨fun _ h => by cases h, fun _ h => by cases h⟩
  | x :: l, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨zs, hz, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨h₁, h₂⟩ := mem_mapM hz
    refine ⟨fun a ha b hb => ?_, fun b hb => ?_⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · rw [hy] at hb; cases hb; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (h₁ a ha b hb)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨x, List.mem_cons_self .., hy⟩
      · obtain ⟨a, ha, hg⟩ := h₂ b hb
        exact ⟨a, List.mem_cons_of_mem _ ha, hg⟩

/-- What a union's dictionary reads is the pair of the tag of a part and of what the part's dictionary reads. -/
private theorem unionEnc_decode {size align to po : Nat} {te : Zig.Enc Value} {parts : List (Value × Zig.Enc Value)}
    {bs : Array Zig.Byte} {v : Value} (hv : ((unionEnc size align to po te parts).decode bs).run = some (.ok v)) :
    ∃ g e x, (g, e) ∈ parts ∧ v = .ofList [g, x] ∧ ∃ bs', (e.decode bs').run = some (.ok x) := by
  obtain ⟨g, -, hv⟩ := Result.bind_ok (x := @Zig.Enc.decodeAt Value te bs to) hv
  dsimp only at hv
  split at hv
  · next a e hf =>
    obtain ⟨x, hx, hv⟩ := Result.bind_ok hv
    cases hv
    have hg := List.find?_some hf
    simp only [beq_iff_eq] at hg
    subst hg
    exact ⟨_, e, x, List.mem_of_find?_eq_some hf, rfl, _, hx⟩
  · cases hv

private theorem unionEncOf_errsIn {name layout : String} {tag : TyId} {fields : Array (String × TyId)} {e : Zig.Enc Value}
    {te : Option (Zig.Enc Value)} {offs l : Option (Nat × Nat)}
    (ht : f.types[t]? = some (.union name layout (some tag) fields)) (ih : ∀ t e, encOf f n t = some e → Reads f n t e)
    (he : unionEncOf te offs l ((unionParts f fields).mapM fun ((_, ft), k) =>
      (unionTagVal? f t k).bind fun tv => (encOf f n ft).map fun e => (tv, e)) = some e) : Reads f (n + 1) t e := by
  intro bs v hv
  have key : ∃ g e' x, (∃ parts, (unionParts f fields).mapM (fun ((_, ft), k) =>
      (unionTagVal? f t k).bind fun tv => (encOf f n ft).map fun e => (tv, e)) = some parts ∧ (g, e') ∈ parts) ∧
      v = .ofList [g, x] ∧ ∃ bs', (e'.decode bs').run = some (.ok x) := by
    unfold unionEncOf at he
    split at he
    · next parts hp =>
      cases he
      obtain ⟨g, e', x, hm, hv, hx⟩ := unionEnc_decode hv
      exact ⟨g, e', x, ⟨_, hp, hm⟩, hv, hx⟩
    · next g e' hp =>
      split at he
      · cases he
        obtain ⟨g, e', x, hm, hv, hx⟩ := unionEnc_decode hv
        exact ⟨g, e', x, ⟨_, hp, hm⟩, hv, hx⟩
      · cases he
    · cases he
  obtain ⟨g, e', x, ⟨parts, hp, hm⟩, rfl, bs', hx⟩ := key
  obtain ⟨⟨⟨m, c⟩, k⟩, hk, hg⟩ := (mem_mapM hp).2 _ hm
  obtain ⟨tv, htv, hg⟩ := Option.bind_eq_some_iff.1 hg
  obtain ⟨e'', he, hg⟩ := Option.map_eq_some_iff.1 hg
  cases hg
  simp only [errsIn, ht]
  cases ha : unionAlts? f t with
  | none => rfl
  | some alts =>
    have hty : tyOf f t = .union name layout (some tag) fields := by simp [tyOf, ht]
    simp only [unionAlts?, hty] at ha
    have hk : fields[k]? = some (m, c) :=
      Array.mk_mem_zipIdx_iff_getElem?.1 (Array.mem_toList_iff.1 (List.mem_filter.1 hk).1)
    have hlt : k < fields.size := (Array.getElem?_eq_some_iff.1 hk).1
    have hmem : (g, c) ∈ alts := (mem_mapM ha).1 k (List.mem_range.2 hlt) _ (by simp [htv, hk])
    have hc : (Value.ofList [g, x]).hasCount 2 = true := rfl
    simp only [Option.all_some, altsAny, hc, Bool.true_and, List.any_eq_true]
    exact ⟨_, hmem, by rw [Bool.and_eq_true]; exact ⟨beq_self_eq_true g, ih _ _ he _ _ hx⟩⟩

/-- **Every error in a value that a dictionary of the interpreter reads is one of its declared set.** -/
theorem encOf_errsIn (f : Func) : ∀ n t e, encOf f n t = some e → Reads f n t e := by
  intro n
  induction n with
  | zero => intro t e he; cases he
  | succ n ih =>
    intro t e he
    rw [encOf] at he
    -- A type without a part that `errsIn` asks for.
    have other (h : ∀ v, errsIn f (n + 1) t v = true) : Reads f (n + 1) t e := fun _ v _ => h v
    split at he <;> rename_i ht
    case h_9 => exact optEncOf_errsIn ht he fun e' he' => ih _ _ he'
    case h_10 =>
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he
      intro bs v hv
      obtain ⟨w, hw, rfl⟩ := Result.map_ok_inv hv
      simp only [errsIn, ht, Value.hasCount, Value.items?_ofList, Option.map_some, Vector.length_toList, BEq.rfl, Bool.true_and,
        Option.getD_some]
      exact List.all_eq_true.2 (decodes_vectorWith (R := fun _ => True) (fun bs a _ h => ih _ _ he' bs a h) _ bs w (all_in bs) hw)
    case h_12 =>
      split at he
      · next hp => exact other fun v => by simp only [errsIn, ht, hp, Bool.true_or]
      · intro bs v hv
        simp only [errsIn, ht]
        rw [structEncOf_errsIn (fun ft : String × TyId => ft.2) ih he bs v hv, Bool.or_true]
    case h_13 =>
      intro bs v hv
      simp only [errsIn, ht]
      exact structEncOf_errsIn (fun ft : TyId => ft) ih he bs v hv
    case h_15 =>
      split at he
      · exact unionEncOf_errsIn ht ih he
      · cases he
    case h_17 =>
      unfold errSetEncOf at he
      split at he
      · next hc =>
        split at he <;> cases he
        intro bs v hv
        obtain ⟨e, hr, rfl⟩ := Result.map_ok_inv hv
        exact errsIn_errName (errIn_of_codes hc (errorEncW_decode hr))
      · cases he
    case h_18 => exact errUnionEncOf_errsIn ht he fun e' he' => ih _ _ he'
    case h_19 =>
      unfold futureEncOf at he
      split at he
      · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 (Option.eq_some_of_filter_eq_some he)
        intro bs v hv
        obtain ⟨x, hx, rfl⟩ := Result.map_ok_inv hv
        have hr := decodes_future (R := fun _ => True) (fun bs a _ h => ih _ _ he' bs a h) bs x (all_in bs) hx
        obtain ⟨task, r⟩ := x
        simp only [errsIn, ht]
        cases r with
        | none => rfl
        | some r => exact hr r rfl
      · cases he
    all_goals first
      | (cases he; done)
      | exact other fun v => by simp only [errsIn, ht]

/-- The body of a function has no part in its values' types. -/
theorem errsIn_noBody (f : Func) : ∀ n t v, errsIn f.noBody n t v = errsIn f n t v
  | 0, _, _ => rfl
  | n + 1, t, v => by
    have ih : errsIn f.noBody n = errsIn f n := funext fun t => funext fun v => errsIn_noBody f n t v
    unfold errsIn
    rw [ih]
    rfl

/-- What the generated code reads through its dictionary `e` of the type, as the interpreter has it. -/
private theorem Stored.read_errsIn {α : Type} {enc : α → Value} {e : Zig.Enc α} (h : Stored f.noBody n t enc e)
    {bs : Array Zig.Byte} {v : α} (hv : (e.decode bs).run = some (.ok v)) : errsIn f n t (enc v) = true := by
  obtain ⟨d, hd, he⟩ := h
  have hr : (d.decode bs).run = some (.ok (enc v)) := by
    rw [he.decode, ExceptT.run_map, hv]
    rfl
  exact (errsIn_noBody f _ _ _).symm.trans (encOf_errsIn f.noBody _ _ _ hd bs _ hr)

/-- What the generated code reads through its dictionary `e` of the type is the decoding of its encoding: a tagged union
in it has a payload. -/
theorem Stored.readUndo {α : Type} {enc : α → Value} {dec : Value → α} {e : Zig.Enc α} (h : Stored f.noBody n t enc e)
    (hd : Undo f n t enc dec) (bs : Array Zig.Byte) (v : α) (hv : (e.decode bs).run = some (.ok v)) : dec (enc v) = v :=
  hd v (h.read_errsIn hv)

/-- It passes the type's test. -/
theorem Stored.readErrs {α : Type} {enc : α → Value} {dec : Value → α} {ok : α → Bool} {e : Zig.Enc α}
    (h : Stored f.noBody n t enc e) (ht : TypedOn f n t enc dec ok) (hd : Undo f n t enc dec) (bs : Array Zig.Byte) (v : α)
    (hv : (e.decode bs).run = some (.ok v)) : ok v = true :=
  h.readUndo hd bs v hv ▸ ht.test (h.read_errsIn hv)

end Air2Lean.Sem
