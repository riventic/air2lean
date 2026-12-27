import Air2Lean.SemStored

/-!
# Optionals and error unions behind a pointer, in certificates

`is_null_ptr`, `optional_payload_ptr`, `is_err_ptr`, `unwrap_errunion_err_ptr`, `errunion_payload_ptr`, their `_set`
forms and `try_ptr`: the interpreter runs ZigLean's operation at its own dictionary of the payload (`encOf`, over
`Value`), the generated code at the payload's Lean type. Every such operation reads of the dictionary only the size and
the alignment (`blank`), which `Stored` says are the same. So there is one rule per operation, for every payload that
memory holds, at every width of the error integer and every target.
-/

namespace Air2Lean.Sem

open Zig

namespace Cert

/-- A dictionary with a size and an alignment only. -/
def blank (s a : Nat) : Zig.Enc Unit := ⟨s, a, fun _ => #[], fun _ => throw .illegal⟩

section
variable {α β : Type} {d : Zig.Enc α} {e : Zig.Enc β} (hs : d.size = e.size) (ha : d.align = e.align)
include hs

theorem optIsSome_congr (q : Ptr) : @Zig.optIsSome α d q = @Zig.optIsSome β e q :=
  show @Zig.optIsSome Unit (blank d.size 1) q = @Zig.optIsSome Unit (blank e.size 1) q by rw [hs]

theorem optSetSome_congr (q : Ptr) : @Zig.optSetSome α d q = @Zig.optSetSome β e q :=
  show @Zig.optSetSome Unit (blank d.size 1) q = @Zig.optSetSome Unit (blank e.size 1) q by rw [hs]

include ha

theorem errIsErrAtW_congr (b a : Nat) (q : Ptr) : @Zig.errIsErrAtW b α d a q = @Zig.errIsErrAtW b β e a q :=
  show @Zig.errIsErrAtW b Unit (blank d.size d.align) a q = @Zig.errIsErrAtW b Unit (blank e.size e.align) a q by
    rw [hs, ha]

theorem errCodeAtW_congr (b a : Nat) (q : Ptr) : @Zig.errCodeAtW b α d a q = @Zig.errCodeAtW b β e a q :=
  show @Zig.errCodeAtW b Unit (blank d.size d.align) a q = @Zig.errCodeAtW b Unit (blank e.size e.align) a q by
    rw [hs, ha]

theorem errPayloadPtrW_congr (b : Nat) : @Zig.errPayloadPtrW b α d = @Zig.errPayloadPtrW b β e :=
  show @Zig.errPayloadPtrW b Unit (blank d.size d.align) = @Zig.errPayloadPtrW b Unit (blank e.size e.align) by
    rw [hs, ha]

theorem errSetOkW_congr (b a : Nat) (q : Ptr) : @Zig.errSetOkW b α d a q = @Zig.errSetOkW b β e a q :=
  show @Zig.errSetOkW b Unit (blank d.size d.align) a q = @Zig.errSetOkW b Unit (blank e.size e.align) a q by
    rw [hs, ha]

theorem tryPayloadPtrW_congr (b a : Nat) (q : Ptr) : @Zig.tryPayloadPtrW b α d a q = @Zig.tryPayloadPtrW b β e a q :=
  show @Zig.tryPayloadPtrW b Unit (blank d.size d.align) a q = @Zig.tryPayloadPtrW b Unit (blank e.size e.align) a q by
    rw [hs, ha]

theorem finiteErrIsErrAtW_congr (b : Nat) (dom : ErrorDomain) (a : Nat) (q : Ptr) :
    @Zig.finiteErrIsErrAtW b dom α d a q = @Zig.finiteErrIsErrAtW b dom β e a q :=
  show @Zig.finiteErrIsErrAtW b dom Unit (blank d.size d.align) a q =
    @Zig.finiteErrIsErrAtW b dom Unit (blank e.size e.align) a q by rw [hs, ha]

end

/-! ## The default error width -/

section
variable {α : Type} [Zig.Enc α]

theorem errIsErrAtW_sixteen (a : Nat) (q : Ptr) : Zig.errIsErrAtW 16 α a q = Zig.errIsErrAt α a q := by
  show (do pure (← (do
      let (eo, _) := errUnionOffsetsW 16 (Enc.size α) (Enc.align α)
      errOfBytesW 16 (← loadBytes (q.add eo) (errCodeSize 16) (Nat.min a (errCodeAlign 16))) :
        MemM (Option ErrName))).isSome) = _
  simp only [errUnionOffsetsW_sixteen, errCodeSize_sixteen, errCodeAlign_sixteen, errOfBytesW_sixteen, bind_assoc]
  rfl

theorem errCodeAtW_sixteen (a : Nat) (q : Ptr) : Zig.errCodeAtW 16 α a q = Zig.errCodeAt α a q := by
  show ((do match ← (do
      let (eo, _) := errUnionOffsetsW 16 (Enc.size α) (Enc.align α)
      errOfBytesW 16 (← loadBytes (q.add eo) (errCodeSize 16) (Nat.min a (errCodeAlign 16))) :
        MemM (Option ErrName)) with
    | some e => pure e
    | none => throw Zig.Error.unspecified) : MemM ErrName) = _
  simp only [errUnionOffsetsW_sixteen, errCodeSize_sixteen, errCodeAlign_sixteen, errOfBytesW_sixteen, bind_assoc]
  rfl

theorem errPayloadPtrW_sixteen : Zig.errPayloadPtrW 16 α = Zig.errPayloadPtr α := by
  funext q
  simp only [errPayloadPtrW, errPayloadPtr, errUnionOffsetsW_sixteen]

theorem errSetOkW_sixteen (a : Nat) (q : Ptr) : Zig.errSetOkW 16 α a q = Zig.errSetOk α a q := by
  simp only [errSetOkW, errSetOk, errUnionOffsetsW_sixteen, errCodeAlign_sixteen, errBytesW_sixteen,
    errPayloadPtrW_sixteen]

theorem tryPayloadPtrW_sixteen (a : Nat) (q : Ptr) : Zig.tryPayloadPtrW 16 α a q = Zig.tryPayloadPtr α a q := by
  show ((do match ← (do
      let (eo, _) := errUnionOffsetsW 16 (Enc.size α) (Enc.align α)
      errOfBytesW 16 (← loadBytes (q.add eo) (errCodeSize 16) (Nat.min a (errCodeAlign 16))) :
        MemM (Option ErrName)) with
    | some e => pure (Except.error e)
    | none => Except.ok <$> ptrProject q (Zig.errPayloadPtrW 16 α)) : MemM (Except ErrName Ptr)) = _
  simp only [errUnionOffsetsW_sixteen, errCodeSize_sixteen, errCodeAlign_sixteen, errOfBytesW_sixteen,
    errPayloadPtrW_sixteen, bind_assoc]
  rfl

theorem finiteErrCodeAtW_sixteen (dom : ErrorDomain) (a : Nat) (q : Ptr) :
    Zig.finiteErrCodeAtW 16 dom α a q = Zig.finiteErrCodeAt dom α a q := by
  simp only [finiteErrCodeAtW, finiteErrCodeAt, errCodeAtW_sixteen]

theorem finiteTryPayloadPtrW_sixteen (dom : ErrorDomain) (a : Nat) (q : Ptr) :
    Zig.finiteTryPayloadPtrW 16 dom α a q = Zig.finiteTryPayloadPtr dom α a q := by
  simp only [finiteTryPayloadPtrW, finiteTryPayloadPtr, tryPayloadPtrW_sixteen]

theorem finiteErrIsErrAtW_sixteen (dom : ErrorDomain) (a : Nat) (q : Ptr) :
    Zig.finiteErrIsErrAtW 16 dom α a q = Zig.finiteErrIsErrAt dom α a q := by
  show (do match ← (do
      let (eo, _) := errUnionOffsetsW 16 (Enc.size α) (Enc.align α)
      errOfBytesW 16 (← loadBytes (q.add eo) (errCodeSize 16) (Nat.min a (errCodeAlign 16))) :
        MemM (Option ErrName)) with
    | some e => (do let _ ← requireError dom e; pure true)
    | none => pure false) = _
  simp only [errUnionOffsetsW_sixteen, errCodeSize_sixteen, errCodeAlign_sixteen, errOfBytesW_sixteen, bind_assoc,
    finiteErrIsErrAt]
  refine bind_congr fun bs => ?_
  have hd : (optionalErrorEnc dom).decode bs = (do
      match ← errOfBytes bs with
      | none => pure none
      | some e => if dom.names.contains e then pure (some e) else throw Zig.Error.unspecified) := rfl
  rw [hd]
  cases h : errOfBytes bs with
  | none => rfl
  | some r => cases r with
    | error x => rfl
    | ok o => cases o with
      | none => rfl
      | some x =>
        show (do let _ ← (StateT.lift (if dom.names.contains x = true then pure x else throw Zig.Error.unspecified) :
              MemM ErrName); pure true) =
          (do let r ← (StateT.lift (if dom.names.contains x = true then pure (some x)
              else throw Zig.Error.unspecified) : MemM (Option ErrName)); pure r.isSome)
        by_cases hx : dom.names.contains x = true <;>
          simp only [hx, ↓reduceIte, Bool.false_eq_true] <;> rfl

theorem optionalErrorIsSomeW_sixteen (dom : ErrorDomain) (a : Nat) (q : Ptr) :
    Zig.optionalErrorIsSomeW 16 dom a q = Zig.optionalErrorIsSome dom a q := by
  simp only [optionalErrorIsSomeW, optionalErrorIsSome, errCodeSize_sixteen]
  rw [optionalErrorEncW_sixteen]

end

/-! ## The operations of the interpreter -/

variable {f : Func} {α : Type} {enc : α → Value} {e : Zig.Enc α} {o u c : TyId}

theorem optIsSomeAt_of (hp : plainOpt f o = true) (hn : optErrIn? f o = none)
    (hq : payloadEnc? f o = encOf f.noBody (f.types.size + 1) c)
    (h : Stored f.noBody (f.types.size + 1) c enc e) (q : Ptr) (a : Nat) :
    optIsSomeAt f o q a = @Zig.optIsSome α e q := by
  obtain ⟨d, hd, he⟩ := h
  simp only [optIsSomeAt, hn, hp, hq, hd, ↓reduceIte]
  exact optIsSome_congr he.size q

theorem optSetSomeAt_of (hp : plainOpt f o = true) (hn : optErrIn? f o = none)
    (hq : payloadEnc? f o = encOf f.noBody (f.types.size + 1) c)
    (h : Stored f.noBody (f.types.size + 1) c enc e) (q : Ptr) (same : MemM Ptr) :
    optSetSomeAt f o q same = @Zig.optSetSome α e q := by
  obtain ⟨d, hd, he⟩ := h
  simp only [optSetSomeAt, hn, hp, hq, hd, ↓reduceIte, Bool.false_eq_true, Option.isSome_none]
  exact optSetSome_congr he.size q

theorem optErrIn?_declared {b : Nat} {dom : ErrorDomain} (h : f.types[o]? = some (.optional c))
    (hs : f.types[c]? = some (.errorSet (some dom.names))) (hb : errStored f b c) (hc : dom.names.size ≤ errCapacity b)
    (hn : dom.names.isEmpty = false) (hr : errIntRepr f = true) (hl : (layoutOf f o == layoutOf f c) = true)
    (hd : (encFor f o).isSome = true) : optErrIn? f o = some (b, dom) := by
  simp only [optErrIn?, hd, optErr?, h, errCodes?_declared hs hb hc, hn, hr, hl, Bool.not_false, Bool.and_self, ↓reduceIte]

theorem optIsSomeAt_err {b : Nat} {dom : ErrorDomain} (h : optErrIn? f o = some (b, dom)) (q : Ptr) (a : Nat) :
    optIsSomeAt f o q a = Zig.optionalErrorIsSomeW b dom a q := by simp only [optIsSomeAt, h]

theorem optSetSomeAt_err {b : Nat} {dom : ErrorDomain} (h : optErrIn? f o = some (b, dom)) (q : Ptr) (same : MemM Ptr) :
    optSetSomeAt f o q same = same := by simp only [optSetSomeAt, h, Option.isSome_some, ↓reduceIte]

/-- An optional pointer or slice has no flag: its test reads it. -/
theorem optIsSomeAt_ptr (hn : optErrIn? f o = none) (hp : plainOpt f o = false) (ho : ptrOpt f o = true) (q : Ptr)
    (a : Nat) : optIsSomeAt f o q a = (do let v ← loadEnc f o q a; StateT.lift (v.optIsSome true)) := by
  simp only [optIsSomeAt, hn, hp, ho, ↓reduceIte, Bool.false_eq_true]

theorem optSetSomeAt_ptr (hn : optErrIn? f o = none) (hp : plainOpt f o = false) (ho : ptrOpt f o = true) (q : Ptr)
    (same : MemM Ptr) : optSetSomeAt f o q same = same := by
  simp only [optSetSomeAt, hn, hp, ho, ↓reduceIte, Bool.false_eq_true, Option.isSome_none]

theorem errUnionAt?_of {s : TyId} {b : Nat} {dom : Option ErrorDomain} (hu : f.types[u]? = some (.errorUnion s c))
    (hd : (encFor f u).isSome = true) (hs : errCodes? f s = some (b, dom))
    (h : Stored f.noBody (f.types.size + 1) c enc e) :
    ∃ d, errUnionAt? f u = some (b, dom, d) ∧ d.size = e.size ∧ d.align = e.align := by
  obtain ⟨d, hd', he⟩ := h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hd
  exact ⟨d, by simp only [errUnionAt?, hx, hu, hs, hd'], he.size, he.align⟩

section
variable {b : Nat} {dom : Option ErrorDomain}
  (h : ∃ d, errUnionAt? f u = some (b, dom, d) ∧ d.size = e.size ∧ d.align = e.align) (q : Ptr) (a : Nat)
include h

theorem errIsErrAt_of : Sem.errIsErrAt f u q a = match dom with
    | some d => @Zig.finiteErrIsErrAtW b d α e a q
    | none => @Zig.errIsErrAtW b α e a q := by
  obtain ⟨d, hd, hs, ha⟩ := h
  cases dom <;> simp only [Sem.errIsErrAt, hd]
  · exact errIsErrAtW_congr hs ha b a q
  · exact finiteErrIsErrAtW_congr hs ha b _ a q

theorem errCodeAt_of : Sem.errCodeAt f u q a = Value.errName <$> match dom with
    | some d => @Zig.finiteErrCodeAtW b d α e a q
    | none => @Zig.errCodeAtW b α e a q := by
  obtain ⟨d, hd, hs, ha⟩ := h
  cases dom <;> simp only [Sem.errCodeAt, hd, map_eq_pure_bind, Zig.finiteErrCodeAtW, errCodeAtW_congr hs ha b a q]

theorem errPayloadAt_of (t rt : TyId) (set : Bool) : Sem.errPayloadAt f t rt u set q a =
    if set then @Zig.errSetOkW b α e a q else projectTo f t rt q (@Zig.errPayloadPtrW b α e) := by
  obtain ⟨d, hd, hs, ha⟩ := h
  simp only [Sem.errPayloadAt, hd, errSetOkW_congr hs ha b a q, errPayloadPtrW_congr hs ha b]

/-- The result of a `try_ptr`: an error union of a pointer. -/
theorem tryPayloadAt_of : Sem.tryPayloadAt f u q a = Value.ofExcept Value.ptr <$> match dom with
    | some d => @Zig.finiteTryPayloadPtrW b d α e a q
    | none => @Zig.tryPayloadPtrW b α e a q := by
  obtain ⟨d, hd, hs, ha⟩ := h
  cases dom <;>
    simp only [Sem.tryPayloadAt, hd, map_eq_pure_bind, Zig.finiteTryPayloadPtrW, tryPayloadPtrW_congr hs ha b a q] <;>
    exact bind_congr fun x => by cases x <;> rfl

end

/-! ### Optional pointers -/

@[air_sem] theorem asOptPtr_ofOpt (x : Option Ptr) : (Value.ofOpt Value.ptr x).asOptPtr = pure x := by cases x <;> rfl

/-- A `?*T` operand of a cast or a comparison, whatever its value: a `match` on it would not compute. -/
theorem optPtrOperand_opt {env : Env} {v : Val} {t c : TyId} {a : Nat} (h : operandTy env v = some t)
    (hp : f.ptrTy t = false) (ho : f.types[t]? = some (.optional c)) (hc : f.ptrTy c = true)
    (ha : ptrAlignOf f c = some a) :
    optPtrOperand f env v = (do let x ← operand f env v; let o ← x.asOptPtr; pure (o, a)) := by
  simp only [optPtrOperand, h, hp, ho, hc, ha, Bool.false_eq_true, ↓reduceIte]
  refine bind_congr fun x => ?_
  cases x with
  | optSome y => cases y <;> rfl
  | _ => rfl

/-! ### Tags and parents (`Certificate.placeFacts`) -/

attribute [air_sem] checkParentOf

@[air_sem] theorem natMin_eq (a b : Nat) : Nat.min a b = min a b := rfl

end Cert

end Air2Lean.Sem
