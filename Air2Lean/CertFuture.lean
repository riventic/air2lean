import Air2Lean.SemConc
import Air2Lean.SemStored
import Air2Lean.SemErrStore

/-!
# Certificates of `Io.async` and `Io.Future`

The rules for a program with futures (docs/futures.md), which its certificate imports (`Air2Lean/Certificate.lean`):

* an `Io.Future` as a value and in memory (`Typed.future`, `Stored.future`), as an optional or an array has them;
* `Io.async` (`futureTask`), `Future.await` and `Future.cancel`: the operation on `Value`s through the interpreter's
  dictionary is the generated one through the generated dictionary (`futureTask_via`, `awaitC_via`,
  `cancelC_via`). As for the other rows (`Air2Lean/SemSync.lean`), a step rewrites both sides to the tree of
  the call and does not unfold it;
* the child of an `Io.async`: the task and the write of its result (`futureChild_le`).

`Future.await` stores the result that it read from the runtime record, so the two dictionaries must agree on every
value, not only on those of the type (`StoredAll`).
-/

namespace Air2Lean.Sem

open Zig (ConcM CM MemM Result)
open Lean.Order

variable {Tgt : Type} {f : Func} {n : Nat} {t c : TyId} {α : Type} {enc : α → Value} {dec : Value → α} {ok : α → Bool}

/-! ## A future as a value -/

/-- The value of a future whose result `enc` encodes (`futureVal`). -/
def Value.ofFuture (enc : α → Value) (x : Zig.Future α) : Value :=
  .aggCons (.handle (.future x.task)) (.aggCons (Value.ofOpt enc x.result) .aggNil)

def Value.toFuture (dec : Value → α) : Value → Zig.Future α
  | .aggCons (.handle (.future task)) (.aggCons r _) => { task, result := r.toOpt dec }
  | _ => { task := none, result := none }

theorem toFuture_ofFuture (h : ∀ a, dec (enc a) = a) (x : Zig.Future α) : (Value.ofFuture enc x).toFuture dec = x := by
  obtain ⟨task, r⟩ := x
  simp only [Value.ofFuture, Value.toFuture, toOpt_ofOpt h]

theorem futureVal_map (x : Zig.Future α) :
    futureVal { task := x.task, result := x.result.map enc } = Value.ofFuture enc x := by
  obtain ⟨task, r⟩ := x
  cases r <;> rfl

theorem noCell_ofFuture (x : Zig.Future α) : (Value.ofFuture enc x).noCell = x.result.all fun a => (enc a).noCell := by
  obtain ⟨task, r⟩ := x
  cases r <;> simp [Value.ofFuture, Value.noCell, Value.ofOpt]

/-- The test of a future's errors (`TypedOn`), by that of its result. -/
def okFuture (ok : α → Bool) (x : Zig.Future α) : Bool := okOpt ok x.result

/-- A value of a type names no register cell. -/
theorem noCell_of_valOk {ty : Ty} {v : Value} (h : valOk ty v = true) : v.noCell = true := by
  unfold valOk at h
  split at h <;> first
    | rfl
    | exact h
    | exact (Bool.and_eq_true_iff.1 h).2
    | cases h
    | (simp only [Value.noCell, h, Bool.and_true]; done)

theorem noCell_of_zip {ι : Type} {p : ι → Value → Bool} (hp : ∀ i x, p i x = true → x.noCell = true) {is : List ι}
    {v : Value} (hn : v.hasCount is.length = true) (h : ((is.zip (v.items?.getD [])).all fun a => p a.1 a.2) = true) :
    v.noCell = true := by
  simp only [Value.hasCount, beq_iff_eq, Option.map_eq_some_iff] at hn
  obtain ⟨vs, hi, hn⟩ := hn
  rw [hi, Option.getD_some, List.all_eq_true] at h
  rw [ofList_of_items? hi]
  refine noCell_ofList fun x hx => ?_
  rw [← List.map_snd_zip (l₁ := is) (l₂ := vs) (Nat.le_of_eq hn)] at hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact hp _ _ (h a ha)

theorem noCell_of_items {p : Value → Bool} (hp : ∀ x, p x = true → x.noCell = true) {k : Nat} {v : Value}
    (hn : v.hasCount k = true) (h : ((v.items?.getD []).all p) = true) : v.noCell = true := by
  simp only [Value.hasCount, beq_iff_eq, Option.map_eq_some_iff] at hn
  obtain ⟨vs, hi, _⟩ := hn
  rw [hi, Option.getD_some, List.all_eq_true] at h
  rw [ofList_of_items? hi]
  exact noCell_ofList fun x hx => hp x (h x hx)

theorem noCell_of_valOkIn (f : Func) : ∀ (n : Nat) (t : TyId) (v : Value), valOkIn f n t v = true → v.noCell = true
  | 0, _, _, h => by simp [valOkIn] at h
  | n + 1, t, v, h => by
    have ih := noCell_of_valOkIn f n
    unfold valOkIn at h
    split at h
    · rfl
    · have := ih _ _ (Bool.and_eq_true_iff.1 h).2
      exact this
    · have := ih _ _ h
      exact this
    · rfl
    · rfl
    · split at h
      · exact (Bool.and_eq_true_iff.1 h).2
      · have h := Bool.and_eq_true_iff.1 h
        exact noCell_of_zip (p := fun (ft : String × TyId) x => valOkIn f n ft.2 x) (fun _ _ => ih _ _)
          (by rw [Array.length_toList]; exact h.1) h.2
    · have h := Bool.and_eq_true_iff.1 h
      exact noCell_of_zip (p := fun ft x => valOkIn f n ft x) (fun _ _ => ih _ _)
        (by rw [Array.length_toList]; exact h.1) h.2
    · have h := Bool.and_eq_true_iff.1 h
      exact noCell_of_items (ih _) h.1 h.2
    · have h := Bool.and_eq_true_iff.1 h
      exact noCell_of_items (ih _) (Bool.and_eq_true_iff.1 h.1).2 h.2
    · have h := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2
      exact noCell_of_zip (p := fun pt x => valOkIn f n pt x) (is := [_, _]) (fun _ _ => ih _ _) h.1 h.2
    · rfl
    · exact noCell_of_valOk (Bool.and_eq_true_iff.1 h).2
    · exact noCell_of_valOk (Bool.and_eq_true_iff.1 h).2
    · exact noCell_of_valOk (Bool.and_eq_true_iff.1 h).1
    · exact noCell_of_valOk h
    · rfl
    · cases h

theorem future_of_valOk {v : Value} (h : valOk (.future c) v = true) : ∃ x : Zig.Future Value, v = futureVal x := by
  unfold valOk at h
  split at h <;> first
    | exact ⟨⟨_, none⟩, rfl⟩
    | exact ⟨⟨_, some _⟩, rfl⟩
    | (simp_all; done)

theorem future_inv (h : f.types[t]? = some (.future c)) (hc : ∀ v, valOkIn f n c v = true → v = enc (dec v)) (v : Value)
    (hv : valOkIn f (n + 1) t v = true) : v = Value.ofFuture enc (Value.toFuture dec v) := by
  simp only [valOkIn, h, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨task, r⟩, rfl⟩, hr⟩ := And.imp_left future_of_valOk hv
  cases r with
  | none => rfl
  | some r => exact congrArg (fun r => futureVal { task := task, result := some r }) (hc r hr)

theorem Typed.future (h : f.types[t]? = some (.future c)) (hc : Typed f n c enc dec) :
    Typed f (n + 1) t (Value.ofFuture enc) (Value.toFuture dec) where
  ok_of {v} hv := by
    have hx := congrArg (Value.toFuture dec) hv
    generalize v.toFuture dec = x at hv hx
    subst hv
    obtain ⟨task, r⟩ := x
    cases r with
    | none => simp [valOkIn, h, valOk, Value.ofFuture, Value.ofOpt]
    | some r =>
      simp only [Value.ofFuture, Value.ofOpt, Value.toFuture, toOpt_some, Zig.Future.mk.injEq, Option.some.injEq,
        true_and] at hx
      have hr := hc.ok_of (v := enc r) (by rw [hx])
      simp [valOkIn, h, valOk, Value.ofFuture, Value.ofOpt, noCell_of_valOkIn _ _ _ _ hr, hr]
  inv := future_inv h hc.inv

theorem TypedOn.future (h : f.types[t]? = some (.future c)) (hc : TypedOn f n c enc dec ok) :
    TypedOn f (n + 1) t (Value.ofFuture enc) (Value.toFuture dec) (okFuture ok) where
  ok_of {v} hv hk := by
    have hx := congrArg (Value.toFuture dec) hv
    generalize v.toFuture dec = x at hv hx hk
    subst hv
    obtain ⟨task, r⟩ := x
    cases r with
    | none => simp [valOkIn, h, valOk, Value.ofFuture, Value.ofOpt]
    | some r =>
      simp only [Value.ofFuture, Value.ofOpt, Value.toFuture, toOpt_some, Zig.Future.mk.injEq, Option.some.injEq,
        true_and] at hx
      have hr := hc.ok_of (v := enc r) (by rw [hx]) (by rw [hx]; exact hk)
      simp [valOkIn, h, valOk, Value.ofFuture, Value.ofOpt, noCell_of_valOkIn _ _ _ _ hr, hr]
  inv := future_inv h hc.inv
  test {v} hv := by
    unfold Value.toFuture
    split
    · next r _ => cases r <;> simp_all [errsIn, okFuture, okOpt, Value.toOpt]; exact hc.test hv
    · rfl

/-! ## A future in memory -/

section Memory
variable {okv : Value → Prop} {d : Zig.Enc Value} {e : Zig.Enc α}

theorem EncVia.resultOff (h : EncVia okv enc d e) : @Zig.Future.resultOff Value d = @Zig.Future.resultOff α e := by
  unfold Zig.Future.resultOff; rw [h.align]

theorem EncVia.futureAlign (h : EncVia okv enc d e) : @Zig.Future.align Value d = @Zig.Future.align α e := by
  unfold Zig.Future.align; rw [h.align]

theorem EncVia.futureSize (h : EncVia okv enc d e) : @Zig.Future.size Value d = @Zig.Future.size α e := by
  unfold Zig.Future.size; rw [h.resultOff, h.futureAlign, h.size]

/-- The bytes of a future without a result, or with one that the dictionaries agree on. -/
theorem EncVia.futureBytes (h : EncVia okv enc d e) (x : Zig.Future α) (hx : ∀ r, x.result = some r → okv (enc r)) :
    @Zig.Future.bytes Value d { task := x.task, result := x.result.map enc } = @Zig.Future.bytes α e x := by
  obtain ⟨task, r⟩ := x
  cases r with
  | none => simp only [Zig.Future.bytes, Option.map_none, h.futureSize]
  | some r => simp only [Zig.Future.bytes, Option.map_some, h.futureSize, h.resultOff, h.encode r (hx r rfl)]

theorem EncVia.decodeResult (h : EncVia okv enc d e) (bs : Array Zig.Byte) :
    @Zig.Future.decodeResult Value d bs = Option.map enc <$> @Zig.Future.decodeResult α e bs := by
  unfold Zig.Future.decodeResult
  rw [h.size, h.decode]
  split
  · rfl
  · rw [Functor.map_map, Functor.map_map]; rfl

theorem EncVia.future (h : EncVia okv enc d e) :
    EncVia (fun w => ∀ r, w.rest.first = .optSome r → okv r) (Value.ofFuture enc) (futureEnc d)
      (@Zig.Future.instEnc α e) where
  size := h.futureSize
  align := h.futureAlign
  encode x hx := by
    have hb := h.futureBytes x fun r hr => hx (enc r) (by simp only [Value.ofFuture, hr]; rfl)
    refine Eq.trans ?_ hb
    obtain ⟨task, r⟩ := x
    cases r <;> rfl
  decode bs := by
    show futureVal <$> (do
        let task ← Zig.Future.taskOfBytes (bs.extract 0 8)
        let result ← @Zig.Future.decodeResult Value d
          (bs.extract (@Zig.Future.resultOff Value d) (@Zig.Future.resultOff Value d + d.size))
        pure ({ task, result } : Zig.Future Value)) = Value.ofFuture enc <$> (do
        let task ← Zig.Future.taskOfBytes (bs.extract 0 8)
        let result ← @Zig.Future.decodeResult α e
          (bs.extract (@Zig.Future.resultOff α e) (@Zig.Future.resultOff α e + e.size))
        pure ({ task, result } : Zig.Future α))
    rw [h.resultOff, h.size, map_bind, map_bind]
    refine bind_congr fun task => ?_
    rw [h.decodeResult, bind_map_left, map_bind, map_bind]
    refine bind_congr fun r => ?_
    rw [map_pure, map_pure, ← futureVal_map]

/-- An `Io.Future` in memory: ZigLean's dictionary over the result's. -/
theorem Stored.future (h : f.types[t]? = some (.future c)) (h8 : (f.dialect.ptrBytes == 8) = true)
    (hl : (layoutOf f t == some ((@Zig.Future.instEnc α e).size, (@Zig.Future.instEnc α e).align)) = true)
    (hc : Stored f n c enc e) : Stored f (n + 1) t (Value.ofFuture enc) (@Zig.Future.instEnc α e) := by
  obtain ⟨d, hd, hv⟩ := hc
  have hf := hv.future
  refine ⟨futureEnc d, ?_, hf.size, hf.align, fun x hx => hf.encode x fun r hr => ?_, hf.decode⟩
  · simp only [encOf, h, futureEncOf, h8, ↓reduceIte, hd, Option.map_some, Option.filter_some, hf.size, hf.align, hl]
  · obtain ⟨task, o⟩ := x
    cases o with
    | none => cases hr
    | some a =>
      cases hr
      simp only [valOkIn, h, Bool.and_eq_true] at hx
      exact hx.2

theorem encFor_future (hu : untaggedUnion f t = false) (hd : hasDicts f = true) (h : f.types[t]? = some (.future c)) :
    encFor f t = encOf f.noBody (f.types.size + 1) t := by
  simp only [encFor, hu, hd, handleTy, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_self]

/-- The arms of `storeAs` at a future: its dictionary. -/
theorem storeAs_ofFuture {motive : Type} (x : Zig.Future α) (int : ∀ (_ : Bool) (w : Nat), BitVec w → motive)
    (bool : Bool → motive) (ptr : Zig.Ptr → motive) (other : Value → motive) :
    storeAs.match_1 (motive := fun _ => motive) (Value.ofFuture enc x) int bool ptr other =
      other (Value.ofFuture enc x) := rfl

/-! `Future.await` writes back what it read, for which nothing says that it is a value of the type. -/

/-- As `Stored`, on every encoding. -/
def StoredAll (f : Func) (n : Nat) (t : TyId) (enc : α → Value) (e : Zig.Enc α) : Prop :=
  ∃ d, encOf f n t = some d ∧ EncVia (fun _ => True) enc d e

/-- Where every encoding is a value of the type: a type without a tagged union and a declared error set. -/
theorem StoredAll.of_typed (h : Stored f n t enc e) (ht : Typed f n t enc dec) (hi : ∀ a, dec (enc a) = a) :
    StoredAll f n t enc e := by
  obtain ⟨d, hd, he⟩ := h
  exact ⟨d, hd, he.size, he.align, fun a _ => he.encode a (ht.ok_of (by rw [hi])), he.decode⟩

/-- An error is written by its name, of the declared set or not. -/
theorem StoredAll.errUnionOf {b : Nat} {s : TyId} {o : Option Zig.ErrorDomain}
    (h : f.types[t]? = some (.errorUnion s c)) (hs : errCodes? f s = some (b, o))
    (hz : (e.size != 0 || errIntRepr f) = true)
    (hl : (layoutOf f t == some ((Zig.Enc.errorUnionWithW b e).size, (Zig.Enc.errorUnionWithW b e).align)) = true)
    (hc : StoredAll f n c enc e) :
    StoredAll f (n + 1) t (Value.ofExcept enc)
      (match (generalizing := false) o with
        | some d => Zig.errorUnionEncW b d e
        | none => Zig.Enc.errorUnionWithW b e) := by
  obtain ⟨dv, hd, hv⟩ := hc
  have he := hv.errUnion b o
  have hsz : (errUnionEnc b o dv).size = (Zig.Enc.errorUnionWithW b e).size := by rw [he.size]; cases o <;> rfl
  have hal : (errUnionEnc b o dv).align = (Zig.Enc.errorUnionWithW b e).align := by rw [he.align]; cases o <;> rfl
  refine ⟨errUnionEnc b o dv, ?_, he.size, he.align, fun a _ => he.encode a ?_, he.decode⟩
  · simp only [encOf, h, errUnionEncOf, payloadOrNever, hs, hd, hv.size, hz, hsz, hal, hl, Bool.and_self, ↓reduceIte]
  · cases a <;> trivial

theorem StoredAll.errUnion {b : Nat} {s : TyId} {d : Zig.ErrorDomain}
    (h : f.types[t]? = some (.errorUnion s c)) (hs : f.types[s]? = some (.errorSet (some d.names)))
    (hb : errStored f b s) (hn : d.names.size ≤ Zig.errCapacity b) (hz : (e.size != 0 || errIntRepr f) = true)
    (hl : (layoutOf f t == some ((Zig.Enc.errorUnionWithW b e).size, (Zig.Enc.errorUnionWithW b e).align)) = true)
    (hc : StoredAll f n c enc e) : StoredAll f (n + 1) t (Value.ofExcept enc) (Zig.errorUnionEncW b d e) :=
  .errUnionOf (o := some d) h (errCodes?_declared hs hb hn) hz hl hc

theorem StoredAll.errUnion16 {s : TyId} {d : Zig.ErrorDomain}
    (h : f.types[t]? = some (.errorUnion s c)) (hs : f.types[s]? = some (.errorSet (some d.names)))
    (hb : errStored f 16 s) (hn : d.names.size ≤ Zig.errCapacity 16) (hz : (e.size != 0 || errIntRepr f) = true)
    (hl : (layoutOf f t == some ((Zig.Enc.errorUnionWithW 16 e).size, (Zig.Enc.errorUnionWithW 16 e).align)) = true)
    (hc : StoredAll f n c enc e) : StoredAll f (n + 1) t (Value.ofExcept enc) (Zig.errorUnionEnc d e) :=
  Zig.errorUnionEncW_sixteen d e ▸ .errUnion h hs hb hn hz hl hc

theorem StoredAll.itemEnc (h : StoredAll f.noBody (f.types.size + 1) t enc e) (hd : hasDicts f = true) :
    ∃ d, itemEnc? f t = some d ∧ EncVia (fun _ => True) enc d e := by
  obtain ⟨d, hs, he⟩ := h
  exact ⟨d, by simp only [itemEnc?, hd, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte], he⟩

end Memory

/-! ## The trees of the calls -/

theorem SameTree.eq_tree {σ β : Type} {x : CM Tgt σ β} {y : CM Tgt Unit β} (h : SameTree x y) :
    x = StateT.lift (Prod.fst <$> y.run ()) := by
  obtain ⟨t, rfl, rfl⟩ := h
  congr 1
  simp only [StateT.run_lift, map_bind, map_pure, bind_pure]

theorem asyncC_same {σ₁ σ₂ : Type} [Zig.Enc α] (policy : Zig.SpawnPolicy) (mk : Zig.Ptr → Tgt) (eager : ConcM Tgt α) :
    SameTree (Zig.asyncWithPolicyC policy mk eager : CM Tgt σ₁ _) (Zig.asyncWithPolicyC policy mk eager : CM Tgt σ₂ _) := by
  have once : SameTree (Zig.asyncEagerC eager : CM Tgt σ₁ _) (Zig.asyncEagerC eager : CM Tgt σ₂ _) :=
    .bind (.lift _) fun _ => .pure _
  unfold Zig.asyncWithPolicyC Zig.asyncOutcomeC
  refine .bind (.lift _) fun (choice : Nat) => .ite once (.bind (.lift _) fun slot => .bind (.lift _) fun r => ?_)
  cases r with
  | ok tid => exact .bind (.lift _) fun _ => .pure _
  | error _ => exact .bind (.lift _) fun _ => once

/-- `Io.async` without the locals around it. The policy is no part of it (`Zig.asyncWithPolicyC`). -/
def asyncTree [Zig.Enc α] (mk : Zig.Ptr → Tgt) (eager : ConcM Tgt α) : ConcM Tgt (Zig.Future α) :=
  Prod.fst <$> (Zig.asyncWithPolicyC .available mk eager : CM Tgt Unit _).run ()

def awaitTree (α : Type) [Zig.Enc α] (p : Zig.Ptr) : ConcM Tgt α := Prod.fst <$> (Zig.awaitC ⟨⟩ p : CM Tgt Unit α).run ()

def cancelTree (α : Type) [Zig.Enc α] (p : Zig.Ptr) : ConcM Tgt α := Prod.fst <$> (Zig.cancelC ⟨⟩ p : CM Tgt Unit α).run ()

section Rows
variable {σ : Type}

theorem asyncC_tree [Zig.Enc α] (policy : Zig.SpawnPolicy) (mk : Zig.Ptr → Tgt) (eager : ConcM Tgt α) :
    (Zig.asyncWithPolicyC policy mk eager : CM Tgt σ _) = StateT.lift (asyncTree mk eager) :=
  (asyncC_same policy mk eager).eq_tree

/-! The results of a task (`errs_<fn>` of a certificate): the test `ok` holds of each. `Io.async` stores the result of a
task that the caller runs itself, and the store needs its test (`Stored.storeEncOn`). -/

section Results
variable {β : Type} [SpawnTargets Tgt]

theorem returns_test {ok : α → Bool} {a : α} (h : ok a = true) :
    Returns (fun r => ok r = true) (pure a : ConcM Tgt α) := LoopMonad.returns_pure h

theorem returns_map {P : β → Prop} {g : α → β} {x : ConcM Tgt α} (h : ∀ a, P (g a)) : Returns P (g <$> x) := by
  rw [map_eq_pure_bind]
  exact LoopMonad.returns_bind (LoopMonad.returns_true _) fun a _ => LoopMonad.returns_pure (h a)

theorem returns_mono {P Q : α → Prop} {x : ConcM Tgt α} (h : Returns Q x) (hq : ∀ a, Q a → P a) : Returns P x := by
  rw [← bind_pure x]
  exact LoopMonad.returns_bind h fun a ha => LoopMonad.returns_pure (hq a ha)

/-- A call whose results pass a test, then the two cases of its error union. -/
theorem returns_bind_err {P : β → Prop} {Q : Except Zig.ErrName α → Prop} {x : ConcM Tgt (Except Zig.ErrName α)}
    {k : Except Zig.ErrName α → ConcM Tgt β} (h : Returns Q x) (he : ∀ e, Q (.error e) → Returns P (k (.error e)))
    (ho : ∀ a, Returns P (k (.ok a))) : Returns P (x >>= k) :=
  LoopMonad.returns_bind h fun
    | .error e, hq => he e hq
    | .ok a, _ => ho a

theorem returns_throw {P : α → Prop} (e : Zig.Error) :
    Returns P (ConcM.liftMem (StateT.lift (throw e)) : ConcM Tgt α) :=
  LoopMonad.returns_lift (M := ConcM Tgt) fun _ h => by cases h

/-- An error of the set `l` is one of a larger set. -/
theorem contains_sub {l m : List Zig.ErrName} {e : Zig.ErrName} (h : l.contains e = true)
    (hs : l.all m.contains = true) : m.contains e = true :=
  List.all_eq_true.1 hs e (List.contains_iff_mem.1 h)

theorem okExcept_sub {l m : List Zig.ErrName} {ok : α → Bool} (hs : l.all m.contains = true) :
    ∀ r : Except Zig.ErrName α, okExcept (fun e => l.contains e) ok r = true →
      okExcept (fun e => m.contains e) (fun _ => true) r = true
  | .error _, h => contains_sub h hs
  | .ok _, _ => rfl

theorem returns_checkCancel : Returns (fun r => okExcept (fun e => List.contains ["Canceled"] e) (fun _ => true) r = true)
    (RowCall.checkCancel (Tgt := Tgt)).tree := by
  have h : Ok (M := ConcM Tgt) (σ := Unit)
      (fun r => okExcept (fun e => List.contains ["Canceled"] e) (fun _ => true) r = true) (Zig.checkCancelC ⟨⟩) := by
    unfold Zig.checkCancelC
    refine ok_bind fun _ => ?_
    refine fun s => LoopMonad.returns_bind (LoopMonad.returns_mem fun m r hr => ?_) fun r hr => LoopMonad.returns_pure hr
    unfold Zig.Future.takeCancel at hr
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hr
    split at hr
    · cases hr; exact (by decide : List.contains ["Canceled"] "Canceled" = true)
    · cases hr; rfl
  rw [RowCall.tree, map_eq_pure_bind]
  exact LoopMonad.returns_bind (h ()) fun _ hr => LoopMonad.returns_pure hr

theorem returns_async {ok : α → Bool} {e : Zig.Enc α} {mk : Zig.Ptr → Tgt} {x : ConcM Tgt α}
    (h : Returns (fun r => ok r = true) x) : Returns (fun r => okFuture ok r = true) (@asyncTree Tgt α e mk x) := by
  have once : Ok (M := ConcM Tgt) (σ := Unit) (fun r => okFuture ok r = true) (Zig.asyncEagerC x) :=
    ok_bind' (Q := fun r => ok r = true) (fun _ => LoopMonad.returns_bind h fun _ hr => LoopMonad.returns_pure hr)
      fun _ hr => ok_pure hr
  have all : Ok (M := ConcM Tgt) (σ := Unit) (fun r => okFuture ok r = true) (Zig.asyncWithPolicyC .available mk x) := by
    unfold Zig.asyncWithPolicyC Zig.asyncOutcomeC Zig.asyncC
    refine ok_bind fun (choice : Nat) => ok_ite once (ok_bind fun slot => ok_bind fun r => ?_)
    cases r with
    | ok tid => exact ok_bind fun _ => ok_pure rfl
    | error _ => exact ok_bind fun _ => once
  rw [asyncTree, map_eq_pure_bind]
  exact LoopMonad.returns_bind (all ()) fun _ hr => LoopMonad.returns_pure hr

end Results

theorem awaitC_tree [Zig.Enc α] (io : Zig.Io) (p : Zig.Ptr) :
    (Zig.awaitC io p : CM Tgt σ α) = StateT.lift (awaitTree α p) := (awaitC_same io p).eq_tree

theorem cancelC_tree [Zig.Enc α] (io : Zig.Io) (p : Zig.Ptr) :
    (Zig.cancelC io p : CM Tgt σ α) = StateT.lift (cancelTree α p) := (cancelC_same io p).eq_tree

variable {d : Zig.Enc Value} {e : Zig.Enc α}

theorem map_callMC' {β γ : Type} (g : β → γ) (x : MemM β) :
    (Zig.callMC (g <$> x) : CM Tgt σ γ) = g <$> Zig.callMC x := (Cert.map_callMC g x).symm

/-- A load of a future through the two dictionaries. -/
theorem EncVia.loadFuture {okv : Value → Prop} (h : EncVia okv enc d e) (al : Nat) (p : Zig.Ptr) :
    @Zig.load (Zig.Future Value) (@Zig.Future.instEnc Value d) al p =
      (fun x : Zig.Future α => { task := x.task, result := x.result.map enc }) <$>
        @Zig.load (Zig.Future α) (@Zig.Future.instEnc α e) al p := by
  have hd : ∀ x, futureOf? (futureVal x) = some x := fun x => by obtain ⟨task, r⟩ := x; cases r <;> rfl
  have h₁ := (EncVia.of_via (ok := fun _ => True) (e := @Zig.Future.instEnc Value d) (inj := futureVal)
    (proj := futureOf?) hd).load al p
  have h₂ := h.future.load al p
  have key := congrArg (fun x => (fun v => (futureOf? v).getD { task := none, result := none }) <$> x) (h₁.symm.trans h₂)
  simp only [Functor.map_map, hd, Option.getD_some, id_map'] at key
  rw [key]
  refine congrArg (· <$> _) (funext fun x => ?_)
  rw [← futureVal_map, hd]; rfl

theorem consumeC_via (h : EncVia (fun _ => True) enc d e) (p slot : Zig.Ptr) (tid : Zig.ThreadId) :
    (@Zig.consumeC Tgt σ Value d p slot tid : CM Tgt σ Value) = enc <$> @Zig.consumeC Tgt σ α e p slot tid := by
  have ht : @Zig.Future.take Value d slot = enc <$> @Zig.Future.take α e slot := by
    unfold Zig.Future.take
    rw [h.align, h.resultOff, h.load, bind_map_left, map_bind]
    exact bind_congr fun _ => by rw [map_bind]; exact bind_congr fun _ => (map_pure ..).symm
  have hs (r : α) : @Zig.store (Zig.Future Value) (@Zig.Future.instEnc Value d) (@Zig.Future.align Value d) p
      { task := none, result := some (enc r) } =
      @Zig.store (Zig.Future α) (@Zig.Future.instEnc α e) (@Zig.Future.align α e) p { task := none, result := some r } := by
    unfold Zig.store
    rw [h.futureAlign]
    exact congrArg (Zig.storeBytes p _) (h.futureBytes { task := none, result := some r } fun _ _ => trivial)
  have hr (r : α) : (Zig.Os.errnoReturn fun _ => enc r) = enc <$> Zig.Os.errnoReturn fun _ => r := by
    unfold Zig.Os.errnoReturn
    rw [map_bind]
    exact bind_congr fun _ => by rw [map_bind]; exact bind_congr fun _ => (map_pure ..).symm
  unfold Zig.consumeC
  rw [map_bind]
  refine bind_congr fun _ => ?_
  rw [ht, map_callMC', bind_map_left, map_bind]
  refine bind_congr fun r => ?_
  rw [hs, map_bind]
  refine bind_congr fun _ => ?_
  rw [hr, map_callMC']

theorem settled_map (x : Zig.Future α) :
    Zig.Future.settled { task := x.task, result := x.result.map enc } = enc <$> x.settled := by
  obtain ⟨task, r⟩ := x
  cases r <;> rfl

theorem awaitC_via (h : EncVia (fun _ => True) enc d e) (io : Zig.Io) (p : Zig.Ptr) :
    (@Zig.awaitC Tgt σ Value d io p : CM Tgt σ Value) = enc <$> @Zig.awaitC Tgt σ α e io p := by
  unfold Zig.awaitC
  rw [h.futureAlign, h.loadFuture, map_callMC', bind_map_left, map_bind]
  refine bind_congr fun x => ?_
  rw [settled_map]
  obtain ⟨task, r⟩ := x
  cases task with
  | none => exact (Cert.map_callRC ..).symm
  | some slot => simp only [map_bind]; exact bind_congr fun _ => consumeC_via h ..

theorem cancelC_via (h : EncVia (fun _ => True) enc d e) (io : Zig.Io) (p : Zig.Ptr) :
    (@Zig.cancelC Tgt σ Value d io p : CM Tgt σ Value) = enc <$> @Zig.cancelC Tgt σ α e io p := by
  unfold Zig.cancelC
  rw [h.futureAlign, h.loadFuture, map_callMC', bind_map_left, map_bind]
  refine bind_congr fun x => ?_
  rw [settled_map]
  obtain ⟨task, r⟩ := x
  cases task with
  | none => exact (Cert.map_callRC ..).symm
  | some slot =>
    simp only [map_bind]
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
    rw [consumeC_via h, bind_map_left]
    refine bind_congr fun _ => bind_congr fun _ => (map_pure ..).symm

/-- `Io.async` uses no more of the dictionary than its size and alignment: the result of an eager execution is a value
of the generated code, that of a task is written by the child. -/
theorem asyncC_via (hs : d.size = e.size) (ha : d.align = e.align) (policy : Zig.SpawnPolicy) (mk : Zig.Ptr → Tgt)
    (x : ConcM Tgt α) : futureVal <$> (@Zig.asyncWithPolicyC Tgt σ Value d policy mk (enc <$> x) : CM Tgt σ _) =
      Value.ofFuture enc <$> @Zig.asyncWithPolicyC Tgt σ α e policy mk x := by
  have once : futureVal <$> (@Zig.asyncEagerC Tgt σ Value (enc <$> x) : CM Tgt σ _) =
      Value.ofFuture enc <$> @Zig.asyncEagerC Tgt σ α x := by
    unfold Zig.asyncEagerC
    rw [show (Zig.callC (enc <$> x) : CM Tgt σ Value) = enc <$> Zig.callC x from ?_, bind_map_left, map_bind, map_bind]
    · exact bind_congr fun r => by rw [map_pure, map_pure]; rfl
    · apply StateT.ext; intro s
      rw [Zig.callC, Zig.callC, StateT.run_map, StateT.run_lift, StateT.run_lift]
      simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  have hsl : @Zig.Future.slotAlloc Value d = @Zig.Future.slotAlloc α e := by
    unfold Zig.Future.slotAlloc Zig.Future.size Zig.Future.resultOff Zig.Future.align; rw [hs, ha]
  unfold Zig.asyncWithPolicyC
  rw [map_bind, map_bind]
  refine bind_congr fun choice => ?_
  unfold Zig.asyncOutcomeC
  split
  · exact once
  · unfold Zig.asyncC
    rw [hsl, map_bind, map_bind]
    refine bind_congr fun slot => ?_
    rw [map_bind, map_bind]
    refine bind_congr fun r => ?_
    cases r with
    | ok tid => simp only [map_bind, map_pure]; rfl
    | error _ => simp only [map_bind]; exact bind_congr fun _ => once

end Rows

/-! ## The calls of a step -/

/-- `Io.async` of the function `name` on `vs`; `r` is the caller's execution of the task. -/
def futureTask [SpawnTargets Tgt] (name : String) (vs : List Value) (r : ConcM Tgt Value) : CM Tgt Frame Value :=
  futureAsyncStep inferInstance name vs >>= fun
    | some v => pure v
    | none => StateT.lift r >>= fun r => pure (futureVal { task := none, result := some r })

theorem callValue_futureTask [SpawnTargets Tgt] {c : Ctx (ConcM Tgt)} {name : String}
    (h : boundFn? c.func name = some (.thread .futureAsync)) (env : Env) (worker : Option String) (io capture : Val) :
    (callValue c env name worker #[io, capture] : StateT Frame (ConcM Tgt) Value) = liftC (do
      let _ ← Zig.callRC (do (← operand c.func env io).asIo)
      let task ← Zig.callRC (do captured worker (← operand c.func env capture))
      futureTask task.1 task.2 (c.call task.1 task.2)) := by
  have lift {α : Type} (x : Zig.CM Tgt Frame α) : (liftC x : StateT Frame (ConcM Tgt) α) = x := rfl
  unfold callValue
  rw [h]
  simp only [lift, bind_assoc, pure_bind, futureTask]
  rfl

/-- The call of the generated code, with the worker's result encoded by `enc`: where the targets give the worker's
result dictionary, of the size and alignment of the generated one, and a target for every record. -/
theorem futureTask_via [SpawnTargets Tgt] {name : String} {vs : List Value} {d : Zig.Enc Value} {e : Zig.Enc α}
    {mk : Zig.Ptr → Tgt} (he : (SpawnTargets.worker Tgt name).bind resultEnc? = some d) (hs : d.size = e.size)
    (ha : d.align = e.align) (hm : ∀ p, SpawnTargets.future? p name vs = some (mk p)) (x : ConcM Tgt α) :
    futureTask name vs (enc <$> x) = Value.ofFuture enc <$> StateT.lift (asyncTree mk x) := by
  have hp {β : Type} (a : β) : (Zig.callRC (pure a) : Zig.CM Tgt Frame β) = pure a := rfl
  rw [← asyncC_tree (SpawnTargets.policy Tgt), ← asyncC_via hs ha]
  unfold futureTask futureAsyncStep Zig.asyncWithPolicyC
  simp only [he, hm, hp, bind_assoc, map_bind]
  refine bind_congr fun choice => ?_
  by_cases h1 : choice = 1
  · simp only [h1, ite_true, Zig.asyncOutcomeC, Zig.asyncEagerC, Zig.callC, map_bind, map_pure, pure_bind]
  · simp only [h1, ite_false, Zig.asyncOutcomeC, Zig.asyncC, map_bind, bind_assoc, pure_bind]
    refine bind_congr fun slot => bind_congr fun r => ?_
    cases r with
    | ok tid => simp only [bind_assoc, pure_bind, map_bind, map_pure]
    | error _ => simp only [Zig.asyncEagerC, Zig.callC, bind_assoc, pure_bind, map_bind, map_pure]

/-- The dictionary of the result type `c` of a future, by the interpreter. -/
@[instance_reducible] def resultDict (f : Func) (c : TyId) : Zig.Enc Value :=
  (itemEnc? f c).getD (encVia (inferInstance : Zig.Enc Unit) (fun _ => .void) fun _ => some ())

/-- `resultDict` where the pointer type `p` points to a future of a result of the type `c`. -/
theorem futureResult?_of {p : TyId} {k : Bool} {e : Zig.Enc α} (hp : f.types[p]? = some (.ptr "one" k t))
    (ht : f.types[t]? = some (.future c)) (h : StoredAll f.noBody (f.types.size + 1) c enc e) (hd : hasDicts f = true) :
    futureResult? f (some p) = some (resultDict f c) := by
  obtain ⟨d, hs, _⟩ := h.itemEnc hd
  simp only [futureResult?, Option.bind_some, hp, ht, resultDict, hs, Option.getD_some]

theorem StoredAll.resultDict {e : Zig.Enc α} (h : StoredAll f.noBody (f.types.size + 1) c enc e) (hd : hasDicts f = true) :
    EncVia (fun _ => True) enc (resultDict f c) e := by
  obtain ⟨d, hs, he⟩ := h.itemEnc hd
  simp only [Sem.resultDict, hs, Option.getD_some]; exact he

theorem StoredAll.await {e : Zig.Enc α} (h : StoredAll f.noBody (f.types.size + 1) c enc e) (hd : hasDicts f = true)
    (p : Zig.Ptr) : (StateT.lift (@awaitTree Tgt Value (Sem.resultDict f c) p) : CM Tgt Frame Value) =
      enc <$> StateT.lift (@awaitTree Tgt α e p) := by
  have hv := awaitC_via (Tgt := Tgt) (σ := Frame) (h.resultDict hd) ⟨⟩ p
  rw [@awaitC_tree Tgt Value Frame (Sem.resultDict f c), @awaitC_tree Tgt α Frame e] at hv
  exact hv

theorem StoredAll.cancel {e : Zig.Enc α} (h : StoredAll f.noBody (f.types.size + 1) c enc e) (hd : hasDicts f = true)
    (p : Zig.Ptr) : (StateT.lift (@cancelTree Tgt Value (Sem.resultDict f c) p) : CM Tgt Frame Value) =
      enc <$> StateT.lift (@cancelTree Tgt α e p) := by
  have hv := cancelC_via (Tgt := Tgt) (σ := Frame) (h.resultDict hd) ⟨⟩ p
  rw [@cancelC_tree Tgt Value Frame (Sem.resultDict f c), @cancelC_tree Tgt α Frame e] at hv
  exact hv

/-! ## The targets and their tasks -/

section Targets
variable {policy : Zig.SpawnPolicy} {task : Tgt → Option (String × List Value)} {dec : String → List Value → Option Tgt}
  {group : Tgt → Option Zig.Ptr} {groupDec : Zig.Ptr → String → List Value → Option Tgt} {osEnv : Option Zig.Os.Env}
  {slot : Tgt → Option Zig.Ptr} {futureDec : Zig.Ptr → String → List Value → Option Tgt}
  {worker : String → Option ResultTy} {name : String} {args : List Value}

/-- `target_ofTask` in a program with futures. -/
theorem target_ofTasks {t : Tgt} (hd : dec name args = some t) (ht : task t = some (name, args)) (hg : group t = none)
    (hs : slot t = none) :
    (SpawnTargets.ofTask policy task dec group groupDec osEnv slot futureDec worker).target? none name args = some t := by
  show (dec name args).filter _ = some t
  rw [hd]
  exact Option.filter_eq_some_iff.mpr
    ⟨rfl, Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨beq_iff_eq.mpr ht, beq_iff_eq.mpr hg⟩, beq_iff_eq.mpr hs⟩⟩

theorem group_ofTasks {g : Zig.Ptr} {t : Tgt} (hd : groupDec g name args = some t) (ht : task t = some (name, args))
    (hg : group t = some g) (hs : slot t = none) :
    (SpawnTargets.ofTask policy task dec group groupDec osEnv slot futureDec worker).target? (some g) name args = some t := by
  show (groupDec g name args).filter _ = some t
  rw [hd]
  exact Option.filter_eq_some_iff.mpr
    ⟨rfl, Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨beq_iff_eq.mpr ht, beq_iff_eq.mpr hg⟩, beq_iff_eq.mpr hs⟩⟩

/-- The task of an `Io.async` with the record `p`. -/
theorem future_ofTasks {p : Zig.Ptr} {t : Tgt} (hd : futureDec p name args = some t) (ht : task t = some (name, args))
    (hg : group t = none) (hs : slot t = some p) :
    (SpawnTargets.ofTask policy task dec group groupDec osEnv slot futureDec worker).future? p name args = some t := by
  show (futureDec p name args).filter _ = some t
  rw [hd]
  exact Option.filter_eq_some_iff.mpr
    ⟨rfl, Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨beq_iff_eq.mpr ht, beq_iff_eq.mpr hg⟩, beq_iff_eq.mpr hs⟩⟩

end Targets

/-- The dictionary of the results of a worker of the type `w`. -/
theorem Stored.resultEnc {w : ResultTy} {e : Zig.Enc α} (h : Stored w.func.noBody (w.func.types.size + 1) w.ret enc e)
    (hd : hasDicts w.func = true) : ∃ d, resultEnc? w = some d ∧ d.size = e.size ∧ d.align = e.align := by
  obtain ⟨d, hs, he⟩ := h.itemEnc hd
  exact ⟨d, hs, he.size, he.align⟩

/-- The write of a task's result: the generated one, or stuck at a result that is no value of the type. -/
theorem completeTask_le {w : ResultTy} {e : Zig.Enc α} (h : Stored w.func.noBody (w.func.types.size + 1) w.ret enc e)
    (hd : hasDicts w.func = true) (slot : Zig.Ptr) (a : α) :
    completeTask slot (some w) (enc a) ⊑ @Zig.Future.complete α e slot a := by
  obtain ⟨d, hs, he⟩ := h.itemEnc hd
  simp only [completeTask, show resultEnc? w = some d from hs]
  split
  · next hk =>
    have hb : d.encode (enc a) = e.encode a := he.encode a (by rw [valOkIn_noBody]; exact hk)
    unfold Zig.Future.complete Zig.store
    rw [he.align, he.resultOff]
    show Zig.storeBytes _ _ (d.encode (enc a)) ⊑ Zig.storeBytes _ _ (e.encode a)
    rw [hb]
  · exact fun _ => FlatOrder.rel.bot

/-- The child of an `Io.async`: its function, and the write of its result. -/
theorem futureChild_le {x : ConcM Tgt α} {slot : Zig.Ptr} {w : Option ResultTy} {k : α → MemM Unit}
    (h : ∀ a, completeTask slot w (enc a) ⊑ k a) :
    (x >>= fun a => ConcM.liftMem (completeTask slot w (enc a))) ⊑ x >>= fun a => ConcM.liftMem (k a) :=
  MonoBind.bind_mono_right fun a => ConcM.monotone_liftMem (fun x : MemM Unit => x) monotone_id _ _ (h a)

namespace Cert
attribute [air_sem] callValue_futureTask asyncC_tree awaitC_tree cancelC_tree toFuture_ofFuture noCell_ofFuture
  storeAs_ofFuture
end Cert

end Air2Lean.Sem
