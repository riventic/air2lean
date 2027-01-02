import Air2Lean.SemView
import Air2Lean.SemRewrite
import Air2Lean.SemSync

/-!
# Renaming instruction IDs preserves the AIR interpreter (Canon `renumber`, V02)

`Raw.renumber` gives every instruction a new ID and renames every operand, branch target and
nested body with it. `execFunc_rename` proves once, for every function, every injective
renaming `ρ`, every argument list and the full memory, that the renamed function has the same
execution as the original, under every call oracle that does not leak an address without memory
(`Oracle.CellFree`): that of a register local (`Value.cell`) or of a read-only copy (`Value.ref`). The program's own least-fixpoint oracles (`run`, `runOn`) satisfy it
(`run_cellFree`, `runOn_cellFree`), so `execFunc_rename_run` and `execFunc_rename_runOn` hold
with no side condition but injectivity. A certificate gets the renaming from the actual snapshots
(`zipRen`, injective by `zipRen_inj`; `CanonCertificate.renumberBound`).

The contract is needed: an arbitrary oracle can return the value `.cell k`, the name of a
caller's register local, and renaming moves that local
(`tests/roadmap/air-semantics/RenumberOracle.lean`). It is not a premise about Zig: a callee
cannot name a caller's register local, and the semantics' own oracles never do.

The proof is a simulation. The renamed run's frame and SSA environment are the original ones
with every cell name mapped by `ρ` (`renFrame`, `renEnv`); a register local's address only
reaches `load` and `store` (`regAlloc`), and that of a read-only copy only its one `store`, casts
and the `load`s through them (`copyAlloc`), so every other operand holds a value without such an
address (`InvEnv`, `operands_noCell`), and both runs compute the same values. This is a statement about the
definitional semantics (SEM-06), not a new judgment or proof rule.
-/

namespace Air2Lean.Renumber

open Zig hiding Env
open Air2Lean.Sem

/-! ## The renaming -/

/-- An injective renaming of instruction IDs. -/
def Inj (ρ : InstId → InstId) : Prop := ∀ a b, ρ a = ρ b → a = b

mutual

/-- An operand with its instruction reference renamed. `Raw.validateRefs` rejects an instruction
reference nested in a constant, so `Raw.renumber` renames only top-level references; renaming the
nested ones `clearOf` inspects too keeps the theorem free of that side condition. -/
def renVal (ρ : InstId → InstId) : Val → Val
  | .inst id => .inst (ρ id)
  | .optSome t v => .optSome t (renVal ρ v)
  | .errUnionOk t v => .errUnionOk t (renVal ρ v)
  | .unionVal t k v => .unionVal t k (renVal ρ v)
  | .agg t ⟨elems⟩ => .agg t ⟨renParts ρ elems⟩
  | .sliceConst t p n => .sliceConst t (renVal ρ p) (renVal ρ n)
  | v => v
termination_by structural v => v

def renParts (ρ : InstId → InstId) : List Val → List Val
  | [] => []
  | v :: vs => renVal ρ v :: renParts ρ vs
termination_by structural l => l

end

theorem renParts_eq (ρ : InstId → InstId) : ∀ l : List Val, renParts ρ l = l.map (renVal ρ)
  | [] => rfl
  | v :: vs => congrArg (renVal ρ v :: ·) (renParts_eq ρ vs)

theorem renVal_agg (ρ : InstId → InstId) (t : TyId) (elems : Array Val) :
    renVal ρ (.agg t elems) = .agg t (elems.map (renVal ρ)) := by
  obtain ⟨l⟩ := elems
  simp only [renVal, renParts_eq, List.map_toArray]

def renAsm (ρ : InstId → InstId) (o : AsmOperand) : AsmOperand := { o with ref := o.ref.map (renVal ρ) }

def renLane (ρ : InstId → InstId) : ShuffleLane → ShuffleLane
  | .value v => .value (renVal ρ v)
  | l => l

/-- Every `Val` operand and branch target of an operation renamed, shuffle-mask values
included (so every operand the program analyses read is renamed, `RenumberProgram`); the
operations with nested bodies are `renInst`'s. -/
def renFlat (ρ : InstId → InstId) : Op → Op
  | .arith op m a b => .arith op m (renVal ρ a) (renVal ρ b)
  | .div op a b => .div op (renVal ρ a) (renVal ρ b)
  | .divFloat a b => .divFloat (renVal ρ a) (renVal ρ b)
  | .minMax x a b => .minMax x (renVal ρ a) (renVal ρ b)
  | .withOverflow op a b => .withOverflow op (renVal ρ a) (renVal ρ b)
  | .shlWithOverflow a b => .shlWithOverflow (renVal ρ a) (renVal ρ b)
  | .countBits op a => .countBits op (renVal ρ a)
  | .permuteBits op a => .permuteBits op (renVal ρ a)
  | .splat a => .splat (renVal ρ a)
  | .select p a b => .select (renVal ρ p) (renVal ρ a) (renVal ρ b)
  | .reduce op a => .reduce op (renVal ρ a)
  | .shuffle a b mask => .shuffle (renVal ρ a) (b.map (renVal ρ)) (mask.map (renLane ρ))
  | .arrayToVector a => .arrayToVector (renVal ρ a)
  | .bit op a b => .bit op (renVal ρ a) (renVal ρ b)
  | .not a => .not (renVal ρ a)
  | .neg a => .neg (renVal ρ a)
  | .abs a => .abs (renVal ρ a)
  | .shift op a b => .shift op (renVal ρ a) (renVal ρ b)
  | .cmp op a b => .cmp op (renVal ρ a) (renVal ρ b)
  | .boolAnd a b => .boolAnd (renVal ρ a) (renVal ρ b)
  | .boolOr a b => .boolOr (renVal ρ a) (renVal ρ b)
  | .intCast s a => .intCast s (renVal ρ a)
  | .trunc a => .trunc (renVal ρ a)
  | .bitcast s a => .bitcast s (renVal ρ a)
  | .floatRound op a => .floatRound op (renVal ρ a)
  | .sqrt a => .sqrt (renVal ρ a)
  | .libm op a => .libm op (renVal ρ a)
  | .mulAdd a b c => .mulAdd (renVal ρ a) (renVal ρ b) (renVal ρ c)
  | .floatConv a => .floatConv (renVal ρ a)
  | .floatFromInt a => .floatFromInt (renVal ρ a)
  | .intFromFloat s a => .intFromFloat s (renVal ρ a)
  | .fastBin op a b => .fastBin op (renVal ρ a) (renVal ρ b)
  | .fastUn op a => .fastUn op (renVal ρ a)
  | .isNull a => .isNull (renVal ρ a)
  | .isNonNull a => .isNonNull (renVal ρ a)
  | .optPayload a => .optPayload (renVal ρ a)
  | .wrapOptional a => .wrapOptional (renVal ρ a)
  | .isNullPtr x p => .isNullPtr x (renVal ρ p)
  | .optPayloadPtr x p => .optPayloadPtr x (renVal ρ p)
  -- The test of a `try_ptr`; `renInst` renames its error body too.
  | .tryPtr p b => .tryPtr (renVal ρ p) b
  | .isErrPtr x p => .isErrPtr x (renVal ρ p)
  | .errPayloadPtr x p => .errPayloadPtr x (renVal ρ p)
  | .errCodePtr p => .errCodePtr (renVal ρ p)
  | .isErr a => .isErr (renVal ρ a)
  | .isNonErr a => .isNonErr (renVal ρ a)
  | .errPayload a => .errPayload (renVal ρ a)
  | .errCode a => .errCode (renVal ρ a)
  | .wrapErrPayload a => .wrapErrPayload (renVal ρ a)
  | .wrapErr a => .wrapErr (renVal ρ a)
  | .isNamedEnum a => .isNamedEnum (renVal ρ a)
  | .unionTag a => .unionTag (renVal ρ a)
  | .unionInit n a => .unionInit n (renVal ρ a)
  | .fieldPtr b n => .fieldPtr (renVal ρ b) n
  | .fieldParentPtr p n => .fieldParentPtr (renVal ρ p) n
  | .setUnionTag p t => .setUnionTag (renVal ρ p) (renVal ρ t)
  | .retLoad p => .retLoad (renVal ρ p)
  | .load p => .load (renVal ρ p)
  | .store p v => .store (renVal ρ p) (renVal ρ v)
  | .atomicLoad p o => .atomicLoad (renVal ρ p) o
  | .atomicStore p v o => .atomicStore (renVal ρ p) (renVal ρ v) o
  | .atomicRmw op o p v => .atomicRmw op o (renVal ρ p) (renVal ρ v)
  | .cmpxchg w p e n s fl => .cmpxchg w (renVal ρ p) (renVal ρ e) (renVal ρ n) s fl
  | .sliceLen s => .sliceLen (renVal ρ s)
  | .sliceElemVal s i => .sliceElemVal (renVal ρ s) (renVal ρ i)
  | .ptrAdd s p n => .ptrAdd s (renVal ρ p) (renVal ρ n)
  | .elemPtr p i => .elemPtr (renVal ρ p) (renVal ρ i)
  | .ptrElemVal p i => .ptrElemVal (renVal ρ p) (renVal ρ i)
  | .arrayElemVal a i => .arrayElemVal (renVal ρ a) (renVal ρ i)
  | .slice p l => .slice (renVal ρ p) (renVal ρ l)
  | .slicePtr s => .slicePtr (renVal ρ s)
  | .arrayToSlice p => .arrayToSlice (renVal ρ p)
  | .sliceFieldPtr l p => .sliceFieldPtr l (renVal ρ p)
  | .memset d v => .memset (renVal ρ d) (renVal ρ v)
  | .memcpy m d s => .memcpy m (renVal ρ d) (renVal ρ s)
  | .tagName a => .tagName (renVal ρ a)
  | .errorName a => .errorName (renVal ρ a)
  | .errorsLenLe a => .errorsLenLe (renVal ρ a)
  | .vectorStoreElem p i v => .vectorStoreElem (renVal ρ p) (renVal ρ i) (renVal ρ v)
  | .structFieldVal s n => .structFieldVal (renVal ρ s) n
  | .aggregateInit es => .aggregateInit (es.map (renVal ρ))
  | .call c args => .call (renVal ρ c) (args.map (renVal ρ))
  | .br t v => .br (ρ t) (renVal ρ v)
  | .«repeat» t => .«repeat» (ρ t)
  | .switchDispatch t s => .switchDispatch (ρ t) (renVal ρ s)
  | .ret v => .ret (renVal ρ v)
  | .dbg n v => .dbg n (v.map (renVal ρ))
  | .asm src vol cl outs ins => .asm src vol cl (outs.map (renAsm ρ)) (ins.map (renAsm ρ))
  | op => op

mutual

/-- A body with every instruction ID, operand and branch target renamed, nested bodies
included. -/
def renBody (ρ : InstId → InstId) : List Inst → List Inst
  | [] => []
  | i :: rest => renInst ρ i :: renBody ρ rest
termination_by l => (sizeOf l, 0)

def renInst (ρ : InstId → InstId) (i : Inst) : Inst :=
  let op := match _h : i.op with
    | .block b => .block (renBody ρ b.toList).toArray
    | .loop b => .loop (renBody ρ b.toList).toArray
    | .condBr v t e => .condBr (renVal ρ v) (renBody ρ t.toList).toArray (renBody ρ e.toList).toArray
    | .switchBr v cs e =>
      .switchBr (renVal ρ v) (renCases ρ cs.toList).toArray (renBody ρ e.toList).toArray
    | .loopSwitchBr v cs e =>
      .loopSwitchBr (renVal ρ v) (renCases ρ cs.toList).toArray (renBody ρ e.toList).toArray
    | .«try» v b => .«try» (renVal ρ v) (renBody ρ b.toList).toArray
    | .tryPtr v b => .tryPtr (renVal ρ v) (renBody ρ b.toList).toArray
    | op => renFlat ρ op
  { id := ρ i.id, ty := i.ty, op }
termination_by (sizeOf i, 1)
decreasing_by
  all_goals
    obtain ⟨id, ty, op⟩ := i
    simp only at _h
    subst _h
    simp_wf
    try simp only [sizeOf_toList]
    omega

def renCases (ρ : InstId → InstId) : List SwitchCase → List SwitchCase
  | [] => []
  | sc :: more =>
    { items := sc.items.map (renVal ρ), ranges := sc.ranges.map fun (l, h) => (renVal ρ l, renVal ρ h),
      body := (renBody ρ sc.body.toList).toArray } :: renCases ρ more
termination_by cs => (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

/-- The values carried as bytes with their instructions renamed. -/
def renRaw (ρ : InstId → InstId) (r : RawValues) : RawValues :=
  { r with insts := r.insts.map ρ, locals := r.locals.map ρ }

/-- `f` with its body and the values carried as bytes renamed (`Func.withBody`: everything but the
body reads the same, `SemRewrite`). -/
abbrev renFunc (ρ : InstId → InstId) (f : Func) : Func :=
  f.withBody (renBody ρ f.body.toList).toArray (renRaw ρ f.raw)

/-- An `alloc` with its size and alignment, or its block, renamed. -/
def renSlot {α : Type} (ρ : InstId → InstId) (s : InstId × α) : InstId × α := (ρ s.1, s.2)

/-! ## Register-cell names in values -/

/-- A value with every register-cell name renamed. -/
def renV (ρ : InstId → InstId) : Value → Value
  | .cell k pt path => .cell (ρ k) pt path
  | .optSome v => .optSome (renV ρ v)
  | .errOk v => .errOk (renV ρ v)
  | .ref t v => .ref t (renV ρ v)
  | .aggCons a b => .aggCons (renV ρ a) (renV ρ b)
  | v => v

theorem all_zip_right {α β : Type} {p : α → β → Bool} :
    ∀ (l : List α) (vs : List β), l.length = vs.length →
      (l.zip vs).all (fun q => p q.1 q.2) = true → ∀ x ∈ vs, ∃ a, p a x = true
  | [], [], _, _ => by simp
  | a :: l, x :: vs, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨a, h.1⟩
    · exact all_zip_right l vs (by simpa using hl) h.2 y hy
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- An aggregate of `n` parts, each with a `noCell` witness `p a x`, is `noCell`. -/
theorem noCell_of_items {α : Type} {w : Value} {n : Nat} (hc : w.hasCount n = true) (l : List α)
    (hl : l.length = n) (p : α → Value → Bool)
    (hall : (l.zip (w.items?.getD [])).all (fun q => p q.1 q.2) = true)
    (hp : ∀ a x, p a x = true → x.noCell = true) : w.noCell = true := by
  unfold Value.hasCount at hc
  cases hi : w.items? with
  | none => simp [hi] at hc
  | some vs =>
    simp only [hi, Option.getD_some] at hall
    have hlen : vs.length = n := by simpa [hi] using hc
    refine (noCell_partWise.items hi).2 fun x hx => ?_
    obtain ⟨a, ha⟩ := all_zip_right l vs (by omega) hall x hx
    exact hp a x ha

/-- An aggregate of `n` parts, each with a `noCell` witness `p x`, is `noCell`. -/
theorem noCell_of_all {w : Value} {n : Nat} (hc : w.hasCount n = true) (p : Value → Bool)
    (hall : (w.items?.getD []).all p = true) (hp : ∀ x, p x = true → x.noCell = true) :
    w.noCell = true := by
  unfold Value.hasCount at hc
  cases hi : w.items? with
  | none => simp [hi] at hc
  | some vs =>
    simp only [hi, Option.getD_some, List.all_eq_true] at hall
    exact (noCell_partWise.items hi).2 fun x hx => hp x (hall x hx)

theorem renV_of_noCell (ρ : InstId → InstId) : ∀ {v : Value}, v.noCell = true → renV ρ v = v
  | .cell .., h | .undef, h => by simp [Value.noCell] at h
  | .optSome v, h => by simp only [Value.noCell] at h; simp only [renV, renV_of_noCell ρ h]
  | .errOk v, h => by simp only [Value.noCell] at h; simp only [renV, renV_of_noCell ρ h]
  | .ref .., h | .refNew, h => by simp [Value.noCell] at h
  | .aggCons a b, h => by
    simp only [Value.noCell, Bool.and_eq_true] at h
    simp only [renV, renV_of_noCell ρ h.1, renV_of_noCell ρ h.2]
  | .aggNil, _ => rfl
  | .int .., _ | .bool _, _ | .void, _ | .ptr _, _ | .slice _, _ | .optNone, _ | .errErr _, _
  | .errName _, _ | .float .., _ | .bytes _, _ | .handle _, _ | .expr .., _ => rfl

/-- `v` is the address of a read-only copy (`copyAlloc`), whose value, if it has one, holds no
such address and no register cell. -/
def IsRef : Value → Prop
  | .refNew => True
  | .ref _ v => v.noCell = true
  | _ => False

theorem IsRef.addr : ∀ {v : Value}, IsRef v → v = .refNew ∨ ∃ t w, v = .ref t w
  | .refNew, _ => .inl rfl
  | .ref t w, _ => .inr ⟨t, w, rfl⟩

theorem renV_of_isRef (ρ : InstId → InstId) : ∀ {v : Value}, IsRef v → renV ρ v = v
  | .refNew, _ => rfl
  | .ref _ v, h => by simp only [renV, renV_of_noCell ρ (v := v) h]

/-- A value of a type is no register cell's name and no read-only copy's address. -/
theorem noCell_of_valOk (t : Ty) (v : Value) (h : valOk t v = true) : v.noCell = true := by
  cases t
  case struct | tuple | array | vector =>
    unfold valOk at h
    simp only [Bool.and_eq_true] at h
    exact h.2
  case union _ _ tag _ =>
    cases tag
    · cases v <;> first | rfl | simp [valOk] at h
    · unfold valOk at h
      simp only [Bool.and_eq_true] at h
      exact h.2
  case future =>
    unfold valOk at h
    split at h <;> first | rfl | contradiction | simpa [Value.noCell] using h
  all_goals cases v <;> first | rfl | exact h | simp [valOk] at h

theorem noCell_of_valOkIn (f : Func) : ∀ n t v, valOkIn f n t v = true → v.noCell = true := by
  intro n
  induction n with
  | zero => intro t v h; simp [valOkIn] at h
  | succ n ih =>
    intro t v h
    simp only [valOkIn] at h
    split at h
    · rfl
    · simp only [Bool.and_eq_true] at h; simp only [Value.noCell]; exact ih _ _ h.2
    · simp only [Value.noCell]; exact ih _ _ h
    · rfl
    · rfl
    · split at h
      · simp only [Bool.and_eq_true] at h
        exact h.2
      · simp only [Bool.and_eq_true] at h
        exact noCell_of_items h.1 _ (by simp) (fun (ft : String × TyId) x => valOkIn f n ft.2 x) h.2
          fun _ _ hx => ih _ _ hx
    · simp only [Bool.and_eq_true] at h
      exact noCell_of_items h.1 _ (by simp) (fun (ft : TyId) x => valOkIn f n ft x) h.2
        fun _ _ hx => ih _ _ hx
    · simp only [Bool.and_eq_true] at h
      exact noCell_of_all h.1 _ h.2 fun _ hx => ih _ _ hx
    · simp only [Bool.and_eq_true] at h
      exact noCell_of_all h.1.2 _ h.2 fun _ hx => ih _ _ hx
    -- A tagged union: its tag and its payload.
    · simp only [Bool.and_eq_true] at h
      exact noCell_of_items h.2.1 _ (by simp) (fun (pt : TyId) x => valOkIn f n pt x) h.2.2
        fun _ _ hx => ih _ _ hx
    -- An `extern` or `packed` union: its bytes.
    · rfl
    · simp only [Bool.and_eq_true] at h; exact noCell_of_valOk _ _ h.2
    -- A pointer or slice (`sliceFits`).
    · simp only [Bool.and_eq_true] at h; exact noCell_of_valOk _ _ h.2
    -- An `Io.Future`.
    · simp only [Bool.and_eq_true] at h; exact noCell_of_valOk _ _ h.1
    · exact noCell_of_valOk _ _ h
    -- A value carried as bytes.
    · rfl
    · cases h

theorem noCell_of_argsOk (f : Func) : ∀ ts args, argsOk f ts args = true → args.all Value.noCell = true
  | [], [], _ => rfl
  | t :: ts, v :: vs, h => by
    simp only [argsOk, Bool.and_eq_true] at h
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨noCell_of_valOkIn f _ _ _ h.1, noCell_of_argsOk f ts vs h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [argsOk] at h

/-! ## Results without cell names -/

/-! A result predicate is `SemView`'s `OkR` (every value returned satisfies it); a `MemM`
computation's is `OkR` of its run from every memory, `∀ m, OkR (P ∘ Prod.fst) (x.run m)`. -/

/-- The oracle contract: on arguments that hold no address of a register local or of a read-only
copy (`Value.noCell`), a call's value holds none either. The semantics' own oracles satisfy it (`run_cellFree`); it is what an
external call model must also satisfy for `execFunc_rename` to apply to it. -/
def Oracle.CellFree {M : Type → Type} {Tgt : Type} [Monad M] [∀ α, Lean.Order.CCPO (M α)]
    [Lean.Order.MonoBind M] [BodyMonad M Tgt] [LoopMonad M] (o : Oracle M) : Prop :=
  ∀ name vs, vs.all Value.noCell = true → Returns (Value.noCell · = true) (o name vs)

/-- An exit's value holds no address of a register local or of a read-only copy. -/
def exitFree : Exit → Prop
  | .br _ v | .ret v => v.noCell = true
  | .rep _ => True

/-- An exit with its target and its value's cell names renamed. -/
def renExit (ρ : InstId → InstId) : Exit → Exit
  | .br t v => .br (ρ t) (renV ρ v)
  | .rep t => .rep (ρ t)
  | .ret v => .ret (renV ρ v)

/-! ## The renamed run's frame and environment -/

open Classical in
/-- The frame of the renamed run: the cell of `ρ k` is the original cell `k`. -/
noncomputable def renFrame (ρ : InstId → InstId) (fr : Frame) : Frame :=
  { cells := fun x => if h : ∃ k, ρ k = x then fr.cells h.choose else none }

open Classical in
/-- The SSA environment of the renamed run: `ρ j` holds `j`'s value, cell names renamed. -/
noncomputable def renEnv (ρ : InstId → InstId) (env : Env) : Env := fun x =>
  if h : ∃ j, ρ j = x then (env h.choose).map fun p => (p.1, renV ρ p.2) else none

/-- `env` with its values' cell names renamed (`renEnv` before the renaming of its IDs). -/
def renVals (ρ : InstId → InstId) (env : Env) : Env := fun j => (env j).map fun p => (p.1, renV ρ p.2)

section
variable {ρ : InstId → InstId} (hρ : Inj ρ)
include hρ

theorem choose_eq {k : InstId} (h : ∃ j, ρ j = ρ k) : h.choose = k := hρ _ _ h.choose_spec

theorem renFrame_cells (fr : Frame) (k : InstId) : (renFrame ρ fr).cells (ρ k) = fr.cells k := by
  simp only [renFrame, dif_pos (⟨k, rfl⟩ : ∃ j, ρ j = ρ k), choose_eq hρ]

theorem renFrame_setCell (fr : Frame) (k : InstId) (v : Option Value) :
    renFrame ρ (fr.setCell k v) = (renFrame ρ fr).setCell (ρ k) v := by
  simp only [renFrame, Frame.setCell, Frame.mk.injEq, true_and]
  funext x
  by_cases h : ∃ j, ρ j = x
  · obtain ⟨j, rfl⟩ := h
    simp only [dif_pos (⟨j, rfl⟩ : ∃ i, ρ i = ρ j), choose_eq hρ]
    by_cases hj : j = k
    · subst hj; simp
    · have : ρ j ≠ ρ k := fun e => hj (hρ _ _ e)
      simp [hj, this]
  · have hx : x ≠ ρ k := fun e => h ⟨k, e.symm⟩
    simp [dif_neg h, hx]

theorem renEnv_apply (env : Env) (j : InstId) :
    renEnv ρ env (ρ j) = (env j).map fun p => (p.1, renV ρ p.2) := by
  simp only [renEnv, dif_pos (⟨j, rfl⟩ : ∃ i, ρ i = ρ j), choose_eq hρ]

theorem renEnv_set (env : Env) (j : InstId) (t : TyId) (v : Value) :
    renEnv ρ (env.set j t v) = (renEnv ρ env).set (ρ j) t (renV ρ v) := by
  funext x
  simp only [renEnv, Env.set]
  by_cases h : ∃ i, ρ i = x
  · obtain ⟨i, rfl⟩ := h
    simp only [dif_pos (⟨i, rfl⟩ : ∃ k, ρ k = ρ i), choose_eq hρ]
    by_cases hi : i = j
    · subst hi; simp
    · have : ρ i ≠ ρ j := fun e => hi (hρ _ _ e)
      simp [hi, this]
  · have hx : x ≠ ρ j := fun e => h ⟨j, e.symm⟩
    simp [dif_neg h, hx]

end

theorem renFrame_empty (ρ : InstId → InstId) : renFrame ρ {} = {} := by
  simp only [renFrame]; congr; funext x; split <;> rfl

theorem renEnv_empty (ρ : InstId → InstId) : renEnv ρ (fun _ => none) = fun _ => none := by
  funext x; simp only [renEnv]; split <;> rfl

/-! ## Register locals are renamed with their allocations -/

mutual

theorem clearOf_ren {ρ : InstId → InstId} (hρ : Inj ρ) (a : InstId) :
    ∀ v : Val, clearOf (ρ a) (renVal ρ v) = clearOf a v
  | .inst b => by
    have e : (ρ b == ρ a) = (b == a) := by
      by_cases h : b = a
      · simp [h]
      · have : ρ b ≠ ρ a := fun e => h (hρ _ _ e)
        rw [beq_false_of_ne this, beq_false_of_ne h]
    simp only [renVal, clearOf, bne, e]
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => by
    simp only [renVal, clearOf, clearOf_ren hρ a v]
  | .agg _ ⟨elems⟩ => by simp only [renVal, clearOf, clearOfs_ren hρ a elems]
  | .sliceConst _ p n => by simp only [renVal, clearOf, clearOf_ren hρ a p, clearOf_ren hρ a n]
  | .int .. | .float .. | .bool _ | .void | .undef _ | .func .. | .optNull _ | .err .. | .errUnionErr ..
  | .enumTag .. | .ptrConst .. | .ptrNull _ | .ptrOther .. | .ptrInt .. => rfl
termination_by structural v => v

theorem clearOfs_ren {ρ : InstId → InstId} (hρ : Inj ρ) (a : InstId) :
    ∀ l : List Val, clearOfs (ρ a) (renParts ρ l) = clearOfs a l
  | [] => rfl
  | v :: vs => by simp only [renParts, clearOfs, clearOf_ren hρ a v, clearOfs_ren hρ a vs]
termination_by structural l => l

end

theorem renCases_all {ρ : InstId → InstId} (cs : List SwitchCase)
    (p : Array Val → Array (Val × Val) → Bool) :
    (renCases ρ cs).all (fun sc => p sc.items sc.ranges) =
      cs.all (fun sc => p (sc.items.map (renVal ρ)) (sc.ranges.map fun (l, h) => (renVal ρ l, renVal ρ h))) := by
  induction cs with
  | nil => simp only [renCases, List.all_nil]
  | cons sc more ih => simp only [renCases, List.all_cons, ih]

section Count
variable {ρ : InstId → InstId} (P Q : Inst → Bool) (h : ∀ i, P (renInst ρ i) = Q i)
include h

-- `cntCases_ren` uses `h` only through `cntBody_ren`, which the linter does not follow.
set_option linter.unusedSectionVars false in
mutual

theorem cntBody_ren : ∀ l, cntBody P (renBody ρ l) = cntBody Q l
  | [] => by simp only [renBody, cntBody]
  | i :: rest => by rw [renBody, cntBody, cntBody, cntInst_ren i, cntBody_ren rest]
termination_by l => (sizeOf l, 0)

theorem cntInst_ren (i : Inst) : cntInst P (renInst ρ i) = cntInst Q i := by
  have hi := h i
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [renInst, renFlat] at hi ⊢ <;> unfold cntInst <;> simp only [hi]
  case block b | loop b | «try» _ b | tryPtr _ b => exact congrArg _ (cntBody_ren b.toList)
  case condBr v t e =>
    exact congrArg _ (congr (congrArg _ (cntBody_ren t.toList)) (cntBody_ren e.toList))
  case switchBr v cs e | loopSwitchBr v cs e =>
    exact congrArg _ (congr (congrArg _ (cntCases_ren cs.toList)) (cntBody_ren e.toList))
termination_by (sizeOf i, 1)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals omega

theorem cntCases_ren : ∀ cs, cntCases P (renCases ρ cs) = cntCases Q cs
  | [] => by simp only [renCases, cntCases]
  | sc :: more => by
    rw [renCases, cntCases, cntCases, List.toList_toArray, cntBody_ren sc.body.toList,
      cntCases_ren more]
termination_by cs => (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

end Count

theorem beq_ren {ρ : InstId → InstId} (hρ : Inj ρ) (a b : InstId) : (ρ a == ρ b) = (a == b) := by
  by_cases h : a = b
  · simp [h]
  · rw [beq_false_of_ne h, beq_false_of_ne fun e => h (hρ _ _ e)]

mutual

theorem undefIn_ren (ρ : InstId → InstId) : ∀ v : Val, undefIn (renVal ρ v) = undefIn v
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => by simp only [renVal, undefIn, undefIn_ren ρ v]
  | .sliceConst _ p n => by simp only [renVal, undefIn, undefIn_ren ρ p, undefIn_ren ρ n]
  | .agg _ ⟨elems⟩ => by simp only [renVal, undefIn, undefInAny_ren ρ elems]
  | .inst _ | .int .. | .float .. | .bool _ | .void | .undef _ | .func .. | .optNull _ | .err ..
  | .errUnionErr .. | .enumTag .. | .ptrConst .. | .ptrNull _ | .ptrOther .. | .ptrInt .. => rfl
termination_by structural v => v

theorem undefInAny_ren (ρ : InstId → InstId) : ∀ vs : List Val, undefInAny (renParts ρ vs) = undefInAny vs
  | [] => rfl
  | v :: vs => by simp only [renParts, undefInAny, undefIn_ren ρ v, undefInAny_ren ρ vs]
termination_by structural vs => vs

end

mutual

theorem nanIn_ren (ρ : InstId → InstId) (f : Func) : ∀ v : Val, nanIn f (renVal ρ v) = nanIn f v
  | .agg _ ⟨elems⟩ => by simp only [renVal, nanIn, nanInAny_ren ρ f elems]
  | .optSome .. | .errUnionOk .. | .unionVal .. | .sliceConst ..
  | .inst _ | .int .. | .float .. | .bool _ | .void | .undef _ | .func .. | .optNull _ | .err ..
  | .errUnionErr .. | .enumTag .. | .ptrConst .. | .ptrNull _ | .ptrOther .. | .ptrInt .. => rfl
termination_by structural v => v

theorem nanInAny_ren (ρ : InstId → InstId) (f : Func) :
    ∀ vs : List Val, nanInAny f (renParts ρ vs) = nanInAny f vs
  | [] => rfl
  | v :: vs => by simp only [renParts, nanInAny, nanIn_ren ρ f v, nanInAny_ren ρ f vs]
termination_by structural vs => vs

end

theorem isUndef_ren (ρ : InstId → InstId) (v : Val) : (renVal ρ v).isUndef = v.isUndef := by
  cases v
  case agg t elems => cases elems; rfl
  all_goals rfl

theorem partUndef_ren (ρ : InstId → InstId) (v : Val) : partUndef (renVal ρ v) = partUndef v := by
  simp only [partUndef, isUndef_ren, undefIn_ren]

theorem placeUse_ren {ρ : InstId → InstId} (hρ : Inj ρ) (a : InstId) (v : Val) :
    placeUse (ρ a) (renVal ρ v) = placeUse a v := by
  have h := clearOf_ren hρ a v
  cases v <;> first | rfl | exact h

theorem regUse_ren {ρ : InstId → InstId} (hρ : Inj ρ) (a : InstId) (i : Inst) :
    regUse (ρ a) (renInst ρ i).op = regUse a i.op := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp [renInst, renFlat, regUse, clearOf_ren hρ, placeUse_ren hρ, partUndef_ren, renAsm, List.all_map, Option.all_map,
    Function.comp_def]
  case shuffle x y mask =>
    have hl : ∀ l, (laneVals (renLane ρ l)).all (clearOf (ρ a)) = (laneVals l).all (clearOf a) := by
      intro l; cases l <;> simp [renLane, laneVals, clearOf_ren hρ]
    cases y <;> simp [hl, clearOf_ren hρ]
  case switchBr v cs e | loopSwitchBr v cs e =>
    rw [renCases_all cs.toList (fun items ranges =>
      items.all (clearOf (ρ a) ·) && ranges.all (fun x => clearOf (ρ a) x.1 && clearOf (ρ a) x.2))]
    simp [clearOf_ren hρ, Array.all_toList]

theorem fieldOf_ren {ρ : InstId → InstId} (hρ : Inj ρ) (a : InstId) (i : Inst) :
    fieldOf (ρ a) (renInst ρ i).op = fieldOf a i.op := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [renInst, renFlat, fieldOf]
  case fieldPtr p idx => cases p <;> simp only [renVal, fieldOf, beq_ren hρ]

theorem valueUse_ren {ρ : InstId → InstId} (hρ : Inj ρ) (a : InstId) (i : Inst) :
    valueUse (ρ a) (renInst ρ i).op = valueUse a i.op := by
  have hr := regUse_ren hρ a i
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [renInst, renFlat] at hr ⊢ <;> try exact hr
  case store p v => cases v <;> simp only [renVal] at hr ⊢ <;> first | exact hr | exact clearOf_ren hρ a p

theorem readUse_ren {ρ : InstId → InstId} (hρ : Inj ρ) (a : InstId) (i : Inst) :
    readUse (ρ a) (renInst ρ i).op = readUse a i.op := by
  have hr := regUse_ren hρ a i
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [renInst, renFlat] at hr ⊢ <;>
    first
      | exact hr
      | (simp only [readUse, clearOf_ren hρ]; done)
      | simp [readUse, clearOf_ren hρ, renAsm, List.all_map, Option.all_map, Function.comp_def]

theorem slicePartOf_ren {ρ : InstId → InstId} (hρ : Inj ρ) (a : InstId) (i : Inst) :
    slicePartOf (ρ a) (renInst ρ i).op = slicePartOf a i.op := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [renInst, renFlat, slicePartOf]
  case sliceFieldPtr len p => cases p <;> simp only [renVal, slicePartOf, beq_ren hρ]

theorem copyCast_ren {ρ : InstId → InstId} (hρ : Inj ρ) (a : InstId) (i : Inst) :
    copyCast (ρ a) (renInst ρ i).op = copyCast a i.op := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [renInst, renFlat, copyCast]
  case bitcast s v => cases v <;> simp only [renVal, copyCast, beq_ren hρ]

theorem readStep_ren {ρ : InstId → InstId} (hρ : Inj ρ) (f : Func) (a : InstId) (t : TyId) (i : Inst) :
    readStep (renFunc ρ f) (ρ a) t (renInst ρ i) = readStep f a t i := by
  simp only [readStep, copyCast_ren hρ, slicePartOf_ren hρ, show (renInst ρ i).ty = i.ty by simp only [renInst]]
  rfl

/-- The uses of an address are renamed with it. -/
theorem onlyUses_ren {u : Uses} {ρ : InstId → InstId} (hρ : Inj ρ)
    (hu : ∀ a i, u.use (ρ a) (renInst ρ i).op = u.use a i.op) (f : Func) :
    ∀ n a t, onlyUses u (renFunc ρ f) n (ρ a) t = onlyUses u f n a t
  | 0, _, _ => by simp only [onlyUses]
  | n + 1, a, t => by
    simp only [onlyUses, show (renFunc ρ f).body.toList = renBody ρ f.body.toList from rfl]
    rw [cntBody_ren _ (fun i => notUse u f n a t i) fun i => ?_]
    simp only [notUse, partStep, cellStep, copyStep, sliceStep, hu, fieldOf_ren hρ, slicePartOf_ren hρ, readStep_ren hρ,
      show (renInst ρ i).id = ρ i.id by simp only [renInst],
      show (renInst ρ i).ty = i.ty by simp only [renInst], onlyUses_ren hρ hu f n,
      onlyUses_ren (u := u.reads) hρ (readUse_ren hρ) f n]
    rfl

theorem copyStore_ren {ρ : InstId → InstId} (hρ : Inj ρ) (a : InstId) (i : Inst) :
    copyStore (ρ a) (renInst ρ i).op = copyStore a i.op := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [renInst, renFlat, copyStore]
  case store p v =>
    cases p <;> cases v <;> simp only [renVal, copyStore, bne, beq_ren hρ]

theorem otherUse_ren {ρ : InstId → InstId} (hρ : Inj ρ) (a : InstId) (i : Inst) :
    otherUse (ρ a) (renInst ρ i).op = otherUse a i.op := by
  have hr := readUse_ren hρ a i
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [renInst, renFlat] at hr ⊢ <;>
    first | exact hr | simp only [otherUse, clearOf_ren hρ]

/-- Read-only copies are renamed with their allocations. -/
theorem copyAlloc_ren {ρ : InstId → InstId} (hρ : Inj ρ) (f : Func) (a : InstId) (pt : TyId) :
    copyAlloc (renFunc ρ f) (ρ a) pt = copyAlloc f a pt := by
  have hid : ∀ i, (renInst ρ i).id = ρ i.id := fun i => by simp only [renInst]
  have hty : ∀ i, (renInst ρ i).ty = i.ty := fun i => by simp only [renInst]
  have hu : ∀ i, copyUse (renFunc ρ f) (ρ a) pt (renInst ρ i) = copyUse f a pt i := fun i => by
    simp only [copyUse, copyStore_ren hρ, copyCast_ren hρ, otherUse_ren hρ, hty]
    rfl
  have hr : ∀ i : Inst, onlyUses readUses (renFunc ρ f) (f.types.size + 1) (ρ i.id) i.ty =
      onlyUses readUses f (f.types.size + 1) i.id i.ty := fun i => onlyUses_ren hρ (readUse_ren hρ) f _ _ _
  simp only [copyAlloc_eq, renFunc, Func.withBody, List.toList_toArray] at hu hr ⊢
  rw [cntBody_ren _ (fun i => copyStore a i.op) (copyStore_ren hρ a),
    cntBody_ren _ (fun i => !copyUse f a pt i) (fun i => congrArg _ (hu i)),
    cntBody_ren _ (fun i => copyCast a i.op && !onlyUses readUses f (f.types.size + 1) i.id i.ty)
      fun i => by rw [copyCast_ren hρ, hid, hty, hr]]
  rfl

/-- Register locals are renamed with their allocations. -/
theorem regAlloc_ren {ρ : InstId → InstId} (hρ : Inj ρ) (f : Func) (a : InstId) (t : TyId) :
    regAlloc (renFunc ρ f) (ρ a) t = regAlloc f a t := by
  simp only [regAlloc, copyAlloc_ren hρ, onlyUses_ren (u := regUses) hρ (regUse_ren hρ),
    onlyUses_ren (u := valueUses) hρ (valueUse_ren hρ)]
  rfl

mutual

theorem allocsBody_ren (ρ : InstId → InstId) : ∀ l, allocsBody (renBody ρ l) = (allocsBody l).map (renInst ρ)
  | [] => by simp only [renBody, allocsBody, List.map_nil]
  | i :: rest => by
    rw [renBody, allocsBody, allocsBody, allocsInst_ren ρ i, allocsBody_ren ρ rest, List.map_append]
termination_by l => (sizeOf l, 0)

theorem allocsInst_ren (ρ : InstId → InstId) (i : Inst) :
    allocsInst (renInst ρ i) = (allocsInst i).map (renInst ρ) := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [renInst, renFlat] <;> unfold allocsInst <;>
    simp only [List.map_nil, List.map_cons, List.map_append, renInst, renFlat]
  case block b | loop b | «try» _ b | tryPtr _ b => exact allocsBody_ren ρ b.toList
  case condBr v t e => exact congr (congrArg _ (allocsBody_ren ρ t.toList)) (allocsBody_ren ρ e.toList)
  case switchBr v cs e | loopSwitchBr v cs e =>
    exact congr (congrArg _ (allocsCases_ren ρ cs.toList)) (allocsBody_ren ρ e.toList)
termination_by (sizeOf i, 1)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals omega

theorem allocsCases_ren (ρ : InstId → InstId) :
    ∀ cs, allocsCases (renCases ρ cs) = (allocsCases cs).map (renInst ρ)
  | [] => by simp only [renCases, allocsCases, List.map_nil]
  | sc :: more => by
    rw [renCases, allocsCases, allocsCases, List.toList_toArray, allocsBody_ren ρ sc.body.toList,
      allocsCases_ren ρ more, List.map_append]
termination_by cs => (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

/-- The renamed function has the stack blocks of the original one, renamed. -/
theorem slotsOf_ren {ρ : InstId → InstId} (hρ : Inj ρ) (f : Func) :
    slotsOf (renFunc ρ f) = (slotsOf f).map (renSlot ρ) := by
  simp only [slotsOf, show (renFunc ρ f).body.toList = renBody ρ f.body.toList from rfl, allocsBody_ren,
    List.filterMap_map, List.map_filterMap]
  refine congrArg (List.filterMap · _) (funext fun i => ?_)
  simp only [Function.comp_apply, slotOf, renInst, regAlloc_ren hρ, copyAlloc_ren hρ, pointee_withBody,
    layoutOf_withBody, ptrAlignOf_withBody]
  split
  · rfl
  · split <;> rfl

theorem lookup_renSlot {α : Type} {ρ : InstId → InstId} (hρ : Inj ρ) (a : InstId) :
    ∀ l : List (InstId × α), (l.map (renSlot ρ)).lookup (ρ a) = l.lookup a
  | [] => rfl
  | (b, x) :: l => by
    simp only [List.map_cons, renSlot, List.lookup_cons, beq_ren hρ]
    rw [← lookup_renSlot hρ a l]

/-! ## Operands -/

theorem constVal_ren (ρ : InstId → InstId) (f : Func) (v : Val) :
    constVal f (renVal ρ v) = constVal f v := by
  cases v
  case agg t elems => cases elems; rfl
  all_goals rfl

theorem soleTag_ren (ρ : InstId → InstId) (f : Func) (t : TyId) (v : Val) :
    soleTag f t (renVal ρ v) = soleTag f t v := by
  unfold soleTag
  rw [constVal_ren]

theorem ptrInit_ren (ρ : InstId → InstId) (f : Func) (b : Nat → Option Nat) (p : Val) :
    ptrInit f b (renVal ρ p) = ptrInit f b p := by
  cases p
  case agg t elems => cases elems; rfl
  all_goals rfl

theorem sliceInit_ren (ρ : InstId → InstId) (f : Func) (b : Nat → Option Nat) (t : TyId) (p n : Val) :
    sliceInit f b t (renVal ρ p) (renVal ρ n) = sliceInit f b t p n := by
  cases n
  case agg t elems => cases elems; rfl
  all_goals simp only [renVal, sliceInit, ptrInit_ren]

/-! The bytes of a constant (`constBytes`) do not depend on the names in it. -/

theorem scalarInit_ren (ρ : InstId → InstId) (f : Func) (b : Nat → Option Nat) (v : Val) :
    scalarInit f b (renVal ρ v) = scalarInit f b v := by
  cases v
  case agg t elems => cases elems; rfl
  case sliceConst t p n => simp only [renVal, scalarInit, sliceInit_ren]
  all_goals rfl

theorem renParts_length (ρ : InstId → InstId) (l : List Val) : (renParts ρ l).length = l.length := by
  rw [renParts_eq, List.length_map]

mutual

theorem packedInit_ren (ρ : InstId → InstId) (f : Func) (u : Bool) :
    ∀ (v : Val) (t : TyId), packedInit f u t (renVal ρ v) = packedInit f u t v
  | .agg _ ⟨elems⟩, t => by
    simp only [renVal, packedInit, renParts_length, packedInits_ren ρ f u elems]
  | .unionVal _ _ v, t => by simp only [renVal, packedInit, packedInit_ren ρ f u v]
  | .optSome t' v, t => by simp only [renVal, packedInit]; rfl
  | .errUnionOk t' v, t => by simp only [renVal, packedInit]; rfl
  | .sliceConst t' p n, t => by
    have h := scalarInit_ren ρ f (fun _ => none) (.sliceConst t' p n)
    simp only [renVal] at h
    simp only [renVal, packedInit, h]
  | .inst _, _ => by simp only [renVal, packedInit]; rfl
  | .int .., _ | .float .., _ | .bool _, _ | .void, _ | .undef _, _ | .func .., _ | .optNull _, _ | .err .., _
  | .errUnionErr .., _ | .enumTag .., _ | .ptrConst .., _ | .ptrNull _, _ | .ptrOther .., _ | .ptrInt .., _ => rfl
termination_by structural v => v

theorem packedInits_ren (ρ : InstId → InstId) (f : Func) (u : Bool) :
    ∀ (vs : List Val) (ts : List TyId), packedInits f u ts (renParts ρ vs) = packedInits f u ts vs
  | [], _ => rfl
  | v :: vs, [] => rfl
  | v :: vs, t :: ts => by simp only [renParts, packedInits, packedInit_ren ρ f u v, packedInits_ren ρ f u vs]
termination_by structural vs => vs

end

mutual

theorem constBytes_ren (ρ : InstId → InstId) (f : Func) (b : Nat → Option Nat) :
    ∀ (v : Val) (e : Bool) (t : TyId), constBytes f b e t (renVal ρ v) = constBytes f b e t v
  | .agg _ ⟨elems⟩, e, t => by
    have hu : (renParts ρ elems).any Val.isUndef = elems.any Val.isUndef := by
      rw [renParts_eq, List.any_map]; exact congrArg (elems.any ·) (funext (isUndef_ren ρ))
    have hs : ∀ c, (renParts ρ elems).mapM (fun v => (scalarInit f b v).bind (ofTy f c)) =
        elems.mapM (fun v => (scalarInit f b v).bind (ofTy f c)) := fun c => by
      rw [renParts_eq, List.mapM_map]
      exact congrArg (elems.mapM ·) (funext fun v => by simp only [Function.comp_apply, scalarInit_ren])
    simp only [renVal, constBytes, renParts_length, packedInits_ren, constParts_ren ρ f b elems, hu, hs]
  | .optSome _ v, e, t | .errUnionOk _ v, e, t => by simp only [renVal, constBytes, constBytes_ren ρ f b v]
  | .unionVal _ _ v, e, t => by simp only [renVal, constBytes, constBytes_ren ρ f b v, packedInit_ren]
  | .sliceConst t' p n, e, t => by
    have h := scalarInit_ren ρ f b (.sliceConst t' p n)
    simp only [renVal] at h
    simp only [renVal, constBytes, isUndef_ren, ptrInit_ren, h]
    cases n
    case agg t elems => cases elems; rfl
    all_goals rfl
  | .inst _, _, _ => by simp only [renVal, constBytes]; rfl
  | .int .., _, _ | .float .., _, _ | .bool _, _, _ | .void, _, _ | .undef _, _, _ | .func .., _, _
  | .optNull _, _, _ | .err .., _, _ | .errUnionErr .., _, _ | .enumTag .., _, _ | .ptrConst .., _, _
  | .ptrNull _, _, _ | .ptrOther .., _, _ | .ptrInt .., _, _ => rfl
termination_by structural v => v

theorem constParts_ren (ρ : InstId → InstId) (f : Func) (b : Nat → Option Nat) :
    ∀ (vs : List Val) (e : Bool) (ts : List TyId), constParts f b e ts (renParts ρ vs) = constParts f b e ts vs
  | [], _, _ => rfl
  | v :: vs, _, [] => rfl
  | v :: vs, e, t :: ts => by
    simp only [renParts, constParts, constBytes_ren ρ f b v, constParts_ren ρ f b vs]
termination_by structural vs => vs

end

theorem storeConst_ren (ρ : InstId → InstId) (f : Func) (t : Option TyId) (p : Zig.Ptr) (a : Nat) (v : Val) :
    storeConst f t p a (renVal ρ v) = storeConst f t p a v := by
  simp only [storeConst, constBytes_ren]

mutual

theorem constAgg_ren (ρ : InstId → InstId) (f : Func) :
    ∀ v : Val, constAgg f (renVal ρ v) = constAgg f v
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => by
    simp only [renVal, constAgg, constAgg_ren ρ f v]
  | .agg _ ⟨elems⟩ => by
    simp only [renVal, constAgg, constAggs_ren ρ f elems]
    rw [renParts_eq, List.length_map]
  | .inst _ | .int .. | .float .. | .bool _ | .void | .undef _ | .func .. | .optNull _ | .err ..
  | .errUnionErr .. | .enumTag .. | .ptrConst .. | .ptrNull _ | .ptrOther .. | .ptrInt .. => rfl
  | .sliceConst _ p n => by simp only [renVal, constAgg, sliceInit_ren]
termination_by structural v => v

theorem constAggs_ren (ρ : InstId → InstId) (f : Func) :
    ∀ l : List Val, constAggs f (renParts ρ l) = constAggs f l
  | [] => rfl
  | v :: vs => by simp only [renParts, constAggs, constAgg_ren ρ f v, constAggs_ren ρ f vs]
termination_by structural l => l

end

/-- A constant has one value, whatever names and environment. -/
theorem operand_const_ren (ρ : InstId → InstId) (f : Func) (env env' : Env) (v : Val)
    (hv : ∀ j, v ≠ .inst j) : operand f env (renVal ρ v) = operand f env' v := by
  cases v
  case inst j => exact absurd rfl (hv j)
  case agg t elems => simpa only [operand, renVal_agg] using constAgg_ren ρ f.noBody (.agg t elems)
  case unionVal t k v => exact constAgg_ren ρ f.noBody (.unionVal t k v)
  case sliceConst t p n => exact constAgg_ren ρ f.noBody (.sliceConst t p n)
  all_goals simp only [renVal, operand, constVal_ren, constAgg_ren]

theorem operand_ren {ρ : InstId → InstId} (hρ : Inj ρ) (f : Func) (env : Env) (v : Val) :
    operand f (renEnv ρ env) (renVal ρ v) = operand f (renVals ρ env) v := by
  cases v
  case inst j => simp only [renVal, operand, renEnv_apply hρ, renVals]
  all_goals exact operand_const_ren ρ f _ _ _ (by simp)

theorem operandTy_ren {ρ : InstId → InstId} (hρ : Inj ρ) (env : Env) (v : Val) :
    operandTy (renEnv ρ env) (renVal ρ v) = operandTy env v := by
  cases v <;> simp [renVal, operandTy, renEnv_apply hρ, Option.map_map, Function.comp_def, Val.constTy?]

/-- The top-level operands that `evalPure`, `evalMem`, `evalAtomic` and `execInst` read. -/
def topVals : Op → List Val
  | .arith _ _ a b | .div _ a b | .minMax _ a b | .bit _ a b | .cmp _ a b | .boolAnd a b
  | .boolOr a b | .ptrAdd _ a b | .elemPtr a b | .ptrElemVal a b | .sliceElemVal a b
  | .store a b | .arrayElemVal a b => [a, b]
  | .not a | .intCast _ a | .trunc a | .bitcast _ a | .isNull a | .isNonNull a | .optPayload a
  | .wrapOptional a | .isErr a | .isNonErr a | .errPayload a | .errCode a | .wrapErrPayload a
  | .wrapErr a | .fieldPtr a _ | .load a | .sliceLen a | .slicePtr a | .condBr a _ _
  | .switchBr a _ _ | .loopSwitchBr a _ _ | .switchDispatch _ a => [a]
  | .«try» a _ | .ret a | .br _ a | .structFieldVal a _ | .isNamedEnum a => [a]
  | .unionTag a | .unionInit _ a => [a]
  | .tagName a | .errorName a | .errorsLenLe a => [a]
  | .setUnionTag p tag => [p, tag]
  | .divFloat a b => [a, b]
  | .mulAdd a b c => [a, b, c]
  | .neg a | .abs a | .sqrt a | .floatRound _ a | .floatConv a | .floatFromInt a
  | .intFromFloat _ a => [a]
  | .call c args => c :: args.toList
  | .aggregateInit elems => elems.toList
  | .memset a b | .memcpy _ a b | .slice a b => [a, b]
  | .fieldParentPtr a _ | .sliceFieldPtr _ a | .arrayToSlice a | .isNullPtr _ a | .optPayloadPtr _ a => [a]
  | .isErrPtr _ a | .errPayloadPtr _ a | .errCodePtr a | .tryPtr a _ => [a]
  | .shift _ a b | .withOverflow _ a b | .shlWithOverflow a b => [a, b]
  | .countBits _ a | .permuteBits _ a => [a]
  -- The vector arms, and the transcendental functions.
  | .splat a | .reduce _ a | .arrayToVector a | .libm _ a | .fastUn _ a => [a]
  | .fastBin _ a b => [a, b]
  | .select a b c => [a, b, c]
  | .shuffle a b mask => a :: b.toList ++ mask.toList.flatMap laneVals
  -- The atomic ops (`evalAtomic`).
  | .atomicLoad p _ => [p]
  | .atomicStore p v _ | .atomicRmw _ _ p v => [p, v]
  | .cmpxchg _ p e n _ _ | .vectorStoreElem p e n => [p, e, n]
  | .asm _ _ _ outs ins => (outs.toList ++ ins.toList).filterMap (·.ref)
  | _ => []

/-- `E₁` holds at the renamed operand what `E₂` holds at the operand. -/
def Agree (ρ : InstId → InstId) (f : Func) (E₁ E₂ : Env) (v : Val) : Prop :=
  operand f E₁ (renVal ρ v) = operand f E₂ v ∧ operandTy E₁ (renVal ρ v) = operandTy E₂ v

theorem storeAs_congr {ρ : InstId → InstId} {f : Func} {E₁ E₂ : Env} {p : Zig.Ptr} {a : Nat} {v : Val}
    {exact : Bool} (h : Agree ρ f E₁ E₂ v) :
    storeAs f E₁ p a (renVal ρ v) exact = storeAs f E₂ p a v exact := by
  have hu := undefIn_ren ρ v
  have hn := nanIn_ren ρ f.noBody v
  have hc := fun t => storeConst_ren ρ f t p a v
  cases v <;> simp only [renVal, Agree] at h hu hn hc <;>
    simp only [renVal, storeAs, h.1, h.2, hu, hn, hc]

theorem storePlace_congr {ρ : InstId → InstId} {f : Func} {E₁ E₂ : Env} {pl : Place} {a : Nat}
    {q : Zig.Ptr} {v : Val} {exact : Bool} (h : Agree ρ f E₁ E₂ v) :
    storePlace f E₁ pl a q (renVal ρ v) exact = storePlace f E₂ pl a q v exact := by
  cases pl with
  | cell t off => exact storeAs_congr h
  | bits r host off d => cases v <;> simp only [renVal, Agree] at h <;> simp only [renVal, storePlace, h.1]

theorem memsetAs_congr {ρ : InstId → InstId} {f : Func} {E₁ E₂ : Env} {t : TyId} {p : Zig.Ptr}
    {n : BitVec 64} {a : Nat} {v : Val} (h : Agree ρ f E₁ E₂ v) :
    memsetAs f E₁ t p n a (renVal ρ v) = memsetAs f E₂ t p n a v := by
  cases v <;> simp only [renVal, Agree] at h <;> simp only [renVal, memsetAs, cellVal, h.1]

theorem memsetOp_congr {ρ : InstId → InstId} {f : Func} {E₁ E₂ : Env} {t : TyId} {p : Zig.Ptr}
    {n : BitVec 64} {a : Nat} {v : Val} (h : Agree ρ f E₁ E₂ v) :
    memsetOp f E₁ t p n a (renVal ρ v) = memsetOp f E₂ t p n a v := by
  have hi : nanItem? f t (renVal ρ v) = nanItem? f t v := by cases v <;> rfl
  simp only [memsetOp, hi, memsetAs_congr h]

theorem mapM_agree {ρ : InstId → InstId} {f : Func} {E₁ E₂ : Env} :
    ∀ l : List Val, (∀ v ∈ l, Agree ρ f E₁ E₂ v) →
      (l.map (renVal ρ)).mapM (operand f E₁) = l.mapM (operand f E₂)
  | [], _ => by simp
  | v :: l, h => by
    simp only [List.map_cons, List.mapM_cons, (h v (by simp)).1,
      mapM_agree l fun w hw => h w (by simp [hw])]

theorem shuffleLane_agree {ρ : InstId → InstId} {f : Func} {E₁ E₂ : Env} (xs ys : List Value)
    (l : ShuffleLane) (h : ∀ v ∈ laneVals l, Agree ρ f E₁ E₂ v) :
    shuffleLane f E₁ xs ys (renLane ρ l) = shuffleLane f E₂ xs ys l := by
  cases l with
  | value v => exact (h v (by simp [laneVals])).1
  | _ => rfl

theorem shuffle_agree {ρ : InstId → InstId} {f : Func} {E₁ E₂ : Env} :
    ∀ l : List ShuffleLane, (∀ v ∈ l.flatMap laneVals, Agree ρ f E₁ E₂ v) → ∀ xs ys : List Value,
      (l.map (renLane ρ)).mapM (shuffleLane f E₁ xs ys) = l.mapM (shuffleLane f E₂ xs ys)
  | [], _, _, _ => rfl
  | x :: l, h, xs, ys => by
    simp only [List.map_cons, List.mapM_cons,
      shuffleLane_agree xs ys x fun v hv => h v (by rw [List.flatMap_cons]; exact List.mem_append_left _ hv),
      shuffle_agree l (fun v hv => h v (by rw [List.flatMap_cons]; exact List.mem_append_right _ hv)) xs ys]

theorem refStore_agree {ρ : InstId → InstId} {f : Func} {E₁ E₂ : Env} {p v : Val}
    (hp : operandTy E₁ (renVal ρ p) = operandTy E₂ p) (hv : Agree ρ f E₁ E₂ v) :
    refStore f E₁ (renVal ρ p) (renVal ρ v) = refStore f E₂ p v := by
  simp only [refStore, hp, hv.1, hv.2]

/-- A carried value's operand reads the environment only through the operand. -/
theorem carriedOperand_agree {ρ : InstId → InstId} {f : Func} {E₁ E₂ : Env} {v : Val} (h : Agree ρ f E₁ E₂ v)
    (exact : Bool) : carriedOperand f E₁ exact (renVal ρ v) = carriedOperand f E₂ exact v := by
  cases v <;> first | exact h.1 | rfl

theorem mapM_carried_agree {ρ : InstId → InstId} {f : Func} {E₁ E₂ : Env} (exact : Bool) :
    ∀ l : List Val, (∀ v ∈ l, Agree ρ f E₁ E₂ v) →
      (l.map (renVal ρ)).mapM (carriedOperand f E₁ exact) = l.mapM (carriedOperand f E₂ exact)
  | [], _ => rfl
  | v :: l, h => by
    simp only [List.map_cons, List.mapM_cons, carriedOperand_agree (h v (by simp)) exact,
      mapM_carried_agree exact l fun w hw => h w (by simp [hw])]

/-- `evalMem` reads the environment only through its operands. -/
theorem evalMem_congr (ρ : InstId → InstId) (f : Func) (E₁ E₂ : Env) (id₁ id₂ : InstId) (ty : TyId)
    (op : Op) (h : ∀ v ∈ topVals op, Agree ρ f E₁ E₂ v) :
    evalMem f E₁ ⟨id₁, ty, renFlat ρ op⟩ = evalMem f E₂ ⟨id₂, ty, op⟩ := by
  cases op
  case shuffle a b mask =>
    have ha : Agree ρ f E₁ E₂ a := h a (by simp [topVals])
    have hm : ∀ v ∈ mask.toList.flatMap laneVals, Agree ρ f E₁ E₂ v := fun v hv => h v (by
      simp only [topVals]
      exact List.mem_append_right _ hv)
    simp only [Agree] at ha
    cases b with
    | none =>
      simp only [renFlat, evalMem, evalLanes, evalVec, laneOf?, vecOperand, Option.map_none, ha.1, ha.2,
        Array.toList_map, Array.size_map, shuffle_agree mask.toList hm]
    | some y =>
      have hy : Agree ρ f E₁ E₂ y := h y (by simp [topVals])
      simp only [Agree] at hy
      simp only [renFlat, evalMem, evalLanes, evalVec, laneOf?, vecOperand, Option.map_some, ha.1, ha.2,
        hy.1, hy.2, Array.toList_map, Array.size_map, shuffle_agree mask.toList hm]
  case store p v =>
    simp only [topVals, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at h
    simp only [renFlat, evalMem, ptrOperand, fieldBaseOperand, h.1.1, h.1.2, storeAs_congr h.2,
      storePlace_congr h.2]
  case vectorStoreElem p idx v =>
    simp only [topVals, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at h
    simp only [renFlat, evalMem, ptrOperand, indexOperand, h.1.1, h.1.2, h.2.1.1, storePlace_congr h.2.2]
  case fastBin op a b =>
    have ha : Agree ρ f E₁ E₂ a := h a (by simp [topVals])
    have hb : Agree ρ f E₁ E₂ b := h b (by simp [topVals])
    simp only [renFlat, evalMem, evalFastBin, ha.1, ha.2, hb.1, hb.2]
  case fastUn op a =>
    have ha : Agree ρ f E₁ E₂ a := h a (by simp [topVals])
    simp only [renFlat, evalMem, evalFastUn, ha.1, ha.2]
  case setUnionTag p tag =>
    simp only [topVals, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at h
    simp only [renFlat, evalMem, ptrOperand, h.1.1, h.1.2, storeAs_congr h.2, soleTag_ren]
  case aggregateInit es =>
    simp only [topVals] at h
    simp only [renFlat, evalMem, evalLanes, evalVec, laneOf?, evalPure, Array.toList_map, Array.size_map,
      mapM_agree _ h, mapM_carried_agree _ _ h]
  case wrapOptional a | wrapErrPayload a | unionInit idx a =>
    simp only [topVals, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at h
    simp only [renFlat, evalMem, evalLanes, evalVec, laneOf?, evalPure, h.1, List.mapM_cons, List.mapM_nil,
      carriedOperand_agree h]
  case bitcast s a =>
    simp only [topVals, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, Agree] at h
    -- `@ptrFromInt` tells an instruction from a constant by `constTy?`, which renaming keeps.
    have hc : (renVal ρ a).constTy? = a.constTy? := by cases a <;> rfl
    have hp : placeholder f ty (renVal ρ a) = placeholder f ty a := by cases a <;> rfl
    have hv : indexOperand f E₁ .void = indexOperand f E₂ .void := rfl
    have hu : ∀ b, undefCast f (renVal ρ a) b = undefCast f a b := fun _ => by cases a <;> rfl
    simp only [renFlat, evalMem, lanePtrAt, evalPure, optPtrOperand, castPtr, castOperand, ptrOperand, hc, hp, hv, hu, h]
  case elemPtr p idx =>
    simp only [topVals, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, Agree] at h
    have hl : ∀ k, laneIdx k (renVal ρ idx) = laneIdx k idx := fun k => by cases idx <;> rfl
    simp only [renFlat, evalMem, lanePtrAt, hl, ptrOperand, sliceOperand, indexOperand, itemBase, h]
  case memset d v =>
    simp only [topVals, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at h
    have hd := h.1
    simp only [Agree] at hd
    simp only [renFlat, evalMem, itemsOperand, ptrOperand, sliceOperand, hd.1, hd.2,
      memsetOp_congr h.2]
  all_goals
    simp only [topVals, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, Agree] at h
    simp only [renFlat, evalMem, evalPure, intBin, floatBin, floatUn, optPtrOperand, castOperand, ptrOperand, ptrVal, optPtrVal,
      fieldBaseOperand, sliceOperand, indexOperand, itemBase, itemsOperand, evalLanes, evalVec, overflowOf, laneOf?,
      laneOperand, vecOperand, List.mapM_cons, List.mapM_nil, h]

/-- An atomic op reads the environment only through its operands. -/
theorem evalAtomic_congr {Tgt : Type} (ρ : InstId → InstId) (f : Func) (E₁ E₂ : Env) (id₁ id₂ : InstId)
    (ty : TyId) (op : Op) (h : ∀ v ∈ topVals op, Agree ρ f E₁ E₂ v) :
    (evalAtomic f E₁ ⟨id₁, ty, renFlat ρ op⟩ : Zig.CM Tgt Frame Value) = evalAtomic f E₂ ⟨id₂, ty, op⟩ := by
  cases op
  case atomicLoad | atomicStore | atomicRmw | cmpxchg =>
    simp only [topVals, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, Agree] at h
    simp only [renFlat, evalAtomic, atomicAt?, ptrOperand, packedOperand, h]
  all_goals rfl

/-- An assembly block's operands evaluate alike. -/
theorem asmCell?_congr {ρ : InstId → InstId} {f : Func} {E₁ E₂ : Env} (o : AsmOperand)
    (h : ∀ v, o.ref = some v → Agree ρ f E₁ E₂ v) : asmCell? f E₁ (renAsm ρ o) = asmCell? f E₂ o := by
  obtain ⟨c, n, _ | r⟩ := o
  · rfl
  · simp only [asmCell?, renAsm, Option.map_some, Option.bind_some, (h r rfl).1]

theorem asmOutput_congr {ρ : InstId → InstId} {f : Func} {E₁ E₂ : Env} (cells : InstId → Option Value) (rt : TyId)
    (o : AsmOperand) (h : ∀ v, o.ref = some v → Agree ρ f E₁ E₂ v) :
    asmOutput f E₁ cells rt (renAsm ρ o) = asmOutput f E₂ cells rt o := by
  have hc := asmCell?_congr o h
  obtain ⟨c, n, _ | r⟩ := o
  · rfl
  · have hr := h r rfl
    simp only [Agree] at hr
    simp only [renAsm, Option.map_some] at hc
    simp only [asmOutput, renAsm, Option.map_some, ptrOperand, hr, hc]

theorem asmInput_congr {ρ : InstId → InstId} {f : Func} {E₁ E₂ : Env} (o : AsmOperand)
    (h : ∀ v, o.ref = some v → Agree ρ f E₁ E₂ v) : asmInput f E₁ (renAsm ρ o) = asmInput f E₂ o := by
  obtain ⟨c, n, _ | r⟩ := o
  · rfl
  · have hr := h r rfl
    simp only [Agree] at hr
    simp only [asmInput, renAsm, Option.map_some, hr]

/-- The allowlist entry of a block does not read the operands' references. -/
theorem asmAllowEntry?_renFlat (ρ : InstId → InstId) (arch : String) (op : Op) :
    (renFlat ρ op).asmAllowEntry? arch = op.asmAllowEntry? arch := by
  cases op
  case asm source vol clobbers outputs inputs =>
    simp [renFlat, Op.asmAllowEntry?, asmConstraints, Array.map_map, Function.comp_def, renAsm]
  all_goals rfl

/-- Nor does the test of a spin hint. -/
theorem spinHint_ren (ρ : InstId → InstId) (f : Func) (id₁ id₂ : InstId) (ty : TyId) (op : Op) :
    spinHint f ⟨id₁, ty, renFlat ρ op⟩ = spinHint f ⟨id₂, ty, op⟩ := by
  have hs : (renFlat ρ op).isSpinHint = op.isSpinHint := by
    cases op
    case asm source vol clobbers outputs inputs => cases vol <;> simp [renFlat, Op.isSpinHint, Array.isEmpty]
    all_goals rfl
  simp only [spinHint, hs, asmAllowEntry?_renFlat]

/-- An assembly block reads the environment only through its operands. -/
theorem evalAsm_congr (ρ : InstId → InstId) (run : AsmRun) (f : Func) (E₁ E₂ : Env) (cells : InstId → Option Value)
    (id₁ id₂ : InstId) (ty : TyId) (op : Op) (h : ∀ v ∈ topVals op, Agree ρ f E₁ E₂ v) :
    evalAsm run f E₁ cells ⟨id₁, ty, renFlat ρ op⟩ = evalAsm run f E₂ cells ⟨id₂, ty, op⟩ := by
  cases op
  case asm source vol clobbers outs ins =>
    have hent := asmAllowEntry?_renFlat ρ f.dialect.arch (.asm source vol clobbers outs ins)
    simp only [renFlat] at hent
    have hr : ∀ o ∈ outs.toList ++ ins.toList, ∀ v, o.ref = some v → Agree ρ f E₁ E₂ v := fun o ho v hv =>
      h v (List.mem_filterMap.2 ⟨o, ho, hv⟩)
    simp only [renFlat, evalAsm, Array.toList_map, hent,
      mapM_map_congr (renAsm ρ) (asmOutput f E₁ cells ty) (asmOutput f E₂ cells ty) _ fun o ho =>
        asmOutput_congr cells ty o (hr o (List.mem_append_left _ ho)),
      mapM_map_congr (renAsm ρ) (asmInput f E₁) (asmInput f E₂) _ fun o ho =>
        asmInput_congr o (hr o (List.mem_append_right _ ho))]
  all_goals rfl

/-- So do its outputs that are locals. -/
theorem asmCells_congr (ρ : InstId → InstId) (f : Func) (E₁ E₂ : Env) (op : Op)
    (h : ∀ v ∈ topVals op, Agree ρ f E₁ E₂ v) : asmCells f E₁ (renFlat ρ op) = asmCells f E₂ op := by
  cases op
  case asm source vol clobbers outs ins =>
    simp only [renFlat, asmCells, Array.toList_map, List.map_map]
    exact List.map_congr_left fun o ho => asmCell?_congr o fun v hv =>
      h v (List.mem_filterMap.2 ⟨o, List.mem_append_left _ ho, hv⟩)
  all_goals rfl

/-- Nor does the test of a declared block. -/
theorem isAsmEvent_renFlat (ρ : InstId → InstId) (d : Option DeviceContract) (arch : String) (op : Op) :
    (renFlat ρ op).isAsmEvent d arch = op.isAsmEvent d arch := by
  cases op
  case asm source vol clobbers outputs inputs =>
    have he := asmAllowEntry?_renFlat ρ arch (.asm source vol clobbers outputs inputs)
    have hc : asmConstraints (outputs.map (renAsm ρ)) (inputs.map (renAsm ρ)) = asmConstraints outputs inputs := by
      simp [asmConstraints, Array.map_map, Function.comp_def, renAsm]
    have ho : (outputs.map (renAsm ρ)).all (·.ref.isNone) = outputs.all (·.ref.isNone) := by
      simp [Array.all_map, Function.comp_def, renAsm]
    have hs : (Op.asm source vol clobbers (outputs.map (renAsm ρ)) (inputs.map (renAsm ρ))).isSpinHint =
        (Op.asm source vol clobbers outputs inputs).isSpinHint := by
      cases vol <;> simp [Op.isSpinHint, Array.isEmpty]
    have ho' : (outputs.map (renAsm ρ)).all (·.ref.isNone) 0 outputs.size = outputs.all (·.ref.isNone) := by
      rw [← ho, Array.size_map]
    simp only [renFlat] at he ⊢
    simp only [Op.isAsmEvent, Op.isDeclaredAsm, Op.isDeviceAsm, Op.isEnvReadAsm, he, hc, ho', hs, Array.size_map]
  all_goals rfl

theorem asmWord_congr {ρ : InstId → InstId} {f : Func} {E₁ E₂ : Env} (o : AsmOperand)
    (h : ∀ v, o.ref = some v → Agree ρ f E₁ E₂ v) : asmWord f E₁ (renAsm ρ o) = asmWord f E₂ o := by
  obtain ⟨c, n, _ | r⟩ := o
  · rfl
  · simp only [asmWord, renAsm, Option.map_some, (h r rfl).1]

/-- The step of a declared block reads only the inputs. -/
theorem envStep?_asm_congr (ρ : InstId → InstId) (w : ProgramEnv) (f : Func) (E₁ E₂ : Env) (id₁ id₂ : InstId) (ty : TyId)
    (source : String) (vol : Bool) (clobbers : Array String) (outs ins : Array AsmOperand)
    (h : ∀ o ∈ ins.toList, ∀ v, o.ref = some v → Agree ρ f E₁ E₂ v) :
    envStep? w f E₁ ⟨id₁, ty, renFlat ρ (.asm source vol clobbers outs ins)⟩ =
      envStep? w f E₂ ⟨id₂, ty, .asm source vol clobbers outs ins⟩ := by
  have he := isAsmEvent_renFlat ρ w.device f.dialect.arch (.asm source vol clobbers outs ins)
  have ho : (outs.map (renAsm ρ)).isEmpty = outs.isEmpty := by simp [Array.isEmpty]
  have hw := mapM_map_congr (renAsm ρ) (asmWord f E₁) (asmWord f E₂) ins.toList fun o ho => asmWord_congr o (h o ho)
  simp only [renFlat] at he
  simp only [renFlat, envStep?, he, deviceAsm, ho, Array.toList_map, hw]

/-- A step on the program's device reads the environment only through its operands. -/
theorem envStep?_congr (ρ : InstId → InstId) (w : ProgramEnv) (f : Func) (E₁ E₂ : Env) (id₁ id₂ : InstId)
    (ty : TyId) (op : Op) (h : ∀ v ∈ topVals op, Agree ρ f E₁ E₂ v) :
    envStep? w f E₁ ⟨id₁, ty, renFlat ρ op⟩ = envStep? w f E₂ ⟨id₂, ty, op⟩ := by
  cases op
  case asm source vol clobbers outs ins =>
    exact envStep?_asm_congr ρ w f E₁ E₂ id₁ id₂ ty source vol clobbers outs ins fun o ho v hv =>
      h v (List.mem_filterMap.2 ⟨o, List.mem_append_right _ ho, hv⟩)
  case load | store | ptrElemVal | fieldPtr | ptrAdd | elemPtr =>
    simp only [topVals, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, Agree] at h
    simp only [renFlat, envStep?, deviceStep?, volatileOperand, indexOperand, h]
  all_goals rfl

theorem onEnv_congr {M : Type → Type} {Tgt : Type} [Monad M] [BodyMonad M Tgt] {w : ProgramEnv} {f f' : Func}
    {E E' : Env} {i i' : Inst} {x y : StateT Frame M Value} (he : envStep? w f' E' i' = envStep? w f E i) (h : x = y) :
    onEnv w f' E' i' x = onEnv w f E i y := by
  rw [onEnv, onEnv, he, h]

/-- `evalStep` reads the environment only through its operands. -/
theorem evalStep_congr {M : Type → Type} {Tgt : Type} [Monad M] [BodyMonad M Tgt] (ρ : InstId → InstId)
    (w : ProgramEnv) (f : Func) (E₁ E₂ : Env) (id₁ id₂ : InstId) (ty : TyId) (op : Op)
    (h : ∀ v ∈ topVals op, Agree ρ f E₁ E₂ v) :
    (evalStep w f E₁ ⟨id₁, ty, renFlat ρ op⟩ : StateT Frame M Value) = evalStep w f E₂ ⟨id₂, ty, op⟩ := by
  have ha : atomicOp (renFlat ρ op) = atomicOp op := by cases op <;> rfl
  have hb : asmOp (renFlat ρ op) = asmOp op := by cases op <;> rfl
  simp only [evalStep, ha, hb, onEnv_congr (envStep?_congr ρ w f E₁ E₂ id₁ id₂ ty op h) rfl, evalAtomic_congr ρ f E₁ E₂ id₁ id₂ ty op h, asmStep, spinHint_ren ρ f id₁ id₂ ty op, asmCells_congr ρ f E₁ E₂ op h,
    fun cells => evalAsm_congr ρ w.asm f E₁ E₂ cells id₁ id₂ ty op h, evalMem_congr ρ f E₁ E₂ id₁ id₂ ty op h]

/-! ## Values without cell names -/

theorem rok_bind {α β : Type} {P : β → Prop} {x : Result α} {k : α → Result β}
    (h : ∀ a, x.run = some (.ok a) → OkR P (k a)) : OkR P (x >>= k) := by
  intro r hr
  obtain ⟨a, ha, hk⟩ := Result.bind_ok hr
  exact h a ha r hk

theorem rok_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : OkR P (pure a) := by
  intro r hr
  have e : (pure a : Result α).run = some (.ok a) := rfl
  rw [e] at hr; cases hr; exact h

theorem rok_stuck {α : Type} {P : α → Prop} : OkR P (stuck : Result α) := fun _ h => by cases h

theorem rok_throw {α : Type} {P : α → Prop} {e : Zig.Error} : OkR P (throw e : Result α) :=
  fun _ h => by cases h

theorem rok_optGet {w : Value} (h : w.noCell = true) : OkR (Value.noCell · = true) w.optGet := by
  cases w <;> first | exact rok_stuck | exact rok_throw | exact rok_pure h

theorem rok_errGet {w : Value} (h : w.noCell = true) : OkR (Value.noCell · = true) w.errGet := by
  cases w <;> first | exact rok_stuck | exact rok_throw | exact rok_pure h

theorem rok_errGetErr (w : Value) : OkR (Value.noCell · = true) w.errGetErr := by
  cases w <;> first | exact rok_stuck | exact rok_throw | exact rok_pure rfl

theorem rok_errWrap (w : Value) : OkR (Value.noCell · = true) w.errWrap := by
  cases w <;> first | exact rok_stuck | exact rok_pure rfl

theorem rok_constVal (f : Func) (v : Val) : OkR (Value.noCell · = true) (constVal f v) := by
  cases v <;> simp only [constVal] <;> (try split) <;>
    first | exact rok_stuck | exact rok_pure rfl | exact noCell_partWise.packedConst_ok _ _ _

theorem rok_enumCast (f : Func) (t : TyId) (safe : Bool) (v : Int) :
    OkR (Value.noCell · = true) (enumCast f t safe v) := by
  unfold enumCast; repeat' split
  all_goals try simp only [Zig.enumOf]
  all_goals first | exact rok_stuck | exact rok_throw | exact rok_pure rfl

/-- A cast to an optional pointer or slice keeps its operand, perhaps wrapped: no cell name. -/
theorem rok_optCast (f : Func) (t s : TyId) {v : Value} (hv : v.noCell = true) :
    OkR (Value.noCell · = true) (optCast f t s v) := by
  intro w hw
  unfold optCast at hw
  repeat' split at hw
  all_goals (cases hw <;> simp_all [Value.noCell])

/-- A cast of errors keeps its operand or makes an integer or an error: no cell name. -/
theorem rok_errCast (f : Func) (c : ErrCast) (s t : TyId) {v : Value} (hv : v.noCell = true) :
    OkR (Value.noCell · = true) (errCast f c s t v) := by
  unfold errCast
  split
  · split
    · exact rok_pure hv
    · exact rok_throw
  · exact rok_bind fun _ _ => rok_pure rfl
  · refine rok_bind fun _ _ => rok_bind fun _ _ => ?_
    split
    · exact rok_pure rfl
    · exact rok_throw
  · exact rok_stuck

/-- A name is a slice: no cell name. -/
theorem rok_tagNameIn {w : Nat} : ∀ (fields : List (String × Int)) (first : Nat) (x : BitVec w),
    OkR (Value.noCell · = true) (tagNameIn first fields x)
  | [], _, _ => rok_throw
  | _ :: fields, first, x => by
    unfold tagNameIn
    split
    · exact rok_pure rfl
    · exact rok_tagNameIn fields (first + 1) x

theorem rok_errorNameIn : ∀ (errors : List (String × Nat)) (e : String),
    OkR (Value.noCell · = true) (errorNameIn errors e)
  | [], _ => rok_throw
  | _ :: errors, e => by
    unfold errorNameIn
    split
    · exact rok_pure rfl
    · exact rok_errorNameIn errors e

/-- `@tagName`'s value is a name. -/
theorem rok_tagNameOf (f : Func) (t s : TyId) (v : Value) :
    OkR (Value.noCell · = true) (tagNameOf f t s v) := by
  unfold tagNameOf
  split
  · split
    · exact rok_bind fun _ _ => rok_tagNameIn _ _ _
    · exact rok_stuck
  · exact rok_stuck

/-- `@errorName`'s value is a name. -/
theorem rok_errorNameOf (f : Func) (t : TyId) (v : Value) :
    OkR (Value.noCell · = true) (errorNameOf f t v) := by
  unfold errorNameOf
  split
  · exact rok_errorNameIn _ _
  · exact rok_stuck

/-- A field read of an `extern` or `packed` union names no cell. -/
theorem rok_rawFieldVal (f : Func) (t : TyId) (idx : Nat) (w : Value) :
    OkR (Value.noCell · = true) (rawFieldVal f t idx w) := by
  cases w
  case bytes bs =>
    exact noCell_partWise.rawFieldVal_ok (R := fun _ => True) trivial (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl) f t idx bs (BytesIn.true _)
  all_goals (unfold rawFieldVal; split <;> first | exact rok_stuck | contradiction)

/-- A field of a value without cell names has none. -/
theorem rok_fieldVal (f : Func) (t : TyId) (idx : Nat) {w : Value} (hw : w.noCell = true) :
    OkR (Value.noCell · = true) (fieldVal f t idx w) := by
  unfold fieldVal
  split
  · exact fun r hr => noCell_partWise.field _ _ hw r hr
  · split
    · exact noCell_partWise.unionField _ _ _ _ hw
    · exact rok_rawFieldVal _ _ _ _

/-- A representation cast's value names no cell: a decoded value never does. -/
theorem rok_reprCast (f : Func) (s t : TyId) (v : Value) :
    OkR (Value.noCell · = true) (reprCast f s t v) :=
  noCell_partWise.reprCast_ok (R := fun _ => True) trivial (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) f s t fun _ _ _ => BytesIn.true _

/-- `union_init` of an `extern` or `packed` union gives bytes: no cell name. -/
theorem rok_rawInit (f : Func) (t : TyId) (idx : Nat) (v : Value) :
    OkR (Value.noCell · = true) (rawInit f t idx v) := fun _ hr => by
  obtain ⟨_, rfl⟩ := rawInit_bytes hr; rfl

theorem rok_carriedPart {f : Func} {E : Env} {a : Val} (h : OkR (Value.noCell · = true) (operand f E a))
    (rt : TyId) (ot : Option TyId) (p : CarriedPart) :
    OkR (Value.noCell · = true) (carriedPart f rt ot (operand f E a) p) :=
  noCell_inBytes.carriedPart h

theorem rok_carriedMade (f : Func) (rt : TyId) (m : CarriedMade) (vs : Result (List Value)) :
    OkR (Value.noCell · = true) (carriedMade f rt m vs) := fun _ hr => by
  obtain ⟨_, rfl⟩ := carriedMade_bytes hr; rfl

/-- In an environment whose operands hold values without cell names, `evalPure`'s value has
none. -/
theorem evalPure_cf (f : Func) (E : Env) (i : Inst)
    (h : ∀ v ∈ topVals i.op, OkR (Value.noCell · = true) (operand f E v)) :
    OkR (Value.noCell · = true) (evalPure f E i) := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [topVals, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at h <;> simp only [evalPure, intBin, floatBin, floatUn] <;>
  repeat' (first
    | with_reducible exact rok_stuck | with_reducible exact rok_throw
    | with_reducible exact h
    | with_reducible exact rok_reprCast _ _ _ _
    | with_reducible exact rok_rawFieldVal _ _ _ _ | with_reducible exact rok_rawInit _ _ _ _
    | with_reducible exact rok_carriedPart h _ _ _ | with_reducible exact rok_carriedPart h.1 _ _ _
    | with_reducible exact rok_carriedMade _ _ _ _
    | (with_reducible apply rok_bind; intro _ _)
    | split
    -- After the steps: at a bind or a match each of these unfolds the arm before it fails.
    | exact rok_enumCast _ _ _ _
    | exact noCell_partWise.packedBitCast_ok (by assumption) _
    | exact rok_optCast _ _ _ (h _ ‹_›)
    | exact rok_errCast _ _ _ _ (h _ ‹_›)
    | exact rok_optGet (h _ ‹_›) | exact rok_errGet (h _ ‹_›)
    | exact rok_errGetErr _ | exact rok_errWrap _
    | (exact fun r hr => noCell_partWise.field _ _ (h _ ‹_›) r hr)
    | (exact fun r hr => noCell_partWise.unionField _ _ _ _ (h _ ‹_›) r hr)
    | exact rok_pure (noCell_partWise.pair (noCell_partWise.unionTagVal ‹_›) (h _ ‹_›))
    | (exact fun r hr => noCell_partWise.item _ _ (h.1 _ ‹_›) r hr)
    | exact rok_pure (noCell_partWise.ofList_sentinel _ _ _
        (Result.mapM_ok _ _ _ ‹_› fun a ha r hr => h a ha r hr))
    | exact rok_pure rfl
    | exact rok_pure (by simp only [Value.noCell]; exact h _ ‹_›)
    | exact noCell_partWise.laneCast_ok (h _ ‹_›))

theorem mok_bind {α β : Type} {P : β → Prop} {x : MemM α} {k : α → MemM β}
    (h : ∀ a m, OkR (P ∘ Prod.fst) ((k a).run m)) : ∀ m, OkR (P ∘ Prod.fst) ((x >>= k).run m) := by
  intro m r hr
  rw [StateT.run_bind] at hr
  obtain ⟨p, _, hk⟩ := Result.bind_ok hr
  exact h p.1 _ _ hk

theorem mok_bind' {α β : Type} {P : β → Prop} {Q : α → Prop} {x : MemM α} {k : α → MemM β}
    (hx : ∀ m, OkR (Q ∘ Prod.fst) (x.run m)) (h : ∀ a, Q a → ∀ m, OkR (P ∘ Prod.fst) ((k a).run m)) :
    ∀ m, OkR (P ∘ Prod.fst) ((x >>= k).run m) := by
  intro m r hr
  rw [StateT.run_bind] at hr
  obtain ⟨p, hp, hk⟩ := Result.bind_ok hr
  exact h p.1 (hx m p hp) _ _ hk

theorem mok_pure {α : Type} {P : α → Prop} {a : α} (h : P a) :
    ∀ m, OkR (P ∘ Prod.fst) ((pure a : MemM α).run m) := by
  intro m r hr
  simp only [StateT.run_pure] at hr
  have e : (pure (a, m) : Result (α × Zig.Mem)).run = some (.ok (a, m)) := rfl
  rw [e] at hr; cases hr; exact h

theorem mok_lift {α : Type} {P : α → Prop} {x : Result α} (h : OkR P x) :
    ∀ m, OkR (P ∘ Prod.fst) ((StateT.lift x : MemM α).run m) := by
  intro m r hr
  simp only [StateT.run_lift] at hr
  obtain ⟨a, ha, hk⟩ := Result.bind_ok hr
  have e : (pure (a, m) : Result (α × Zig.Mem)).run = some (.ok (a, m)) := rfl
  rw [e] at hk; cases hk; exact h a ha

theorem mok_errCodeAt (f : Func) (u : TyId) (q : Zig.Ptr) (a : Nat) :
    ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((Sem.errCodeAt f u q a).run m) := by
  unfold Sem.errCodeAt
  split
  · apply mok_bind; intro _; exact mok_pure rfl
  · apply mok_bind; intro _; exact mok_pure rfl
  · exact mok_lift rok_stuck

theorem mok_loadInt (f : Func) (s : Bool) (w : Nat) (q : Zig.Ptr) (a : Nat) :
    ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((loadInt f s w q a).run m) := by
  unfold loadInt
  split
  · apply mok_bind; intro _; exact mok_pure rfl
  · exact mok_lift rok_stuck

theorem mok_loadPlace {f : Func} {t : TyId} {pl : Place} (hpl : place? f t = some pl) (a : Nat) (q : Zig.Ptr) :
    ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((loadPlace f pl a q).run m) := by
  cases pl with
  | bits r host off d =>
    exact fun m => noCell_partWise.loadBits_ok (noCell_partWise.place_ofBits hpl) r (byteOrder f) host a off q m
  | cell t off =>
    have henc : ∀ p al m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((loadEnc f t p al).run m) := fun p al m =>
      noCell_inBytes.loadEnc_ok _ _ _ _ m (BlockBytesIn.true _ _)
    simp only [loadPlace, loadAs, withBoolEnc, withPtrEnc]
    repeat' (first
      | exact mok_loadInt _ _ _ _ _
      | exact henc _ _
      | exact mok_lift rok_stuck
      | (apply mok_bind; intro _; exact mok_pure rfl)
      | split)

theorem mok_tryPayloadAt (f : Func) (u : TyId) (q : Zig.Ptr) (a : Nat) :
    ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((tryPayloadAt f u q a).run m) := by
  have hrun : ∀ x : MemM (Except Zig.ErrName Zig.Ptr),
      ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((do
        match ← x with
        | .ok r => pure (Value.errOk (.ptr r))
        | .error n => pure (.errErr n) : MemM Value).run m) := by
    intro x
    apply mok_bind; intro r
    cases r <;> exact mok_pure rfl
  unfold tryPayloadAt
  split
  · exact hrun _
  · exact hrun _
  · exact mok_lift rok_stuck

theorem mok_nullCast (c : NullCast) (a b : Nat) (q : Option Zig.Ptr) :
    ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((nullCast c a b q).run m) := by
  have hconv : ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((nullConv c q).run m) := by
    cases c <;> cases q <;> simp only [nullConv]
    · exact mok_pure rfl
    · exact mok_pure rfl
    · exact mok_lift rok_stuck
    · exact mok_bind fun _ => mok_pure rfl
    · exact mok_lift rok_stuck
    · refine mok_bind fun o => ?_
      cases o <;> exact mok_pure rfl
    · exact mok_bind fun _ => mok_pure rfl
    · exact mok_bind fun _ => mok_pure rfl
    · exact mok_pure rfl
    · exact mok_pure rfl
    all_goals split <;> first | contradiction | exact mok_bind fun _ => mok_pure rfl
  unfold nullCast
  split
  · exact mok_bind fun _ => hconv
  · exact hconv

theorem mok_optPtrOfAddr (al n : Nat) :
    ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((optPtrOfAddr al n).run m) := by
  unfold optPtrOfAddr
  refine mok_bind fun _ => mok_bind fun o => ?_
  cases o <;> exact mok_pure rfl

theorem mok_sliceCast (f : Func) (t : TyId) (b : Nat) (v : Value) :
    ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((sliceCast f t b v).run m) := by
  unfold sliceCast
  split
  · refine mok_bind fun _ => ?_
    split <;> exact mok_pure rfl
  · exact mok_bind fun _ => mok_pure rfl
  · exact mok_pure rfl
  · exact mok_lift rok_stuck

theorem mok_bind_lift {α β : Type} {P : β → Prop} {Q : α → Prop} {x : Result α} {k : α → MemM β}
    (hx : OkR Q x) (h : ∀ a, Q a → ∀ m, OkR (P ∘ Prod.fst) ((k a).run m)) :
    ∀ m, OkR (P ∘ Prod.fst) (((StateT.lift x : MemM α) >>= k).run m) := by
  intro m r hr
  rw [StateT.run_bind] at hr
  obtain ⟨p, hp, hk⟩ := Result.bind_ok hr
  exact h p.1 (mok_lift hx m p hp) _ _ hk

theorem mok_libmScalar (f : Func) (op : LibmOp) (t : TyId) (v : Value) :
    ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((Sem.libmScalar f op t v).run m) := by
  unfold Sem.libmScalar
  split
  · exact mok_bind fun _ => mok_bind fun _ => mok_bind fun _ => mok_pure rfl
  · exact mok_lift rok_stuck

theorem mok_libmLanes (f : Func) (op : LibmOp) (c : TyId) (vs : List Value) :
    ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((Sem.libmLanes f op c vs).run m) := by
  unfold Sem.libmLanes
  split
  · refine mok_bind fun _ => mok_bind fun _ => mok_bind fun ys => mok_pure ((noCell_partWise.ofList _).2 fun x hx => ?_)
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    rfl
  · exact mok_lift rok_stuck

theorem mok_mapM {α : Type} {k : α → MemM Value} (hk : ∀ a m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((k a).run m)) :
    ∀ (l : List α) m, OkR ((fun ys : List Value => ∀ y ∈ ys, y.noCell = true) ∘ Prod.fst) ((l.mapM k).run m)
  | [] => by rw [List.mapM_nil]; exact mok_pure (by simp)
  | a :: l => by
    rw [List.mapM_cons]
    exact mok_bind' (hk a) fun y hy => mok_bind' (mok_mapM hk l) fun ys hys =>
      mok_pure (List.forall_mem_cons.2 ⟨hy, hys⟩)

/-- The arms of flagged floats give expressions, floats, integers and `bool`s. -/
theorem mok_evalFastBin (f : Func) (env : Env) (t : TyId) (op : FastBin) (a b : Val) :
    ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((evalFastBin f env t op a b).run m) := by
  have hk (fmt : FloatFmt) (v w : Value) :
      ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((fastBinLane fmt op v w).run m) := by
    refine mok_bind fun _ => mok_bind fun _ => mok_bind fun r => ?_
    cases r <;> exact mok_pure rfl
  unfold evalFastBin
  split
  · refine mok_bind fun _ => mok_bind fun _ => ?_
    unfold onLanes₂
    split
    · exact hk _ _ _
    · exact mok_bind fun _ => mok_bind fun _ => mok_bind' (mok_mapM (fun _ => hk _ _ _) _) fun ys hys =>
        mok_pure ((noCell_partWise.ofList _).2 hys)
  · exact mok_lift rok_stuck

theorem mok_evalFastUn (f : Func) (env : Env) (t : TyId) (op : FastUn) (a : Val) :
    ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((evalFastUn f env t op a).run m) := by
  have hk (fmt : FloatFmt) (op : FastUn) (d : TyId) (v : Value) :
      ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((fastUnLane f fmt op d v).run m) := by
    unfold fastUnLane
    split
    · exact mok_bind fun _ => mok_bind fun _ => mok_pure rfl
    · exact mok_bind fun _ => mok_pure rfl
    · exact mok_bind fun _ => mok_bind fun _ => mok_pure rfl
    · split
      · refine mok_bind fun _ => ?_
        dsimp only
        split <;> exact mok_bind fun _ => mok_pure rfl
      · exact mok_lift rok_stuck
    · exact mok_lift rok_stuck
  unfold evalFastUn
  split
  · refine mok_bind fun _ => ?_
    split
    · refine mok_bind fun _ => ?_
      split
      · exact mok_lift rok_stuck
      · split
        · exact mok_bind fun _ => mok_pure rfl
        · exact mok_lift rok_stuck
    · unfold onLanes
      split
      · exact hk _ _ _ _
      · exact mok_bind fun _ => mok_bind' (mok_mapM (hk _ _ _) _) fun ys hys =>
          mok_pure ((noCell_partWise.ofList _).2 hys)
  · exact mok_lift rok_stuck

theorem mok_castPtr {f : Func} {E : Env} {a : Val} (h : OkR (Value.noCell · = true) (operand f E a))
    (b : Nat) : ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((castPtr f E a b).run m) := by
  unfold castPtr
  split
  · exact mok_bind fun _ => mok_pure rfl
  · refine mok_bind_lift h fun w hw => ?_
    split
    · exact mok_pure hw
    · exact mok_pure hw
    · refine mok_bind fun ⟨q, al⟩ => ?_
      simp only [alignTo]
      split
      · exact mok_bind fun _ => mok_pure rfl
      · exact mok_pure rfl

/-- A cast to a pointer of the address of a read-only copy is that address or stuck. -/
theorem evalMem_cast_ref (f : Func) {env : Env} (id : InstId) {ty : TyId} (safe : Bool) {a : InstId}
    {u : TyId} {v : Value} (hv : v = .refNew ∨ ∃ t w, v = .ref t w) (ha : env a = some (u, v)) (hp : f.ptrTy ty = true) :
    evalMem f env ⟨id, ty, .bitcast safe (.inst a)⟩ = StateT.lift stuck ∨
      evalMem f env ⟨id, ty, .bitcast safe (.inst a)⟩ = StateT.lift (pure v) := by
  have ho : operand f env (.inst a) = pure v := by simp only [operand, ha]
  have hty : operandTy env (.inst a) = some u := by simp only [operandTy, ha, Option.map_some]
  have hco : castOperand f env (.inst a) = stuck := by
    simp only [castOperand, hty, ho, pure_bind]
    rcases hv with rfl | ⟨_, _, rfl⟩ <;> split <;> first | rfl | (rename_i h; cases h)
  have hop : optPtrOperand f env (.inst a) = stuck := by
    simp only [optPtrOperand, hty, hco, ho, pure_bind]
    rcases hv with rfl | ⟨_, _, rfl⟩
    all_goals
      split
      · rfl
      · split
        · split <;> first | rfl | (rename_i h; cases h)
        · rfl
  rcases hv with rfl | ⟨_, _, rfl⟩
  all_goals
    simp only [evalMem, laneTy_of_ptrTy hp, show placeholder f ty (.inst a) = false from rfl, hop, hp,
      Bool.true_or, Bool.false_eq_true, ↓reduceIte, ho, castPtr, undefCast, hco]
    split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · split
        · exact .inl rfl
        · first | exact .inr rfl | exact .inl rfl

/-- A cast of an address in a register local keeps it, or is stuck: the types alone decide. -/
theorem evalMem_cast_cell (f : Func) {ty : TyId} (hp : f.ptrTy ty = true) (u : TyId) :
    ∃ b : Bool, ∀ {env : Env} (id : InstId) (safe : Bool) {a k : InstId} {pt : TyId} {path : List Nat},
      env a = some (u, .cell k pt path) → evalMem f env ⟨id, ty, .bitcast safe (.inst a)⟩ =
        StateT.lift (if b then pure (.cell k pt path) else stuck) := by
  refine ⟨(nullCast? f u ty).isNone && (castAlign? f (some u) ty).isSome && (usizeOf? f u).isNone, ?_⟩
  intro env id safe a k pt path ha
  have ho : operand f env (.inst a) = pure (.cell k pt path) := by simp only [operand, ha]
  have hty : operandTy env (.inst a) = some u := by simp only [operandTy, ha, Option.map_some]
  have hco : castOperand f env (.inst a) = stuck := by
    simp only [castOperand, hty, ho, pure_bind]
    split <;> first | rfl | (rename_i h; cases h)
  have hop : optPtrOperand f env (.inst a) = stuck := by
    simp only [optPtrOperand, hty, hco, ho, pure_bind]
    split
    · rfl
    · split
      · split <;> first | rfl | (rename_i h; cases h)
      · rfl
  simp only [evalMem, laneTy_of_ptrTy hp, show placeholder f ty (.inst a) = false from rfl, hop, hp, hty,
    Bool.true_or, Bool.false_eq_true, ↓reduceIte, ho, castPtr, undefCast, hco, Option.bind_some]
  cases nullCast? f u ty with
  | some q => rfl
  | none => cases castAlign? f (some u) ty with
    | none => rfl
    | some b => cases usizeOf? f u <;> rfl

/-- A field pointer into a register local is the address of that part of it, or stuck. -/
theorem evalMem_field_cell (f : Func) {env : Env} (id : InstId) (ty : TyId) (idx : Nat) {a : InstId}
    {u : TyId} {k : InstId} {pt : TyId} {path : List Nat} (ha : env a = some (u, .cell k pt path)) :
    evalMem f env ⟨id, ty, .fieldPtr (.inst a) idx⟩ = StateT.lift stuck ∨
      evalMem f env ⟨id, ty, .fieldPtr (.inst a) idx⟩ = StateT.lift (pure (.cell k pt (path ++ [idx]))) := by
  have ho : operand f env (.inst a) = pure (.cell k pt path) := by simp only [operand, ha]
  have e : ∀ g : Value → MemM Value, (StateT.lift (pure (.cell k pt path) : Result Value) >>= g) =
      g (.cell k pt path) :=
    fun _ => rfl
  simp only [evalMem, ho, e]
  split
  · exact .inr rfl
  · exact .inl rfl

/-- A field pointer into a read-only copy is the address of that part of it. -/
theorem evalMem_field_ref (f : Func) {env : Env} (id : InstId) (ty : TyId) (idx : Nat) {a : InstId}
    {u : TyId} {v : Value} (hv : IsRef v) (ha : env a = some (u, v)) :
    ∀ m, OkR (IsRef ∘ Prod.fst) ((evalMem f env ⟨id, ty, .fieldPtr (.inst a) idx⟩).run m) := by
  have ho : operand f env (.inst a) = pure v := by simp only [operand, ha]
  have hty : operandTy env (.inst a) = some u := by simp only [operandTy, ha, Option.map_some]
  have hfo : fieldBaseOperand f env (.inst a) = stuck := by
    simp only [fieldBaseOperand, hty, ho, pure_bind]
    rcases hv.addr with rfl | ⟨_, _, rfl⟩ <;> split <;> first | rfl | (rename_i h; cases h)
  have e : ∀ g : Value → MemM Value, (StateT.lift (pure v : Result Value) >>= g) = g v := fun _ => rfl
  simp only [evalMem, ho, e, hfo]
  rcases hv.addr with rfl | ⟨t, w, rfl⟩
  · exact mok_lift rok_stuck
  · dsimp only
    split
    · exact mok_bind_lift (okR_copyPart (rok_fieldVal _ _ _ hv)) fun w hw => mok_pure hw
    · exact mok_lift rok_stuck

/-- An optional slice names no cell. -/
theorem noCell_optSlice (n : BitVec 64) (o : Option Zig.Ptr) :
    (Value.ofOpt (fun q => .slice ⟨q, n⟩) o).noCell = true := by cases o <;> rfl

theorem rok_lenAs (f : Func) (c : TyId) (v : Value) : OkR (Value.noCell · = true) (v.lenAs f c) := by
  rcases lenAs_cases f c v with h | ⟨_, _, _, h⟩ <;> rw [h]
  · exact rok_stuck
  · exact rok_pure rfl

theorem rok_slicePart (f : Func) (len : Bool) (c : TyId) (v : Value) :
    OkR (Value.noCell · = true) (v.slicePart f len c) := by
  rcases slicePart_cases f len c v with h | ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> rw [h]
  · exact rok_stuck
  · exact rok_pure rfl
  · exact rok_pure rfl

/-- The pointer to the length of a slice in a register local is the address of that part of it, or stuck. -/
theorem evalMem_slicePart_cell (f : Func) {env : Env} (id : InstId) (ty : TyId) (len : Bool) {a : InstId}
    {u : TyId} {k : InstId} {pt : TyId} {path : List Nat} (ha : env a = some (u, .cell k pt path)) :
    evalMem f env ⟨id, ty, .sliceFieldPtr len (.inst a)⟩ = StateT.lift stuck ∨
      evalMem f env ⟨id, ty, .sliceFieldPtr len (.inst a)⟩ = StateT.lift (pure (.cell k pt (path ++ [1]))) := by
  have ho : operand f env (.inst a) = pure (.cell k pt path) := by simp only [operand, ha]
  have e : ∀ g : Value → MemM Value, (StateT.lift (pure (.cell k pt path) : Result Value) >>= g) =
      g (.cell k pt path) :=
    fun _ => rfl
  simp only [evalMem, ho, e]
  split
  · exact .inr rfl
  · exact .inl rfl

/-- The pointer to a part of a read-only copy of a slice is the address of that part. -/
theorem evalMem_slicePart_ref (f : Func) {env : Env} (id : InstId) (ty : TyId) (len : Bool) {a : InstId}
    {u : TyId} {v : Value} (hv : IsRef v) (ha : env a = some (u, v)) :
    ∀ m, OkR (IsRef ∘ Prod.fst) ((evalMem f env ⟨id, ty, .sliceFieldPtr len (.inst a)⟩).run m) := by
  have ho : operand f env (.inst a) = pure v := by simp only [operand, ha]
  have hty : operandTy env (.inst a) = some u := by simp only [operandTy, ha, Option.map_some]
  have hpo : (∀ q, v ≠ .ptr q) → ptrOperand f env (.inst a) = stuck := fun hq => by
    simp only [ptrOperand, hty, ho, pure_bind]
    split <;> first | rfl | exact absurd rfl (hq _)
  have e : ∀ g : Value → MemM Value, (StateT.lift (pure v : Result Value) >>= g) = g v := fun _ => rfl
  simp only [evalMem, ho, e]
  cases v
  case ref t w =>
    dsimp only
    split
    · exact mok_bind_lift (rok_slicePart f _ _ w) fun w hw => mok_pure hw
    · exact mok_lift rok_stuck
  all_goals first
    | (simp [IsRef] at hv; done)
    | (simp only [hpo (by simp)]; exact mok_lift rok_stuck)

/-- The base of a pointer to a part of a place: a field, or the item pointer or length of a slice. -/
@[simp] def partBase? : Op → Option Val
  | .fieldPtr a _ | .sliceFieldPtr _ a => some a
  | _ => none

/-- When `evalPure`'s and `evalLanes`' values have no cell names, neither has `evalMem`'s: its own
arms load and build integers, `bool`s, pointers and errors, a cast may keep its operand, and a pointer
to a part may be one into its operand. -/
theorem evalMem_cf (f : Func) (E : Env) (i : Inst) (hp : OkR (Value.noCell · = true) (evalPure f E i))
    (hl : OkR (Value.noCell · = true) (evalLanes f E i))
    (hb : ∀ s a, i.op = .bitcast s a → OkR (Value.noCell · = true) (operand f E a))
    (hf : ∀ a, partBase? i.op = some a → OkR (Value.noCell · = true) (operand f E a)) :
    ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((evalMem f E i).run m) := by
  obtain ⟨id, ty, op⟩ := i
  cases op
  case sliceFieldPtr len a =>
    simp only [evalMem]
    refine mok_bind_lift (hf _ rfl) fun w hw => ?_
    split
    · simp [Value.noCell] at hw
    · simp [Value.noCell] at hw
    · refine mok_bind fun _ => ?_
      split
      · split
        · exact mok_bind fun _ => mok_pure rfl
        · exact mok_lift rok_stuck
      · exact mok_lift rok_stuck
  case fieldPtr a k =>
    simp only [evalMem]
    refine mok_bind_lift (hf _ rfl) fun w hw => ?_
    split
    · simp [Value.noCell] at hw
    · simp [Value.noCell] at hw
    · refine mok_bind fun _ => ?_
      split
      · exact mok_bind fun _ => mok_pure rfl
      · unfold undefField
        split
        · exact mok_lift (rok_pure rfl)
        · exact mok_lift rok_stuck
  case libm op a =>
    simp only [evalMem]
    split
    · exact mok_bind fun _ => mok_libmLanes _ _ _ _
    · exact mok_bind fun _ => mok_libmScalar _ _ _ _
  case fastBin op a b => exact mok_evalFastBin _ _ _ _ _ _
  case fastUn op a => exact mok_evalFastUn _ _ _ _ _
  all_goals simp only [evalMem, lanePtrAt, loadAs, withBoolEnc, withPtrEnc, ptrOfAddr, nullPtrOfAddr, addrOf] <;>
  repeat' (first
    | with_reducible exact mok_castPtr (hb _ _ rfl) _
    | (with_reducible apply mok_bind; intro _)
    | with_reducible exact mok_loadInt _ _ _ _ _
    | with_reducible exact mok_errCodeAt _ _ _ _
    | with_reducible exact mok_tryPayloadAt _ _ _ _
    | with_reducible exact mok_nullCast _ _ _ _
    | with_reducible exact mok_sliceCast _ _ _ _
    | with_reducible exact mok_optPtrOfAddr _ _
    | with_reducible exact mok_pure (noCell_optSlice _ _)
    | exact mok_lift hl | exact mok_lift hp | exact mok_lift rok_stuck | exact mok_pure rfl
    | exact mok_lift (rok_bind fun _ _ => rok_tagNameOf _ _ _ _)
    | exact mok_lift (rok_bind fun _ _ => rok_errorNameOf _ _ _)
    | exact fun m => noCell_inBytes.loadEnc_ok _ _ _ _ m (BlockBytesIn.true _ _)
    | exact mok_loadPlace (Option.bind_eq_some_iff.1 (by assumption)).choose_spec.2 _ _
    | (apply mok_bind; intro _)
    | split)

/-! ### Atomic ops

An atomic op gives an integer, a pointer, or a value that its dictionary makes of bits; it reads and
writes nothing of the frame. -/

section Atomic
variable {Tgt : Type} [SpawnTargets Tgt]

/-- Every value that the dictionary of an atomic op makes of bits is without cell names. -/
theorem atomicAt_bits {f : Func} {E : Env} {u : AtomicUse} {p : Val} {t : TyId} {d : PackedDict} {cell : Nat}
    {ar : Bool} (h : atomicAt? f E u p = some (t, .bits d cell ar)) :
    ∀ b, (@Zig.Packed.ofBits Value d.bits d.inst b).noCell = true := by
  unfold atomicAt? at h
  split at h
  case h_2 => cases h
  obtain ⟨k, hk, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  unfold atomicFor? at hk
  obtain ⟨k', hk', e⟩ := Option.map_eq_some_iff.1 hk
  have hk' := (Option.filter_eq_some_iff.1 hk').1
  cases k' <;> simp only [reduceCtorEq] at e
  cases e
  unfold atomicKind? at hk'
  split at hk'
  · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 hk'; cases e
  · cases hk'; exact fun _ => rfl
  · obtain ⟨d', hd, hk'⟩ := Option.bind_eq_some_iff.1 hk'
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 hk'; cases e
    exact noCell_partWise.ofBits_packedOf _ _ _ _ hd
  · obtain ⟨d', hd, hk'⟩ := Option.bind_eq_some_iff.1 hk'
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 hk'; cases e
    exact noCell_partWise.ofBits_packedStruct hd
  · split at hk' <;> cases hk'
  · split at hk' <;> cases hk'
  · cases hk'

theorem rok_ofBits {d : PackedDict} (hd : ∀ b, (@Zig.Packed.ofBits Value d.bits d.inst b).noCell = true)
    (b : BitVec d.bits) : OkR (Value.noCell · = true) (@Zig.Packed.ofBits? Value d.bits d.inst b) := by
  unfold Zig.Packed.ofBits?
  split
  · exact rok_pure (hd b)
  · exact rok_throw

theorem ok_callMC {α σ : Type} {P : α → Prop} {x : MemM α} (h : ∀ m, OkR (P ∘ Prod.fst) (x.run m)) :
    Ok P (Zig.callMC x : Zig.CM Tgt σ α) :=
  fun _ => LoopMonad.returns_bind (LoopMonad.returns_mem (M := Zig.ConcM Tgt) h) fun _ ha =>
    LoopMonad.returns_pure ha

theorem ok_map {σ α β : Type} {P : β → Prop} {Q : α → Prop} {g : α → β} {x : Zig.CM Tgt σ α} (hx : Ok Q x)
    (h : ∀ a, Q a → P (g a)) : Ok P (g <$> x) := by
  rw [map_eq_pure_bind]; exact ok_bind' hx fun a ha => ok_pure (h a ha)

/-- An atomic op's value has no cell names. -/
theorem evalAtomic_cf (f : Func) (E : Env) (i : Inst) :
    Ok (Value.noCell · = true) (evalAtomic f E i : Zig.CM Tgt Frame Value) := by
  have hstuck : Ok (Value.noCell · = true) (Zig.callRC stuck : Zig.CM Tgt Frame Value) :=
    ok_callMC (mok_lift rok_stuck)
  have hopt : ∀ {β : Type} (enc : β → Value), (∀ b, (enc b).noCell = true) → ∀ o : Option β,
      (Value.ofOpt enc o).noCell = true := fun enc h o => by
    cases o
    · rfl
    · exact h _
  obtain ⟨id, ty, op⟩ := i
  cases op
  case atomicLoad p ord =>
    simp only [evalAtomic]
    split
    · exact hstuck
    split
    case h_2 => exact hstuck
    next t k hk =>
    split
    · exact hstuck
    refine ok_bind fun ⟨q, a⟩ => ?_
    split
    · exact ok_bind fun _ => ok_pure rfl
    · have hd := atomicAt_bits hk
      unfold atomicLoadBits
      split
      · exact ok_bind fun _ => ok_callMC (mok_bind fun b => mok_lift (rok_ofBits hd b))
      · exact ok_bind fun _ => ok_callMC (mok_bind fun b => mok_lift (rok_ofBits hd b))
      · exact ok_bind fun b => ok_callMC (mok_lift (rok_ofBits hd b))
      · exact ok_bind fun b => ok_callMC (mok_lift (rok_ofBits hd b))
    · exact ok_bind fun _ => ok_pure rfl
    · exact ok_bind fun _ => ok_pure (hopt _ (fun _ => rfl) _)
  case atomicStore p v ord =>
    simp only [evalAtomic]
    split
    · exact hstuck
    split
    case h_2 => exact hstuck
    refine ok_bind fun _ => ?_
    split <;> exact ok_bind fun _ => ok_bind fun _ => ok_pure rfl
  case atomicRmw op ord p v =>
    simp only [evalAtomic]
    split
    case h_2 => exact hstuck
    next t k r hk _ =>
    split
    · exact hstuck
    refine ok_bind fun ⟨q, a⟩ => ?_
    split
    · exact ok_bind fun _ => ok_bind fun _ => ok_pure rfl
    · have hd := atomicAt_bits hk
      refine ok_bind fun x => ?_
      unfold atomicRmwBits
      split
      · exact ok_bind fun _ => ok_callMC (mok_bind fun b => mok_lift (rok_ofBits hd b))
      · exact ok_bind fun b => ok_callMC (mok_lift (rok_ofBits hd b))
    · exact ok_bind fun _ => ok_bind fun _ => ok_pure rfl
    · exact ok_bind fun _ => ok_bind fun _ => ok_pure (hopt _ (fun _ => rfl) _)
  case cmpxchg weak p e n s l =>
    simp only [evalAtomic]
    split
    · exact hstuck
    split
    case h_2 => exact hstuck
    next t k c s l hk _ _ _ =>
    split
    · exact hstuck
    refine ok_bind fun ⟨q, a⟩ => ?_
    split
    · exact ok_bind fun _ => ok_bind fun _ => ok_bind fun _ => ok_pure (hopt _ (fun _ => rfl) _)
    · rename_i d _ _
      have hd := atomicAt_bits hk
      refine ok_bind fun x => ok_bind fun y => ?_
      have hnone : ∀ m, OkR ((fun o : Option Value => ∀ v, o = some v → v.noCell = true) ∘ Prod.fst)
          ((pure none : MemM (Option Value)).run m) := mok_pure nofun
      have hsome : ∀ b, ∀ m, OkR ((fun o : Option Value => ∀ v, o = some v → v.noCell = true) ∘ Prod.fst)
          ((some <$> StateT.lift (@Zig.Packed.ofBits? Value d.bits d.inst b) : MemM (Option Value)).run m) :=
        fun b => by
          rw [map_eq_pure_bind]
          exact mok_bind_lift (rok_ofBits hd b) fun v hv => mok_pure fun _ e => by cases e; exact hv
      unfold cmpxchgBits
      refine ok_map (Q := fun o => ∀ v, o = some v → v.noCell = true) ?_ fun o ho => by
        cases o with
        | none => rfl
        | some v => exact hopt (fun _ : Unit => v) (fun _ => ho _ rfl) (some ())
      split
      · refine ok_bind fun _ => ok_callMC (mok_bind fun b => ?_)
        cases b
        · exact hnone
        · exact hsome _
      · refine ok_bind fun _ => ok_callMC (mok_bind fun b => ?_)
        cases b
        · exact hnone
        · exact hsome _
      · refine ok_bind fun b => ?_
        cases b
        · exact ok_pure nofun
        · exact ok_map (ok_callMC (mok_lift (rok_ofBits hd _))) fun v hv _ e => by cases e; exact hv
      · refine ok_bind fun b => ?_
        cases b
        · exact ok_pure nofun
        · exact ok_map (ok_callMC (mok_lift (rok_ofBits hd _))) fun v hv _ e => by cases e; exact hv
    · exact ok_bind fun _ => ok_bind fun _ => ok_bind fun _ => ok_pure (hopt _ (fun _ => rfl) _)
    · exact ok_bind fun _ => ok_bind fun _ => ok_bind fun _ => ok_pure (hopt _ (fun o => hopt _ (fun _ => rfl) o) _)
  all_goals exact hstuck

/-- The result of a future has no cell names: its dictionary makes none. -/
theorem futureResult_cf {f : Func} {t : Option TyId} {e : Zig.Enc Value} (h : futureResult? f t = some e) :
    ∀ bs v, BytesIn (fun _ => True) bs → (e.decode bs).run = some (.ok v) → v.noCell = true := by
  unfold futureResult? at h
  split at h
  · split at h
    · exact noCell_inBytes.decodes_itemEnc h
    · cases h
  · cases h

/-- The consumed result of a future is what its dictionary decodes, from the record or from the future. -/
theorem ok_consumeC {e : Zig.Enc Value}
    (he : ∀ bs v, BytesIn (fun _ => True) bs → (e.decode bs).run = some (.ok v) → v.noCell = true)
    (p slot : Zig.Ptr) (tid : Zig.ThreadId) :
    Ok (Value.noCell · = true) (@Zig.consumeC Tgt Frame Value e p slot tid) := by
  unfold Zig.consumeC Zig.Future.take
  refine ok_bind fun _ => ok_bind' (Q := (Value.noCell · = true)) (ok_callMC ?_) fun r hr => ok_bind fun _ => ok_callMC ?_
  · exact mok_bind' (Q := (Value.noCell · = true)) (fun m => load_decodes he _ _ m (BlockBytesIn.true _ _)) fun r hr =>
      mok_bind fun _ => mok_pure hr
  · unfold Zig.Os.errnoReturn
    exact mok_bind fun _ => mok_bind fun _ => mok_pure hr

/-- The result that a future at `p` holds. -/
theorem ok_loadFuture {e : Zig.Enc Value}
    (he : ∀ bs v, BytesIn (fun _ => True) bs → (e.decode bs).run = some (.ok v) → v.noCell = true) (a : Nat) (p : Zig.Ptr) :
    Ok (fun x : Zig.Future Value => ∀ r, x.result = some r → r.noCell = true)
      (Zig.callMC (@Zig.load (Zig.Future Value) (@Zig.Future.instEnc Value e) a p) : Zig.CM Tgt Frame _) :=
  ok_callMC fun m => load_decodes (decodes_future he) _ _ m (BlockBytesIn.true _ _)

theorem ok_settled {x : Zig.Future Value} (h : ∀ r, x.result = some r → r.noCell = true) :
    Ok (Value.noCell · = true) (Zig.callRC x.settled : Zig.CM Tgt Frame Value) := by
  refine ok_callMC (mok_lift ?_)
  unfold Zig.Future.settled
  split
  · next r hr => exact rok_pure (h r hr)
  · exact rok_throw

theorem ok_awaitC {e : Zig.Enc Value}
    (he : ∀ bs v, BytesIn (fun _ => True) bs → (e.decode bs).run = some (.ok v) → v.noCell = true) (io : Zig.Io) (p : Zig.Ptr) :
    Ok (Value.noCell · = true) (@Zig.awaitC Tgt Frame Value e io p) := by
  unfold Zig.awaitC
  refine ok_bind' (ok_loadFuture he _ _) fun x hx => ?_
  split
  · exact ok_settled hx
  · exact ok_bind fun _ => ok_consumeC he _ _ _

theorem ok_cancelC {e : Zig.Enc Value}
    (he : ∀ bs v, BytesIn (fun _ => True) bs → (e.decode bs).run = some (.ok v) → v.noCell = true) (io : Zig.Io) (p : Zig.Ptr) :
    Ok (Value.noCell · = true) (@Zig.cancelC Tgt Frame Value e io p) := by
  unfold Zig.cancelC
  refine ok_bind' (ok_loadFuture he _ _) fun x hx => ?_
  split
  · exact ok_settled hx
  · exact ok_bind fun _ => ok_bind fun _ => ok_bind fun _ => ok_bind' (ok_consumeC he _ _ _) fun _ hr =>
      ok_bind fun _ => ok_pure hr

/-- The value of a bound concurrent call has no cell names. -/
theorem evalBound_cf (T : SpawnTargets Tgt) (f : Func) (E : Env) (fn : ThreadFn) (worker : Option String)
    (args : List Val) : Ok (Value.noCell · = true) (evalBound T f E fn worker args : Zig.CM Tgt Frame Value) := by
  have hexc : ∀ {α : Type} (enc : α → Value), (∀ a, (enc a).noCell = true) → ∀ r : Except Zig.ErrName α,
      (Value.ofExcept enc r).noCell = true := fun enc h r => by
    cases r
    · rfl
    · exact h _
  unfold evalBound
  repeat' (first
    | (with_reducible exact ok_awaitC (futureResult_cf (by assumption)) _ _)
    | (with_reducible exact ok_cancelC (futureResult_cf (by assumption)) _ _)
    | exact ok_callMC (mok_lift rok_stuck)
    | exact ok_pure rfl
    | exact ok_pure (hexc _ (fun _ => rfl) _)
    | (refine ok_bind fun _ => ?_)
    | (unfold futexWait)
    | exact ok_map (Q := fun _ => True) (fun _ => LoopMonad.returns_true _) fun _ _ => rfl
    | exact ok_map (Q := fun _ => True) (fun _ => LoopMonad.returns_true _) fun _ _ => hexc _ (fun _ => rfl) _
    | dsimp only
    | split)

/-- The items of an aggregate without cell names have none. -/
theorem noCell_items : ∀ (v : Value) vs, v.noCell = true → v.items? = some vs → vs.all Value.noCell = true := by
  intro v
  induction v with
  | aggNil => intro vs _ h; cases h; rfl
  | aggCons v t _ ih =>
    intro vs hc h
    simp only [Value.noCell, Bool.and_eq_true] at hc
    obtain ⟨ws, hw, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨hc.1, ih ws hc.2 hw⟩
  | _ => intro _ _ h; cases h

/-- So have the captured arguments of a task. -/
theorem rok_captured (worker : Option String) {v : Value} (hv : v.noCell = true) :
    OkR (fun a => a.2.all Value.noCell = true) (captured worker v) := by
  unfold captured
  split
  · next hvs => exact rok_pure (noCell_items v _ hv hvs)
  · exact rok_stuck

/-- The captured arguments of a target that a spawn makes are the items of its tuple. -/
theorem rok_spawnTarget (T : SpawnTargets Tgt) (g : Option Zig.Ptr) (worker : Option String) {v : Value} (hv : v.noCell = true) :
    OkR (fun t => ∀ n vs, T.task t = some (n, vs) → vs.all Value.noCell = true) (spawnTarget T g worker v) := by
  unfold spawnTarget
  split
  · rename_i vs hvs
    split
    · rename_i t ht
      refine rok_pure fun n ws h => ?_
      rw [(T.task_target ht).1] at h
      cases h
      exact noCell_items v vs hv hvs
    · exact rok_stuck
  · exact rok_stuck

/-- The task that `Io.Group.async` leaves to the caller is the one it was given. -/
theorem ok_groupAsyncStep {P : Tgt → Prop} (g : Zig.Ptr) (io : Zig.Io) {t : Tgt} (h : P t) :
    Ok (fun o => ∀ t, o = some t → P t) (groupAsyncStep g io t : Zig.CM Tgt Frame (Option Tgt)) := by
  unfold groupAsyncStep
  repeat' (first
    | exact ok_pure fun _ e => by cases e <;> exact h
    | (refine ok_bind fun _ => ?_)
    | split)

/-- A pending future has no cell names. -/
theorem ok_futureAsyncStep (T : SpawnTargets Tgt) (name : String) (vs : List Value) :
    Ok (fun o => ∀ v, o = some v → v.noCell = true) (futureAsyncStep T name vs : Zig.CM Tgt Frame (Option Value)) := by
  unfold futureAsyncStep
  split
  · exact ok_callMC (mok_lift rok_stuck)
  · refine ok_bind fun _ => ?_
    split
    · exact ok_pure nofun
    · refine ok_bind fun _ => ok_bind fun _ => ok_bind fun r => ?_
      split
      · exact ok_bind fun _ => ok_pure fun _ e => by cases e; rfl
      · exact ok_bind fun _ => ok_pure nofun

end Atomic

section FrameFree
variable {Tgt : Type}

theorem evalAtomic_frameFree (f : Func) (E : Env) (i : Inst) :
    FrameFree (evalAtomic f E i : Zig.CM Tgt Frame Value) := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [evalAtomic, atomicLoadInt, atomicStoreInt, atomicLoadBits, atomicStoreBits, atomicRmwBits,
    cmpxchgInt, cmpxchgBits, atomicLoadPtr, atomicStorePtr, cmpxchgPtr,
    Zig.atomicLoadCOf, Zig.atomicStoreCOf, Zig.atomicRmwCOf, Zig.cmpxchgCOf, Zig.cmpxchgWeakCOf,
    Zig.atomicLoadUnorderedCOf, Zig.atomicStoreUnorderedCOf,
    Zig.atomicLoadC, Zig.atomicStoreC, Zig.atomicRmwC, Zig.cmpxchgC, Zig.cmpxchgWeakC,
    Zig.atomicLoadUnorderedC, Zig.atomicStoreUnorderedC, Zig.atomicLoadPtrC, Zig.atomicStorePtrC,
    Zig.atomicXchgPtrC, Zig.cmpxchgPtrC, Zig.cmpxchgWeakPtrC, Zig.atomicLoadUnorderedEncC,
    Zig.atomicStoreUnorderedEncC, Zig.atomicLoadAsC, Zig.atomicStoreAsC, Zig.atomicRmwAsC, Zig.cmpxchgAsC,
    Zig.cmpxchgWeakAsC, Zig.atomicLoadUnorderedAsC, Zig.atomicStoreUnorderedAsC, Zig.atomicLoadAsCOf,
    Zig.atomicStoreAsCOf, Zig.atomicRmwAsCOf, Zig.cmpxchgAsCOf, Zig.cmpxchgWeakAsCOf,
    Zig.atomicLoadUnorderedAsCOf, Zig.atomicStoreUnorderedAsCOf] <;>
  repeat' (first
    | exact .pure _
    | exact .lift _
    | (with_reducible refine .bind ?_ fun _ => ?_)
    | (with_reducible refine .map _ ?_)
    | split)

/-- Every operation of the thread model that a bound call runs is one on the memory and the scheduler. -/
theorem evalBound_frameFree (T : SpawnTargets Tgt) (f : Func) (E : Env) (fn : ThreadFn) (worker : Option String)
    (args : List Val) : FrameFree (evalBound T f E fn worker args : Zig.CM Tgt Frame Value) := by
  simp only [evalBound, futexWait, Cert.spawnWithPolicyC_tree, Cert.joinC_tree, Cert.detachC_tree,
    Cert.futexWaitC_tree, Cert.futexWaitCOf_tree, Cert.futexWaitCancelableC_tree, Cert.futexWaitCancelableCOf_tree,
    Cert.futexWakeC_tree, Cert.groupConcurrentWithPolicyC_tree, Cert.groupAwaitC_tree, Cert.groupCancelC_tree,
    Cert.checkCancelC_tree]
  repeat' (first
    | (with_reducible exact awaitC_same _ _)
    | (with_reducible exact cancelC_same _ _)
    | exact .pure _
    | exact .lift _
    | (with_reducible refine .bind ?_ fun _ => ?_)
    | (with_reducible refine .map _ ?_)
    | dsimp only
    | split)

theorem groupAsyncStep_frameFree (g : Zig.Ptr) (io : Zig.Io) (t : Tgt) :
    FrameFree (groupAsyncStep g io t : Zig.CM Tgt Frame (Option Tgt)) := by
  simp only [groupAsyncStep, Zig.groupDeferC]
  repeat' (first
    | exact .pure _
    | exact .lift _
    | (with_reducible refine .bind ?_ fun _ => ?_)
    | split)

theorem futureAsyncStep_frameFree (T : SpawnTargets Tgt) (name : String) (vs : List Value) :
    FrameFree (futureAsyncStep T name vs : Zig.CM Tgt Frame (Option Value)) := by
  unfold futureAsyncStep
  repeat' (first
    | exact .pure _
    | exact .lift _
    | (with_reducible refine .bind ?_ fun _ => ?_)
    | split)

end FrameFree

/-! ## Addresses without memory stay in their slots

The address of a register local (`Value.cell`) and that of a read-only copy (`Value.refNew`,
`Value.ref`) name no memory. The interpreter's static tests (`regAlloc`, `copyAlloc`) keep each in
the slots of its `alloc`, of its casts to a const pointer and of the pointers to its parts. -/

/-- The slot `j` of `f` may hold the address of a read-only copy or of a part of one: `j` is the copy, or
every use of `j` is the pointer of a `load`, as for every cast of a copy and every field pointer into it. -/
def RefAt (f : Func) (j : InstId) : Prop :=
  (∃ pt, copyAlloc f j pt = true) ∨ ∃ n t, onlyUses readUses f n j t = true

/-- The uses that an address in a register local may have: those of the local, or of an address that only reads. -/
def RegUses (u : Uses) : Prop := u = regUses ∨ u = valueUses ∨ u = valueUses.reads

theorem regUse_of_valueUse {a : InstId} {op : Op} (h : valueUse a op = true) : regUse a op = true := by
  unfold valueUse at h
  split at h
  · rfl
  · exact h

theorem RegUses.reads {u : Uses} (h : RegUses u) (hr : u.read = true) : RegUses u.reads := by
  rcases h with rfl | rfl | rfl
  · cases hr
  · exact .inr (.inr rfl)
  · exact .inr (.inr rfl)

theorem RegUses.use {u : Uses} (h : RegUses u) {a : InstId} {op : Op} (hu : u.use a op = true) :
    regUse a op = true ∨ readUse a op = true := by
  rcases h with rfl | rfl | rfl
  · exact .inl hu
  · exact .inl (regUse_of_valueUse hu)
  · exact .inr hu

/-- The slot `j` of `f` may hold the address of a register local, or of a part of one: every use of `j`
is that of a register or reads, as for the `alloc`, every pointer to a part of it and every cast of these. -/
def RegAt (f : Func) (j : InstId) : Prop := ∃ u n t, RegUses u ∧ onlyUses u f n j t = true

/-- The slot `a` of `f` may hold an address that names no memory. -/
def Taken (f : Func) (a : InstId) : Prop := RegAt f a ∨ RefAt f a

/-- What the slot `j` holds if it is no address in a register local. -/
def Slot (f : Func) (j : InstId) (v : Value) : Prop := v.noCell = true ∨ (RefAt f j ∧ IsRef v)

/-- `k` is a local of `f`: the body has its `alloc`, which every test that finds nothing in the body misses. -/
def LocalAt (f : Func) (k : InstId) : Prop :=
  ∃ t, ∀ P : Inst → Bool, cntBody P f.body.toList = 0 → P ⟨k, t, .alloc⟩ = false

/-- What the slot `j` holds: the address of a register local or of a part of one, in the slot of the
local or of a field pointer into it; that of a read-only copy, in the slot of the copy or of a cast of
it; or a value without such addresses. -/
def SlotOk (f : Func) (j : InstId) (v : Value) : Prop :=
  Slot f j v ∨ (RegAt f j ∧ ∃ k pt path, v = .cell k pt path ∧ LocalAt f k)

/-- The SSA environment of a run. -/
def InvEnv (f : Func) (env : Env) : Prop := ∀ j t v, env j = some (t, v) → SlotOk f j v

/-- What no instruction of `f` does, none of `l` does: `l` is a part of `f`'s body. -/
def BodyOk (f : Func) (l : List Inst) : Prop :=
  ∀ P, cntBody P f.body.toList = 0 → cntBody P l = 0

/-- What an instruction gives the slot `j` from the environment `env`: `SlotOk`, where the address in a register
local comes from a slot of `env` with an address in the same local. -/
def SlotFrom (f : Func) (env : Env) (j : InstId) (v : Value) : Prop :=
  Slot f j v ∨ (RegAt f j ∧ ∃ k pt path, v = .cell k pt path ∧ ∃ a t pt' path', env a = some (t, .cell k pt' path'))

theorem SlotFrom.slotOk {f : Func} {env : Env} (hinv : InvEnv f env) {j : InstId} {v : Value}
    (h : SlotFrom f env j v) : SlotOk f j v := by
  rcases h with h | ⟨hr, k, pt, path, e, a, t, pt', path', ha⟩
  · exact .inl h
  · rcases hinv a t _ ha with (h | ⟨_, h⟩) | ⟨_, _, _, _, h, hk⟩
    · simp [Value.noCell] at h
    · simp [IsRef] at h
    · cases h; exact .inr ⟨hr, k, pt, path, e, hk⟩

/-- `BodyOk` of one instruction with its nested bodies. -/
def InstOk (f : Func) (i : Inst) : Prop := ∀ P, cntBody P f.body.toList = 0 → cntInst P i = 0

/-- `BodyOk` of the bodies of cases. -/
def CasesOk (f : Func) (cs : List SwitchCase) : Prop :=
  ∀ P, cntBody P f.body.toList = 0 → cntCases P cs = 0

section BodyOk
variable {f : Func} {id : InstId} {ty : TyId}

theorem BodyOk.cons {i : Inst} {rest : List Inst} (h : BodyOk f (i :: rest)) :
    InstOk f i ∧ BodyOk f rest := by
  constructor <;> intro P hP <;> have := h P hP <;> rw [cntBody] at this <;> omega

theorem CasesOk.cons {sc : SwitchCase} {more : List SwitchCase} (h : CasesOk f (sc :: more)) :
    BodyOk f sc.body.toList ∧ CasesOk f more := by
  constructor <;> intro P hP <;> have := h P hP <;> rw [cntCases] at this <;> omega

theorem InstOk.head {i : Inst} (h : InstOk f i) {P : Inst → Bool}
    (hP : cntBody P f.body.toList = 0) : P i = false := by
  have := h P hP
  unfold cntInst at this
  cases hi : P i with
  | false => rfl
  | true => simp only [hi, ↓reduceIte] at this; omega

theorem InstOk.block {b : Array Inst} (h : InstOk f ⟨id, ty, .block b⟩) : BodyOk f b.toList := by
  intro P hP; have := h P hP; unfold cntInst at this; simp only at this; omega

theorem InstOk.loop {b : Array Inst} (h : InstOk f ⟨id, ty, .loop b⟩) : BodyOk f b.toList := by
  intro P hP; have := h P hP; unfold cntInst at this; simp only at this; omega

theorem InstOk.try {v : Val} {b : Array Inst} (h : InstOk f ⟨id, ty, .«try» v b⟩) :
    BodyOk f b.toList := by
  intro P hP; have := h P hP; unfold cntInst at this; simp only at this; omega

theorem InstOk.tryPtr {v : Val} {b : Array Inst} (h : InstOk f ⟨id, ty, .tryPtr v b⟩) :
    BodyOk f b.toList := by
  intro P hP; have := h P hP; unfold cntInst at this; simp only at this; omega

theorem InstOk.condBr {v : Val} {t e : Array Inst} (h : InstOk f ⟨id, ty, .condBr v t e⟩) :
    BodyOk f t.toList ∧ BodyOk f e.toList := by
  constructor <;> intro P hP <;> have := h P hP <;> unfold cntInst at this <;>
    simp only at this <;> omega

theorem InstOk.switchBr {op : Op} {v : Val} {cs : Array SwitchCase} {e : Array Inst}
    (h : InstOk f ⟨id, ty, op⟩) (ho : op = .switchBr v cs e ∨ op = .loopSwitchBr v cs e) :
    CasesOk f cs.toList ∧ BodyOk f e.toList := by
  rcases ho with rfl | rfl <;> constructor <;> intro P hP <;> have := h P hP <;> unfold cntInst at this <;>
    simp only at this <;> omega

end BodyOk

/-- `op` is the pointer to a part of the place `a`: a field, or a part of a slice. -/
def IsPart (a : InstId) (op : Op) : Prop :=
  (∃ idx, op = .fieldPtr (.inst a) idx) ∨ ∃ len, op = .sliceFieldPtr len (.inst a)

theorem isPart_of_slicePartOf {a : InstId} {op : Op} {len : Bool} (h : slicePartOf a op = some len) :
    IsPart a op := by
  cases op <;> try (simp [slicePartOf] at h; done)
  case sliceFieldPtr len p =>
    cases p <;> try (simp [slicePartOf] at h; done)
    rename_i b
    by_cases hb : b = a
    · subst hb; exact .inr ⟨len, rfl⟩
    · simp [slicePartOf, hb] at h

theorem isPart_of_fieldOf {a : InstId} {op : Op} {P : Nat → Bool} (h : (fieldOf a op).any P = true) :
    IsPart a op := by
  cases op <;> try (simp [fieldOf] at h; done)
  case fieldPtr p idx =>
    cases p <;> try (simp [fieldOf] at h; done)
    rename_i b
    by_cases hb : b = a
    · subst hb; exact .inl ⟨idx, rfl⟩
    · simp [fieldOf, hb] at h

theorem partStep_isPart {u : Uses} {f : Func} {a : InstId} {t : TyId} {i : Inst} (h : partStep u f a t i = true) :
    IsPart a i.op := by
  simp only [partStep, cellStep, copyStep, sliceStep, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h, _⟩ | ⟨_, h | h⟩
  · exact isPart_of_fieldOf h
  · exact isPart_of_fieldOf h
  · cases hs : slicePartOf a i.op with
    | none => simp [hs] at h
    | some len => exact isPart_of_slicePartOf hs

/-- An address that only reads is a cast to a pointer, or a pointer to a part. -/
theorem readStep_cases {f : Func} {a : InstId} {t : TyId} {i : Inst} (h : readStep f a t i = true) :
    (copyCast a i.op = true ∧ f.ptrTy i.ty = true) ∨ IsPart a i.op := by
  simp only [readStep, copyPtr, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hc, _⟩, ht⟩ | ⟨hs, _⟩
  · exact .inl ⟨hc, by simp only [Func.ptrTy, ht.1.1, Bool.true_or]⟩
  · exact .inr (isPart_of_slicePartOf hs)

/-- An instruction uses an address as `u` admits, or is a pointer to a part that is used alike, or an address that
only reads. -/
theorem InstOk.only {f : Func} {i : Inst} (h : InstOk f i) {u : Uses} {n : Nat} {a : InstId}
    {t : TyId} (ha : onlyUses u f n a t = true) :
    u.use a i.op = true ∨ (IsPart a i.op ∧ ∃ n t, onlyUses u f n i.id t = true) ∨
      (u.read = true ∧ ((copyCast a i.op = true ∧ f.ptrTy i.ty = true) ∨ IsPart a i.op) ∧
        ∃ n t, onlyUses u.reads f n i.id t = true) := by
  cases n with
  | zero => simp [onlyUses] at ha
  | succ n =>
    simp only [onlyUses, beq_iff_eq] at ha
    have hu := h.head ha
    simp only [notUse, Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true] at hu
    rcases hu with (hu | ⟨hs, hu⟩) | ⟨⟨hr, hs⟩, hu⟩
    · exact .inl hu
    · exact .inr (.inl ⟨partStep_isPart hs, n, _, hu⟩)
    · exact .inr (.inr ⟨hr, readStep_cases hs, n, _, hu⟩)

/-- An instruction uses an address in a register local as a register or to read, or makes another such address. -/
theorem InstOk.reg {f : Func} {i : Inst} (h : InstOk f i) {a : InstId} (ha : RegAt f a) :
    regUse a i.op = true ∨ readUse a i.op = true ∨
      (((copyCast a i.op = true ∧ f.ptrTy i.ty = true) ∨ IsPart a i.op) ∧ RegAt f i.id) := by
  obtain ⟨u, n, t, hr, ha⟩ := ha
  rcases h.only ha with hu | ⟨hp, n, t, hu⟩ | ⟨hd, hp, n, t, hu⟩
  · exact (hr.use hu).imp_right .inl
  · exact .inr (.inr ⟨.inr hp, u, n, t, hr, hu⟩)
  · exact .inr (.inr ⟨hp, u.reads, n, t, hr.reads hd, hu⟩)

/-- How an instruction of `f` may use a slot that holds an address without memory. -/
theorem InstOk.use {f : Func} {i : Inst} (h : InstOk f i) {a : InstId} (ha : Taken f a) :
    regUse a i.op = true ∨ readUse a i.op = true ∨ copyStore a i.op = true ∨
      (copyCast a i.op = true ∧ f.ptrTy i.ty = true ∧ (RefAt f a → RefAt f i.id)) ∨
      IsPart a i.op := by
  by_cases hc : RefAt f a
  rotate_left
  · rcases h.reg (ha.resolve_right hc) with hu | hu | ⟨⟨hu, ht⟩ | hu, _⟩
    · exact .inl hu
    · exact .inr (.inl hu)
    · exact .inr (.inr (.inr (.inl ⟨hu, ht, fun h => absurd h hc⟩)))
    · exact .inr (.inr (.inr (.inr hu)))
  rcases hc with ⟨pt, ha⟩ | ⟨n, t, ha⟩
  · simp only [copyAlloc_eq, Bool.and_eq_true, beq_iff_eq] at ha
    have hu := h.head ha.1.2
    have hc := h.head ha.2
    simp only [Bool.not_eq_false', copyUse, Bool.or_eq_true, Bool.and_eq_true] at hu
    rcases hu with (hu | ⟨hu, ht⟩) | hu
    · exact .inr (.inr (.inl hu))
    · simp only [hu, Bool.true_and, Bool.not_eq_false'] at hc
      simp only [copyPtr, Bool.and_eq_true] at ht
      exact .inr (.inr (.inr (.inl ⟨hu, by simp only [Func.ptrTy, ht.1.1, Bool.true_or], fun _ => .inr ⟨_, _, hc⟩⟩)))
    · refine .inr (.inl ?_)
      obtain ⟨id, ty, op⟩ := i
      cases op <;> first | exact hu | rfl
  · rcases h.only ha with hu | hu | ⟨hr, _⟩
    · exact .inr (.inl hu)
    · exact .inr (.inr (.inr (.inr hu.1)))
    · cases hr

/-- A pointer to a part of a register local is an address in one. -/
theorem InstOk.partReg {f : Func} {id a : InstId} {ty : TyId} {op : Op}
    (h : InstOk f ⟨id, ty, op⟩) (hb : partBase? op = some (.inst a)) (ha : RegAt f a) : RegAt f id := by
  rcases h.reg ha with hu | hu | ⟨_, hu⟩
  · cases op <;> cases hb <;> simp [regUse, clearOf] at hu
  · cases op <;> cases hb <;> simp [readUse, regUse, clearOf] at hu
  · exact hu

/-- A cast of an address in a register local is to a pointer, and an address in one. -/
theorem InstOk.castReg {f : Func} {id a : InstId} {ty : TyId} {safe : Bool}
    (h : InstOk f ⟨id, ty, .bitcast safe (.inst a)⟩) (ha : RegAt f a) : f.ptrTy ty = true ∧ RegAt f id := by
  rcases h.reg ha with hu | hu | ⟨⟨_, ht⟩ | hu, hr⟩
  · simp [regUse, clearOf] at hu
  · simp [readUse, regUse, clearOf] at hu
  · exact ⟨ht, hr⟩
  · simp [IsPart] at hu

/-- A pointer to a part of a read-only copy is used as a cast of the copy. -/
theorem InstOk.partRef {f : Func} {id a : InstId} {ty : TyId} {op : Op}
    (h : InstOk f ⟨id, ty, op⟩) (hb : partBase? op = some (.inst a)) (ha : RefAt f a) : RefAt f id := by
  rcases ha with ⟨pt, ha⟩ | ⟨n, t, ha⟩
  · simp only [copyAlloc_eq, Bool.and_eq_true, beq_iff_eq] at ha
    have hu := h.head ha.1.2
    cases op <;> cases hb <;> simp [copyUse, copyStore, copyCast, otherUse, readUse, regUse, clearOf] at hu
  · rcases h.only ha with hu | ⟨_, hu⟩ | ⟨hr, _⟩
    · cases op <;> cases hb <;> simp [readUses, readUse, regUse, clearOf] at hu
    · exact .inr hu
    · cases hr

theorem InvEnv.setSlot {f : Func} {env : Env} (h : InvEnv f env) (j : InstId) (t : TyId) {v : Value}
    (hv : SlotOk f j v) : InvEnv f (env.set j t v) := by
  intro k t' w hk
  simp only [Env.set] at hk
  split at hk
  · cases hk; subst_vars; exact hv
  · exact h k t' w hk

theorem InvEnv.set {f : Func} {env : Env} (h : InvEnv f env) (j : InstId) (t : TyId) {v : Value}
    (hv : v.noCell = true) : InvEnv f (env.set j t v) := h.setSlot j t (.inl (.inl hv))

/-- What a store through `p` gives a read-only copy: its address, in its slot. -/
def Held (f : Func) (p : Val) (held : Option Value) : Prop :=
  ∀ w, held = some w → IsRef w ∧ ∃ a, p = .inst a ∧ RefAt f a

theorem InvEnv.hold {f : Func} {env : Env} (h : InvEnv f env) {p : Val} {held : Option Value}
    (hv : Held f p held) : InvEnv f (env.hold p held) := by
  cases held with
  | none => exact h
  | some w =>
    obtain ⟨hw, a, rfl, ha⟩ := hv w rfl
    intro k t v hk
    simp only [Env.hold] at hk
    split at hk
    · cases hq : env a with
      | none => rw [hq] at hk; cases hk
      | some q => rw [hq] at hk; cases hk; subst_vars; exact .inl (.inr ⟨ha, hw⟩)
    · exact h k t v hk

theorem rok_refStore (f : Func) (env : Env) (p v : Val) : OkR IsRef (refStore f env p v) := by
  unfold refStore
  split
  · refine rok_bind fun w _ => ?_
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      exact rok_pure (noCell_of_valOk _ w h.2)
    · exact rok_stuck
  · exact rok_stuck

theorem RegAt.of_alloc {f : Func} {j : InstId} {t : TyId} (hr : regAlloc f j t = true) : RegAt f j := by
  simp only [regAlloc, Bool.or_eq_true, Bool.and_eq_true] at hr
  rcases hr with hr | ⟨_, hr⟩
  · exact ⟨_, _, t, .inl rfl, hr⟩
  · exact ⟨_, _, t, .inr (.inl rfl), hr⟩

theorem InvEnv.setReg {f : Func} {env : Env} (h : InvEnv f env) {j : InstId} {t : TyId}
    (hr : regAlloc f j t = true) (hi : InstOk f ⟨j, t, .alloc⟩) : InvEnv f (env.set j t (.cell j t [])) :=
  h.setSlot j t (.inr ⟨.of_alloc hr, j, t, [], rfl, t, fun _ hP => hi.head hP⟩)

theorem topVals_regUse {a : InstId} {op : Op} (h : regUse a op = true) (hl : ∀ p, op ≠ .load p)
    (hs : ∀ p v, op ≠ .store p v) (hm : asmOp op = false) : ∀ v ∈ topVals op, clearOf a v = true := by
  cases op
  case shuffle x y mask =>
    simp only [regUse, Bool.and_eq_true, List.all_eq_true] at h
    intro v hv
    simp only [topVals, List.mem_cons, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · rw [hv]; exact h.1.1
    · cases y with
      | none => simp at hv
      | some y =>
        have hy : clearOf a y = true := by simpa using h.1.2
        have hyv : v = y := by simpa using hv
        rw [hyv]; exact hy
    · exact h.2 v hv
  case call cv args =>
    simp only [regUse, Bool.and_eq_true, List.all_eq_true] at h
    simp only [topVals, List.mem_cons]
    rintro v (rfl | hv)
    · exact h.1
    · exact h.2 v hv
  case aggregateInit elems =>
    simp only [regUse, List.all_eq_true] at h
    exact h
  case asm => cases hm
  all_goals simp_all [regUse, topVals]

/-- Only a `load`, a `store`, an assembly block, a cast, a pointer to a part and a `ret_load` name a slot that may hold an address
without memory. -/
theorem topVals_clear {f : Func} {a : InstId} {i : Inst} (h : InstOk f i) (ha : Taken f a)
    (hl : ∀ p, i.op ≠ .load p) (hs : ∀ p v, i.op ≠ .store p v) (hb : ∀ s v, i.op ≠ .bitcast s v)
    (hf : ∀ v, partBase? i.op ≠ some v) (hm : asmOp i.op = false) : ∀ v ∈ topVals i.op, clearOf a v = true := by
  have hu := h.use ha
  obtain ⟨id, ty, op⟩ := i
  simp only at hl hs hb hf hm hu ⊢
  rcases hu with hu | hu | hu | ⟨hu, _⟩ | hu
  · exact topVals_regUse hu hl hs hm
  · cases op <;> first
      | exact topVals_regUse (op := _) hu hl hs hm
      | (cases hm; done)
      | (simp only [readUse, List.all_eq_true] at hu; exact hu)
      | simp_all [readUse, topVals]
  · cases op <;> first | exact absurd rfl (hs _ _) | simp [copyStore] at hu
  · cases op <;> first | exact absurd rfl (hb _ _) | simp [copyCast] at hu
  · rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd rfl (hf _)

/-- No input of an assembly block is an address without memory. -/
theorem InstOk.asmInput {f : Func} {a : InstId} {id : InstId} {ty : TyId} {source : String} {vol : Bool}
    {clobbers : Array String} {outs ins : Array AsmOperand} (h : InstOk f ⟨id, ty, .asm source vol clobbers outs ins⟩)
    (ha : Taken f a) {o : AsmOperand} (ho : o ∈ ins.toList) {v : Val} (hv : o.ref = some v) : clearOf a v = true := by
  have key : o.ref.all (clearOf a) = true := by
    rcases h.use ha with hu | hu | hu | ⟨hu, _⟩ | hu
    · simp only [regUse, Bool.and_eq_true, List.all_eq_true] at hu; exact hu.2 o ho
    · simp only [readUse, List.all_eq_true] at hu; exact hu o (List.mem_append_right _ ho)
    · simp [copyStore] at hu
    · simp [copyCast] at hu
    · simp [IsPart] at hu
  rw [hv] at key; exact key

/-- No stored value is an address without memory. -/
theorem InstOk.store {f : Func} {a : InstId} {id : InstId} {ty : TyId} {p v : Val}
    (h : InstOk f ⟨id, ty, .store p v⟩) (ha : Taken f a) : clearOf a v = true := by
  rcases h.use ha with hu | hu | hu | ⟨hu, _⟩ | hu
  · simp only [regUse, Bool.and_eq_true] at hu; exact hu.1
  · simp only [readUse, Bool.and_eq_true] at hu; exact hu.2
  · cases p <;> cases v <;> simp only [copyStore, Bool.false_eq_true, Bool.and_eq_true] at hu
    exact hu.2
  · simp [copyCast] at hu
  · simp [IsPart] at hu

/-- No case compares with an address without memory. -/
theorem InstOk.casesClear {f : Func} {a : InstId} {id : InstId} {ty : TyId} {op : Op} {v : Val}
    {cs : Array SwitchCase} {e : Array Inst} (h : InstOk f ⟨id, ty, op⟩)
    (ho : op = .switchBr v cs e ∨ op = .loopSwitchBr v cs e)
    (ha : Taken f a) : clearOf a v = true ∧ cs.toList.all (fun sc =>
      sc.items.toList.all (clearOf a ·) &&
        sc.ranges.toList.all fun (l, h) => clearOf a l && clearOf a h) = true := by
  rcases ho with rfl | rfl <;> rcases h.use ha with hu | hu | hu | ⟨hu, _⟩ | hu <;> first
    | simpa only [regUse, Bool.and_eq_true] using hu
    | simpa only [readUse, regUse, Bool.and_eq_true] using hu
    | (simp [copyStore] at hu; done)
    | (simp [copyCast] at hu; done)
    | (simp [IsPart] at hu; done)

/-- A constant operand's value has no cell names. -/
theorem rok_operand_const (f : Func) (env : Env) (v : Val) (hv : ∀ j, v ≠ .inst j) :
    OkR (Value.noCell · = true) (operand f env v) := by
  cases v
  case inst j => exact absurd rfl (hv j)
  all_goals simp only [operand]
  all_goals repeat' (first
    | with_reducible exact rok_stuck | exact rok_constVal _ _
    | exact noCell_partWise.constAgg_ok (fun _ _ _ => ⟨rfl, fun _ => rfl⟩) _
    | (with_reducible apply rok_bind; intro _ _)
    | split
    | exact rok_pure rfl
    | exact rok_pure (by
        simp only [Value.noCell]
        exact noCell_partWise.constAgg_ok (fun _ _ _ => ⟨rfl, fun _ => rfl⟩) _ _ ‹_›))

/-- An operand's value is an address in a register local, a read-only copy's address or neither. -/
theorem operand_inv {f : Func} {env : Env} (hinv : InvEnv f env) (v : Val) {w : Value}
    (hw : (operand f env v).run = some (.ok w)) :
    (w.noCell = true ∨ (IsRef w ∧ ∃ a, v = .inst a ∧ RefAt f a)) ∨ ∃ k pt path, w = .cell k pt path := by
  cases v
  case inst j =>
    simp only [operand] at hw
    cases hj : env j with
    | none => rw [hj] at hw; cases hw
    | some p =>
      obtain ⟨t, u⟩ := p
      rw [hj] at hw
      have e : w = u := rok_pure (P := fun x => x = u) rfl w hw
      subst e
      rcases hinv j t w hj with (h | ⟨ha, h⟩) | ⟨_, k, pt, path, h, _⟩
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨h, j, rfl, ha⟩)
      · exact .inr ⟨k, pt, path, h⟩
  all_goals exact .inl (.inl <| rok_operand_const f env _ (by intro _ h; cases h) w hw)

/-- An operand's cell is that of a local. -/
theorem operand_local {f : Func} {env : Env} (hinv : InvEnv f env) (v : Val) {k : InstId} {pt : TyId}
    {path : List Nat} (hw : (operand f env v).run = some (.ok (.cell k pt path))) : LocalAt f k := by
  cases v
  case inst j =>
    simp only [operand] at hw
    cases hj : env j with
    | none => rw [hj] at hw; cases hw
    | some p =>
      obtain ⟨t, u⟩ := p
      rw [hj] at hw
      have e : Value.cell k pt path = u := rok_pure (P := fun x => x = u) rfl _ hw
      subst e
      rcases hinv j t _ hj with (h | ⟨_, h⟩) | ⟨_, _, _, _, h, hk⟩
      · simp [Value.noCell] at h
      · simp [IsRef] at h
      · cases h; exact hk
  all_goals
    have h := rok_operand_const f env _ (by intro _ h; cases h) _ hw
    simp [Value.noCell] at h

/-- An operand in an environment whose values have no cell names has none. -/
theorem rok_operand_env {f : Func} {E : Env} (hE : ∀ j t w, E j = some (t, w) → w.noCell = true)
    (v : Val) : OkR (Value.noCell · = true) (operand f E v) := by
  by_cases hv : ∃ j, v = .inst j
  · obtain ⟨j, rfl⟩ := hv
    intro w hw
    simp only [operand] at hw
    split at hw
    · cases hw; exact hE _ _ _ ‹_›
    · cases hw
  · exact rok_operand_const f E v fun j hj => hv ⟨j, hj⟩

/-- `evalLanes`' value has no cell names when its operands' have none (`PartWise.evalLanes_ok`):
a lane's environment holds only lanes of the operands. -/
theorem evalLanes_cf (f : Func) (E : Env) (i : Inst)
    (h : ∀ v ∈ topVals i.op, OkR (Value.noCell · = true) (operand f E v)) :
    OkR (Value.noCell · = true) (evalLanes f E i) := by
  have hpure : ∀ E' : Env, (∀ j t w, E' j = some (t, w) → w.noCell = true) → ∀ i' : Inst,
      OkR (Value.noCell · = true) (evalPure f E' i') :=
    fun E' hE' i' => evalPure_cf f E' i' fun v _ => rok_operand_env hE' v
  obtain ⟨id, ty, op⟩ := i
  cases op <;>
    first
    | exact evalPure_cf f E _ h
    | exact noCell_partWise.evalLanes_ok (evalPure_cf f E _ h)
        (fun v hv => h v (by simpa [opVals, topVals] using hv)) hpure

/-- The operand `v` is no address in a register local. -/
def NoCellAt (env : Env) (v : Val) : Prop := ∀ a t k pt path, v = .inst a → env a ≠ some (t, .cell k pt path)

theorem NoCellAt.of_clear {f : Func} {env : Env} (hinv : InvEnv f env) {v : Val}
    (hc : ∀ a, RegAt f a → clearOf a v = true) : NoCellAt env v := by
  rintro a t k pt path rfl ha
  rcases hinv a t _ ha with (h | ⟨_, h⟩) | ⟨hr, _⟩
  · simp [Value.noCell] at h
  · simp [IsRef] at h
  · have := hc a hr; simp [clearOf] at this

/-- An operand that is no address in a register local holds the same value in both environments. -/
theorem operand_same (ρ : InstId → InstId) {f : Func} {env : Env} (hinv : InvEnv f env) (v : Val)
    (hc : NoCellAt env v) :
    operand f (renVals ρ env) v = operand f env v := by
  cases v
  case inst j =>
    simp only [operand, renVals]
    cases hj : env j with
    | none => rfl
    | some p =>
      obtain ⟨t, w⟩ := p
      have hw : renV ρ w = w := by
        rcases hinv j t w hj with (h | ⟨_, h⟩) | ⟨_, hr⟩
        · exact renV_of_noCell ρ h
        · exact renV_of_isRef ρ h
        · obtain ⟨k, pt, path, rfl, _⟩ := hr
          exact absurd hj (hc j t k pt path rfl)
      simp only [Option.map_some, hw]
  all_goals rfl

/-- An operand that names no slot of an address without memory holds none. -/
theorem operand_noCell {f : Func} {env : Env} (hinv : InvEnv f env) (v : Val)
    (hc : ∀ a, Taken f a → clearOf a v = true) : OkR (Value.noCell · = true) (operand f env v) := by
  cases v
  case inst j =>
    simp only [operand]
    cases hj : env j with
    | none => exact rok_stuck
    | some p =>
      obtain ⟨t, w⟩ := p
      rcases hinv j t w hj with (h | ⟨hr, _⟩) | ⟨hr, _⟩
      · exact rok_pure h
      · have := hc j (.inr hr); simp [clearOf] at this
      · have := hc j (.inl hr); simp [clearOf] at this
  all_goals exact rok_operand_const f env _ fun _ h => by cases h

theorem operands_noCell {f : Func} {env : Env} (hinv : InvEnv f env) {i : Inst} (h : InstOk f i)
    (hl : ∀ p, i.op ≠ .load p) (hs : ∀ p v, i.op ≠ .store p v) (hb : ∀ s v, i.op ≠ .bitcast s v)
    (hf : ∀ v, partBase? i.op ≠ some v) (hm : asmOp i.op = false) :
    ∀ v ∈ topVals i.op, OkR (Value.noCell · = true) (operand f env v) :=
  fun v hv => operand_noCell hinv v fun _ ha => topVals_clear h ha hl hs hb hf hm v hv

/-- A cast's value is an ordinary value, the address of a read-only copy in a slot that only `load`s read, or an
address in a register local in a slot that only reads it. -/
theorem cast_slot {f : Func} {env : Env} (hinv : InvEnv f env) {id : InstId} {ty : TyId}
    {s : Bool} {x : Val} (h : InstOk f ⟨id, ty, .bitcast s x⟩) :
    ∀ m, OkR ((fun v => (NoCellAt env x → Slot f id v) ∧ SlotFrom f env id v) ∘ Prod.fst)
      ((evalMem f env ⟨id, ty, .bitcast s x⟩).run m) := by
  have hslot {v : Value} (hv : Slot f id v) : (NoCellAt env x → Slot f id v) ∧ SlotFrom f env id v := ⟨fun _ => hv, .inl hv⟩
  have hplain : OkR (Value.noCell · = true) (operand f env x) → ∀ m,
      OkR ((fun v => (NoCellAt env x → Slot f id v) ∧ SlotFrom f env id v) ∘ Prod.fst)
        ((evalMem f env ⟨id, ty, .bitcast s x⟩).run m) := fun hx m r hr =>
    hslot (.inl (evalMem_cf f env _ (evalPure_cf f env _ (by simpa [topVals] using hx))
      (evalLanes_cf f env _ (by simpa [topVals] using hx)) (fun _ _ e => by cases e; exact hx) (fun _ e => by cases e) m r hr))
  cases x
  case inst a =>
    cases ha : env a with
    | none => exact hplain (by simp only [operand, ha]; exact rok_stuck)
    | some p =>
      obtain ⟨u, w⟩ := p
      have hno : ∀ {P : Prop}, clearOf a (.inst a) = true → P := fun h => by simp [clearOf] at h
      rcases hinv a u w ha with (hw | ⟨hr, hw⟩) | ⟨hr, k, pt, path, rfl, _⟩
      · exact hplain (by simp only [operand, ha]; exact rok_pure hw)
      · rcases h.use (.inr hr) with hu | hu | hu | ⟨_, ht, hr'⟩ | hu
        · exact hno hu
        · exact hno hu
        · simp [copyStore] at hu
        · rcases evalMem_cast_ref f id s hw.addr ha ht with e | e <;> rw [e]
          · exact mok_lift rok_stuck
          · exact mok_lift (rok_pure (hslot (.inr ⟨hr' hr, hw⟩)))
        · simp [IsPart] at hu
      · obtain ⟨ht, hr⟩ := h.castReg hr
        obtain ⟨b, hb⟩ := evalMem_cast_cell f ht u
        rw [hb id s ha]
        cases b
        · exact mok_lift rok_stuck
        · exact mok_lift (rok_pure ⟨fun hn => absurd ha (hn a u k pt path rfl), .inr ⟨hr, _, _, _, rfl, _, _, _, _, ha⟩⟩)
  all_goals exact hplain (rok_operand_const f env _ fun _ h => by cases h)

/-- The value of a pointer to a part is an ordinary value, the address of a part of a register local in a slot
that is used as a register, or that of a part of a read-only copy in a slot that only `load`s read. -/
theorem part_slot {f : Func} {env : Env} (hinv : InvEnv f env) {id : InstId} {ty : TyId}
    {op : Op} {x : Val} (hb : partBase? op = some x) (h : InstOk f ⟨id, ty, op⟩) :
    ∀ m, OkR (SlotFrom f env id ∘ Prod.fst) ((evalMem f env ⟨id, ty, op⟩).run m) := by
  have hplain : OkR (Value.noCell · = true) (operand f env x) → ∀ m,
      OkR (SlotFrom f env id ∘ Prod.fst) ((evalMem f env ⟨id, ty, op⟩).run m) := fun hx m r hr => by
    have hv : ∀ v ∈ topVals op, OkR (Value.noCell · = true) (operand f env v) := by
      cases op <;> cases hb <;> simpa [topVals] using hx
    exact .inl (.inl (evalMem_cf f env _ (evalPure_cf f env _ hv) (evalLanes_cf f env _ hv)
      (fun _ _ e => by cases e; cases hb) (fun _ e => by cases hb.symm.trans e; exact hx) m r hr))
  cases x
  case inst a =>
    cases ha : env a with
    | none => exact hplain (by simp only [operand, ha]; exact rok_stuck)
    | some p =>
      obtain ⟨u, w⟩ := p
      rcases hinv a u w ha with (hw | ⟨hr, hw⟩) | ⟨hr, k, pt, path, rfl, _⟩
      · exact hplain (by simp only [operand, ha]; exact rok_pure hw)
      · refine fun m r hr' => .inl (.inr ⟨h.partRef hb hr, ?_⟩)
        cases op <;> cases hb
        · exact evalMem_field_ref f id ty _ hw ha m r hr'
        · exact evalMem_slicePart_ref f id ty _ hw ha m r hr'
      · have hr := h.partReg hb hr
        have hcell {p : List Nat} {x : MemM Value} (e : x = StateT.lift stuck ∨ x = StateT.lift (pure (.cell k pt p))) :
            ∀ m, OkR (SlotFrom f env id ∘ Prod.fst) (x.run m) := by
          rcases e with e | e <;> rw [e]
          · exact mok_lift rok_stuck
          · exact mok_lift (rok_pure (.inr ⟨hr, _, _, _, rfl, _, _, _, _, ha⟩))
        cases op <;> cases hb
        · exact hcell (evalMem_field_cell f id ty _ ha)
        · exact hcell (evalMem_slicePart_cell f id ty _ ha)
  all_goals exact hplain (rok_operand_const f env _ fun _ h => by cases h)

/-- What `evalMem` gives an instruction's slot. -/
theorem evalMem_slot {f : Func} {env : Env} (hinv : InvEnv f env) {i : Inst} (h : InstOk f i)
    (hl : ∀ p, i.op ≠ .load p) (hs : ∀ p v, i.op ≠ .store p v) (hf : ∀ v, partBase? i.op ≠ some v)
    (hc : ∀ s x, i.op = .bitcast s x → NoCellAt env x) :
    ∀ m, OkR (Slot f i.id ∘ Prod.fst) ((evalMem f env i).run m) := by
  by_cases hb : ∃ s x, i.op = .bitcast s x
  · obtain ⟨s, x, hb⟩ := hb
    obtain ⟨id, ty, op⟩ := i; simp only at hb; subst hb
    exact fun m r hr => (cast_slot hinv h m r hr).1 (hc s x rfl)
  · have hb : ∀ s x, i.op ≠ .bitcast s x := fun s x e => hb ⟨s, x, e⟩
    cases hm : asmOp i.op with
    | true =>
      -- `evalMem` has no assembly block.
      obtain ⟨id, ty, op⟩ := i
      cases op <;> first | (cases hm; done) | exact mok_lift rok_stuck
    | false =>
    have ho := operands_noCell hinv h hl hs hb hf hm
    exact fun m r hr => .inl (evalMem_cf _ _ _ (evalPure_cf _ _ _ ho) (evalLanes_cf _ _ _ ho)
      (fun s a e => absurd e (hb s a)) (fun a e => absurd e (hf a)) m r hr)

theorem rok_mapM {f : Func} {env : Env} :
    ∀ (l : List Val), (∀ v ∈ l, OkR (Value.noCell · = true) (operand f env v)) →
      OkR (fun vs => vs.all Value.noCell = true) (l.mapM (operand f env))
  | [], _ => rok_pure rfl
  | v :: l, h => by
    simp only [List.mapM_cons]
    apply rok_bind; intro a ha
    apply rok_bind; intro as has
    apply rok_pure
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨h v (by simp) a ha, rok_mapM l (fun w hw => h w (by simp [hw])) as has⟩

-- Every rule below is stated under the whole interface of a body monad, so that a client needs one
-- list of instances.
set_option linter.unusedSectionVars false

section OkMem
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M] [LoopMonad M]

theorem ok_liftMem {α : Type} {P : α → Prop} {x : MemM α} (h : ∀ m, OkR (P ∘ Prod.fst) (x.run m)) :
    Ok P (liftMem x : StateT Frame M α) :=
  fun _ => LoopMonad.returns_bind (LoopMonad.returns_mem h) fun _ ha => LoopMonad.returns_pure ha

/-- The results of a call are the callee's. -/
theorem ok_call {α : Type} {P : α → Prop} {x : M α} (h : Returns P x) : Ok P (StateT.lift x : StateT Frame M α) :=
  fun _ => LoopMonad.returns_bind h fun _ ha => LoopMonad.returns_pure ha

theorem ok_liftC {α : Type} {P : α → Prop} {x : Zig.CM Tgt Frame α}
    (h : letI : SpawnTargets Tgt := BodyMonad.targets M; Ok P x) : Ok P (liftC x : StateT Frame M α) :=
  fun fr => LoopMonad.returns_conc (h fr)

/-- A step of the OS model has no cell name in its value. -/
theorem ok_osRun {X α : Type} {enc : α → Value} (r : Result X) (step : X → M α) (h : ∀ a, (enc a).noCell = true) :
    Ok (Value.noCell · = true) (osRun enc r step : StateT Frame M Value) :=
  ok_bind fun x => ok_call <| by
    rw [map_eq_pure_bind]
    exact LoopMonad.returns_bind (LoopMonad.returns_true (step x)) fun a _ => LoopMonad.returns_pure (h a)

theorem ok_evalOs (w : ProgramEnv) (f : Func) (env : Env) (fn : OsFn) (args : List Val) :
    Ok (Value.noCell · = true) (evalOs w f env fn args : StateT Frame M Value) := by
  unfold evalOs
  dsimp only
  repeat' (first
    | exact ok_stuck
    | exact ok_osRun _ _ fun a => by first | rfl | (cases a <;> rfl)
    | split)

/-- A converted pointer is no cell name. -/
theorem mok_abiConv (c : AbiPtrConv) {v : Value} (hv : v.noCell = true) (m : Zig.Mem) :
    OkR ((Value.noCell · = true) ∘ Prod.fst) ((abiConv c v).run m) := by
  unfold abiConv
  split
  · exact mok_pure (P := (Value.noCell · = true)) hv m
  · refine mok_bind (P := (Value.noCell · = true)) (fun p => ?_) m
    dsimp only
    split
    · exact mok_bind (P := (Value.noCell · = true)) fun o => mok_pure (by cases o <;> rfl)
    · exact mok_bind (P := (Value.noCell · = true)) fun q => mok_pure rfl

theorem mok_abiConv? (c : Option AbiPtrConv) {v : Value} (hv : v.noCell = true) (m : Zig.Mem) :
    OkR ((Value.noCell · = true) ∘ Prod.fst) ((abiConv? c v).run m) := by
  cases c with
  | none => exact mok_pure (P := (Value.noCell · = true)) hv m
  | some c => exact mok_abiConv c hv m

/-- A call of a function on values without cell names has a value without them, if the oracle does. -/
theorem ok_callFn (c : Ctx M) (hcf : Oracle.CellFree c.call) (via : Option String) (name : String)
    {vs : List Value} (hvs : vs.all Value.noCell = true) :
    Ok (Value.noCell · = true) (callFn c via name vs : StateT Frame M Value) := by
  unfold callFn
  split
  · exact ok_call (hcf _ vs hvs)
  · rename_i a _
    have ha : ∀ (vs : List Value) (k : Nat), vs.all Value.noCell = true → ∀ m,
        OkR ((fun vs : List Value => vs.all Value.noCell = true) ∘ Prod.fst) ((abiArgs a k vs).run m) := by
      intro vs
      induction vs with
      | nil => exact fun _ _ m => mok_pure (P := fun vs : List Value => vs.all Value.noCell = true) rfl m
      | cons v vs ih =>
        intro k h m
        simp only [List.all_cons, Bool.and_eq_true] at h
        exact mok_bind' (mok_abiConv? _ h.1) (fun v hv => mok_bind' (ih _ h.2) fun vs hvs =>
          mok_pure (by simp only [List.all_cons, hv, hvs, Bool.and_self])) m
    exact ok_bind' (ok_liftMem (ha vs 0 hvs)) fun vs hvs => ok_bind' (ok_call (hcf _ vs hvs)) fun r hr =>
      ok_liftMem (mok_abiConv? _ hr)

/-- A direct call on operands without cell names has a value without them, if the oracle does. -/
theorem ok_callValue (c : Ctx M) (hcf : Oracle.CellFree c.call) {env : Env} (name : String) (worker : Option String)
    {args : Array Val} (ho : ∀ v ∈ args.toList, OkR (Value.noCell · = true) (operand c.func env v)) :
    Ok (Value.noCell · = true) (callValue c env name worker args : StateT Frame M Value) := by
  letI : SpawnTargets Tgt := BodyMonad.targets M
  unfold callValue
  split
  · exact ok_bind' (ok_lift (rok_mapM _ ho)) fun vs hvs => ok_callFn c hcf _ _ hvs
  · rename_i g io capture _ hargs
    refine ok_bind' (Q := fun o => ∀ t, o = some t → ∀ n vs,
      (BodyMonad.targets M : SpawnTargets Tgt).task t = some (n, vs) → vs.all Value.noCell = true)
      (ok_liftC (ok_bind fun _ => ok_bind' (ok_callMC (mok_lift ?_)) fun t ht => ok_bind fun _ =>
        ok_groupAsyncStep _ _ ht)) fun o hq => ?_
    · exact rok_bind fun v hv => rok_spawnTarget _ _ _ (ho capture (by simp [hargs]) v hv)
    · split
      · rename_i t
        split
        · rename_i n vs ht
          exact ok_bind fun _ => ok_pure rfl
        · exact ok_stuck
      · exact ok_pure rfl
  · rename_i io capture _ hargs
    refine ok_bind' (Q := fun a : (String × List Value) × Option Value =>
      a.1.2.all Value.noCell = true ∧ ∀ v, a.2 = some v → v.noCell = true)
      (ok_liftC (ok_bind fun _ => ok_bind' (Q := fun a : String × List Value => a.2.all Value.noCell = true)
        (ok_callMC (mok_lift (rok_bind fun v hv => rok_captured _ (ho capture (by simp [hargs]) v hv)))) fun _ ha =>
        ok_bind' (ok_futureAsyncStep _ _ _) fun _ hq => ok_pure ⟨ha, hq⟩)) fun a ha => ?_
    split
    · next hv => exact ok_pure (ha.2 _ hv)
    · exact ok_bind' (ok_call (hcf _ _ ha.1)) fun r hr => ok_pure (by
        simp only [futureVal, Value.noCell, Bool.true_and, Bool.and_true]; exact hr)
  · exact ok_liftC (evalBound_cf _ _ _ _ _ _)
  · exact ok_evalOs _ _ _ _ _

/-- So has a call through a function pointer. -/
theorem ok_callPtr (c : Ctx M) (hcf : Oracle.CellFree c.call) {env : Env} (callee : Val)
    {args : Array Val} (ho : ∀ v ∈ args.toList, OkR (Value.noCell · = true) (operand c.func env v)) :
    Ok (Value.noCell · = true) (callPtr c env callee args : StateT Frame M Value) :=
  ok_bind fun _ => ok_bind' (ok_lift (rok_mapM _ ho)) fun vs hvs => ok_bind fun callee => by
    cases callee with
    | fn name => exact ok_callFn c hcf _ _ hvs
    | env tn => exact ok_call (hcf tn _ (by simpa only [List.all_cons, Value.noCell, Bool.true_and] using hvs))

/-- The new value of an assembly block's output is a pointer, or made of its bits. -/
theorem rok_asmNew (f : Func) (o : AsmSlot Value) (old : Option Value) (x : BitVec 128) :
    OkR (Value.noCell · = true) (asmNew (asmOps f) o old x) := by
  unfold asmNew
  split
  · exact rok_pure rfl
  · simp only [asmOps, asmDict?]
    split
    · rename_i d hd
      split at hd
      · cases hd
      · exact rok_pure (noCell_partWise.ofBits_packedOf _ _ _ _ hd _)
    · exact rok_stuck

theorem rok_mapM_all {α : Type} {P : Value → Prop} {g : α → Result Value} (h : ∀ a, OkR P (g a)) :
    ∀ l : List α, OkR (fun vs => ∀ v ∈ vs, P v) (l.mapM g)
  | [] => rok_pure (by simp)
  | a :: l => by
    simp only [List.mapM_cons]
    exact rok_bind fun v hv => rok_bind fun vs hvs => rok_pure
      (List.forall_mem_cons.2 ⟨h a v hv, rok_mapM_all h l vs hvs⟩)

/-- An assembly block's value has no cell name. -/
theorem mok_evalAsm (run : AsmRun) (f : Func) (env : Env) (cells : InstId → Option Value) (i : Inst) :
    ∀ m, OkR ((fun r : Value × List Value => r.1.noCell = true) ∘ Prod.fst) ((evalAsm run f env cells i).run m) := by
  have hstuck : ∀ m, OkR ((fun r : Value × List Value => r.1.noCell = true) ∘ Prod.fst)
      ((asmStuck : MemM (Value × List Value)).run m) := mok_lift rok_stuck
  have hfin : ∀ outs olds writes r m,
      OkR ((fun r : Value × List Value => r.1.noCell = true) ∘ Prod.fst) ((asmFinish (asmOps f) outs olds writes r).run m) := by
    intro outs olds writes r
    unfold asmFinish
    split
    · refine mok_bind fun _ => mok_bind_lift (rok_mapM_all (fun _ => rok_asmNew f _ _ _) _) fun news hn =>
        mok_bind fun _ => mok_pure ?_
      cases hr : (outs.zip news).find? (·.1.place.isResult) with
      | none => rfl
      | some p => exact hn p.2 (List.of_mem_zip (List.mem_of_find?_eq_some hr)).2
    · exact hstuck
  unfold evalAsm
  split
  · refine mok_bind fun _ => mok_bind fun _ => ?_
    split
    · exact mok_bind fun _ => mok_bind fun _ => mok_bind fun _ => mok_bind fun _ => mok_bind fun _ =>
        mok_bind fun _ => mok_bind fun _ => hfin _ _ _ _
    · exact hstuck
  · exact hstuck

/-- So has its step on the frame. -/
theorem ok_asmStep (run : AsmRun) (f : Func) (env : Env) (i : Inst) :
    Ok (Value.noCell · = true) (asmStep run f env i : StateT Frame M Value) := by
  unfold asmStep
  split
  · letI : SpawnTargets Tgt := BodyMonad.targets M
    exact ok_liftC (ok_bind fun _ => ok_pure rfl)
  split
  · exact ok_bind fun fr => ok_bind' (Q := fun r : Value × List Value => r.1.noCell = true)
      (ok_liftMem (mok_evalAsm run f env fr.cells i)) fun r hr => ok_bind fun _ => ok_pure hr
  · exact ok_stuck

/-- A step on the program's device gives no cell name. -/
theorem envStep?_cf {w : ProgramEnv} {f : Func} {env : Env} {i : Inst} {s : EnvStep} (h : envStep? w f env i = some s) :
    ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) (s.mem.run m) := by
  have hstuck : ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((StateT.lift stuck : MemM Value).run m) :=
    mok_lift rok_stuck
  have hmap : ∀ {α : Type} (enc : α → Value) (x : MemM α), (∀ a, (enc a).noCell = true) →
      ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((enc <$> x).run m) := fun enc x he => by
    rw [map_eq_pure_bind]
    exact mok_bind fun a => mok_pure (he a)
  have hload : ∀ d g rt a q, ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((deviceLoad d g rt a q).run m) := by
    intro d g rt a q
    unfold deviceLoad
    split
    · exact hmap _ _ fun _ => rfl
    · exact hstuck
  have hproj : ∀ d q k, ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((deviceProject d q k).run m) :=
    fun d q k => hmap _ _ fun _ => rfl
  have hstep : ∀ {p : Val} {mk : MemM Value → EnvStep} {step}, deviceStep? w f env p mk step = some s →
      (∀ x, (mk x).mem = x) →
      (∀ d g t q a, ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((step d g t q a).run m)) →
      ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) (s.mem.run m) := by
    intro p mk step h hmk hs
    obtain ⟨_, _, _, _, rfl⟩ := deviceStep?_some h
    rw [hmk]
    exact mok_bind fun q => hs _ _ _ _ _
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [envStep?, reduceCtorEq] at h
  case load => exact hstep h (fun _ => rfl) fun _ _ _ _ _ => hload _ _ _ _ _
  case store =>
    refine hstep h (fun _ => rfl) fun _ _ _ _ _ => ?_
    split
    · exact mok_bind fun _ => mok_bind fun _ => mok_pure rfl
    · exact hstuck
  case ptrElemVal =>
    refine hstep h (fun _ => rfl) fun _ _ _ _ _ => mok_bind fun _ => ?_
    split
    · exact mok_bind fun _ => hload _ _ _ _ _
    · exact hstuck
  case fieldPtr =>
    refine hstep h (fun _ => rfl) fun _ _ _ _ _ => ?_
    split
    · exact hproj _ _ _
    · exact hstuck
  case ptrAdd =>
    refine hstep h (fun _ => rfl) fun _ _ _ _ _ => mok_bind fun _ => ?_
    split
    · exact hproj _ _ _
    · exact hstuck
  case elemPtr =>
    split at h
    · cases h
    refine hstep h (fun _ => rfl) fun _ _ _ _ _ => mok_bind fun _ => mok_bind fun _ => ?_
    split
    · exact hproj _ _ _
    · exact hstuck
  case asm =>
    split at h
    · split at h
      · cases h
        show ∀ m, OkR ((Value.noCell · = true) ∘ Prod.fst) ((deviceAsm _ _ _ _ _ _ _).run m)
        unfold deviceAsm
        refine mok_bind fun _ => ?_
        split
        · exact mok_bind fun _ => mok_pure rfl
        · split
          · exact hmap _ _ fun _ => rfl
          · exact hstuck
      · cases h
    · cases h

/-- An instruction with a step on the program's device has a value without cell names. -/
theorem ok_onEnv {w : ProgramEnv} {f : Func} {env : Env} {i : Inst} {P : Value → Prop} {other : StateT Frame M Value}
    (hP : ∀ v, v.noCell = true → P v) (h : Ok P other) : Ok P (onEnv w f env i other) := by
  unfold onEnv
  split
  · rename_i s hs
    refine ok_mono ?_ hP
    have := envStep?_cf hs
    cases s
    · exact ok_call (LoopMonad.returns_shared this)
    · exact ok_liftMem this
  · exact h

/-- What `evalStep` gives an instruction's slot. -/
theorem evalStep_slot {w : ProgramEnv} {f : Func} {env : Env} (hinv : InvEnv f env) {i : Inst} (h : InstOk f i)
    (hl : ∀ p, i.op ≠ .load p) (hs : ∀ p v, i.op ≠ .store p v) (hf : ∀ v, partBase? i.op ≠ some v)
    (hc : ∀ s x, i.op = .bitcast s x → NoCellAt env x) :
    Ok (Slot f i.id) (evalStep w f env i : StateT Frame M Value) := by
  unfold evalStep
  split
  · letI : SpawnTargets Tgt := BodyMonad.targets M
    exact ok_liftC (ok_mono (evalAtomic_cf f env i) fun _ hv => Or.inl hv)
  · refine ok_onEnv (fun _ hv => Or.inl hv) ?_
    split
    · exact ok_mono (ok_asmStep w.asm f env i) fun _ hv => Or.inl hv
    · exact ok_liftMem (evalMem_slot hinv h hl hs hf hc)

/-- `evalStep_slot` for every operation that has no arm of `execInst`, pointers to a part included. -/
theorem evalStep_slotFrom {w : ProgramEnv} {f : Func} {env : Env} (hinv : InvEnv f env) {i : Inst} (h : InstOk f i)
    (hl : ∀ p, i.op ≠ .load p) (hs : ∀ p v, i.op ≠ .store p v) :
    Ok (SlotFrom f env i.id) (evalStep w f env i : StateT Frame M Value) := by
  by_cases hf : ∃ x, partBase? i.op = some x
  · obtain ⟨x, hf⟩ := hf
    obtain ⟨id, ty, op⟩ := i
    have hm := ok_onEnv (w := w) (f := f) (env := env) (i := ⟨id, ty, op⟩) (fun _ hv => .inl (.inl hv))
      (ok_liftMem (M := M) (part_slot hinv hf h))
    cases op <;> cases hf <;> exact hm
  by_cases hb : ∃ s x, i.op = .bitcast s x
  · obtain ⟨s, x, hb⟩ := hb
    obtain ⟨id, ty, op⟩ := i; simp only at hb; subst hb
    exact ok_onEnv (w := w) (f := f) (env := env) (i := ⟨id, ty, .bitcast s x⟩) (fun _ hv => .inl (.inl hv))
      (ok_liftMem (M := M) fun m r hr => (cast_slot hinv h m r hr).2)
  · exact ok_mono (evalStep_slot hinv h hl hs (fun x e => hf ⟨x, e⟩) fun s x e => absurd ⟨s, x, e⟩ hb) fun _ hv => .inl hv

theorem evalStep_slotOk {w : ProgramEnv} {f : Func} {env : Env} (hinv : InvEnv f env) {i : Inst} (h : InstOk f i)
    (hl : ∀ p, i.op ≠ .load p) (hs : ∀ p v, i.op ≠ .store p v) :
    Ok (SlotOk f i.id) (evalStep w f env i : StateT Frame M Value) :=
  ok_mono (evalStep_slotFrom hinv h hl hs) fun _ hv => hv.slotOk hinv

end OkMem

theorem rok_cellRead (f : Func) (t : TyId) (v : Option Value) (path : List Nat) :
    OkR (Value.noCell · = true) (cellRead f t v path) := by
  unfold cellRead
  split
  · split
    · exact rok_pure (noCell_of_valOk _ _ ‹_›)
    · split
      · exact rok_pure (noCell_of_valOk _ _ ‹_›)
      · split
        · exact rok_throw
        · exact rok_stuck
  · exact rok_stuck

/-- A renamed value is a function's name only if the value is. -/
theorem renVal_not_func {ρ : InstId → InstId} {v : Val} (h : ∀ n r s, v ≠ .func n r s) :
    ∀ n r s, renVal ρ v ≠ .func n r s := by
  cases v <;> simp_all [renVal]

/-- `execInst`'s last arm: every operation without an arm of its own is `evalStep`'s. -/
theorem execInst_default {M : Type → Type} {Tgt : Type} [Monad M] [∀ α, Lean.Order.CCPO (M α)]
    [Lean.Order.MonoBind M] [BodyMonad M Tgt] {c : Ctx M} {id : InstId} {ty : TyId} {op : Op}
    {rest : List Inst} {env : Env}
    (h1 : ∀ index, op ≠ .arg index) (h2 : ∀ b, op ≠ .block b) (h3 : ∀ b, op ≠ .loop b)
    (h4 : ∀ t v, op ≠ .br t v) (h5 : ∀ t, op ≠ .«repeat» t) (h6 : ∀ v, op ≠ .ret v)
    (h7 : op ≠ .unreach) (h8 : op ≠ .trap) (h9 : ∀ v t e, op ≠ .condBr v t e)
    (h10 : ∀ v cs e, op ≠ .switchBr v cs e) (h11 : op ≠ .alloc) (h12 : ∀ p, op ≠ .load p)
    (h13 : ∀ p v, op ≠ .store p v) (h14 : ∀ v args, op ≠ .call v args)
    (h15 : ∀ n, op ≠ .line n) (h16 : ∀ n v, op ≠ .dbg n v) (h17 : ∀ v b, op ≠ .«try» v b)
    (h18 : ∀ k idx, op ≠ .sliceElemVal (.inst k) idx) (h19 : ∀ p, op ≠ .retLoad p)
    (h20 : ∀ p b, op ≠ .tryPtr p b) (h21 : ∀ v cs e, op ≠ .loopSwitchBr v cs e)
    (h22 : ∀ t v, op ≠ .switchDispatch t v) :
    execInst c ⟨id, ty, op⟩ rest env =
      evalStep c.prog.toProgramEnv c.func env ⟨id, ty, op⟩ >>= fun v => execBody c rest (env.set id ty v) := by
  cases op
  case sliceElemVal sv idx =>
    cases sv <;> first | exact (h18 _ _ rfl).elim | (rw [execInst] <;> rfl)
  all_goals first
    | exact (h1 _ rfl).elim | exact (h2 _ rfl).elim | exact (h3 _ rfl).elim
    | exact (h4 _ _ rfl).elim | exact (h5 _ rfl).elim | exact (h6 _ rfl).elim | exact (h7 rfl).elim
    | exact (h8 rfl).elim | exact (h9 _ _ _ rfl).elim | exact (h10 _ _ _ rfl).elim
    | exact (h11 rfl).elim | exact (h12 _ rfl).elim | exact (h13 _ _ rfl).elim
    | exact (h14 _ _ rfl).elim | exact (h15 _ rfl).elim | exact (h16 _ _ rfl).elim | exact (h17 _ _ rfl).elim
    | exact (h19 _ rfl).elim | exact (h20 _ _ rfl).elim | exact (h21 _ _ _ rfl).elim
    | exact (h22 _ _ rfl).elim
    | (rw [execInst] <;> rfl)

section Held
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M] [LoopMonad M]

/-- What an `alloc` binds is a value without a cell name, or the address of a read-only copy. -/
theorem slot_allocVal? {f : Func} {slots : List (InstId × Zig.Ptr)} {i : Inst} {v : Value}
    (h : allocVal? f slots i = some v) : Slot f i.id v := by
  unfold allocVal? at h
  split at h
  · cases h; exact .inr ⟨.inl ⟨_, ‹_›⟩, trivial⟩
  · obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inl rfl

/-- What a store gives a read-only copy (`Env.hold`) is its address, in its slot. -/
theorem ok_held {f : Func} {env : Env} (hinv : InvEnv f env) (x : StateT Frame M Value) (pv : Val × Val) :
    Ok (Held f pv.1) (do
      match ← liftR (operand f env pv.1) with
      | .cell k pt path => do
        let x ← liftR (cellVal f env pv.2)
        let w ← liftR (cellWrite f pt ((← get).cells k) x path)
        modify (·.setCell k w)
        pure none
      | .refNew => some <$> liftR (refStore f env pv.1 pv.2)
      | _ => do let _ ← x; pure none : StateT Frame M (Option Value)) := by
  refine ok_bind' (ok_lift fun w hw => operand_inv hinv pv.1 hw) fun w hw => ?_
  split
  · exact ok_bind fun _ => ok_bind fun _ => ok_bind fun _ => ok_bind fun _ => ok_pure nofun
  · rw [← bind_pure_comp]
    have ha : ∃ a, pv.1 = .inst a ∧ RefAt f a := by
      rcases hw with (h | ⟨_, h⟩) | ⟨_, h⟩
      · simp [Value.noCell] at h
      · exact h
      · simp at h
    exact ok_bind' (ok_lift (rok_refStore _ _ _ _)) fun w hw => ok_pure fun _ e => by
      cases e; exact ⟨hw, ha⟩
  · exact ok_bind fun _ => ok_pure nofun

end Held

/-- A load from a read-only copy gives the value it holds. -/
theorem rok_refLoad {t ty : TyId} {v : Value} {P Q : Prop}
    (h : ((Value.ref t v).noCell = true ∨ (IsRef (.ref t v) ∧ P)) ∨ Q) (hQ : Q → False) :
    OkR (Value.noCell · = true) (if t = ty then pure v else stuck : Result Value) := by
  split
  · rcases h with (h | h) | h
    · simp [Value.noCell] at h
    · exact rok_pure h.1
    · exact (hQ h).elim
  · exact rok_stuck

/-- An item of a view without cell names has none. -/
theorem rok_index {items : Array Value} (h : items.all Value.noCell = true) (j : BitVec 64) :
    OkR (Value.noCell · = true) (Zig.index items j) := by
  unfold Zig.index
  split
  · exact rok_pure (Array.all_eq_true'.mp h _ (Array.getElem_mem _))
  · exact rok_throw

/-- Does the instruction ask the oracle? A call of a panic handler throws. -/
def asks (i : Inst) : Bool :=
  match i.op with
  | .call (.func name _ _) _ => (panicOf? name).isNone
  | .call .. => true
  | _ => false

/-- No call of the run has a value with a cell's name: the oracle has none, or the function does not ask it. -/
def CallsFree {M : Type → Type} {Tgt : Type} [Monad M] [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M]
    [BodyMonad M Tgt] [LoopMonad M] (c : Ctx M) : Prop :=
  Oracle.CellFree c.call ∨ cntBody asks c.func.body.toList = 0

theorem CallsFree.oracle {M : Type → Type} {Tgt : Type} [Monad M] [∀ α, Lean.Order.CCPO (M α)]
    [Lean.Order.MonoBind M] [BodyMonad M Tgt] [LoopMonad M] {c : Ctx M} (h : CallsFree c) {id : InstId} {ty : TyId}
    {callee : Val} {args : Array Val} (hi : InstOk c.func ⟨id, ty, .call callee args⟩)
    (ha : asks ⟨id, ty, .call callee args⟩ = true) : Oracle.CellFree c.call :=
  h.elim _root_.id fun h => by rw [hi.head h] at ha; cases ha

/-- A call through a pointer asks the oracle. -/
theorem asks_ptr {id : InstId} {ty : TyId} {callee : Val} {args : Array Val} (h : ∀ n r s, callee ≠ .func n r s) :
    asks ⟨id, ty, .call callee args⟩ = true := by
  cases callee <;> first | rfl | exact absurd rfl (h _ _ _)

section Flow
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M] [LoopMonad M]

variable {c : Ctx M} (hcf : CallsFree c) (hargs : c.args.all Value.noCell = true)
  (hview : ∀ k items, c.view k = some items → items.all Value.noCell = true)
include hcf hargs hview

/-- A run never moves a register local's cell or a read-only copy's address out of its slots: every
exit's value holds neither. -/
theorem execBody_flow : ∀ l env, InvEnv c.func env → BodyOk c.func l → Ok exitFree (execBody c l env) := by
  apply execBody.induct c
    (motive2 := fun i rest env => InvEnv c.func env → BodyOk c.func (i :: rest) →
      Ok exitFree (execInst c i rest env))
    (motive4 := fun x cs el env => InvEnv c.func env →
      CasesOk c.func cs ∧ BodyOk c.func el.toList →
      Ok exitFree (execSwitch c x cs el env))
    (motive5 := fun id body env => InvEnv c.func env → BodyOk c.func body.toList →
      Ok (fun e => Exit.again id e = false ∧ exitFree e) (execLoop c id body env))
    (motive3 := fun id cs el env => InvEnv c.func env →
      CasesOk c.func cs.toList ∧ BodyOk c.func el.toList →
      Ok (fun e => Exit.again id e = false ∧ exitFree e) (execDispatch c id cs el env))
  case case1 => intro env _ _; simp only [execBody]; exact ok_stuck
  case case2 => intro i rest env ih hinv hreg; simp only [execBody]; exact ih hinv hreg
  case case33 =>
    intro x el env ih hinv hreg
    simp only [execSwitch]
    exact ih hinv hreg.2
  case case34 =>
    intro x sc more el env ihb ihm hinv hreg
    simp only [execSwitch]
    apply ok_bind; intro b
    apply ok_ite
    · exact ihb hinv hreg.1.cons.1
    · exact ihm hinv ⟨hreg.1.cons.2, hreg.2⟩
  case case35 =>
    intro id body env ih hinv hreg
    simp only [execLoop]
    refine ok_loop (ok_iteration c (ok_mono (ih hinv hreg) ?_))
    intro e he
    cases e <;> simp_all [exitFree, Exit.again]
  case case32 =>
    intro id cs el env ih hinv hreg
    simp only [execDispatch]
    refine ok_loop (ok_iteration c (ok_mono (P := exitFree) (ok_bind fun fr => ?_) ?_))
    · split
      · exact ih _ hinv hreg
      · exact ok_stuck
    · intro e he
      cases e <;> simp_all [exitFree, Exit.again]
  case case28 =>
    intro i rest env v cs el hop ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    exact ok_bind fun _ => ok_bind fun _ =>
      ok_mono (ih hinv ((BodyOk.cons hreg).1.switchBr (.inr rfl))) fun e he => he.2
  case case29 =>
    intro i rest env t v hop _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    exact ok_bind fun _ => ok_bind fun _ => ok_pure trivial
  case case3 =>
    intro i rest env index hop v hv ih hinv hreg
    have hc : v.noCell = true := List.all_eq_true.mp hargs v (List.mem_of_getElem? hv)
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, hv]
    exact ih (hinv.set _ _ hc) (BodyOk.cons hreg).2
  case case4 =>
    intro i rest env index hop hv _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, hv]; exact ok_stuck
  case case5 =>
    intro i rest env body hop ihb ihr hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨h1, h2⟩ := BodyOk.cons hreg
    simp only [execInst]
    refine ok_bind' (ihb hinv h1.block) fun e he => ?_
    split
    · rename_i t v
      split
      · subst_vars; exact ihr _ _ rfl (hinv.set _ _ he) h2
      · exact ok_pure he
    · exact ok_pure he
  case case6 =>
    intro i rest env body hop ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨h1, _⟩ := BodyOk.cons hreg
    simp only [execInst]
    exact ok_mono (ih hinv h1.loop) fun e he => he.2
  case case7 =>
    intro i rest env t v hop hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have ho := operands_noCell hinv (BodyOk.cons hreg).1 (by simp) (by simp) (by simp) (by simp) rfl
    simp only [execInst]
    exact ok_bind' (ok_lift (ho v (by simp [topVals]))) fun x hx => ok_pure hx
  case case8 =>
    intro i rest env t hop _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]; exact ok_pure trivial
  case case9 =>
    intro i rest env v hop hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have ho := operands_noCell hinv (BodyOk.cons hreg).1 (by simp) (by simp) (by simp) (by simp) rfl
    simp only [execInst]
    exact ok_bind' (ok_lift (ho v (by simp [topVals]))) fun x hx => ok_pure hx
  case case10 =>
    intro i rest env hop _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]; exact ok_throw
  case case11 =>
    intro i rest env hop _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]; exact ok_throw
  case case12 =>
    intro i rest env cv th el hop iht ihe hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨h1, _⟩ := BodyOk.cons hreg
    simp only [execInst]
    exact ok_bind fun _ => ok_bind fun _ => ok_ite (iht hinv h1.condBr.1) (ihe hinv h1.condBr.2)
  case case13 =>
    intro i rest env v cs el hop ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨h1, _⟩ := BodyOk.cons hreg
    simp only [execInst]
    exact ok_bind fun x => ih x hinv (h1.switchBr (.inl rfl))
  case case14 =>
    intro i rest env hop hr ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, hr, ite_true]
    exact ok_bind fun _ => ih (hinv.setReg hr (BodyOk.cons hreg).1) (BodyOk.cons hreg).2
  case case15 =>
    intro i rest env hop hr v hv ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, hr, Bool.false_eq_true, ite_false, hv]
    exact ih (hinv.setSlot _ _ (.inl (slot_allocVal? hv))) (BodyOk.cons hreg).2
  case case16 =>
    intro i rest env hop hr hv _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, hr, Bool.false_eq_true, ite_false, hv]
    exact ok_stuck
  case case17 =>
    intro i rest env p hop ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    refine ok_bind' (Q := (Value.noCell · = true)) ?_ fun v hv => ih v (hinv.set _ _ hv) (BodyOk.cons hreg).2
    refine ok_bind' (ok_lift fun w hw => operand_inv hinv p hw) fun w hw => ?_
    split
    · exact ok_bind fun _ => ok_lift (rok_cellRead _ _ _ _)
    · exact ok_lift (rok_refLoad hw (by rintro ⟨_, _, _, h⟩; cases h))
    · exact ok_onEnv (fun _ hv => hv) (ok_liftMem (evalMem_cf _ _ _ rok_stuck rok_stuck nofun nofun))
  case case18 =>
    intro i rest env p v hop ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    exact ok_bind' (ok_held hinv _ (p, v)) fun held hh =>
      ih held ((hinv.hold hh).set _ _ rfl) (BodyOk.cons hreg).2
  case case19 =>
    intro i rest env name nr sp args hop e he _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, he]; exact ok_throw
  case case20 =>
    intro i rest env name nr sp args hop hn ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have ho := operands_noCell hinv (BodyOk.cons hreg).1 (by simp) (by simp) (by simp) (by simp) rfl
    simp only [execInst, hn]
    exact ok_bind' (ok_callValue c (hcf.oracle (BodyOk.cons hreg).1 (by simp [asks, hn])) name _ fun v hv => ho v (List.mem_cons_of_mem _ hv))
      fun v hv => ih v (hinv.set _ _ hv) (BodyOk.cons hreg).2
  case case30 =>
    intro i rest env callee args hnf hop ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have ho := operands_noCell hinv (BodyOk.cons hreg).1 (by simp) (by simp) (by simp) (by simp) rfl
    rw [execInst_call hnf]
    exact ok_bind' (ok_callPtr c (hcf.oracle (BodyOk.cons hreg).1 (asks_ptr hnf)) callee fun v hv => ho v (List.mem_cons_of_mem _ hv))
      fun v hv => ih v (hinv.set _ _ hv) (BodyOk.cons hreg).2
  case case21 =>
    intro i rest env n hop ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]; exact ih hinv (BodyOk.cons hreg).2
  case case22 =>
    intro i rest env n v hop ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]; exact ih hinv (BodyOk.cons hreg).2
  case case23 =>
    intro i rest env v eb hop ihr ihe hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨h1, h2⟩ := BodyOk.cons hreg
    have ho := operands_noCell hinv h1 (by simp) (by simp) (by simp) (by simp) rfl
    simp only [execInst]
    refine ok_bind' (Q := (Value.noCell · = true)) (ok_lift ?_) fun w hw => ?_
    · unfold errUnionOperand
      split
      · exact ho v (by simp [topVals])
      · exact rok_stuck
    · split
      · exact ihr _ (hinv.set _ _ hw) h2
      · exact ihe hinv h1.try
      · exact ok_stuck
  case case24 =>
    intro i rest env k idx hop items hv ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, hv]
    refine ok_bind fun a => ok_bind fun j => ?_
    split
    · exact ok_bind' (ok_lift (rok_index (hview k items hv) j)) fun v hv =>
        ih v (hinv.set _ _ hv) (BodyOk.cons hreg).2
    · exact ok_stuck
  case case25 =>
    intro i rest env k idx hop hv ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have ho := operands_noCell hinv (BodyOk.cons hreg).1 (by simp) (by simp) (by simp) (by simp) rfl
    simp only [execInst, hv]
    exact ok_bind' (ok_liftMem (evalMem_cf _ _ _ (evalPure_cf _ _ _ ho) (evalLanes_cf _ _ _ ho) nofun nofun))
      fun v hv => ih v (hinv.set _ _ hv) (BodyOk.cons hreg).2
  case case26 =>
    intro i rest env p hop _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, retLoadVal]
    refine ok_bind' (Q := (Value.noCell · = true)) ?_ fun v hv => ok_pure hv
    cases (operandTy env p).bind (retLoadTy? c.func) with
    | none =>
      cases hu : (operandTy env p).bind (retUnit? c.func) with
      | none => exact ok_stuck
      | some v => exact ok_pure (noCell_partWise.retUnit_ok hu)
    | some t =>
      refine ok_bind fun w => ?_
      split
      · exact ok_bind fun _ => ok_lift (rok_cellRead _ _ _ _)
      · exact ok_liftMem (evalMem_cf _ _ _ rok_stuck rok_stuck nofun nofun)
  case case27 =>
    intro i rest env p eb hop ihr ihe hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨h1, h2⟩ := BodyOk.cons hreg
    simp only [execInst]
    refine ok_bind' (Q := (Value.noCell · = true)) (ok_liftMem (evalMem_cf _ _ _ rok_stuck rok_stuck nofun nofun))
      fun w hw => ?_
    split
    · exact ihr _ (hinv.set _ _ hw) h2
    · exact ihe hinv h1.tryPtr
    · exact ok_stuck
  case case31 =>
    intro i rest env h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 ih hinv
      hreg
    obtain ⟨id, ty, op⟩ := i
    rw [execInst_default (fun index e => h1 index e) (fun b e => h2 b e) (fun b e => h3 b e)
      (fun t v e => h4 t v e) (fun t e => h5 t e) (fun v e => h6 v e) (fun e => h7 e) (fun e => h8 e)
      (fun v t el e => h9 v t el e) (fun v cs el e => h10 v cs el e) (fun e => h11 e)
      (fun p e => h12 p e) (fun p v e => h13 p v e) (fun v a e => h23 v a e)
      (fun n e => h15 n e) (fun n v e => h16 n v e) (fun v b e => h17 v b e)
      (fun k idx e => h18 k idx e) (fun p e => h19 p e) (fun p b e => h20 p b e)
      (fun v cs el e => h21 v cs el e) (fun t v e => h22 t v e)]
    exact ok_bind' (evalStep_slotOk hinv (BodyOk.cons hreg).1 (fun p e => h12 p e)
      fun p v e => h13 p v e) fun v hv => ih v (hinv.setSlot _ _ hv) (BodyOk.cons hreg).2

end Flow

/-- The context of the renamed run. Everything it reads besides the body and the IDs of the stack
blocks is the original function's (`SemRewrite`'s `_withBody` lemmas). -/
abbrev renCtx {M : Type → Type} (ρ : InstId → InstId) (c : Ctx M) : Ctx M :=
  { c with func := renFunc ρ c.func, slots := c.slots.map (renSlot ρ) }

/-- The renamed `alloc` binds the address of the original one. -/
theorem allocVal?_ren {ρ : InstId → InstId} (hρ : Inj ρ) (f : Func) (slots : List (InstId × Zig.Ptr))
    (id : InstId) (ty : TyId) :
    allocVal? (renFunc ρ f) (slots.map (renSlot ρ)) ⟨ρ id, ty, .alloc⟩ = allocVal? f slots ⟨id, ty, .alloc⟩ := by
  simp only [allocVal?, copyAlloc_ren hρ, lookup_renSlot hρ]

/-! ## Operands of the renamed run -/

theorem rok_of_run {α : Type} {P : α → Prop} {x : Result α} {a : α} (hx : x.run = some (.ok a))
    (h : P a) : OkR P x := fun b hb => by rw [hx] at hb; cases hb; exact h

theorem map_renV_of_rok {ρ : InstId → InstId} {x : Result Value} (h : OkR (fun v => renV ρ v = v) x) :
    renV ρ <$> x = x := by
  apply ExceptT.ext
  rw [ExceptT.run_map]
  cases hx : x.run with
  | none => rfl
  | some e =>
    cases e with
    | error _ => rfl
    | ok a =>
      show some (Except.ok (renV ρ a)) = some (Except.ok a)
      rw [h a hx]

/-- `renVals` renames the cell names of every operand's value. -/
theorem operand_renVals (ρ : InstId → InstId) (f : Func) (env : Env) (v : Val) :
    operand f (renVals ρ env) v = renV ρ <$> operand f env v := by
  cases v
  case inst j =>
    simp only [operand, renVals]
    cases env j with
    | none => rfl
    | some p => rfl
  all_goals
    symm
    exact map_renV_of_rok fun w hw =>
      renV_of_noCell ρ (rok_operand_const f env _ (by intro _ h; cases h) w hw)

theorem agree_of_reg {ρ : InstId → InstId} (hρ : Inj ρ) {f : Func} {env : Env} (hinv : InvEnv f env)
    (v : Val) (hc : NoCellAt env v) : Agree ρ f (renEnv ρ env) env v :=
  ⟨by rw [operand_ren hρ, operand_same ρ hinv v hc], operandTy_ren hρ env v⟩

theorem agree_of_clear {ρ : InstId → InstId} (hρ : Inj ρ) {f : Func} {env : Env} (hinv : InvEnv f env)
    (v : Val) (hc : ∀ a, Taken f a → clearOf a v = true) : Agree ρ f (renEnv ρ env) env v :=
  agree_of_reg hρ hinv v (.of_clear hinv fun a ha => hc a (.inl ha))

theorem cellVal_ren {ρ : InstId → InstId} (hρ : Inj ρ) {f : Func} {env : Env} (hinv : InvEnv f env)
    (v : Val) (hc : ∀ a, Taken f a → clearOf a v = true) :
    cellVal f (renEnv ρ env) (renVal ρ v) = cellVal f env v := by
  have h := (agree_of_clear hρ hinv v hc).1
  cases v
  case undef t => rfl
  all_goals exact congrArg (some <$> ·) h

theorem renEnv_hold {ρ : InstId → InstId} (hρ : Inj ρ) {f : Func} {env : Env} {p : Val}
    {held : Option Value} (hv : Held f p held) :
    (renEnv ρ env).hold (renVal ρ p) held = renEnv ρ (env.hold p held) := by
  cases held with
  | none => rfl
  | some w =>
    cases p with
    | inst a =>
      funext x
      simp only [renVal, Env.hold, renEnv_apply hρ]
      by_cases h : ∃ i, ρ i = x
      · obtain ⟨i, rfl⟩ := h
        rw [renEnv_apply hρ, renEnv_apply hρ]
        by_cases hi : i = a
        · subst hi
          cases env i <;> simp [renV_of_isRef ρ (hv w rfl).1]
        · have : ρ i ≠ ρ a := fun e => hi (hρ _ _ e)
          simp only [hi, this, ↓reduceIte]
      · have hx : x ≠ ρ a := fun e => h ⟨a, e.symm⟩
        simp only [hx, ↓reduceIte, renEnv, dif_neg h]
    | _ => rfl

theorem renEnv_set_cf {ρ : InstId → InstId} (hρ : Inj ρ) {env : Env} {j : InstId} {t : TyId} {v : Value}
    (hv : v.noCell = true) : (renEnv ρ env).set (ρ j) t v = renEnv ρ (env.set j t v) := by
  rw [renEnv_set hρ, renV_of_noCell ρ hv]

theorem renEnv_set_slot {ρ : InstId → InstId} (hρ : Inj ρ) {f : Func} {env : Env} {j : InstId}
    {t : TyId} {v : Value} (hv : Slot f j v) :
    (renEnv ρ env).set (ρ j) t v = renEnv ρ (env.set j t v) := by
  rw [renEnv_set hρ, hv.elim (renV_of_noCell ρ) fun h => renV_of_isRef ρ h.2]

theorem renV_of_slot (ρ : InstId → InstId) {f : Func} {j : InstId} {v : Value} (hv : Slot f j v) :
    renV ρ v = v := hv.elim (renV_of_noCell ρ) fun h => renV_of_isRef ρ h.2

theorem fieldBaseOperand_ren {ρ : InstId → InstId} (hρ : Inj ρ) (f : Func) (env : Env) (v : Val) :
    fieldBaseOperand f (renEnv ρ env) (renVal ρ v) = fieldBaseOperand f env v := by
  simp only [fieldBaseOperand, operandTy_ren hρ, operand_ren hρ, operand_renVals]
  cases operandTy env v with
  | none => rfl
  | some t =>
    dsimp only
    rcases result_split (operand f env v) with h | ⟨e, h⟩ | ⟨w, h⟩
    · rw [h]; rfl
    · rw [h]; rfl
    · rw [h]; cases w <;> cases ptrAlignOf f t <;> cases (f.ptrTy t || f.placeTy t) <;> rfl

theorem field_renV (ρ : InstId → InstId) (idx : Nat) (v : Value) : (renV ρ v).field idx = renV ρ <$> v.field idx := by
  induction idx generalizing v with
  | zero => cases v <;> rfl
  | succ n ih => cases v <;> first | rfl | exact ih _

theorem fieldVal_renV (ρ : InstId → InstId) (f : Func) (t : TyId) (idx : Nat) (v : Value) :
    fieldVal f t idx (renV ρ v) = renV ρ <$> fieldVal f t idx v := by
  unfold fieldVal
  split
  · exact field_renV ρ idx v
  split
  · unfold unionField
    rw [field_renV, field_renV]
    rcases result_split (v.field 0) with h | ⟨_, h⟩ | ⟨tag, h⟩ <;> rw [h] <;> try rfl
    simp only [map_pure, pure_bind]
    unfold unionTagVal?
    cases unionTagOf? f t idx with
    | none => rfl
    | some k =>
      obtain ⟨s, w, n⟩ := k
      simp only [Option.map_some]
      have hk : (Value.int s w (litBV w n) == renV ρ tag) = (Value.int s w (litBV w n) == tag) := by
        cases tag <;> rfl
      rw [hk]
      split <;> rfl
  · have h : rawFieldVal f t idx (renV ρ v) = rawFieldVal f t idx v := by
      cases v <;> first
        | rfl
        | (simp only [renV, rawFieldVal]; rcases rawField? f t idx with _ | ⟨_, _ | _⟩ <;> rfl)
    rw [h]
    rcases result_split (rawFieldVal f t idx v) with h | ⟨_, h⟩ | ⟨w, h⟩
    · rw [h]; rfl
    · rw [h]; rfl
    · rw [h, map_pure, renV_of_noCell ρ (rok_rawFieldVal f t idx v w (by rw [h]; rfl))]

theorem copyPart_renV (ρ : InstId → InstId) (f : Func) (t : TyId) (idx : Nat) (v : Value) :
    copyPart f t idx (renV ρ v) = renV ρ <$> copyPart f t idx v := by
  unfold copyPart
  rw [fieldVal_renV]
  rcases result_split (fieldVal f t idx v) with h | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl

/-- A field pointer into a renamed local is the renamed address of the field. -/
theorem evalMem_field_ren {ρ : InstId → InstId} (hρ : Inj ρ) (f : Func) (env : Env) (id : InstId) (ty : TyId)
    (x : Val) (idx : Nat) :
    evalMem f (renEnv ρ env) ⟨ρ id, ty, .fieldPtr (renVal ρ x) idx⟩ =
      renV ρ <$> evalMem f env ⟨id, ty, .fieldPtr x idx⟩ := by
  simp only [evalMem, operandTy_ren hρ, fieldBaseOperand_ren hρ, operand_ren hρ, operand_renVals]
  have hplain : ∀ y : MemM Value, y = (do
      let (q, _) ← StateT.lift (fieldBaseOperand f env x)
      match (operandTy env x).bind (fieldPtrOffset? f · idx ty) with
      | some off => do pure (.ptr (← projectTo f ((operandTy env x).getD 0) ty q (·.add off)))
      | none => StateT.lift (undefField f ty q)) → y = renV ρ <$> y := by
    rintro y rfl
    rw [map_bind]
    refine bind_congr fun ⟨q, a⟩ => ?_
    dsimp only
    split
    · simp only [map_bind, map_pure, renV]
    · unfold undefField; split <;> rfl
  rcases result_split (operand f env x) with h | ⟨e, h⟩ | ⟨w, h⟩
  · rw [h]; rfl
  · rw [h]; rfl
  · rw [h]
    have e : ∀ (v : Value) (g : Value → MemM Value), (StateT.lift (pure v : Result Value) >>= g) = g v :=
      fun _ _ => rfl
    rw [show (renV ρ <$> (pure w : Result Value)) = pure (renV ρ w) from rfl, e, e]
    cases w
    case cell k pt path =>
      simp only [renV]
      split <;> rfl
    case ref t v =>
      simp only [renV]
      split
      · simp only [map_bind, map_pure, renV]
        rw [copyPart_renV]
        rcases copyPart_cases f t idx v with h | ⟨_, _, h⟩ <;> rw [h] <;> rfl
      · rfl
    all_goals exact hplain _ rfl

theorem ptrOperand_ren {ρ : InstId → InstId} (hρ : Inj ρ) (f : Func) (env : Env) (v : Val) :
    ptrOperand f (renEnv ρ env) (renVal ρ v) = ptrOperand f env v := by
  simp only [ptrOperand, operandTy_ren hρ, operand_ren hρ, operand_renVals]
  cases operandTy env v with
  | none => rfl
  | some t =>
    dsimp only
    rcases result_split (operand f env v) with h | ⟨e, h⟩ | ⟨w, h⟩
    · rw [h]; rfl
    · rw [h]; rfl
    · rw [h]; cases w <;> cases ptrAlignOf f t <;> cases f.ptrTy t <;> rfl

theorem slicePart_renV (ρ : InstId → InstId) (f : Func) (len : Bool) (c : TyId) (v : Value) :
    (renV ρ v).slicePart f len c = renV ρ <$> v.slicePart f len c := by
  have h : (renV ρ v).slicePart f len c = v.slicePart f len c := by cases len <;> cases v <;> rfl
  rw [h]
  rcases slicePart_cases f len c v with h | ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] <;> rfl

theorem volatileOperand_ren {ρ : InstId → InstId} (hρ : Inj ρ) (f : Func) (env : Env) (t : TyId) (v : Val) :
    volatileOperand f (renEnv ρ env) t (renVal ρ v) = volatileOperand f env t v := by
  simp only [volatileOperand, operand_ren hρ, operand_renVals]
  rcases result_split (operand f env v) with h | ⟨e, h⟩ | ⟨w, h⟩
  · rw [h]; cases ptrAlignOf f t <;> rfl
  · rw [h]; cases ptrAlignOf f t <;> rfl
  · rw [h]; cases w <;> cases ptrAlignOf f t <;> rfl

/-- A cast of an address in a renamed local is the renamed address. -/
theorem evalMem_cast_ren {ρ : InstId → InstId} (hρ : Inj ρ) (f : Func) {env : Env} (id : InstId) {ty : TyId} (safe : Bool)
    (hp : f.ptrTy ty = true) {a : InstId} {u : TyId} {k : InstId} {pt : TyId} {path : List Nat}
    (ha : env a = some (u, .cell k pt path)) :
    evalMem f (renEnv ρ env) ⟨ρ id, ty, .bitcast safe (renVal ρ (.inst a))⟩ =
      renV ρ <$> evalMem f env ⟨id, ty, .bitcast safe (.inst a)⟩ := by
  obtain ⟨b, hb⟩ := evalMem_cast_cell f hp u
  rw [hb id safe ha, renVal, hb (ρ id) safe (k := ρ k) (pt := pt) (path := path) (by rw [renEnv_apply hρ, ha]; rfl)]
  cases b <;> rfl

/-- The pointer to the item pointer or the length of a slice at a renamed local is the renamed address. -/
theorem evalMem_slicePart_ren {ρ : InstId → InstId} (hρ : Inj ρ) (f : Func) (env : Env) (id : InstId) (ty : TyId)
    (len : Bool) (x : Val) :
    evalMem f (renEnv ρ env) ⟨ρ id, ty, .sliceFieldPtr len (renVal ρ x)⟩ =
      renV ρ <$> evalMem f env ⟨id, ty, .sliceFieldPtr len x⟩ := by
  simp only [evalMem, operandTy_ren hρ, ptrOperand_ren hρ, operand_ren hρ, operand_renVals]
  have hplain : ∀ y : MemM Value, y = (do
      let (q, _) ← StateT.lift (ptrOperand f env x)
      match (operandTy env x).bind (pointee? f), f.ptrTy ty with
      | some s, true =>
        if f.sliceTy s then do
          pure (.ptr (← projectTo f ((operandTy env x).getD 0) ty q
            (·.add (if len then (f.dialect.ptrBytes : Int) else 0))))
        else StateT.lift stuck
      | _, _ => StateT.lift stuck) → y = renV ρ <$> y := by
    rintro y rfl
    rw [map_bind]
    refine bind_congr fun ⟨q, a⟩ => ?_
    dsimp only
    split
    · split
      · simp only [map_bind, map_pure, renV]
      · rfl
    · rfl
  rcases result_split (operand f env x) with h | ⟨e, h⟩ | ⟨w, h⟩
  · rw [h]; rfl
  · rw [h]; rfl
  · rw [h]
    have e : ∀ (v : Value) (g : Value → MemM Value), (StateT.lift (pure v : Result Value) >>= g) = g v :=
      fun _ _ => rfl
    rw [show (renV ρ <$> (pure w : Result Value)) = pure (renV ρ w) from rfl, e, e]
    cases w
    case cell k pt path =>
      simp only [renV]
      split <;> rfl
    case ref t v =>
      simp only [renV]
      split
      · simp only [map_bind, map_pure, renV]
        rw [slicePart_renV]
        rcases result_split (v.slicePart f _ _) with h | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl
      · rfl
    all_goals exact hplain _ rfl

/-- A renamed case compares the same values when its items and ranges are clear. -/
theorem caseHit_ren {ρ : InstId → InstId} (hρ : Inj ρ) {f : Func} {env : Env} (hinv : InvEnv f env)
    (x : Value) (sc : SwitchCase) (b : Array Inst)
    (hc : ∀ a, Taken f a → (sc.items.toList.all (clearOf a ·) &&
      sc.ranges.toList.all fun (l, h) => clearOf a l && clearOf a h) = true) :
    caseHit f (renEnv ρ env) x
        { items := sc.items.map (renVal ρ), ranges := sc.ranges.map fun (l, h) => (renVal ρ l, renVal ρ h),
          body := b } =
      caseHit f env x sc := by
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  exact caseHit_congr (renVal ρ) x sc b
    (fun it hit => agree_of_clear hρ hinv it fun a ha => (hc a ha).1 it hit)
    fun r hr => ⟨agree_of_clear hρ hinv r.1 fun a ha => ((hc a ha).2 r hr).1,
      agree_of_clear hρ hinv r.2 fun a ha => ((hc a ha).2 r hr).2⟩

/-! ## The simulation -/

section SimLemmas
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M] [LoopMonad M]
variable {ρ : InstId → InstId}

/-- The renamed computation `x` runs as `y`, with every cell name of the frame and the result
(`g`) renamed. -/
def Sim {M : Type → Type} [Monad M] {α β : Type} (ρ : InstId → InstId) (g : β → α) (x : StateT Frame M α)
    (y : StateT Frame M β) : Prop :=
  ∀ s, x.run (renFrame ρ s) = mapRes g (renFrame ρ) <$> y.run s

theorem sim_bind {α β α' β' : Type} {g : β → α} {g' : β' → α'} {x : StateT Frame M α} {y : StateT Frame M β}
    {k₁ : α → StateT Frame M α'} {k₂ : β → StateT Frame M β'} {Q : β → Prop}
    (hxy : Sim ρ g x y) (hy : Ok Q y) (hk : ∀ b, Q b → Sim ρ g' (k₁ (g b)) (k₂ b)) :
    Sim ρ g' (x >>= k₁) (y >>= k₂) := by
  intro s
  rw [StateT.run_bind, StateT.run_bind, hxy s, bind_map_left, map_bind]
  exact LoopMonad.returns_congr (hy s) fun p hp => hk p.1 hp p.2

theorem ok_true {σ α : Type} (x : StateT σ M α) : Ok (fun _ => True) x := fun _ => LoopMonad.returns_true _

theorem sim_pure {α β : Type} {g : β → α} {a : α} {b : β} (h : a = g b) :
    Sim (M := M) ρ g (pure a) (pure b) := by
  intro s; subst h; simp only [StateT.run_pure, map_pure]

/-- A step that does not depend on the frame: a call. -/
theorem sim_lift {α : Type} (x : M α) : Sim ρ id (StateT.lift x) (StateT.lift x) := by
  intro s
  simp only [StateT.run_lift, map_bind, map_pure, mapRes, id]

theorem sim_liftMem {α β : Type} (g : β → α) (x : MemM β) :
    Sim (M := M) ρ g (liftMem (g <$> x)) (liftMem x) := by
  intro s
  simp only [liftMem, StateT.run_lift, map_eq_pure_bind, LawfulBody.mem_bind, LawfulBody.mem_pure,
    bind_assoc, pure_bind, mapRes]

theorem sim_liftR {α β : Type} (g : β → α) (x : Result β) :
    Sim (M := M) ρ g (liftR (g <$> x)) (liftR x) := by
  have h : (StateT.lift (g <$> x) : MemM α) = g <$> StateT.lift x := by
    apply StateT.ext; intro m
    simp only [StateT.run_lift, StateT.run_map, map_bind, bind_map_left, map_pure]
  show Sim ρ g (liftMem (StateT.lift (g <$> x))) (liftMem (StateT.lift x))
  rw [h]; exact sim_liftMem g _

theorem sim_liftMem_eq {α : Type} {x₁ x₂ : MemM α} (h : x₁ = x₂) :
    Sim (M := M) ρ id (liftMem x₁) (liftMem x₂) := h ▸ sim_lift _

theorem sim_liftR_eq {α : Type} {x₁ x₂ : Result α} (h : x₁ = x₂) :
    Sim (M := M) ρ id (liftR x₁) (liftR x₂) := h ▸ sim_lift _

/-- `x` neither reads nor writes the frame: one computation, whatever the frame is. -/
def OffFrame {α : Type} (x : StateT Frame M α) : Prop := ∃ y : M α, ∀ s, x.run s = (·, s) <$> y

theorem offFrame_lift {α : Type} (x : M α) : OffFrame (StateT.lift x) :=
  ⟨x, fun s => by simp only [StateT.run_lift, map_eq_pure_bind]⟩

theorem offFrame_pure {α : Type} (a : α) : OffFrame (M := M) (pure a) :=
  ⟨pure a, fun s => by simp only [StateT.run_pure, map_pure]⟩

theorem offFrame_bind {α β : Type} {x : StateT Frame M α} {k : α → StateT Frame M β} (hx : OffFrame x)
    (hk : ∀ a, OffFrame (k a)) : OffFrame (x >>= k) := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice hk
  exact ⟨y >>= z, fun s => by simp only [StateT.run_bind, hy, hz, bind_map_left, map_bind]⟩

/-- A step on the memory and the scheduler does not depend on the frame. -/
theorem offFrame_liftC {α : Type} {x : Zig.CM Tgt Frame α} (h : FrameFree x) : OffFrame (M := M) (liftC x) := by
  obtain ⟨y, e, -⟩ := h
  have hrun : ∀ s, x.run s = (·, s) <$> y := fun s => by rw [e, StateT.run_lift, map_eq_pure_bind]
  exact ⟨BodyMonad.conc y, fun s => by simp only [run_liftC, hrun, LawfulBody.conc_map]⟩

/-- Nor does a spin hint. -/
theorem offFrame_spin : OffFrame (M := M) (liftC (do Zig.yieldC; pure Value.void)) :=
  offFrame_liftC (.bind (.lift _) fun _ => .pure _)

theorem sim_offFrame {α : Type} {x : StateT Frame M α} (h : OffFrame x) : Sim ρ id x x := by
  obtain ⟨y, h⟩ := h
  intro s
  simp only [h, Functor.map_map, mapRes, id]

theorem sim_offFrame_eq {α : Type} {x y : StateT Frame M α} (e : x = y) (h : OffFrame y) : Sim ρ id x y := by
  subst e; exact sim_offFrame h

/-- The step of a load, a store, or an instruction on the program's device does not depend on the frame. -/
theorem offFrame_onEnv (w : ProgramEnv) (f : Func) (E : Env) (i : Inst) {other : StateT Frame M Value}
    (h : OffFrame other) : OffFrame (onEnv w f E i other) := by
  unfold onEnv
  split
  · rename_i s _
    cases s <;> exact offFrame_lift _
  · exact h

/-- The step of an instruction that is no assembly block neither reads nor writes the frame. -/
theorem offFrame_evalStep (w : ProgramEnv) (f : Func) (E : Env) (i : Inst) (hm : asmOp i.op = false) :
    OffFrame (evalStep w f E i : StateT Frame M Value) := by
  unfold evalStep
  split
  · exact offFrame_liftC (evalAtomic_frameFree f E i)
  · refine offFrame_onEnv w f E i ?_
    split
    · rename_i h; rw [hm] at h; cases h
    · exact offFrame_lift _

/-- An instruction's step on operands that agree: an atomic op does not depend on the frame either. -/
theorem sim_evalStep {w : ProgramEnv} {f f' : Func} {E E' : Env} {i i' : Inst} (hm : asmOp i.op = false)
    (h : (evalStep w f' E' i' : StateT Frame M Value) = evalStep w f E i) :
    Sim (M := M) ρ id (evalStep w f' E' i') (evalStep w f E i) := by
  rw [h]
  exact sim_offFrame (offFrame_evalStep w f E i hm)

theorem sim_stuck {α β : Type} {g : β → α} : Sim (M := M) ρ g (liftR (stuck : Result α)) (liftR stuck) :=
  sim_liftR (x := stuck) g

theorem sim_throw {α β : Type} {g : β → α} {e : Zig.Error} :
    Sim (M := M) ρ g (liftR (throw e : Result α)) (liftR (throw e)) :=
  sim_liftR (x := throw e) g

theorem sim_ite {α β : Type} {g : β → α} {c : Prop} [Decidable c] {x₁ x₂ : StateT Frame M α}
    {y₁ y₂ : StateT Frame M β} (h₁ : Sim ρ g x₁ y₁) (h₂ : Sim ρ g x₂ y₂) :
    Sim ρ g (if c then x₁ else x₂) (if c then y₁ else y₂) := by
  by_cases hc : c
  · simp only [if_pos hc]; exact h₁
  · simp only [if_neg hc]; exact h₂

/-- A call of a function reads nothing of the frame. -/
theorem offFrame_callFn (c : Ctx M) (via : Option String) (name : String) (vs : List Value) :
    OffFrame (callFn c via name vs) := by
  unfold callFn
  split
  · exact offFrame_lift _
  · exact offFrame_bind (offFrame_lift _) fun _ => offFrame_bind (offFrame_lift _) fun _ => offFrame_lift _

/-- A direct call reads its operands, and nothing of the frame. -/
theorem offFrame_callValue (c : Ctx M) (env : Env) (name : String) (worker : Option String) (args : Array Val) :
    OffFrame (callValue c env name worker args) := by
  unfold callValue
  split
  · exact offFrame_bind (offFrame_lift _) fun _ => offFrame_callFn c _ _ _
  · refine offFrame_bind (offFrame_liftC ?_) fun o => ?_
    · exact .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
        groupAsyncStep_frameFree _ _ _
    · split
      · split
        · exact offFrame_bind (offFrame_lift _) fun _ => offFrame_pure _
        · exact offFrame_lift _
      · exact offFrame_pure _
  · refine offFrame_bind (offFrame_liftC (.bind (.lift _) fun _ => .bind (.lift _) fun _ =>
      .bind (futureAsyncStep_frameFree _ _ _) fun _ => .pure _)) fun o => ?_
    split
    · exact offFrame_pure _
    · exact offFrame_bind (offFrame_lift _) fun _ => offFrame_pure _
  · exact offFrame_liftC (evalBound_frameFree _ _ _ _ _ _)
  · unfold evalOs osRun
    dsimp only
    repeat' (first
      | exact offFrame_lift _
      | exact offFrame_bind (offFrame_lift _) fun _ => offFrame_lift _
      | split)

/-- So does a call through a function pointer. -/
theorem offFrame_callPtr (c : Ctx M) (env : Env) (callee : Val) (args : Array Val) :
    OffFrame (callPtr c env callee args) :=
  offFrame_bind (offFrame_lift _) fun _ => offFrame_bind (offFrame_lift _) fun _ => offFrame_bind (offFrame_lift _) fun callee => by
    cases callee with
    | fn name => exact offFrame_callFn c _ _ _
    | env tn => exact offFrame_lift _

theorem sim_iteration {α β : Type} {g : β → α} (c : Ctx M) {x : StateT Frame M α} {y : StateT Frame M β}
    (h : Sim ρ g x y) :
    Sim ρ g (iteration c x) (iteration c y) := by
  by_cases ht : c.prog.ticked c.func.name = true
  · simp only [iteration, ht, ↓reduceIte]
    exact sim_bind (sim_liftMem_eq rfl) (ok_true _) fun _ _ => h
  · simp only [iteration, ht, Bool.false_eq_true, ↓reduceIte]
    exact h

theorem sim_modify_setCell (hρ : Inj ρ) (k : InstId) (v : Option Value) :
    Sim (M := M) ρ id (modify fun x => x.setCell (ρ k) v) (modify fun x => x.setCell k v) := by
  intro s; simp only [StateT.run_modify, map_pure, mapRes, id, renFrame_setCell hρ]

theorem sim_cellRead (hρ : Inj ρ) (f : Func) (t : TyId) (k : InstId) (path : List Nat) :
    Sim (M := M) ρ id (get >>= fun fr : Frame => liftR (cellRead f t (fr.cells (ρ k)) path))
      (get >>= fun fr : Frame => liftR (cellRead f t (fr.cells k) path)) := by
  intro s
  simp only [StateT.run_bind, StateT.run_get, pure_bind, renFrame_cells hρ]
  exact sim_liftR_eq rfl s

theorem sim_cellWrite (hρ : Inj ρ) (f : Func) (t : TyId) (k : InstId) (x : Option Value) (path : List Nat) :
    Sim (M := M) ρ id (get >>= fun fr : Frame => liftR (cellWrite f t (fr.cells (ρ k)) x path))
      (get >>= fun fr : Frame => liftR (cellWrite f t (fr.cells k) x path)) := by
  intro s
  simp only [StateT.run_bind, StateT.run_get, pure_bind, renFrame_cells hρ]
  exact sim_liftR_eq rfl s

/-- The part of a local that `ρ` renames. -/
def renCell (ρ : InstId → InstId) (c : AsmCell) : AsmCell := (ρ c.1, c.2)

theorem cellOf?_renV (ρ : InstId → InstId) (r : Result Value) :
    cellOf? (renV ρ <$> r) = (cellOf? r).map (renCell ρ) := by
  rcases result_split r with h | ⟨_, h⟩ | ⟨w, h⟩ <;> rw [h]
  · rfl
  · rfl
  · cases w <;> rfl

theorem asmCell?_ren (hρ : Inj ρ) (f : Func) (env : Env) (o : AsmOperand) :
    asmCell? f (renEnv ρ env) (renAsm ρ o) = (asmCell? f env o).map (renCell ρ) := by
  obtain ⟨c, n, _ | r⟩ := o
  · rfl
  · simp only [asmCell?, renAsm, Option.map_some, Option.bind_some, operand_ren hρ, operand_renVals, cellOf?_renV]

/-- An output that is a local has the value of the renamed local in the renamed frame. -/
theorem asmOutput_ren (hρ : Inj ρ) (f : Func) (env : Env) (fr : Frame) (rt : TyId) (o : AsmOperand) :
    asmOutput f (renEnv ρ env) (renFrame ρ fr).cells rt (renAsm ρ o) = asmOutput f env fr.cells rt o := by
  have hc := asmCell?_ren hρ f env o
  obtain ⟨c, n, _ | r⟩ := o
  · rfl
  · simp only [renAsm, Option.map_some] at hc
    simp only [asmOutput, renAsm, Option.map_some, operandTy_ren hρ, ptrOperand_ren hρ, hc]
    split
    · cases asmCell? f env ⟨c, n, some r⟩ with
      | none => rfl
      | some d => simp only [Option.map_some, renCell, renFrame_cells hρ]
    · rfl

theorem asmApart_ren (hρ : Inj ρ) : ∀ l : List AsmCell, asmApart (l.map (renCell ρ)) = asmApart l
  | [] => rfl
  | c :: l => by
    simp only [List.map_cons, asmApart, List.all_map, Function.comp_def, renCell, bne, beq_ren hρ, asmApart_ren hρ l]

theorem filterMap_ren : ∀ l : List (Option AsmCell),
    (l.map (Option.map (renCell ρ))).filterMap _root_.id = (l.filterMap _root_.id).map (renCell ρ)
  | [] => rfl
  | none :: l => by simpa using filterMap_ren l
  | some c :: l => by simpa using filterMap_ren l

theorem sim_asmWrites (hρ : Inj ρ) (f : Func) : ∀ (cs : List (Option AsmCell)) (vs : List Value),
    Sim (M := M) ρ _root_.id (asmWrites f ((cs.map (Option.map (renCell ρ))).zip vs)) (asmWrites f (cs.zip vs))
  | [], _ => by simpa only [List.map_nil, List.zip_nil_left, asmWrites] using sim_pure rfl
  | _ :: _, [] => by simpa only [List.zip_nil_right, asmWrites] using sim_pure rfl
  | none :: cs, v :: vs => by
    simp only [List.map_cons, Option.map_none, List.zip_cons_cons, asmWrites]
    exact sim_asmWrites hρ f cs vs
  | some (k, pt, path) :: cs, v :: vs => by
    simp only [List.map_cons, Option.map_some, renCell, List.zip_cons_cons, asmWrites]
    exact sim_bind (sim_cellWrite hρ f pt k (some v) path) (ok_true _) fun w _ =>
      sim_bind (sim_modify_setCell hρ k w) (ok_true _) fun _ _ => sim_asmWrites hρ f cs vs

/-- **An assembly block of the renamed function**: it reads and writes the renamed locals. -/
theorem sim_asmStep (hρ : Inj ρ) {run : AsmRun} {f : Func} {env : Env} (hinv : InvEnv f env) (id : InstId) (ty : TyId)
    {source : String} {vol : Bool} {clobbers : Array String} {outs ins : Array AsmOperand}
    (hi : InstOk f ⟨id, ty, .asm source vol clobbers outs ins⟩) :
    Sim (M := M) ρ _root_.id
      (asmStep run f (renEnv ρ env) ⟨ρ id, ty, renFlat ρ (.asm source vol clobbers outs ins)⟩)
      (asmStep run f env ⟨id, ty, .asm source vol clobbers outs ins⟩) := by
  have hcells : asmCells f (renEnv ρ env) (renFlat ρ (.asm source vol clobbers outs ins)) =
      (asmCells f env (.asm source vol clobbers outs ins)).map (Option.map (renCell ρ)) := by
    simp only [renFlat, asmCells, Array.toList_map, List.map_map]
    exact List.map_congr_left fun o _ => asmCell?_ren hρ f env o
  have hent := asmAllowEntry?_renFlat ρ f.dialect.arch (.asm source vol clobbers outs ins)
  simp only [renFlat] at hent
  have hev : ∀ fr : Frame, evalAsm run f (renEnv ρ env) (renFrame ρ fr).cells
      ⟨ρ id, ty, renFlat ρ (.asm source vol clobbers outs ins)⟩ =
        evalAsm run f env fr.cells ⟨id, ty, .asm source vol clobbers outs ins⟩ := fun fr => by
    simp only [renFlat, evalAsm, Array.toList_map, hent,
      mapM_map_congr (renAsm ρ) (asmOutput f (renEnv ρ env) (renFrame ρ fr).cells ty) (asmOutput f env fr.cells ty) _
        fun o _ => asmOutput_ren hρ f env fr ty o,
      mapM_map_congr (renAsm ρ) (asmInput f (renEnv ρ env)) (asmInput f env) _ fun o ho =>
        asmInput_congr o fun v hv => agree_of_clear hρ hinv v fun _ ha => hi.asmInput ha ho hv]
  simp only [asmStep, spinHint_ren ρ f (ρ id) id, hcells, filterMap_ren, asmApart_ren hρ]
  split
  · exact sim_offFrame offFrame_spin
  split
  · intro s
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hev]
    have h := sim_bind (M := M) (ρ := ρ) (g := _root_.id)
      (k₁ := fun r : Value × List Value =>
        asmWrites f (((asmCells f env (.asm source vol clobbers outs ins)).map (Option.map (renCell ρ))).zip r.2) >>=
          fun _ => pure r.1)
      (sim_liftMem_eq (x₁ := evalAsm run f env s.cells ⟨id, ty, .asm source vol clobbers outs ins⟩) rfl)
      (ok_true _) (fun r _ => sim_bind (sim_asmWrites hρ f _ r.2) (ok_true _) fun _ _ => sim_pure (g := _root_.id) rfl) s
    simpa only [StateT.run_bind, id_eq] using h
  · exact sim_stuck

/-- Two runs with the same values, none the address of a register local, agree up to renaming. -/
theorem sim_renV {x y : StateT Frame M Value} (h : Sim ρ id x y) (hy : Ok (fun v => renV ρ v = v) y) :
    Sim ρ (renV ρ) x y := by
  intro s
  rw [h s]
  simp only [map_eq_pure_bind]
  exact LoopMonad.returns_congr (hy s) fun p hp => by simp only [mapRes, id, hp]

/-- An instruction with the same step on the program's device, if any, in both runs. -/
theorem sim_onEnv {w : ProgramEnv} {f f' : Func} {E E' : Env} {i i' : Inst} {x y : StateT Frame M Value}
    (he : envStep? w f' E' i' = envStep? w f E i) (h : Sim ρ (renV ρ) x y) :
    Sim ρ (renV ρ) (onEnv w f' E' i' x) (onEnv w f E i y) := by
  unfold onEnv
  rw [he]
  split
  · rename_i s hs
    have hok : Ok (Value.noCell · = true) (s.run : StateT Frame M Value) := by
      have := ok_onEnv (M := M) (w := w) (f := f) (env := E) (i := i) (other := liftR stuck) (fun _ hv => hv) ok_stuck
      simpa only [onEnv, hs] using this
    refine sim_renV (sim_offFrame ?_) (ok_mono hok fun _ => renV_of_noCell ρ)
    cases s <;> exact offFrame_lift _
  · exact h

/-- An assembly block, on the program's device or not. -/
theorem sim_evalStep_asm (hρ : Inj ρ) {w : ProgramEnv} {f : Func} {env : Env} (hinv : InvEnv f env) (id : InstId)
    (ty : TyId) {source : String} {vol : Bool} {clobbers : Array String} {outs ins : Array AsmOperand}
    (hi : InstOk f ⟨id, ty, .asm source vol clobbers outs ins⟩) :
    Sim (M := M) ρ (renV ρ) (evalStep w f (renEnv ρ env) ⟨ρ id, ty, renFlat ρ (.asm source vol clobbers outs ins)⟩)
      (evalStep w f env ⟨id, ty, .asm source vol clobbers outs ins⟩) := by
  have he := envStep?_asm_congr ρ w f (renEnv ρ env) env (ρ id) id ty source vol clobbers outs ins fun o ho v hv =>
    agree_of_clear hρ hinv v fun _ ha => hi.asmInput ha ho hv
  have hs := sim_renV (sim_asmStep (M := M) hρ (run := w.asm) hinv id ty hi)
    (ok_mono (ok_asmStep w.asm f env _) fun _ => renV_of_noCell ρ)
  exact sim_onEnv he hs

theorem sim_env {cG c : Ctx M} {l l' : List Inst} {E env : Env} (h : E = renEnv ρ env)
    (hs : Sim ρ (renExit ρ) (execBody cG l (renEnv ρ env)) (execBody c l' env)) :
    Sim ρ (renExit ρ) (execBody cG l E) (execBody c l' env) := by
  subst h; exact hs

theorem again_ren (hρ : Inj ρ) (id : InstId) : ∀ e, Exit.again (ρ id) (renExit ρ e) = Exit.again id e
  | .rep t => by
    simp only [renExit, Exit.again]
    by_cases h : t = id
    · subst h; simp
    · have : ρ t ≠ ρ id := fun e => h (hρ _ _ e)
      rw [beq_false_of_ne this, beq_false_of_ne h]
  | .br .. | .ret _ => rfl

/-- `execInst`'s last arm, renamed: the step of a clear instruction, then the rest. -/
theorem sim_default {cG c : Ctx M} {f : Func} {env : Env} {id : InstId} {ty : TyId} {x y : StateT Frame M Value}
    {L rest : List Inst} (hρ : Inj ρ) (hev : Sim ρ (renV ρ) x y) (hok : Ok (SlotOk f id) y)
    (ih : ∀ v, SlotOk f id v →
      Sim ρ (renExit ρ) (execBody cG L (renEnv ρ (env.set id ty v))) (execBody c rest (env.set id ty v))) :
    Sim ρ (renExit ρ) (x >>= fun v => execBody cG L ((renEnv ρ env).set (ρ id) ty v))
      (y >>= fun v => execBody c rest (env.set id ty v)) :=
  sim_bind hev hok fun v hv => sim_env (renEnv_set hρ _ _ _ _).symm (ih v hv)

end SimLemmas

/-- The items and ranges of every case are clear of `a`. -/
abbrev casesClear (a : InstId) (cs : List SwitchCase) : Bool :=
  cs.all fun sc => sc.items.toList.all (clearOf a ·) && sc.ranges.toList.all fun (l, h) => clearOf a l && clearOf a h

section Sim
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M] [LoopMonad M]
variable {ρ : InstId → InstId} (hρ : Inj ρ) {c : Ctx M} (hcf : Oracle.CellFree c.call)
  (hargs : c.args.all Value.noCell = true) (hview : ∀ k, c.view k = none)
include hρ hcf hargs hview

/-- The renamed body runs as the original, with every cell name renamed. -/
theorem execBody_sim : ∀ l env, InvEnv c.func env → BodyOk c.func l →
    Sim ρ (renExit ρ) (execBody (renCtx ρ c) (renBody ρ l) (renEnv ρ env)) (execBody c l env) := by
  have flow := execBody_flow (.inl hcf) hargs fun k _ h => by rw [hview k] at h; cases h
  apply execBody.induct c
    (motive2 := fun i rest env => InvEnv c.func env → BodyOk c.func (i :: rest) →
      Sim ρ (renExit ρ) (execInst (renCtx ρ c) (renInst ρ i) (renBody ρ rest) (renEnv ρ env))
        (execInst c i rest env))
    (motive4 := fun x cs el env => InvEnv c.func env →
      CasesOk c.func cs ∧ BodyOk c.func el.toList ∧ (∀ a, Taken c.func a → casesClear a cs = true) →
      Sim ρ (renExit ρ) (execSwitch (renCtx ρ c) x (renCases ρ cs) (renBody ρ el.toList).toArray
        (renEnv ρ env)) (execSwitch c x cs el env))
    (motive5 := fun id body env => InvEnv c.func env → BodyOk c.func body.toList →
      Sim ρ (renExit ρ) (execLoop (renCtx ρ c) (ρ id) (renBody ρ body.toList).toArray (renEnv ρ env))
        (execLoop c id body env))
    (motive3 := fun id cs el env => InvEnv c.func env →
      CasesOk c.func cs.toList ∧ BodyOk c.func el.toList ∧
        (∀ a, Taken c.func a → casesClear a cs.toList = true) →
      Sim ρ (renExit ρ) (execDispatch (renCtx ρ c) (ρ id) (renCases ρ cs.toList).toArray
        (renBody ρ el.toList).toArray (renEnv ρ env)) (execDispatch c id cs el env))
  case case1 => intro env _ _; simp only [renBody, execBody]; exact sim_stuck
  case case2 => intro i rest env ih hinv hreg; simp only [renBody, execBody]; exact ih hinv hreg
  case case33 =>
    intro x el env ih hinv hreg
    simp only [renCases, execSwitch]
    exact ih hinv hreg.2.1
  case case34 =>
    intro x sc more el env ihb ihm hinv hreg
    have hc : ∀ a, Taken c.func a → (sc.items.toList.all (clearOf a ·) &&
        sc.ranges.toList.all fun (l, h) => clearOf a l && clearOf a h) = true := fun a ha => by
      have := hreg.2.2 a ha; simp only [casesClear, List.all_cons, Bool.and_eq_true] at this
      simp only [Bool.and_eq_true]; exact this.1
    simp only [renCases, execSwitch, renCtx, caseHit_withBody]
    refine sim_bind (sim_liftMem_eq (caseHit_ren hρ hinv x sc _ hc)) (ok_true _) fun b _ => sim_ite ?_ ?_
    · exact ihb hinv hreg.1.cons.1
    · exact ihm hinv ⟨hreg.1.cons.2, hreg.2.1, fun a ha => by
        have h := hreg.2.2 a ha
        simp only [casesClear, List.all_cons, Bool.and_eq_true] at h
        exact h.2⟩
  case case35 =>
    intro id body env ih hinv hreg
    intro s
    simp only [execLoop, iteration_withBody]
    exact loop_comm _ _ _ _ (renExit ρ) (renFrame ρ) (sim_iteration c (ih hinv hreg)) (again_ren hρ id) s
  case case32 =>
    intro id cs el env ih hinv hreg s
    simp only [execDispatch, iteration_withBody, List.toList_toArray]
    refine loop_comm _ _ _ _ (renExit ρ) (renFrame ρ) (sim_iteration c fun s => ?_) (again_ren hρ id) s
    simp only [StateT.run_bind, StateT.run_get, pure_bind, renFrame_cells hρ]
    cases s.cells id with
    | none => exact sim_stuck s
    | some x => exact ih x hinv hreg s
  case case28 =>
    intro i rest env v cs el hop ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have h1 := (BodyOk.cons hreg).1
    have hc := fun a ha => h1.casesClear (a := a) (.inr rfl) ha
    have hs := h1.switchBr (.inr rfl)
    simp only [renInst, execInst, renCtx, selectorOf_withBody]
    exact sim_bind (sim_liftR_eq (selectorOf_congr (agree_of_clear hρ hinv v fun a ha => (hc a ha).1)))
      (ok_true _) fun x _ => sim_bind (sim_modify_setCell hρ id _) (ok_true _) fun _ _ =>
        ih hinv ⟨hs.1, hs.2, fun a ha => (hc a ha).2⟩
  case case29 =>
    intro i rest env t v hop hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hc : ∀ a, Taken c.func a → clearOf a v = true := fun a ha =>
      topVals_clear (BodyOk.cons hreg).1 ha (by simp) (by simp) (by simp) (by simp) rfl v (by simp [topVals])
    simp only [renInst, renFlat, execInst, renCtx, selectorOf_withBody]
    exact sim_bind (sim_liftR_eq (selectorOf_congr (agree_of_clear hρ hinv v hc))) (ok_true _) fun x _ =>
      sim_bind (sim_modify_setCell hρ t _) (ok_true _) fun _ _ => sim_pure rfl
  case case3 =>
    intro i rest env index hop v hv ih hinv hreg
    have hc : v.noCell = true := List.all_eq_true.mp hargs v (List.mem_of_getElem? hv)
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [renInst, renFlat, execInst, renCtx, hv]
    exact sim_env (renEnv_set_cf hρ hc) (ih (hinv.set _ _ hc) (BodyOk.cons hreg).2)
  case case4 =>
    intro i rest env index hop hv _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [renInst, renFlat, execInst, renCtx, hv]; exact sim_stuck
  case case5 =>
    intro i rest env body hop ihb ihr hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨h1, h2⟩ := BodyOk.cons hreg
    simp only [renInst, execInst]
    refine sim_bind (ihb hinv h1.block) (flow _ _ hinv h1.block) fun e he => ?_
    cases e with
    | br t v =>
      by_cases ht : t = id
      · subst ht
        simp only [renExit, ↓reduceIte]
        exact sim_env (renEnv_set hρ env t ty v).symm (ihr _ _ rfl (hinv.set _ _ he) h2)
      · have : ρ t ≠ ρ id := fun e => ht (hρ _ _ e)
        simp only [renExit, ht, this, ↓reduceIte]
        exact sim_pure rfl
    | rep t => exact sim_pure rfl
    | ret v => exact sim_pure rfl
  case case6 =>
    intro i rest env body hop ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨h1, _⟩ := BodyOk.cons hreg
    simp only [renInst, execInst]
    exact ih hinv h1.loop
  case case7 =>
    intro i rest env t v hop hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hc : ∀ a, Taken c.func a → clearOf a v = true := fun a ha =>
      topVals_clear (BodyOk.cons hreg).1 ha (by simp) (by simp) (by simp) (by simp) rfl v (by simp [topVals])
    simp only [renInst, renFlat, execInst, renCtx, operand_withBody]
    exact sim_bind (sim_liftR_eq (agree_of_clear hρ hinv v hc).1) (ok_lift (operand_noCell hinv v hc))
      fun w hw => sim_pure (by simp only [renExit, id_eq, renV_of_noCell ρ hw])
  case case8 =>
    intro i rest env t hop _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [renInst, renFlat, execInst]; exact sim_pure rfl
  case case9 =>
    intro i rest env v hop hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hc : ∀ a, Taken c.func a → clearOf a v = true := fun a ha =>
      topVals_clear (BodyOk.cons hreg).1 ha (by simp) (by simp) (by simp) (by simp) rfl v (by simp [topVals])
    simp only [renInst, renFlat, execInst, renCtx, operand_withBody]
    exact sim_bind (sim_liftR_eq (agree_of_clear hρ hinv v hc).1) (ok_lift (operand_noCell hinv v hc))
      fun w hw => sim_pure (by simp only [renExit, id_eq, renV_of_noCell ρ hw])
  case case10 =>
    intro i rest env hop _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [renInst, renFlat, execInst]; exact sim_throw
  case case11 =>
    intro i rest env hop _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [renInst, renFlat, execInst]; exact sim_throw
  case case12 =>
    intro i rest env cv th el hop iht ihe hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hc : ∀ a, Taken c.func a → clearOf a cv = true := fun a ha =>
      topVals_clear (BodyOk.cons hreg).1 ha (by simp) (by simp) (by simp) (by simp) rfl cv (by simp [topVals])
    obtain ⟨h1, _⟩ := BodyOk.cons hreg
    simp only [renInst, execInst, renCtx, operand_withBody]
    exact sim_bind (sim_liftR_eq (agree_of_clear hρ hinv cv hc).1) (ok_true _) fun w _ =>
      sim_bind (sim_liftR_eq rfl) (ok_true _) fun b _ =>
        sim_ite (iht hinv h1.condBr.1) (ihe hinv h1.condBr.2)
  case case13 =>
    intro i rest env v cs el hop ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨h1, _⟩ := BodyOk.cons hreg
    have hc := fun a ha => h1.casesClear (a := a) (.inl rfl) ha
    have hs := h1.switchBr (.inl rfl)
    simp only [renInst, execInst, renCtx, selectorOf_withBody]
    exact sim_bind (sim_liftR_eq (selectorOf_congr (agree_of_clear hρ hinv v fun a ha => (hc a ha).1)))
      (ok_true _) fun x _ => ih x hinv ⟨hs.1, hs.2, fun a ha => (hc a ha).2⟩
  case case14 =>
    intro i rest env hop hr ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hr
    have hr' : regAlloc (renFunc ρ c.func) (ρ id) ty = true := by rw [regAlloc_ren hρ]; exact hr
    simp only [renInst, renFlat, execInst, renCtx, hr, hr', ↓reduceIte]
    exact sim_bind (sim_modify_setCell hρ id none) (ok_true _) fun _ _ =>
      sim_env (by simp only [renEnv_set hρ, renV]) (ih (hinv.setReg hr (BodyOk.cons hreg).1) (BodyOk.cons hreg).2)
  case case15 =>
    intro i rest env hop hr v hv ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hr hv
    have hr' : ¬regAlloc (renFunc ρ c.func) (ρ id) ty = true := by rw [regAlloc_ren hρ]; exact hr
    have hv' := (allocVal?_ren hρ c.func c.slots id ty).trans hv
    simp only [renInst, renFlat, execInst, hr, hr', hv, hv', Bool.false_eq_true, ↓reduceIte]
    exact sim_env (renEnv_set_slot hρ (slot_allocVal? hv))
      (ih (hinv.setSlot _ _ (.inl (slot_allocVal? hv))) (BodyOk.cons hreg).2)
  case case16 =>
    intro i rest env hop hr hv _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hr hv
    have hr' : ¬regAlloc (renFunc ρ c.func) (ρ id) ty = true := by rw [regAlloc_ren hρ]; exact hr
    have hv' := (allocVal?_ren hρ c.func c.slots id ty).trans hv
    simp only [renInst, renFlat, execInst, hr, hr', hv, hv', Bool.false_eq_true, ↓reduceIte]
    exact sim_stuck
  case case17 =>
    intro i rest env p hop ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [renInst, renFlat, execInst, renCtx, operand_withBody, evalMem_withBody, onEnv_withBody, tyOf_withBody]
    rw [operand_ren hρ, operand_renVals]
    refine sim_bind (g := _root_.id) (Q := (Value.noCell · = true)) ?_ ?_
      fun v hv => sim_env (renEnv_set_cf hρ hv) (ih v (hinv.set _ _ hv) (BodyOk.cons hreg).2)
    · refine sim_bind (sim_liftR (renV ρ) _)
        (Q := fun w => (operand c.func env p).run = some (.ok w) ∧ ((w.noCell = true ∨ (IsRef w ∧ ∃ a, p = .inst a ∧ RefAt c.func a)) ∨ ∃ k pt path, w = .cell k pt path))
        (ok_lift fun w hw => ⟨hw, operand_inv hinv p hw⟩) fun w ⟨hX, hw⟩ => ?_
      rcases hw with hw | ⟨k, pt, path, rfl⟩
      · have hr : renV ρ w = w := hw.elim (renV_of_noCell ρ) fun h => renV_of_isRef ρ h.1
        have hag : Agree ρ c.func (renEnv ρ env) env p :=
          ⟨by rw [operand_ren hρ, operand_renVals, map_renV_of_rok (rok_of_run hX hr)],
            operandTy_ren hρ env p⟩
        rw [hr]
        split
        · simp [Value.noCell, IsRef] at hw
        · exact sim_liftR_eq rfl
        · have hag' : ∀ u ∈ topVals (.load p), Agree ρ c.func (renEnv ρ env) env u :=
            fun u hu => by simp only [topVals, List.mem_singleton] at hu; subst hu; exact hag
          exact sim_offFrame_eq (onEnv_congr (envStep?_congr ρ _ c.func _ _ (ρ id) id ty (.load p) hag')
            (congrArg liftMem (evalMem_congr ρ c.func _ _ (ρ id) id ty (.load p) hag')))
            (offFrame_onEnv _ _ _ _ (offFrame_lift _))
      · exact sim_cellRead hρ _ _ k path
    · exact ok_bind' (ok_lift fun w hw => operand_inv hinv p hw) fun w hw => by
        split
        · exact ok_bind fun _ => ok_lift (rok_cellRead _ _ _ _)
        · exact ok_lift (rok_refLoad hw (by rintro ⟨_, _, _, h⟩; cases h))
        · exact ok_onEnv (fun _ hv => hv) (ok_liftMem (evalMem_cf _ _ _ rok_stuck rok_stuck nofun nofun))
  case case18 =>
    intro i rest env p v hop ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hcv : ∀ a, Taken c.func a → clearOf a v = true := fun a ha => (BodyOk.cons hreg).1.store ha
    simp only [renInst, renFlat, execInst, renCtx, operand_withBody, evalMem_withBody, onEnv_withBody, cellVal_withBody,
      refStore_withBody, cellWrite_withBody]
    rw [operand_ren hρ, operand_renVals]
    refine sim_bind (g := _root_.id) (Q := Held c.func p) ?_
      (ok_held hinv _ (p, v)) fun held hh =>
        sim_env (by rw [_root_.id, renEnv_hold hρ hh, renEnv_set_cf hρ (v := .void) rfl])
          (ih held ((hinv.hold hh).set _ _ rfl) (BodyOk.cons hreg).2)
    refine sim_bind (sim_liftR (renV ρ) _)
      (Q := fun w => (operand c.func env p).run = some (.ok w) ∧ ((w.noCell = true ∨ (IsRef w ∧ ∃ a, p = .inst a ∧ RefAt c.func a)) ∨ ∃ k pt path, w = .cell k pt path))
      (ok_lift fun w hw => ⟨hw, operand_inv hinv p hw⟩) fun w ⟨hX, hw⟩ => ?_
    rcases hw with hw | ⟨k, pt, path, rfl⟩
    · have hr : renV ρ w = w := hw.elim (renV_of_noCell ρ) fun h => renV_of_isRef ρ h.1
      have hag : Agree ρ c.func (renEnv ρ env) env p :=
        ⟨by rw [operand_ren hρ, operand_renVals, map_renV_of_rok (rok_of_run hX hr)],
          operandTy_ren hρ env p⟩
      rw [hr]
      split
      · simp [Value.noCell, IsRef] at hw
      · rw [refStore_agree (operandTy_ren hρ env p) (agree_of_clear hρ hinv v hcv)]
        rw [← bind_pure_comp]
        exact sim_bind (sim_liftR_eq rfl) (ok_true _) fun _ _ => sim_pure rfl
      · have hag' : ∀ u ∈ topVals (.store p v), Agree ρ c.func (renEnv ρ env) env u := fun u hu => by
          simp only [topVals, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hag
          · exact agree_of_clear hρ hinv _ hcv
        exact sim_bind (sim_offFrame_eq (onEnv_congr (envStep?_congr ρ _ c.func _ _ (ρ id) id ty (.store p v) hag')
          (congrArg liftMem (evalMem_congr ρ c.func _ _ (ρ id) id ty (.store p v) hag')))
          (offFrame_onEnv _ _ _ _ (offFrame_lift _))) (ok_true _) fun _ _ => sim_pure rfl
    · simp only [renV]
      refine sim_bind (sim_liftR_eq (cellVal_ren hρ hinv v hcv)) (ok_true _) fun x _ => ?_
      simp only [← bind_assoc]
      refine sim_bind (g := _root_.id) ?_ (ok_true _) fun _ _ => sim_pure rfl
      simp only [bind_assoc]
      have h := sim_bind (g' := _root_.id) (k₁ := fun nv => modify fun x => x.setCell (ρ k) nv)
        (k₂ := fun nv => modify fun x => x.setCell k nv) (sim_cellWrite (M := M) hρ c.func pt k x path)
        (ok_true _) fun nv _ => sim_modify_setCell hρ k nv
      simp only [bind_assoc] at h
      exact h
  case case19 =>
    intro i rest env name nr sp args hop e he _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [renInst, renFlat, renVal, execInst, he]; exact sim_throw
  case case20 =>
    intro i rest env name nr sp args hop hn ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hc := fun a ha => topVals_clear (a := a) (BodyOk.cons hreg).1 ha (by simp) (by simp) (by simp) (by simp) rfl
    have hcall : (callValue (renCtx ρ c) (renEnv ρ env) name sp (args.map (renVal ρ)) : StateT Frame M Value) =
        callValue c env name sp args := by
      show callValue { c with func := c.func.withBody _ (renRaw ρ c.func.raw) } _ _ _ _ = _
      rw [callValue_withBody]
      exact callValue_congr c name sp (renVal ρ) args fun v hv =>
        agree_of_clear hρ hinv v fun b hb => hc b hb v (List.mem_cons_of_mem _ hv)
    simp only [renInst, renFlat, renVal, execInst, hn, hcall]
    exact sim_bind (sim_offFrame (offFrame_callValue c env name sp args))
      (ok_callValue c hcf name sp fun v hv => operand_noCell hinv v fun b hb =>
        hc b hb v (List.mem_cons_of_mem _ hv)) fun v hv =>
      sim_env (renEnv_set_cf hρ hv) (ih v (hinv.set _ _ hv) (BodyOk.cons hreg).2)
  case case30 =>
    intro i rest env callee args hnf hop ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hc := fun a ha => topVals_clear (a := a) (BodyOk.cons hreg).1 ha (by simp) (by simp) (by simp) (by simp) rfl
    have hv := fun v hv => agree_of_clear hρ hinv v fun b hb => hc b hb v hv
    have hcall : (callPtr (renCtx ρ c) (renEnv ρ env) (renVal ρ callee) (args.map (renVal ρ)) :
        StateT Frame M Value) = callPtr c env callee args := by
      show callPtr { c with func := c.func.withBody _ (renRaw ρ c.func.raw) } _ _ _ = _
      rw [callPtr_withBody]
      exact callPtr_congr c (renVal ρ) callee args (hv _ (List.mem_cons_self ..)) fun v h =>
        hv v (List.mem_cons_of_mem _ h)
    simp only [renInst, renFlat]
    rw [execInst_call hnf, execInst_call (renVal_not_func hnf), hcall]
    exact sim_bind (sim_offFrame (offFrame_callPtr c env callee args))
      (ok_callPtr c hcf callee fun v hv => operand_noCell hinv v fun b hb =>
        hc b hb v (List.mem_cons_of_mem _ hv)) fun v hv =>
      sim_env (renEnv_set_cf hρ hv) (ih v (hinv.set _ _ hv) (BodyOk.cons hreg).2)
  case case21 =>
    intro i rest env n hop ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [renInst, renFlat, execInst]; exact ih hinv (BodyOk.cons hreg).2
  case case22 =>
    intro i rest env n v hop ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [renInst, renFlat, execInst]; exact ih hinv (BodyOk.cons hreg).2
  case case23 =>
    intro i rest env v eb hop ihr ihe hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hc : ∀ a, Taken c.func a → clearOf a v = true := fun a ha =>
      topVals_clear (BodyOk.cons hreg).1 ha (by simp) (by simp) (by simp) (by simp) rfl v (by simp [topVals])
    obtain ⟨h1, h2⟩ := BodyOk.cons hreg
    have he : errUnionOperand c.func (renEnv ρ env) (renVal ρ v) = errUnionOperand c.func env v := by
      simp only [errUnionOperand, operandTy_ren hρ, (agree_of_clear hρ hinv v hc).1]
    simp only [renInst, execInst, renCtx, errUnionOperand_withBody]
    refine sim_bind (sim_liftR_eq he) (Q := (Value.noCell · = true)) (ok_lift ?_) fun w hw => ?_
    · unfold errUnionOperand
      split
      · exact operand_noCell hinv v hc
      · exact rok_stuck
    · cases w
      case errOk x =>
        have hx : x.noCell = true := hw
        exact sim_env (renEnv_set_cf hρ hx) (ihr x (hinv.set _ _ hx) h2)
      case errErr n => exact ihe hinv h1.try
      all_goals exact sim_stuck
  case case24 =>
    intro i rest env k idx hop items hv _ _ _
    simp [hview] at hv
  case case25 =>
    intro i rest env k idx hop hv ih hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have h1 := (BodyOk.cons hreg).1
    simp only [renInst, renFlat, renVal, execInst, renCtx, hview, evalMem_withBody]
    have hok := ok_liftMem (M := M) (evalMem_slot hinv h1 (by simp) (by simp) (by simp) (by simp))
    exact sim_default hρ
      (sim_renV (sim_liftMem_eq (evalMem_congr ρ c.func _ _ (ρ id) id ty (.sliceElemVal (.inst k) idx) fun u hu =>
        agree_of_clear hρ hinv u fun a ha =>
          topVals_clear h1 ha (by simp) (by simp) (by simp) (by simp) rfl u hu)) (ok_mono hok fun _ => renV_of_slot ρ))
      (ok_mono hok fun _ hv => .inl hv)
      fun v hv => ih v (hinv.setSlot _ _ hv) (BodyOk.cons hreg).2
  case case26 =>
    intro i rest env p hop hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hty : (operandTy (renEnv ρ env) (renVal ρ p)).bind (retLoadTy? (renFunc ρ c.func)) =
        (operandTy env p).bind (retLoadTy? c.func) := by rw [operandTy_ren hρ]; rfl
    have hun : (operandTy (renEnv ρ env) (renVal ρ p)).bind (retUnit? (renFunc ρ c.func)) =
        (operandTy env p).bind (retUnit? c.func) := by rw [operandTy_ren hρ]; rfl
    simp only [renInst, renFlat, execInst, renCtx, retLoadVal, hty, hun, operand_withBody, evalMem_withBody,
      tyOf_withBody]
    refine sim_bind (g := _root_.id) (Q := (Value.noCell · = true)) ?_ ?_
      fun v hv => sim_pure (by simp only [renExit, id_eq, renV_of_noCell ρ hv])
    · cases (operandTy env p).bind (retLoadTy? c.func) with
      | none =>
        cases hu : (operandTy env p).bind (retUnit? c.func) with
        | none => exact sim_stuck
        | some v => exact sim_pure rfl
      | some t =>
        dsimp only
        rw [operand_ren hρ, operand_renVals]
        refine sim_bind (sim_liftR (renV ρ) _)
          (Q := fun w => (operand c.func env p).run = some (.ok w) ∧ ((w.noCell = true ∨ (IsRef w ∧ ∃ a, p = .inst a ∧ RefAt c.func a)) ∨ ∃ k pt path, w = .cell k pt path))
          (ok_lift fun w hw => ⟨hw, operand_inv hinv p hw⟩) fun w ⟨hX, hw⟩ => ?_
        rcases hw with hw | ⟨k, pt, path, rfl⟩
        · have hr : renV ρ w = w := hw.elim (renV_of_noCell ρ) fun h => renV_of_isRef ρ h.1
          have hag : Agree ρ c.func (renEnv ρ env) env p :=
            ⟨by rw [operand_ren hρ, operand_renVals, map_renV_of_rok (rok_of_run hX hr)],
              operandTy_ren hρ env p⟩
          rw [hr]
          split
          · simp [Value.noCell, IsRef] at hw
          · exact sim_liftMem_eq (evalMem_congr ρ c.func _ _ (ρ id) id t (.load p)
              fun u hu => by simp only [topVals, List.mem_singleton] at hu; subst hu; exact hag)
        · exact sim_cellRead hρ _ _ k path
    · cases (operandTy env p).bind (retLoadTy? c.func) with
      | none =>
        cases hu : (operandTy env p).bind (retUnit? c.func) with
        | none => exact ok_stuck
        | some v => exact ok_pure (noCell_partWise.retUnit_ok hu)
      | some t =>
        refine ok_bind fun w => ?_
        split
        · exact ok_bind fun _ => ok_lift (rok_cellRead _ _ _ _)
        · exact ok_liftMem (evalMem_cf _ _ _ rok_stuck rok_stuck nofun nofun)
  case case27 =>
    intro i rest env p eb hop ihr ihe hinv hreg
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨h1, h2⟩ := BodyOk.cons hreg
    have hev : evalMem c.func (renEnv ρ env) ⟨ρ id, ty, .tryPtr (renVal ρ p) (renBody ρ eb.toList).toArray⟩ =
        evalMem c.func env ⟨id, ty, .tryPtr p eb⟩ := by
      have h := evalMem_congr ρ c.func (renEnv ρ env) env (ρ id) id ty (.tryPtr p eb) fun u hu =>
        agree_of_clear hρ hinv u fun a ha =>
          topVals_clear h1 ha (by simp) (by simp) (by simp) (by simp) rfl u hu
      simpa only [renFlat, evalMem] using h
    simp only [renInst, execInst, renCtx, evalMem_withBody]
    refine sim_bind (sim_liftMem_eq hev) (Q := (Value.noCell · = true))
      (ok_liftMem (evalMem_cf _ _ _ rok_stuck rok_stuck nofun nofun)) fun w hw => ?_
    cases w
    case errOk x =>
      have hx : x.noCell = true := hw
      exact sim_env (renEnv_set_cf hρ hx) (ihr x (hinv.set _ _ hx) h2)
    case errErr n => exact ihe hinv h1.tryPtr
    all_goals exact sim_stuck
  case case31 =>
    intro i rest env h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 ih hinv
      hreg
    obtain ⟨id, ty, op⟩ := i
    have hi := (BodyOk.cons hreg).1
    have hok := evalStep_slotOk (M := M) (w := c.prog.toProgramEnv) hinv hi (fun p e => h12 p e) (fun p v e => h13 p v e)
    have ih' : ∀ v, SlotOk c.func id v → Sim ρ (renExit ρ)
        (execBody (renCtx ρ c) (renBody ρ rest) (renEnv ρ (env.set id ty v)))
        (execBody c rest (env.set id ty v)) :=
      fun v hv => ih v (hinv.setSlot _ _ hv) (BodyOk.cons hreg).2
    by_cases hfp : ∃ x, partBase? op = some x
    · obtain ⟨x, hfp⟩ := hfp
      cases op <;> cases hfp <;> simp only [renInst, renFlat, execInst, renCtx, evalStep_withBody] <;>
        refine sim_default hρ ?_ hok ih'
      · exact sim_onEnv (by simp only [envStep?, deviceStep?, operandTy_ren hρ, volatileOperand_ren hρ])
          (by rw [evalMem_field_ren hρ]; exact sim_liftMem _ _)
      · show Sim ρ (renV ρ) (liftMem (evalMem c.func (renEnv ρ env) ⟨ρ id, ty, .sliceFieldPtr _ (renVal ρ x)⟩))
          (liftMem (evalMem c.func env ⟨id, ty, .sliceFieldPtr _ x⟩))
        rw [evalMem_slicePart_ren hρ]
        exact sim_liftMem _ _
    have hf : ∀ x, partBase? op ≠ some x := fun x e => hfp ⟨x, e⟩
    by_cases hcell : ∃ s a u k pt path, op = .bitcast s (.inst a) ∧ env a = some (u, .cell k pt path)
    · obtain ⟨s, a, u, k, pt, path, rfl, ha⟩ := hcell
      have hr : RegAt c.func a := by
        rcases hinv a u _ ha with (h | ⟨_, h⟩) | ⟨hr, _⟩
        · simp [Value.noCell] at h
        · simp [IsRef] at h
        · exact hr
      simp only [renInst, renFlat, execInst, renCtx, evalStep_withBody]
      refine sim_default hρ ?_ hok ih'
      show Sim ρ (renV ρ) (liftMem (evalMem c.func (renEnv ρ env) ⟨ρ id, ty, .bitcast s (renVal ρ (.inst a))⟩))
        (liftMem (evalMem c.func env ⟨id, ty, .bitcast s (.inst a)⟩))
      rw [evalMem_cast_ren hρ c.func id s (hi.castReg hr).1 ha]
      exact sim_liftMem _ _
    have hc : ∀ s x, op = .bitcast s x → NoCellAt env x := by
      rintro s _ rfl a u k pt path rfl ha
      exact hcell ⟨s, a, u, k, pt, path, rfl, ha⟩
    have hid : Ok (fun v => renV ρ v = v) (evalStep c.prog.toProgramEnv c.func env ⟨id, ty, op⟩ : StateT Frame M Value) :=
      ok_mono (evalStep_slot hinv hi (fun p e => h12 p e) (fun p v e => h13 p v e) hf hc)
        fun _ => renV_of_slot ρ
    cases hm : asmOp op with
    | true =>
      cases op <;> first
        | (cases hm; done)
        | (simp only [renInst, renFlat, execInst, renCtx, evalStep_withBody]
           exact sim_default hρ (sim_evalStep_asm hρ hinv id ty hi) hok ih')
    | false =>
    have hev : (evalStep c.prog.toProgramEnv c.func (renEnv ρ env) ⟨ρ id, ty, renFlat ρ op⟩ : StateT Frame M Value) =
        evalStep c.prog.toProgramEnv c.func env ⟨id, ty, op⟩ :=
      evalStep_congr ρ c.prog.toProgramEnv c.func _ _ (ρ id) id ty op fun u hu => by
        by_cases hb : ∃ s x, op = .bitcast s x
        · obtain ⟨s, x, rfl⟩ := hb
          simp only [topVals, List.mem_singleton] at hu; subst hu
          exact agree_of_reg hρ hinv u (hc s _ rfl)
        · exact agree_of_clear hρ hinv u fun a ha => topVals_clear hi ha (fun p e => h12 p e)
            (fun p v e => h13 p v e) (fun s x e => hb ⟨s, x, e⟩) hf hm u hu
    clear hi hfp hcell hc
    clear ih hreg hinv
    cases op
    case call cv args => exact (h23 _ _ rfl).elim
    case sliceElemVal sv idx =>
      cases sv <;> first
        | exact (h18 _ _ rfl).elim
        | (simp only [renInst, renFlat, renVal, execInst, renCtx, evalStep_withBody]
           exact sim_default hρ (sim_renV (sim_evalStep hm hev) hid) hok ih')
    all_goals first
      | exact (h1 _ rfl).elim | exact (h2 _ rfl).elim | exact (h3 _ rfl).elim
      | exact (h4 _ _ rfl).elim | exact (h5 _ rfl).elim | exact (h6 _ rfl).elim | exact (h7 rfl).elim
      | exact (h8 rfl).elim | exact (h9 _ _ _ rfl).elim | exact (h10 _ _ _ rfl).elim
      | exact (h11 rfl).elim | exact (h12 _ rfl).elim | exact (h13 _ _ rfl).elim
      | exact (h15 _ rfl).elim | exact (h16 _ _ rfl).elim | exact (h17 _ _ rfl).elim
      | exact (hf _ _ rfl).elim | exact (h19 _ rfl).elim | exact (h20 _ _ rfl).elim
      | exact (h21 _ _ _ rfl).elim | exact (h22 _ _ rfl).elim
      | (simp only [renInst, renFlat, execInst, renCtx, evalStep_withBody]
         exact sim_default hρ (sim_renV (sim_evalStep hm hev) hid) hok ih')

end Sim

/-! ## Functions and programs -/

section Functions
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M] [LoopMonad M]

/-- Renamed `alloc`s allocate the same blocks. -/
theorem allocSlots_ren (ρ : InstId → InstId) : ∀ ss,
    (allocSlots (ss.map (renSlot ρ)) : M _) = List.map (renSlot ρ) <$> allocSlots ss
  | [] => by simp only [List.map_nil, allocSlots, map_pure]
  | (a, size, align) :: ss => by
    simp only [List.map_cons, renSlot, allocSlots]
    simp only [allocSlots_ren ρ ss, map_bind, bind_map_left, map_pure, List.map_cons, renSlot]

theorem frees_renSlot (ρ : InstId → InstId) : ∀ ps : List (InstId × Zig.Ptr),
    (List.forM (ps.map (renSlot ρ)) fun s => BodyMonad.mem (Zig.free s.2) : M PUnit) =
      ps.forM fun s => BodyMonad.mem (Zig.free s.2)
  | [] => rfl
  | p :: ps => congrArg (BodyMonad.mem (Zig.free p.2) >>= fun _ => ·) (frees_renSlot ρ ps)

theorem returns_stuck {α : Type} {P : α → Prop} : Returns P (BodyMonad.mem (StateT.lift stuck) : M α) :=
  LoopMonad.returns_mem fun _ _ h => by cases h

/-- A function's value holds no address of a register local or of a read-only copy, under every
oracle that keeps the contract. -/
theorem execFunc_cellFree (prog : Prog) {o : Oracle M} (ho : Oracle.CellFree o) (f : Func)
    (args : List Value) : Returns (Value.noCell · = true) (execFunc prog o f args) := by
  by_cases h : argsOk f f.params.toList args = true
  · have hflow := fun slots => execBody_flow (c := ⟨prog, f, args, o, fun _ => none, slots⟩) (.inl ho)
      (noCell_of_argsOk f _ _ h) (fun _ _ h => by cases h) f.body.toList (fun _ => none)
      (fun _ _ _ h => by cases h) (fun _ ha => ha) {}
    -- The entry tick and frame, the frees and the frame's release are unit steps around the body.
    by_cases ht : prog.entryTicked f.name = true <;> by_cases hf : prog.framed f.name = true <;>
      simp only [execFunc, h, ht, hf, Bool.false_eq_true, ↓reduceIte] <;>
      (repeat' (first
        | refine LoopMonad.returns_bind (hflow _) fun e he => ?_
        | refine LoopMonad.returns_bind (LoopMonad.returns_true _) fun _ _ => ?_)) <;>
      (obtain ⟨e, fr⟩ := e
       cases e <;> first | exact LoopMonad.returns_pure he | exact returns_stuck)
  · simp only [execFunc, h, Bool.false_eq_true, ↓reduceIte]
    exact returns_stuck

/-- **Renaming instruction IDs preserves a function's execution** (V02, Canon `renumber`): for
every function, every injective renaming, every argument list and every oracle that keeps the
contract, the renamed function has the same execution, memory included. -/
theorem execFunc_rename {ρ : InstId → InstId} (hρ : Inj ρ) (prog : Prog) {o : Oracle M}
    (ho : Oracle.CellFree o) (f : Func) (args : List Value) :
    execFunc prog o (renFunc ρ f) args = execFunc prog o f args := by
  simp only [execFunc, slotsOf_ren hρ, allocSlots_ren, bind_map_left, argsOk_withBody,
    show (renFunc ρ f).params = f.params from rfl, show (renFunc ρ f).name = f.name from rfl]
  by_cases h : argsOk f f.params.toList args = true
  · simp only [h, ↓reduceIte]
    have hargs := noCell_of_argsOk f _ _ h
    have key : ∀ slots,
        ((execBody (renCtx ρ ⟨prog, f, args, o, fun _ => none, slots⟩) (renBody ρ f.body.toList)
            (fun _ => none)).run {} >>= fun (p : Exit × Frame) => do
          (slots.map (renSlot ρ)).reverse.forM fun s => BodyMonad.mem (Zig.free s.2)
          if prog.framed f.name then BodyMonad.mem Zig.leaveFrame
          match p.1 with | .ret v => pure v | _ => BodyMonad.mem (StateT.lift stuck) : M Value) =
        ((execBody ⟨prog, f, args, o, fun _ => none, slots⟩ f.body.toList (fun _ => none)).run {} >>=
            fun (p : Exit × Frame) => do
          slots.reverse.forM fun s => BodyMonad.mem (Zig.free s.2)
          if prog.framed f.name then BodyMonad.mem Zig.leaveFrame
          match p.1 with | .ret v => pure v | _ => BodyMonad.mem (StateT.lift stuck)) := by
      intro slots
      have hs := execBody_sim hρ (c := ⟨prog, f, args, o, fun _ => none, slots⟩) ho hargs (fun _ => rfl)
        f.body.toList (fun _ => none) (fun _ _ _ h => by cases h) (fun _ ha => ha) {}
      have hflow := execBody_flow (c := ⟨prog, f, args, o, fun _ => none, slots⟩) (.inl ho) hargs
        (fun _ _ h => by cases h) f.body.toList (fun _ => none) (fun _ _ _ h => by cases h) (fun _ ha => ha) {}
      rw [renEnv_empty, renFrame_empty] at hs
      rw [hs, bind_map_left]
      refine LoopMonad.returns_congr hflow fun ⟨e, fr⟩ he => ?_
      simp only [mapRes, ← List.map_reverse, frees_renSlot]
      cases e with
      | ret v =>
        have hv : v.noCell = true := he
        simp only [renExit, renV_of_noCell ρ hv]
      | br t v => rfl
      | rep t => rfl
    have hk := bind_congr (x := (allocSlots (slotsOf f) : M _)) key
    by_cases ht : prog.entryTicked f.name = true <;> by_cases hf : prog.framed f.name = true <;>
      simp only [ht, hf, Bool.false_eq_true, ↓reduceIte] at hk ⊢ <;>
      first
        | exact hk
        | exact bind_congr fun _ => hk
        | exact bind_congr fun _ => bind_congr fun _ => hk
  · simp only [h, Bool.false_eq_true, ↓reduceIte]

end Functions

section Fixpoint
open Lean.Order
variable {M : Type → Type} {Tgt : Type} [Monad M] [∀ α, CCPO (M α)] [MonoBind M] [BodyMonad M Tgt] [LoopMonad M]

theorem cellFree_adm : admissible (fun o : Oracle M => Oracle.CellFree o) := by
  apply admissible_pi; intro name
  apply admissible_pi; intro vs
  apply admissible_pi; intro _
  apply admissible_apply (fun _ (o : List Value → M Value) => Returns (Value.noCell · = true) (o vs)) name
  exact admissible_apply (fun _ (x : M Value) => Returns (Value.noCell · = true) x) vs (LoopMonad.returns_adm _)

/-- A registry model's call keeps the oracle contract, whatever the oracle: its value has the type of the
call (`modelValue`), and no type has a register cell's name. -/
theorem modelCall_cellFree (p : Prog) [Models p] : Oracle.CellFree (modelCall p) := by
  intro name vs _
  unfold modelCall
  split
  · refine LoopMonad.returns_bind (M := MemM) (LoopMonad.returns_true _) fun v _ => ?_
    unfold modelValue
    split
    · split
      · exact LoopMonad.returns_pure (M := MemM) (noCell_of_valOkIn _ _ _ _ ‹_›)
      · exact returns_stuck (M := MemM)
    · exact returns_stuck (M := MemM)
  · exact returns_stuck (M := MemM)

/-- So does a call of the environment, whatever it is: its value has the type of the call (`openValue`). -/
theorem openCall_cellFree (Tgt : Type) [SpawnTargets Tgt] (p : Prog) [Environment Tgt p] :
    Oracle.CellFree (openCall Tgt p) := by
  intro tn vs _
  have hv (v : Value) : Returns (M := MemM) (Value.noCell · = true) (openValue p tn v) := by
    unfold openValue
    split
    · split
      · exact LoopMonad.returns_pure (M := MemM) (noCell_of_valOkIn _ _ _ _ ‹_›)
      · exact returns_stuck (M := MemM)
    · exact returns_stuck (M := MemM)
  unfold openCall
  split
  · exact LoopMonad.returns_bind (M := Zig.ConcM Tgt) (LoopMonad.returns_true _) fun v _ =>
      LoopMonad.returns_mem (M := Zig.ConcM Tgt) (hv v)
  · exact returns_stuck (M := Zig.ConcM Tgt)

/-- The program's own semantics keeps the oracle contract: `run p` never returns a register
cell's name. -/
theorem run_cellFree (p : Prog) [Models p] : Oracle.CellFree (run p) := by
  apply run.fixpoint_induct p (motive := fun o => Oracle.CellFree o) cellFree_adm
  intro o ho name vs hvs
  dsimp only
  split
  · exact execFunc_cellFree p ho _ vs
  · exact modelCall_cellFree p name vs hvs

/-- `runOn p names` keeps the oracle contract too. -/
theorem runOn_cellFree (p : Prog) [Models p] (names : List String) : Oracle.CellFree (runOn p names) := by
  apply runOn.fixpoint_induct p names (motive := fun o => Oracle.CellFree o) cellFree_adm
  intro o ho name vs hvs
  dsimp only
  split
  · split
    · exact execFunc_cellFree p ho _ vs
    · exact returns_stuck (M := MemM)
  · exact modelCall_cellFree p name vs hvs

/-- The semantics with concurrent functions keeps the oracle contract, after every schedule. -/
theorem runConc_cellFree (Tgt : Type) [SpawnTargets Tgt] (p : Prog) [Models p] [Environment Tgt p] (names conc : List String) :
    Oracle.CellFree (runConc Tgt p names conc) := by
  apply runConc.fixpoint_induct Tgt p names conc (motive := fun o => Oracle.CellFree o) cellFree_adm
  intro o ho name vs hvs
  dsimp only
  split
  · exact LoopMonad.returns_bind (M := Zig.ConcM Tgt) (LoopMonad.returns_true _)
      fun _ _ => LoopMonad.returns_mem (M := Zig.ConcM Tgt) (modelCall_cellFree p name vs hvs)
  split
  · exact openCall_cellFree Tgt p name vs hvs
  split
  · split
    · exact execFunc_cellFree p ho _ vs
    · exact returns_stuck (M := Zig.ConcM Tgt)
  · exact LoopMonad.returns_mem (M := Zig.ConcM Tgt) (runOn_cellFree p names name vs hvs)

end Fixpoint

/-- `execFunc_rename` under the program's own semantics. -/
theorem execFunc_rename_run {ρ : InstId → InstId} (hρ : Inj ρ) (p : Prog) [Models p] (f : Func) (args : List Value) :
    execFunc p (run p) (renFunc ρ f) args = execFunc p (run p) f args :=
  execFunc_rename hρ p (run_cellFree p) f args

/-- `execFunc_rename` for a concurrent function. -/
theorem execFunc_rename_runConc {ρ : InstId → InstId} (hρ : Inj ρ) (Tgt : Type) [SpawnTargets Tgt] (p : Prog)
    [Models p] [Environment Tgt p] (names conc : List String) (f : Func) (args : List Value) :
    execFunc p (runConc Tgt p names conc) (renFunc ρ f) args = execFunc p (runConc Tgt p names conc) f args :=
  execFunc_rename hρ p (runConc_cellFree Tgt p names conc) f args

/-! ## The renaming of actual snapshots -/

/-- The renaming that maps each source of `pairs` to its (first) target and every other ID above
all targets. A certificate builds it from the instruction IDs before and after `renumber`. -/
def zipRen (pairs : List (InstId × InstId)) (x : InstId) : InstId :=
  match pairs.lookup x with
  | some t => t
  | none => pairs.foldr (fun p m => max p.2 m) 0 + 1 + x

theorem lookup_mem : ∀ (pairs : List (InstId × InstId)) (x t : InstId),
    pairs.lookup x = some t → (x, t) ∈ pairs
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: ps, x, t, h => by
    by_cases hx : x = a
    · subst hx; simp [List.lookup] at h; subst h; simp
    · have : (x == a) = false := beq_false_of_ne hx
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (lookup_mem ps x t h)

theorem le_foldr_max : ∀ (pairs : List (InstId × InstId)) (x t : InstId), (x, t) ∈ pairs →
    t ≤ pairs.foldr (fun p m => max p.2 m) 0
  | [], _, _, h => by cases h
  | p :: ps, x, t, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with e | h
    · subst e; exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max ps x t h) (Nat.le_max_right _ _)

theorem eq_of_mem_nodup : ∀ (pairs : List (InstId × InstId)), (pairs.map (·.2)).Nodup →
    ∀ x y t : InstId, (x, t) ∈ pairs → (y, t) ∈ pairs → x = y
  | [], _, _, _, _, h, _ => by cases h
  | p :: ps, hn, x, y, t, hx, hy => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
    · exact (Prod.mk.inj (ex.trans ey.symm)).1
    · exfalso; apply hn.1; subst ex; exact List.mem_map.mpr ⟨_, hy', rfl⟩
    · exfalso; apply hn.1; subst ey; exact List.mem_map.mpr ⟨_, hx', rfl⟩
    · exact eq_of_mem_nodup ps hn.2 x y t hx' hy'

/-- `zipRen` is injective when no two pairs share a target. -/
theorem zipRen_inj (pairs : List (InstId × InstId)) (h : (pairs.map (·.2)).Nodup) :
    Inj (zipRen pairs) := by
  intro x y hxy
  have bound : ∀ z t, pairs.lookup z = some t → t < pairs.foldr (fun p m => max p.2 m) 0 + 1 :=
    fun z t hz => Nat.lt_succ_of_le (le_foldr_max pairs z t (lookup_mem pairs z t hz))
  unfold zipRen at hxy
  cases hx : pairs.lookup x <;> cases hy : pairs.lookup y <;> simp only [hx, hy] at hxy
  -- `omega` needs `Nat`, not the abbreviation `InstId`.
  · dsimp only [InstId] at *; omega
  · have := bound y _ hy; dsimp only [InstId] at *; omega
  · have := bound x _ hx; dsimp only [InstId] at *; omega
  · subst hxy; exact eq_of_mem_nodup pairs h x y _ (lookup_mem pairs x _ hx) (lookup_mem pairs y _ hy)

/-- `execFunc_rename` under a certified subprogram's semantics. -/
theorem execFunc_rename_runOn {ρ : InstId → InstId} (hρ : Inj ρ) (p : Prog) [Models p] (names : List String)
    (f : Func) (args : List Value) :
    execFunc p (runOn p names) (renFunc ρ f) args = execFunc p (runOn p names) f args :=
  execFunc_rename hρ p (runOn_cellFree p names) f args

end Air2Lean.Renumber
