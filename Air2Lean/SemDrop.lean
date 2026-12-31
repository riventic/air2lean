import Air2Lean.SemRewrite
import Air2Lean.SemItem
import Air2Lean.SemFree

/-!
# Dropping and folding instructions preserves a function's execution

Five Canon rewrites drop instructions from a body: the dead-code passes
(`dropDeadAllocPlaceholders`, `dropDeadRuntimeLanePtrs`), `forwardReadOnlyCopies`, `itemReads`
and `dropTrueChecks`, each with the debug instructions that name a dropped one. This module
states once what such a rewrite does to `Sem.execFunc`, for every function, every set `D` of
dropped instruction IDs, every set `F` of instructions that go with a value (`Fold`), every
argument list, the full memory and every call oracle:

* `execFunc_dropDebug`: dropping debug instructions (`line`, `dbg`) is an **equality**;
* `execFunc_drop_ub`: folding, besides those, an item pointer and the `load` directly after it
  into one item read (`Raw.itemReads`), and dropping a pointer that nothing reads
  (`Raw.dropDeadRuntimeLanePtrs`; Sema's placeholder of a comptime-resolved local and the pointers
  formed from it, `Raw.dropDeadAllocPlaceholders`), is a **refinement that admits illegal behaviour
  before** (`≼`, `SemUb`): the function before is stuck, illegal, or has the outcome of the function
  after.

The second is no refinement in `⊑`: the function before forms the pointer (the index check of an item
pointer, then `Zig.ptrProject`, illegal for a base outside its block) and the function after
does not (`tests/roadmap/air-semantics/CanonDrop.lean` has the boundaries).

The per-function obligation is the decidable `okBody`: every instruction dropped without a value is
debug information; every kept `alloc` is a register local after
the rewrite exactly when it was one before (`Sem.regAlloc` reads the whole body, so a dropped
use can change it); every folded pair meets the side conditions of its step
(`Sem.itemRead_ptr_ub`, `Sem.itemRead_slice_ub`: static facts of the function's types,
`foldOk`); and an instruction that goes alone makes a pointer (`Sem.makesPtr`, a silent
step: `Sem.evalMem_makesPtr`), of any result type. Nothing after either names the pointer that
goes (`Sem.freeBody`).
`CanonCertificate.dropBound` evaluates it.

These are compiler-correctness statements about `Sem`, not program judgments or premises.
-/

namespace Air2Lean.Drop

open Zig hiding Env
open Air2Lean.Sem Lean.Order

/-! ## The rewrite -/

/-- Debug information: `Sem` gives it no effect and no value. -/
def isDebug : Op → Bool
  | .line _ | .dbg .. => true
  | _ => false

/-- The item read that an item pointer and the `load` after it fold to: `slice_elem_val` for a
slice base, `ptr_elem_val` for a pointer base. -/
def foldOp (slice : Bool) : Op → Op
  | .elemPtr p idx => if slice then .sliceElemVal p idx else .ptrElemVal p idx
  | op => op

/-- How an instruction that has a value goes. The replacement of a pair is computed from the
pair (`foldOp`), not given: the obligation then compares no operations. -/
inductive Fold where
  /-- With the instruction after it, into one item read at that instruction's ID: of a slice
  (`true`) or through a pointer (`false`). -/
  | pair (slice : Bool)
  /-- Alone: nothing after it names it. -/
  | alone
  deriving DecidableEq, Repr

/-- What goes at an instruction that is not in `D`: `F` names the instructions that go with a
value (`Fold`). -/
def fused (D : InstId → Bool) (F : InstId → Option Fold) (i : Inst) : Option Fold :=
  if D i.id then none else F i.id

section Rewrite
variable (D : InstId → Bool) (F : InstId → Option Fold)

mutual

/-- `l` without the instructions whose ID is in `D`, without those that `F` drops alone, and
with each instruction that `F` pairs folded into the one after it (`foldOp`, at the second
one's ID), nested bodies included. -/
def dropBody : List Inst → List Inst
  | [] => []
  | [i] =>
    match fused D F i with
    | some .alone => []
    | _ => if D i.id then [] else [dropInst i]
  | i :: j :: rest =>
    match fused D F i with
    | some (.pair slice) => ⟨j.id, j.ty, foldOp slice i.op⟩ :: dropBody rest
    | some .alone => dropBody (j :: rest)
    | none => if D i.id then dropBody (j :: rest) else dropInst i :: dropBody (j :: rest)
termination_by l => (sizeOf l, 0)

def dropInst (i : Inst) : Inst :=
  let op := match _h : i.op with
    | .block b => .block (dropBody b.toList).toArray
    | .loop b => .loop (dropBody b.toList).toArray
    | .condBr v t e => .condBr v (dropBody t.toList).toArray (dropBody e.toList).toArray
    | .switchBr v cs e => .switchBr v (dropCases cs.toList).toArray (dropBody e.toList).toArray
    | .loopSwitchBr v cs e =>
      .loopSwitchBr v (dropCases cs.toList).toArray (dropBody e.toList).toArray
    | .«try» v b => .«try» v (dropBody b.toList).toArray
    | .tryPtr v b => .tryPtr v (dropBody b.toList).toArray
    | op => op
  { id := i.id, ty := i.ty, op }
termination_by (sizeOf i, 1)
decreasing_by
  all_goals
    obtain ⟨id, ty, op⟩ := i
    simp only at _h
    subst _h
    simp_wf
    try simp only [sizeOf_toList]
    omega

def dropCases : List SwitchCase → List SwitchCase
  | [] => []
  | sc :: more =>
    { items := sc.items, ranges := sc.ranges, body := (dropBody sc.body.toList).toArray } ::
      dropCases more
termination_by cs => (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

/-- `f` after the rewrite (`Func.withBody`: everything but the body reads the same,
`SemRewrite`). -/
abbrev dropFunc (f : Func) : Func :=
  f.withBody (dropBody D F f.body.toList).toArray

theorem dropBody_drop {i : Inst} (rest : List Inst) (hD : D i.id = true) :
    dropBody D F (i :: rest) = dropBody D F rest := by
  cases rest <;> simp only [dropBody, fused, hD, ↓reduceIte]

theorem dropBody_keep {i : Inst} (rest : List Inst) (hD : D i.id = false) (hF : F i.id = none) :
    dropBody D F (i :: rest) = dropInst D F i :: dropBody D F rest := by
  cases rest <;> simp only [dropBody, fused, hD, hF, Bool.false_eq_true, ↓reduceIte]

theorem dropBody_fuse {i j : Inst} (rest : List Inst) {slice : Bool} (hD : D i.id = false)
    (hF : F i.id = some (.pair slice)) :
    dropBody D F (i :: j :: rest) = ⟨j.id, j.ty, foldOp slice i.op⟩ :: dropBody D F rest := by
  simp only [dropBody, fused, hD, hF, Bool.false_eq_true, ↓reduceIte]

theorem dropBody_alone {i : Inst} (rest : List Inst) (hD : D i.id = false)
    (hF : F i.id = some .alone) : dropBody D F (i :: rest) = dropBody D F rest := by
  cases rest <;> simp only [dropBody, fused, hD, hF, Bool.false_eq_true, ↓reduceIte]

end Rewrite

/-! ## The per-function obligation

The relation of a rewrite to the function before it is a parameter (`Sem.Rel`, `Sem.Rl`: `=`,
`⊑` or `≼`, `SemUb`). -/

/-- The obligation of an instruction that goes alone, with the body `post` after it in the
rewritten function: admitted only for `≼`; it makes a pointer (`Sem.makesPtr`: its only
behaviour is illegal behaviour, `Sem.evalMem_makesPtr`); it has its static type in `T`; and
nothing after it names it. -/
def aloneOk (r : Rel) (T : InstId → Option TyId) (f : Func) (i : Inst) (post : List Inst) : Bool :=
  r == .ub && makesPtr f i.ty i.op && T i.id == some i.ty && freeBody i.id post

/-- The side conditions of folding an item pointer of type `tx` over the base `p` and the `load`
of type `tu` after it (`Sem.itemRead_ptr_ub`, `Sem.itemRead_slice_ub`), by the static type of
`p` (`T`): the base is a slice exactly when the fold reads a slice item; the item pointer is a
plain or nullable pointer (`Func.ptrTy`) whose pointee has the size of the loaded type; and its
alignment is the one the item read loads with (`Sem.itemLayout`). -/
def foldOk (T : InstId → Option TyId) (f : Func) (tx : TyId) (p : Val) (tu : TyId) (slice : Bool) :
    Bool :=
  match valTy T p with
  | some t =>
    f.sliceTy t == slice && f.ptrTy tx &&
      itemPtrAligned f.layouts[t]? f.layouts[tx]? f.layouts[tu]? &&
      match (pointee? f tx).bind (layoutOf f), layoutOf f tu with
      | some (size, _), some (size', _) => size == size'
      | _, _ => false
  | none => false

/-- The folded pair: `i` is an item pointer, `j` the `load` of it, both have their static types
in `T`, and the fold's side conditions hold. -/
def pairOk (T : InstId → Option TyId) (f : Func) (i j : Inst) (slice : Bool) : Bool :=
  match i.op, j.op with
  | .elemPtr p _, .load (.inst y) =>
    y == i.id && T i.id == some i.ty && T j.id == some j.ty && foldOk T f i.ty p j.ty slice
  | _, _ => false

section Ok
variable (r : Rel) (D : InstId → Bool) (F : InstId → Option Fold) (T : InstId → Option TyId)
  (f f' : Func)

mutual

/-- The obligation of a rewrite from `f` to `f'`, on a body of `f`: every dropped instruction is
debug information; every kept
`alloc` is a register local of `f'` exactly when it is one of `f`; a folded pair is admitted
only for `≼`, meets `pairOk`, and nothing after it in the rewritten body names its pointer; an
instruction that goes alone meets `aloneOk`; and for `≼` every kept instruction has its static
type in `T`. -/
def okBody : List Inst → Bool
  | [] => true
  | [i] =>
    match fused D F i with
    | some .alone => aloneOk r T f i []
    | some (.pair _) => false
    | none => okInst i
  | i :: j :: rest =>
    match fused D F i with
    | some (.pair slice) =>
      r == .ub && !D j.id && pairOk T f i j slice && freeBody i.id (dropBody D F rest) &&
        okBody rest
    | some .alone => aloneOk r T f i (dropBody D F (j :: rest)) && okBody (j :: rest)
    | none => okInst i && okBody (j :: rest)
termination_by l => (sizeOf l, 0)

def okInst (i : Inst) : Bool :=
  if D i.id then isDebug i.op
  else (r != .ub || T i.id == some i.ty) && match _h : i.op with
    | .alloc => regAlloc f' i.id i.ty == regAlloc f i.id i.ty &&
        copyAlloc f' i.id i.ty == copyAlloc f i.id i.ty
    | .block b | .loop b | .«try» _ b | .tryPtr _ b => okBody b.toList
    | .condBr _ t e => okBody t.toList && okBody e.toList
    | .switchBr _ cs e | .loopSwitchBr _ cs e => okCases cs.toList && okBody e.toList
    | _ => true
termination_by (sizeOf i, 1)
decreasing_by
  all_goals
    obtain ⟨id, ty, op⟩ := i
    simp only at _h
    subst _h
    simp_wf
    try simp only [sizeOf_toList]
    omega

def okCases : List SwitchCase → Bool
  | [] => true
  | sc :: more => okBody sc.body.toList && okCases more
termination_by l => (sizeOf l, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

end Ok

/-- The obligation of the rewrite `D`, `F` of the whole function `f`, with the static types
`T`; the function after has the stack blocks of `f`. -/
def dropOk (r : Rel) (D : InstId → Bool) (F : InstId → Option Fold) (T : InstId → Option TyId)
    (f : Func) : Bool :=
  okBody r D F T f (dropFunc D F f) f.body.toList && slotsOf (dropFunc D F f) == slotsOf f

/-! ## The static types -/

/-- The environment binds an instruction only at its static type. -/
def EnvT (T : InstId → Option TyId) (env : Env) : Prop := ∀ id t v, env id = some (t, v) → T id = some t

theorem EnvT.set {T : InstId → Option TyId} {env : Env} (h : EnvT T env) {id : InstId} {t : TyId}
    (hid : T id = some t) (v : Value) : EnvT T (env.set id t v) := by
  intro d t' v' hd
  simp only [Env.set] at hd
  split at hd
  · next he =>
    cases hd
    rw [he]
    exact hid
  · exact h d t' v' hd

/-- The address of a read-only copy keeps its type when it gets its value. -/
theorem EnvT.hold {T : InstId → Option TyId} {env : Env} (h : EnvT T env) (p : Val)
    (held : Option Value) : EnvT T (env.hold p held) := by
  intro d t v hd
  cases held <;> cases p <;> simp only [Env.hold] at hd <;> try exact h d t v hd
  rename_i a
  split at hd
  · subst_vars
    cases ha : env a with
    | none => rw [ha] at hd; cases hd
    | some q => rw [ha] at hd; cases hd; exact h a _ q.2 ha
  · exact h d t v hd

/-- The static type of an operand that the environment types. -/
theorem valTy_of_env {T : InstId → Option TyId} {env : Env} (hT : EnvT T env) {p : Val} {t : TyId}
    (h : operandTy env p = some t) : valTy T p = some t := by
  cases p <;> first
    | exact h
    | (rename_i a
       cases he : env a with
       | none => simp only [operandTy, he, Option.map_none] at h; cases h
       | some tv =>
         obtain ⟨t', v⟩ := tv
         simp only [operandTy, he, Option.map_some, Option.some.injEq] at h
         subst h
         exact hT _ _ _ he)

/-- The simulation's invariant: for `≼` every binding has its static type. -/
def Inv (r : Rel) (T : InstId → Option TyId) (env : Env) : Prop := r = .ub → EnvT T env

theorem Inv.set {r : Rel} {T : InstId → Option TyId} {env : Env} (h : Inv r T env) {id : InstId} {t : TyId}
    (hT : (r != .ub || T id == some t) = true) (v : Value) : Inv r T (env.set id t v) := fun hr =>
  (h hr).set (by subst hr; simpa only [bne_self_eq_false, Bool.false_or, beq_iff_eq] using hT) v

theorem Inv.hold {r : Rel} {T : InstId → Option TyId} {env : Env} (h : Inv r T env) (p : Val)
    (held : Option Value) : Inv r T (env.hold p held) := fun hr => (h hr).hold p held

/-- A step that never panics, followed by a stuck one, is stuck. -/
theorem bind_lift_stuck {α β : Type} {x : Result α}
    (hx : x.run = none ∨ ∃ a, x.run = some (.ok a)) (k : α → MemM β)
    (hk : ∀ a, k a = StateT.lift stuck) : (StateT.lift x : MemM α) >>= k = StateT.lift stuck := by
  have hk' : k = fun _ => StateT.lift stuck := funext hk
  subst hk'
  apply StateT.ext; intro m
  simp only [StateT.run_bind, StateT.run_lift]
  apply ExceptT.ext
  rcases hx with h | ⟨a, h⟩
  · simp only [ExceptT.run_bind, h]; rfl
  · simp only [ExceptT.run_bind, h]; rfl

/-- A pointer type of the semantics is a pointer type. -/
theorem ptrTy_ptr {f : Func} {t : TyId} (h : f.ptrTy t = true) :
    ∃ size k c, f.types[t]? = some (.ptr size k c) := by
  unfold Func.ptrTy Func.plainPtr plainPtrOf Func.nullPtr at h
  cases ht : f.types[t]? with
  | none => simp [ht] at h
  | some ty => cases ty <;> first | exact ⟨_, _, _, rfl⟩ | simp [ht] at h

/-- An integer constant is no pointer of a comparison. -/
theorem ptrVal_int (f : Func) (env : Env) (t : TyId) (n : Int) : ptrVal f env (.int t n) = stuck := by
  simp only [ptrVal, operandTy, Val.constTy?, operand, constVal]
  cases tyOf f t <;> first | rfl | (cases f.ptrTy t <;> rfl) | skip
  all_goals
    unfold packedConst
    cases hs : packedVal? f t
    · cases f.ptrTy t <;> rfl
    · cases hp : f.ptrTy t
      · rfl
      · exfalso
        unfold packedVal? packedStruct? packedUnion? at hs
        obtain ⟨size, k, c, ht⟩ := ptrTy_ptr hp
        simp_all

theorem optPtrVal_int (f : Func) (env : Env) (t : TyId) (n : Int) : optPtrVal f env (.int t n) = stuck := by
  simp only [optPtrVal, operandTy, Val.constTy?, Option.bind_some]
  split
  · next c ht =>
    have : operand f env (.int t n) = stuck := by
      simp only [operand, constVal, tyOf, ht, Option.getD_some]
      unfold packedConst packedVal? packedStruct? packedUnion?
      simp [ht]
    rw [this]; exact stuck_bind _
  · rfl

theorem ptrVal_unbound (f : Func) {env : Env} {p : InstId} (h : env p = none) :
    ptrVal f env (.inst p) = stuck := by
  simp only [ptrVal, operandTy, h, Option.map_none]

theorem optPtrVal_unbound (f : Func) {env : Env} {p : InstId} (h : env p = none) :
    optPtrVal f env (.inst p) = stuck := by
  simp only [optPtrVal, operandTy, h, Option.map_none, Option.bind_none]

/-- An item pointer over a base that the environment does not type is stuck. -/
theorem elemPtr_untyped (f : Func) {env : Env} (id : InstId) (ty : TyId) {p : Val} (idx : Val)
    (h : operandTy env p = none) : evalMem f env ⟨id, ty, .elemPtr p idx⟩ = StateT.lift stuck := by
  simp only [evalMem]
  split
  · simp only [lanePtrAt, h, Option.bind_none]
  refine bind_lift_stuck (indexOperand_run f env idx) _ fun k => ?_
  simp only [itemBase, h]
  rfl

/-! ## What the obligation says -/

section OkLemmas
variable {r : Rel} {D : InstId → Bool} {F : InstId → Option Fold} {T : InstId → Option TyId}
  {f f' : Func}

theorem okBody_cons {i : Inst} {rest : List Inst} (h : okBody r D F T f f' (i :: rest) = true)
    (hF : fused D F i = none) :
    okInst r D F T f f' i = true ∧ okBody r D F T f f' rest = true := by
  cases rest with
  | nil =>
    simp only [okBody, hF] at h
    exact ⟨h, by simp only [okBody]⟩
  | cons j rest => simpa only [okBody, hF, Bool.and_eq_true] using h

theorem fused_dropped {i : Inst} (hD : D i.id = true) : fused D F i = none := by
  simp only [fused, hD, ↓reduceIte]

/-- A folded pair, by the obligation. -/
theorem okBody_fuse {i : Inst} {rest : List Inst} {slice : Bool}
    (h : okBody r D F T f f' (i :: rest) = true) (hF : fused D F i = some (.pair slice)) :
    ∃ j rest2, rest = j :: rest2 ∧ r = .ub ∧ D j.id = false ∧ pairOk T f i j slice = true ∧
      freeBody i.id (dropBody D F rest2) = true ∧ okBody r D F T f f' rest2 = true := by
  cases rest with
  | nil => simp only [okBody, hF] at h; cases h
  | cons j rest2 =>
    simp only [okBody, hF, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    exact ⟨j, rest2, rfl, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- An instruction that goes alone, by the obligation. -/
theorem okBody_alone {i : Inst} {rest : List Inst} (h : okBody r D F T f f' (i :: rest) = true)
    (hF : fused D F i = some .alone) :
    r = .ub ∧ makesPtr f i.ty i.op = true ∧ T i.id = some i.ty ∧
      freeBody i.id (dropBody D F rest) = true ∧ okBody r D F T f f' rest = true := by
  cases rest with
  | nil =>
    simp only [okBody, hF, aloneOk, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, by simp only [dropBody]; exact h.2, by simp only [okBody]⟩
  | cons j rest2 =>
    simp only [okBody, hF, aloneOk, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- What `pairOk` says of a pair. -/
theorem pairOk_elim {id : InstId} {ty : TyId} {op : Op} {j : Inst} {slice : Bool}
    (h : pairOk T f ⟨id, ty, op⟩ j slice = true) :
    ∃ p idx, op = .elemPtr p idx ∧ j.op = .load (.inst id) ∧ T id = some ty ∧ T j.id = some j.ty ∧
      foldOk T f ty p j.ty slice = true := by
  unfold pairOk at h
  split at h
  · next p idx y hi hj =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hy, hTi⟩, hTj⟩, hfold⟩ := h
    simp only at hi
    subst hi
    subst hy
    exact ⟨p, idx, rfl, hj, hTi, hTj, hfold⟩
  · cases h

/-- A kept instruction that is no pointer formation does not go with a value. -/
theorem okBody_kept {id : InstId} {ty : TyId} {op : Op} {rest : List Inst}
    (h : okBody r D F T f f' (⟨id, ty, op⟩ :: rest) = true) (hD : D id = false)
    (hop : makesPtr f ty op = false) :
    F id = none ∧ okInst r D F T f f' ⟨id, ty, op⟩ = true ∧ okBody r D F T f f' rest = true := by
  cases hF : F id with
  | none =>
    exact ⟨rfl, okBody_cons h (by simp only [fused, hD, hF, Bool.false_eq_true, ↓reduceIte])⟩
  | some fo =>
    have hfu : fused D F ⟨id, ty, op⟩ = some fo := by
      simp only [fused, hD, hF, Bool.false_eq_true, ↓reduceIte]
    cases fo with
    | pair slice =>
      obtain ⟨j, rest2, _, _, _, hp, _, _⟩ := okBody_fuse h hfu
      obtain ⟨p, idx, hpair, _⟩ := pairOk_elim hp
      subst hpair
      exact Bool.noConfusion hop
    | alone => exact Bool.noConfusion ((okBody_alone h hfu).2.1.symm.trans hop)

/-- What the obligation says of a dropped instruction. -/
theorem okInst_dropped {id : InstId} {ty : TyId} {op : Op} (hD : D id = true)
    (h : okInst r D F T f f' ⟨id, ty, op⟩ = true) :
    isDebug op = true := by
  unfold okInst at h
  simpa only [hD, ↓reduceIte] using h

/-- An instruction that is no debug information is not dropped without a value. -/
theorem okBody_live {id : InstId} {ty : TyId} {op : Op} {rest : List Inst}
    (h : okBody r D F T f f' (⟨id, ty, op⟩ :: rest) = true) (hd : isDebug op = false) : D id ≠ true := fun hD =>
  Bool.noConfusion (hd.symm.trans (okInst_dropped hD (okBody_cons h (fused_dropped hD)).1))

/-- A kept instruction has its static type, for `≼`. -/
theorem okInst_ty {id : InstId} {ty : TyId} {op : Op} (hD : D id = false)
    (h : okInst r D F T f f' ⟨id, ty, op⟩ = true) : (r != .ub || T id == some ty) = true := by
  unfold okInst at h
  simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  exact h.1

/-- What `foldOk` says where the environment types the base. -/
theorem foldOk_elim {env : Env} (hT : EnvT T env) {tx tu : TyId} {p : Val} {slice : Bool} {t : TyId}
    (h : foldOk T f tx p tu slice = true) (ht : operandTy env p = some t) :
    f.sliceTy t = slice ∧ f.ptrTy tx = true ∧ ∃ a size al₁ al₂,
      ptrAlignOf f t = some a ∧ (pointee? f tx).bind (layoutOf f) = some (size, al₁) ∧
      layoutOf f tu = some (size, al₂) ∧ ptrAlignOf f tx = some (Nat.min a al₂) := by
  unfold foldOk at h
  rw [valTy_of_env hT ht] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hs, hp⟩, hax⟩, hm⟩ := h
  split at hm
  · next size al₁ size' al₂ hsz hlay =>
    obtain rfl : size = size' := by simpa using hm
    have hal : (f.layouts[tu]?).bind (·.align) = some al₂ := by
      simp only [layoutOf, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq, Prod.mk.injEq] at hlay
      obtain ⟨l, hl, _, _, _, hal, _, rfl⟩ := hlay
      rw [hl]; exact hal
    unfold itemPtrAligned at hax
    rw [hal] at hax
    split at hax
    · next a al ha hal' =>
      cases hal'
      exact ⟨hs, hp, a, size, al₁, al₂, ha, hsz, hlay, by simpa [ptrAlignOf] using hax⟩
    · cases hax
  · cases hm

end OkLemmas

/-! ## The simulation -/

/-- `c` running the body `b`. -/
abbrev dctx {M : Type → Type} (c : Ctx M) (b : Array Inst) : Ctx M := { c with func := c.func.withBody b }

/-- The item pointer that `elem_ptr` forms, of a type that is not a pointer to a lane. -/
def elemPtrP (f : Func) (env : Env) (tx : TyId) (p idx : Val) : MemM Zig.Ptr := do
  let k ← StateT.lift (indexOperand f env idx)
  let base ← itemBase f env p k
  let t := (operandTy env p).getD 0
  match (pointee? f tx).bind (layoutOf f), f.ptrTy tx with
  | some (size, _), true => projectTo f t tx base (itemPtr f t false size k)
  | _, _ => StateT.lift stuck

theorem volatileTy_of_ptrTy {f : Func} {t : TyId} (h : f.ptrTy t = true) : f.volatileTy t = false :=
  (Bool.or_eq_false_iff.1 (placeTy_ptrTy h)).1

/-- No step on a device through `p`, whatever the step is. -/
theorem deviceStep?_none {w : ProgramEnv} {f : Func} {env : Env} {p : Val} {mk mk' : MemM Value → EnvStep}
    {step step' : Zig.Device → Func → TyId → Zig.Ptr → Nat → MemM Value} (h : deviceStep? w f env p mk step = none) :
    deviceStep? w f env p mk' step' = none := by
  unfold deviceStep? at h ⊢
  split at h
  · split at h
    · cases h
    · rename_i hv; exact if_neg hv
  · rfl

/-- An item pointer on a device has no value if its type is not `volatile`. -/
theorem elemPtr_device {w : ProgramEnv} {f : Func} {env : Env} {x : InstId} {tx : TyId} {p idx : Val} {s : EnvStep}
    (hv : f.volatileTy tx = false) (h : envStep? w f env ⟨x, tx, .elemPtr p idx⟩ = some s) :
    ∃ y : MemM Unit, Silent y ∧ s = .address (y >>= fun _ => StateT.lift stuck) := by
  simp only [envStep?] at h
  split at h
  · cases h
  unfold deviceStep? at h
  split at h
  · split at h
    · rename_i t _ _ _
      cases h
      refine ⟨StateT.lift (volatileOperand f env t p) >>= fun _ => StateT.lift (indexOperand f env idx) >>= fun k =>
        checkCount f.unvolatile t k, Silent.bind (Silent.lift (volatileOperand_run _ _ _ _)) fun _ =>
          Silent.bind (Silent.lift (indexOperand_run _ _ _)) fun _ => checkCount_silent _ _ _, ?_⟩
      simp only [hv, bind_assoc]
      refine congrArg EnvStep.address (bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_)
      split
      · contradiction
      · rfl
    · cases h
  · cases h

/-- `elem_ptr` has a pointer value. -/
theorem evalMem_elemPtr (f : Func) (env : Env) (x : InstId) {tx : TyId} (p idx : Val) (hl : f.laneTy tx = false) :
    evalMem f env ⟨x, tx, .elemPtr p idx⟩ = elemPtrP f env tx p idx >>= fun q => pure (.ptr q) := by
  simp only [evalMem, elemPtrP, hl, Bool.false_eq_true, ↓reduceIte, bind_assoc]
  refine bind_congr fun k => bind_congr fun base => ?_
  rcases (pointee? f tx).bind (layoutOf f) with _ | ⟨size, snd⟩ <;> cases f.ptrTy tx <;> rfl

section Sim
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]
variable {r : Rel} {D : InstId → Bool} {F : InstId → Option Fold} {T : InstId → Option TyId}
  (c : Ctx M) (b : Array Inst)

/-- The folded pair: an item pointer and the `load` of it, against the item read, with the
bodies after them related in every environment that binds both. -/
theorem execInst_fold (hview : ∀ k, c.view k = none) {env : Env} (hT : EnvT T env) {x u : InstId}
    {tx tu : TyId} {p idx : Val} {slice : Bool} {rest post : List Inst}
    (hfold : foldOk T c.func tx p tu slice = true) (hfree : freeBody x post = true)
    (ih : ∀ v w, Ub (execBody c rest ((env.set x tx v).set u tu w))
      (execBody (dctx c b) post ((env.set x tx v).set u tu w))) :
    Ub (execInst c ⟨x, tx, .elemPtr p idx⟩ (⟨u, tu, .load (.inst x)⟩ :: rest) env)
      (execBody (dctx c b) (⟨u, tu, foldOp slice (.elemPtr p idx)⟩ :: post) env) := by
  cases ht : operandTy env p with
  | none =>
    have hno : envStep? c.prog.toProgramEnv c.func env ⟨x, tx, .elemPtr p idx⟩ = none := by
      simp only [envStep?]
      rw [deviceStep?_plain (fun t h => by rw [ht] at h; cases h), ite_self]
    simp only [execInst, evalStep, onEnv, hno,
      atomicOp, asmOp, Bool.false_eq_true, ↓reduceIte, elemPtr_untyped c.func x tx idx ht]
    exact Ub.of_le (stuck_le _ _)
  | some t =>
    obtain ⟨hs, hp, a, size, al₁, al₂, ha, hsz, hlay, hax⟩ := foldOk_elim hT hfold ht
    cases hd : envStep? c.prog.toProgramEnv c.func env ⟨x, tx, .elemPtr p idx⟩ with
    | some s =>
      -- On a device the item pointer of the type `tx`, which is not `volatile`, has no value.
      obtain ⟨y, hy, hs⟩ := elemPtr_device (volatileTy_of_ptrTy hp) hd
      simp only [execInst, evalStep, onEnv, hd, hs, atomicOp, Bool.false_eq_true, ↓reduceIte, EnvStep.run, liftMem_bind,
        bind_assoc]
      exact Ub.silent hy fun _ => Ub.of_le (stuck_le _ _)
    | none =>
    have hplain : ∀ {mk step}, deviceStep? c.prog.toProgramEnv c.func env p mk step = none :=
      deviceStep?_none (by simpa only [envStep?, laneTy_of_ptrTy hp, Bool.false_eq_true, ↓reduceIte] using hd)
    -- The run before: the pointer, the load through it, the rest.
    have hb : execInst c ⟨x, tx, .elemPtr p idx⟩ (⟨u, tu, .load (.inst x)⟩ :: rest) env =
        liftMem (elemPtrP c.func env tx p idx) >>= fun q =>
          liftMem (evalMem c.func (env.set x tx (.ptr q)) ⟨u, tu, .load (.inst x)⟩) >>= fun w =>
            execBody c rest ((env.set x tx (.ptr q)).set u tu w) := by
      have hl : ∀ q {mk step}, deviceStep? c.prog.toProgramEnv c.func (env.set x tx (.ptr q)) (.inst x) mk step = none :=
        fun q => deviceStep?_plain fun t h => by
          simp only [operandTy, Env.set, ↓reduceIte, Option.map_some, Option.some.injEq] at h
          rw [← h]; exact volatileTy_of_ptrTy hp
      have hu : ∀ q, envStep? c.prog.toProgramEnv c.func (env.set x tx (.ptr q)) ⟨u, tu, .load (.inst x)⟩ = none :=
        fun q => by simp only [envStep?]; exact hl q
      simp only [execInst, evalStep, onEnv, hd, hu, atomicOp, asmOp, Bool.false_eq_true, execBody, evalMem_elemPtr _ _ _ _ _ (laneTy_of_ptrTy hp), liftMem_bind,
        liftMem_pure, bind_assoc, pure_bind, operand, Env.set, ↓reduceIte, liftR_pure_bind]
    -- After the pair, the pointer's binding does not matter to the rewritten body.
    have hK : ∀ q w, Ub (execBody c rest ((env.set x tx (.ptr q)).set u tu w))
        (execBody (dctx c b) post (env.set u tu w)) := fun q w => by
      have h := ih (.ptr q) w
      rwa [execBody_off (dctx c b) x post _ _ ((EnvOff.unset x env tx (.ptr q)).set u tu w) hfree] at h
    rw [hb]
    cases slice with
    | false =>
      have hstep := itemRead_ptr_ub c.func env x u tx tu t p idx ht hs ha hp hsz hlay hax
      rw [evalMem_elemPtr _ _ _ _ _ (laneTy_of_ptrTy hp), bind_assoc] at hstep
      simp only [pure_bind] at hstep
      have ha' : execBody (dctx c b) (⟨u, tu, foldOp false (.elemPtr p idx)⟩ :: post) env =
          liftMem (evalMem c.func env ⟨u, tu, .ptrElemVal p idx⟩) >>= fun w =>
            execBody (dctx c b) post (env.set u tu w) := by
        have hi : envStep? c.prog.toProgramEnv c.func env ⟨u, tu, .ptrElemVal p idx⟩ = none := by
          simp only [envStep?]; exact hplain
        simp only [foldOp, Bool.false_eq_true, ↓reduceIte, execBody, execInst, evalStep, onEnv_withBody, atomicOp, asmOp, dctx,
          evalMem_withBody]
        simp only [onEnv, hi]
      rw [ha']
      exact Ub.bind_pair hstep hK
    | true =>
      have hstep := itemRead_slice_ub c.func env x u tx tu t p idx ht hs ha hp hsz hlay hax
      rw [evalMem_elemPtr _ _ _ _ _ (laneTy_of_ptrTy hp), bind_assoc] at hstep
      simp only [pure_bind] at hstep
      have ha' : execBody (dctx c b) (⟨u, tu, foldOp true (.elemPtr p idx)⟩ :: post) env =
          liftMem (evalMem c.func env ⟨u, tu, .sliceElemVal p idx⟩) >>= fun w =>
            execBody (dctx c b) post (env.set u tu w) := by
        cases p <;>
          simp only [foldOp, ↓reduceIte, execBody, execInst, evalStep, onEnv, envStep?, atomicOp, asmOp, Bool.false_eq_true, dctx,
            hview, evalMem_withBody]
      rw [ha']
      exact Ub.bind_pair hstep hK

/-- The statement of the simulation for a body in an environment. -/
abbrev Stmt (r : Rel) (D : InstId → Bool) (F : InstId → Option Fold) (T : InstId → Option TyId)
    (c : Ctx M) (b : Array Inst) (l : List Inst) (env : Env) : Prop :=
  Inv r T env → okBody r D F T c.func (c.func.withBody b) l = true →
    Rl r (execBody c l env) (execBody (dctx c b) (dropBody D F l) env)

/-- After a `load`, the statement holds for the rest of the body, whatever was loaded: what a
fold of the instruction before the `load` uses. -/
abbrev Next (r : Rel) (D : InstId → Bool) (F : InstId → Option Fold) (T : InstId → Option TyId)
    (c : Ctx M) (b : Array Inst) (i : Inst) (rest : List Inst) (env : Env) : Prop :=
  ∀ p, i.op = .load p → ∀ w, Stmt r D F T c b rest (env.set i.id i.ty w)

theorem execBody_drop_next (hview : r = .ub → ∀ k, c.view k = none) : ∀ l env,
    Stmt r D F T c b l env ∧ ∀ i rest, l = i :: rest → Next r D F T c b i rest env := by
  apply execBody.induct c
    (motive2 := fun i rest env =>
      (Inv r T env → okBody r D F T c.func (c.func.withBody b) (i :: rest) = true →
        Rl r (execInst c i rest env) (execBody (dctx c b) (dropBody D F (i :: rest)) env)) ∧
      Next r D F T c b i rest env)
    (motive4 := fun x cs el env => Inv r T env →
      okCases r D F T c.func (c.func.withBody b) cs = true →
      okBody r D F T c.func (c.func.withBody b) el.toList = true →
      Rl r (execSwitch c x cs el env)
        (execSwitch (dctx c b) x (dropCases D F cs) (dropBody D F el.toList).toArray env))
    (motive5 := fun id body env => Inv r T env →
      okBody r D F T c.func (c.func.withBody b) body.toList = true →
      Rl r (execLoop c id body env)
        (execLoop (dctx c b) id (dropBody D F body.toList).toArray env))
    (motive3 := fun id cs el env => Inv r T env →
      okCases r D F T c.func (c.func.withBody b) cs.toList = true →
      okBody r D F T c.func (c.func.withBody b) el.toList = true →
      Rl r (execDispatch c id cs el env)
        (execDispatch (dctx c b) id (dropCases D F cs.toList).toArray (dropBody D F el.toList).toArray env))
  case case1 =>
    intro env
    exact ⟨fun _ _ => by simp only [dropBody, execBody]; exact Rl.refl _, fun _ _ hl => by cases hl⟩
  case case2 =>
    intro i rest env ih
    exact ⟨fun henv hok => by simp only [execBody]; exact ih.1 henv hok,
      fun _ _ hl => by cases hl; exact ih.2⟩
  case case33 =>
    intro x el env ih henv _ hel
    simp only [dropCases, execSwitch]
    exact ih.1 henv hel
  case case34 =>
    intro x sc more el env ihb ihm henv hcs hel
    simp only [okCases, Bool.and_eq_true] at hcs
    simp only [dropCases, execSwitch, dctx, caseHit_withBody]
    exact Rl.bind_right fun hit => Rl.ite (ihb.1 henv hcs.1) (ihm henv hcs.2 hel)
  case case35 =>
    intro id body env ih henv hok
    simp only [execLoop]
    exact Rl.loop _ (Rl.iteration c (dctx c b) rfl rfl (ih.1 henv hok))
  case case32 =>
    intro id cs el env ih henv hcs hel
    simp only [execDispatch]
    refine Rl.loop _ (Rl.iteration c (dctx c b) rfl rfl (Rl.bind_right fun fr => ?_))
    cases fr.cells id with
    | none => exact Rl.refl _
    | some x => exact ih x henv hcs hel
  case case28 =>
    intro i rest env v cs el hop ih
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      unfold okInst at hi
      simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hi
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, selectorOf_withBody]
      exact Rl.bind_right fun _ => Rl.bind_right fun _ => ih henv hi.2.1 hi.2.2
    · exact absurd hD (okBody_live hok rfl)
  case case29 =>
    intro i rest env t v hop
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, -, -⟩ := okBody_kept hok hD rfl
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, selectorOf_withBody]
      exact Rl.refl _
    · exact absurd hD (okBody_live hok rfl)
  case case3 =>
    intro i rest env index hop v hv ih
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, hv]
      exact ih.1 (henv.set (okInst_ty hD hi) _) hrest
    · exact absurd hD (okBody_live hok rfl)
  case case4 =>
    intro i rest env index hop hv
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, hv]
      exact Rl.refl _
    · exact absurd hD (okBody_live hok rfl)
  case case5 =>
    intro i rest env body hop ihb ihr
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      have hT := okInst_ty hD hi
      unfold okInst at hi
      simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hi
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst]
      refine Rl.bind (ihb.1 henv hi.2) fun e => ?_
      cases e with
      | br t v =>
        by_cases ht : t = id
        · subst ht
          simp only [↓reduceIte]
          exact (ihr _ _ rfl).1 (henv.set hT _) hrest
        · simp only [ht, ↓reduceIte]
          exact Rl.refl _
      | rep t => exact Rl.refl _
      | ret v => exact Rl.refl _
    · exact absurd hD (okBody_live hok rfl)
  case case6 =>
    intro i rest env body hop ih
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      unfold okInst at hi
      simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hi
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst]
      exact ih henv hi.2
    · exact absurd hD (okBody_live hok rfl)
  case case7 =>
    intro i rest env t v hop
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, operand_withBody]
      exact Rl.refl _
    · exact absurd hD (okBody_live hok rfl)
  case case8 =>
    intro i rest env t hop
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst]
      exact Rl.refl _
    · exact absurd hD (okBody_live hok rfl)
  case case9 =>
    intro i rest env v hop
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, operand_withBody]
      exact Rl.refl _
    · exact absurd hD (okBody_live hok rfl)
  case case10 =>
    intro i rest env hop
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst]
      exact Rl.refl _
    · exact absurd hD (okBody_live hok rfl)
  case case11 =>
    intro i rest env hop
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst]
      exact Rl.refl _
    · exact absurd hD (okBody_live hok rfl)
  case case12 =>
    intro i rest env cv th el hop iht ihe
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      unfold okInst at hi
      simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hi
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, operand_withBody]
      exact Rl.bind_right fun w => Rl.bind_right fun bv =>
        Rl.ite (iht.1 henv hi.2.1) (ihe.1 henv hi.2.2)
    · exact absurd hD (okBody_live hok rfl)
  case case13 =>
    intro i rest env v cs el hop ih
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      unfold okInst at hi
      simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hi
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, selectorOf_withBody]
      exact Rl.bind_right fun x => ih x henv hi.2.1 hi.2.2
    · exact absurd hD (okBody_live hok rfl)
  case case14 =>
    intro i rest env hop hr ih
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hr
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      have hT := okInst_ty hD hi
      unfold okInst at hi
      simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hi
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, hi.2.1, hr, ↓reduceIte]
      exact Rl.bind_right fun _ => ih.1 (henv.set hT _) hrest
    · exact absurd hD (okBody_live hok rfl)
  case case15 =>
    intro i rest env hop hr v hv ih
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hr hv
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      have hT := okInst_ty hD hi
      unfold okInst at hi
      simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hi
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, hi.2.1, hr, Bool.false_eq_true, ↓reduceIte,
        allocVal?_withBody b c (i := ⟨id, ty, .alloc⟩) hi.2.2, hv]
      exact ih.1 (henv.set hT _) hrest
    · exact absurd hD (okBody_live hok rfl)
  case case16 =>
    intro i rest env hop hr hv
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hr hv
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      unfold okInst at hi
      simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hi
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, hi.2.1, hr, Bool.false_eq_true, ↓reduceIte,
        allocVal?_withBody b c (i := ⟨id, ty, .alloc⟩) hi.2.2, hv]
      exact Rl.refl _
    · exact absurd hD (okBody_live hok rfl)
  case case17 =>
    intro i rest env p hop ih
    refine ⟨fun henv hok => ?_, fun _ _ w => (ih w).1⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, operand_withBody, evalMem_withBody, onEnv_withBody, tyOf_withBody]
      exact Rl.bind_right fun v => (ih v).1 (henv.set (okInst_ty hD hi) _) hrest
    · exact absurd hD (okBody_live hok rfl)
  case case18 =>
    intro i rest env p v hop ih
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, operand_withBody, evalMem_withBody, onEnv_withBody, cellVal_withBody,
        cellWrite_withBody, refStore_withBody]
      exact Rl.bind_right fun held => (ih held).1 ((henv.hold p held).set (okInst_ty hD hi) _) hrest
    · exact absurd hD (okBody_live hok rfl)
  case case19 =>
    intro i rest env name nr sp args hop e he
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, he]
      exact Rl.refl _
    · exact absurd hD (okBody_live hok rfl)
  case case20 =>
    intro i rest env name nr sp args hop hn ih
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, hn, callValue_withBody]
      exact Rl.bind_right fun v => (ih v).1 (henv.set (okInst_ty hD hi) _) hrest
    · exact absurd hD (okBody_live hok rfl)
  case case30 =>
    intro i rest env callee args hnf hop ih
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody]
      rw [execInst_call hnf, execInst_call hnf]
      exact Rl.bind_right fun v => (ih v).1 (henv.set (okInst_ty hD hi) _) hrest
    · exact absurd hD (okBody_live hok rfl)
  case case21 =>
    intro i rest env n hop ih
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst]
      exact ih.1 henv hrest
    · rw [dropBody_drop D F rest hD]
      simp only [execInst]
      exact ih.1 henv (okBody_cons hok (fused_dropped hD)).2
  case case22 =>
    intro i rest env n v hop ih
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst]
      exact ih.1 henv hrest
    · rw [dropBody_drop D F rest hD]
      simp only [execInst]
      exact ih.1 henv (okBody_cons hok (fused_dropped hD)).2
  case case23 =>
    intro i rest env v eb hop ihr ihe
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      have hT := okInst_ty hD hi
      unfold okInst at hi
      simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hi
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, errUnionOperand_withBody]
      refine Rl.bind_right fun w => ?_
      cases w
      case errOk x => exact (ihr x).1 (henv.set hT _) hrest
      case errErr n => exact ihe.1 henv hi.2
      all_goals exact Rl.refl _
    · exact absurd hD (okBody_live hok rfl)
  case case24 =>
    intro i rest env k idx hop items hv ih
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, hv, sliceOperand_withBody,
        indexOperand_withBody, itemLayout_withBody]
      refine Rl.bind_right fun sa => Rl.bind_right fun j => ?_
      cases hI : itemLayout c.func ty sa.2 with
      | none => exact Rl.refl _
      | some lay => exact Rl.bind_right fun v => (ih v).1 (henv.set (okInst_ty hD hi) _) hrest
    · exact absurd hD (okBody_live hok rfl)
  case case25 =>
    intro i rest env k idx hop hv ih
    refine ⟨fun henv hok => ?_, fun p hp => by rw [hop] at hp; cases hp⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, hv, evalMem_withBody]
      exact Rl.bind_right fun v => (ih v).1 (henv.set (okInst_ty hD hi) _) hrest
    · exact absurd hD (okBody_live hok rfl)
  case case26 =>
    intro i rest env p hop
    refine ⟨fun henv hok => ?_, fun q hq => by rw [hop] at hq; cases hq⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, retLoadVal_withBody]
      exact Rl.refl _
    · exact absurd hD (okBody_live hok rfl)
  case case27 =>
    intro i rest env p eb hop ihr ihe
    refine ⟨fun henv hok => ?_, fun q hq => by rw [hop] at hq; cases hq⟩
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hD : D id
    · obtain ⟨hF, hi, hrest⟩ := okBody_kept hok hD rfl
      have hT := okInst_ty hD hi
      unfold okInst at hi
      simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hi
      rw [dropBody_keep D F rest hD hF]
      simp only [dropInst, execBody, execInst, dctx, evalMem_withBody]
      refine Rl.bind (Rl.refl _) fun w => ?_
      cases w
      case errOk x => exact (ihr x).1 (henv.set hT _) hrest
      case errErr n => exact ihe.1 henv hi.2
      all_goals exact Rl.refl _
    · exact absurd hD (okBody_live hok rfl)
  case case31 =>
    intro i rest env h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 ih
    refine ⟨fun henv hok => ?_, fun p hp => (h12 p hp).elim⟩
    obtain ⟨id, ty, op⟩ := i
    cases hD : D id
    · cases hF : F id with
      | some fo =>
        have hfu : fused D F ⟨id, ty, op⟩ = some fo := by
          simp only [fused, hD, hF, Bool.false_eq_true, ↓reduceIte]
        cases fo
        case alone =>
          -- A pointer formation that nothing reads: silent before, absent after.
          obtain ⟨hr, hform, hTx, hfree, hrest⟩ := okBody_alone hok hfu
          subst hr
          rw [dropBody_alone D F rest hD hF,
            Renumber.execInst_default h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h23 h15 h16 h17 h18 h19
              h20 h21 h22]
          have hop : formation op = true ∨ deviceOp op = false := by
            cases op <;> first | exact .inl rfl | exact .inr rfl | (simp [makesPtr, formation, ptrCast] at hform)
          have he : (evalStep c.prog.toProgramEnv c.func env ⟨id, ty, op⟩ : StateT Frame M Value) =
              liftMem (evalOn c.prog.toProgramEnv c.func env ⟨id, ty, op⟩) := by
            rw [← onEnv_evalOn _ _ _ _ _ hop]
            cases op <;> first | rfl | (simp [makesPtr, formation, ptrCast] at hform)
          rw [he]
          refine Ub.silent (evalOn_makesPtr _ c.func env id ty hform) fun v => ?_
          have h := (ih v).1 (henv.set (by simp only [hTx, beq_self_eq_true, Bool.or_true]) v) hrest
          rwa [execBody_off (dctx c b) id _ _ _ (EnvOff.unset id env ty v) hfree] at h
        -- A folded pair: the item pointer `id` and the `load` after it.
        rename_i slice
        obtain ⟨j, rest2, hrest, hr, hDj, hp, hfree, hrest2⟩ := okBody_fuse hok hfu
        subst hrest
        subst hr
        obtain ⟨jid, jty, jop⟩ := j
        obtain ⟨p, idx, hop, hjop, hTx, hTu, hfold⟩ := pairOk_elim hp
        simp only at hjop hTu hfold hDj
        subst hop
        subst hjop
        rw [dropBody_fuse D F rest2 hD hF]
        have henv₂ : ∀ v w, Inv .ub T ((env.set id ty v).set jid jty w) := fun v w =>
          (henv.set (by simp only [hTx, beq_self_eq_true, Bool.or_true]) v).set
            (by simp only [hTu, beq_self_eq_true, Bool.or_true]) w
        exact execInst_fold c b (hview rfl) (henv rfl) hfold hfree fun v w =>
          (ih v).2 _ _ rfl (.inst id) rfl w (henv₂ v w) hrest2
      | none =>
        obtain ⟨hi, hrest⟩ := okBody_cons hok (by simp only [fused, hD, hF, Bool.false_eq_true, ↓reduceIte])
        have ih' : ∀ v, Rl r (execBody c rest (env.set id ty v))
            (execBody (dctx c b) (dropBody D F rest) (env.set id ty v)) :=
          fun v => (ih v).1 (henv.set (okInst_ty hD hi) _) hrest
        rw [dropBody_keep D F rest hD hF]
        clear ih hok hi hrest henv
        cases op
        case call cv args => exact (h23 _ _ rfl).elim
        case sliceElemVal sv idx =>
          cases sv <;> first
            | exact (h18 _ _ rfl).elim
            | (simp only [dropInst, execBody, execInst, dctx, evalStep_withBody]
               exact Rl.bind_right ih')
        all_goals first
          | exact (h1 _ rfl).elim | exact (h2 _ rfl).elim | exact (h3 _ rfl).elim
          | exact (h4 _ _ rfl).elim | exact (h5 _ rfl).elim | exact (h6 _ rfl).elim | exact (h7 rfl).elim
          | exact (h8 rfl).elim | exact (h9 _ _ _ rfl).elim | exact (h10 _ _ _ rfl).elim
          | exact (h11 rfl).elim | exact (h12 _ rfl).elim | exact (h13 _ _ rfl).elim
          | exact (h15 _ rfl).elim | exact (h16 _ _ rfl).elim | exact (h17 _ _ rfl).elim
          | exact (h19 _ rfl).elim | exact (h20 _ _ rfl).elim | exact (h21 _ _ _ rfl).elim
          | exact (h22 _ _ rfl).elim
          | (simp only [dropInst, execBody, execInst, dctx, evalStep_withBody]
             exact Rl.bind_right ih')
    · have h := okInst_dropped hD (okBody_cons hok (fused_dropped hD)).1
      cases op <;> first
        | exact (h15 _ rfl).elim | exact (h16 _ _ rfl).elim
        | (simp [isDebug] at h)

/-- The body before the rewrite and the body after it, in the same environment and frame, in
the relation `r`. -/
theorem execBody_drop (hview : r = .ub → ∀ k, c.view k = none) (l : List Inst) (env : Env)
    (henv : Inv r T env) (hok : okBody r D F T c.func (c.func.withBody b) l = true) :
    Rl r (execBody c l env) (execBody (dctx c b) (dropBody D F l) env) :=
  (execBody_drop_next c b hview l env).1 henv hok

end Sim

/-! ## Functions -/

section Lift
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]

/-- `execFunc` before and after a rewrite that meets its obligation. -/
theorem execFunc_drop {r : Rel} {D : InstId → Bool} {F : InstId → Option Fold}
    {T : InstId → Option TyId} (prog : Prog) (o : Oracle M) (f : Func) (args : List Value)
    (hok : dropOk r D F T f = true) :
    RlM r (execFunc prog o f args) (execFunc prog o (dropFunc D F f) args) :=
  have hok := (Bool.and_eq_true _ _).mp hok
  execFunc_of_body prog o f _ args (beq_iff_eq.mp hok.2) fun slots =>
    (execBody_drop (r := r) (D := D) (F := F) (T := T) ⟨prog, f, args, o, fun _ => none, slots⟩
      (dropBody D F f.body.toList).toArray (fun _ _ => rfl) f.body.toList (fun _ => none)
      (fun _ _ _ _ h => by cases h) hok.1).run {}

/-- **Dropping debug information preserves a function's execution** (V02, the debug
instructions that Canon's dropping rewrites remove): for every function, every set of
instruction IDs that names only `line` and `dbg` instructions and whose drop keeps each `alloc`'s
register classification (`dropOk .eq`), every argument list, the full memory and every oracle. -/
theorem execFunc_dropDebug {D : InstId → Bool} {F : InstId → Option Fold} {T : InstId → Option TyId}
    (prog : Prog) (o : Oracle M) (f : Func) (args : List Value) (hok : dropOk .eq D F T f = true) :
    execFunc prog o (dropFunc D F f) args = execFunc prog o f args :=
  (execFunc_drop prog o f args hok : execFunc prog o f args = _).symm

/-- **Folding an item pointer and its `load`, and dropping a pointer formation that nothing
reads, refine a function's execution up to illegal behaviour before** (V02, Canon `itemReads`,
`dropDeadAllocPlaceholders` and `dropDeadRuntimeLanePtrs`): for every function, every rewrite that
drops debug information, folds item pointers with the `load` directly after them under the
fold's static side conditions, and drops pointer formations and casts that nothing after them names
(`dropOk .ub`), every argument list, the full memory and every oracle, the function before is
stuck, illegal, or has the outcome of the function after (`≼`). It is no refinement in `⊑`: the
function before forms the pointer, which is illegal for an index past the count and for a base
outside its block. -/
theorem execFunc_drop_ub {D : InstId → Bool} {F : InstId → Option Fold} {T : InstId → Option TyId}
    (prog : Prog) (o : Oracle M) (f : Func) (args : List Value) (hok : dropOk .ub D F T f = true) :
    UbM (execFunc prog o f args) (execFunc prog o (dropFunc D F f) args) :=
  execFunc_drop prog o f args hok

/-- Where the function before the rewrite returns or panics on the memory `m` otherwise than by
illegal behaviour, the function after has the same outcome. -/
theorem execFunc_drop_ub_eq {D : InstId → Bool} {F : InstId → Option Fold} {T : InstId → Option TyId}
    (prog : Prog) (o : Oracle) (f : Func) (args : List Value) (hok : dropOk .ub D F T f = true)
    (m : Zig.Mem) (hs : ((execFunc prog o f args).run m).run ≠ none)
    (hi : ((execFunc prog o f args).run m).run ≠ some (.error .illegal)) :
    ((execFunc prog o (dropFunc D F f) args).run m).run = ((execFunc prog o f args).run m).run := by
  rcases ubM_memM.mp (execFunc_drop_ub prog o f args hok) m with h | h | h
  · exact absurd h hs
  · exact absurd h hi
  · exact h.symm

end Lift

end Air2Lean.Drop
