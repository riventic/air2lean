import Air2Lean.SemDrop

/-!
# Forwarding a read-only copy preserves a function's execution

Sema lowers `&v` of a constant value `v` to a copy: an `alloc`, one `store` of `v`, casts to const
pointers and `load`s through them, or through pointers to parts: a field, or the length of a slice.
`Raw.forwardReadOnlyCopies` (Canon) drops the copy, makes a pointer to a part that part of `v`, and lets every
use of such a `load` name the value itself. `Sem` gives such an `alloc` no memory block (`Value.ref`,
SEM-06): its address holds the value, from the `store` on. This module states what the rewrite does
to `Sem.execFunc`, for every function, every set of forwarded copies, every argument list, the full
memory and every call oracle: the function after the rewrite **refines** the function before it
(`⊑`, `execFunc_forward_le`).

It is no equality: a function before may be stuck at a copy that it cannot read (a source at another
type), and the function after it has no such step (`tests/roadmap/air-semantics/CanonCopies.lean` has
the boundaries).

The rewrite is one walk (`fwdBody`) that carries what it knows of the instructions that it dropped
(`Roles`): a copy without a value (`new`), an address of a copy that holds the value of `y` (`ref y`),
the value of `y` (`val y`). A pointer to a part is not dropped: the part takes its place (`proj`), and
its address then holds the value of that instruction. What it knows is scoped as `Sem`'s environment is: a nested body starts
from what its instruction knows, and the rest after it does too. So no dominance test is needed: a
read that the walk does not know to run after the `store` is no instruction that it drops, and
`okBody` refuses its operand.

The per-function obligation is the decidable `okBody`: no kept instruction names a dropped one but as
a value; none binds an instruction that a role names; and a kept `alloc` has the same class after the
rewrite (`Sem.regAlloc`, `Sem.copyAlloc`). `CanonCertificate.copyBound` evaluates it.

This is a compiler-correctness statement about `Sem`, not a program judgment or premise.
-/

namespace Air2Lean.Copies

open Zig hiding Env
open Air2Lean.Sem Air2Lean.Renumber Lean.Order

/-! ## The rewrite -/

/-- What an instruction that the rewrite dropped was: the address of a copy without a value
(`new`), of a copy that holds the value of `y` (`ref y`), the value of `y` (`val y`), or nothing
that is used (`dead`: a `store`). -/
inductive Role where
  | new
  | ref (y : InstId)
  | val (y : InstId)
  | dead

/-- The instruction whose value the role holds. -/
def Role.src : Role → Option InstId
  | .ref y | .val y => some y
  | _ => none

/-- The dropped instructions in scope, the latest first. -/
abbrev Roles := List (InstId × Role)

/-- The instruction that holds the value of `j` after the rewrite. -/
def ren (R : Roles) (j : InstId) : InstId :=
  match R.lookup j with
  | some (.val y) => y
  | _ => j

/-- The operand has a value after the rewrite: it names no dropped instruction but one that `ren`
replaces. -/
def use (R : Roles) : Val → Bool
  | .inst j => match R.lookup j with
    | none | some (.val _) => true
    | _ => false
  | _ => true

/-- No role names `i`, as its instruction or as its source: `i` may be bound anew. -/
def fresh (R : Roles) (i : InstId) : Bool := R.all fun (k, r) => k != i && r.src != some i

/-- What is known after the instruction `i`, if the rewrite drops it; `S` selects the `alloc`s of
the copies. -/
def step (S : Inst → Bool) (f : Func) (R : Roles) (i : Inst) : Option Roles :=
  match i.op with
  | .alloc => if S i then some ((i.id, .new) :: R) else none
  | .store (.inst a) (.inst s) => match R.lookup a with
    | some .new =>
      if use R (.inst s) then some ((i.id, .dead) :: (a, .ref (ren R s)) :: R) else none
    | _ => none
  | .bitcast _ (.inst a) => match R.lookup a with
    | some (.ref y) => if f.ptrTy i.ty then some ((i.id, .ref y) :: R) else none
    | _ => none
  | .load (.inst b) => match R.lookup b with
    | some (.ref y) => some ((i.id, .val y) :: R)
    | _ => none
  | .dbg _ (some (.inst j)) => if (R.lookup j).isSome then some R else none
  | _ => none

/-- What the rewrite makes of `i`, a pointer to a part of a dropped copy, a field or the length of a slice: that
part of the copy's value, in the place of the pointer. The slot of `i` then holds what the pointer's address
held (`ref`). -/
def proj (f : Func) (R : Roles) (i : Inst) : Option Inst :=
  let part (a : InstId) (op : InstId → Op) : Option Inst := match R.lookup a with
    | some (.ref y) => (pointee? f i.ty).map fun c => ⟨i.id, c, op y⟩
    | _ => none
  match i.op with
  | .fieldPtr (.inst a) idx => part a fun y => .structFieldVal (.inst y) idx
  | .sliceFieldPtr true (.inst a) => part a fun y => .sliceLen (.inst y)
  | _ => none

section Rewrite
variable (S : Inst → Bool) (f : Func)

mutual

/-- A body without the forwarded copies, nested bodies included, with every use of a dropped `load`
renamed to the value's instruction. -/
def fwdBody (R : Roles) : List Inst → List Inst
  | [] => []
  | i :: rest => match step S f R i with
    | some R' => fwdBody R' rest
    | none => match proj f R i with
      | some i' => i' :: fwdBody ((i.id, .ref i.id) :: R) rest
      | none => fwdInst R i :: fwdBody R rest
termination_by l => (sizeOf l, 0)

def fwdInst (R : Roles) (i : Inst) : Inst :=
  let op := match _h : i.op with
    | .block b => .block (fwdBody R b.toList).toArray
    | .loop b => .loop (fwdBody R b.toList).toArray
    | .condBr v t e =>
      .condBr (renVal (ren R) v) (fwdBody R t.toList).toArray (fwdBody R e.toList).toArray
    | .switchBr v cs e =>
      .switchBr (renVal (ren R) v) (fwdCases R cs.toList).toArray (fwdBody R e.toList).toArray
    | .loopSwitchBr v cs e =>
      .loopSwitchBr (renVal (ren R) v) (fwdCases R cs.toList).toArray (fwdBody R e.toList).toArray
    | .«try» v b => .«try» (renVal (ren R) v) (fwdBody R b.toList).toArray
    | .tryPtr v b => .tryPtr (renVal (ren R) v) (fwdBody R b.toList).toArray
    | op => renFlat (ren R) op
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

def fwdCases (R : Roles) : List SwitchCase → List SwitchCase
  | [] => []
  | sc :: more =>
    { items := sc.items.map (renVal (ren R)),
      ranges := sc.ranges.map fun (l, h) => (renVal (ren R) l, renVal (ren R) h),
      body := (fwdBody R sc.body.toList).toArray } :: fwdCases R more
termination_by cs => (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

/-! ## The obligation -/

variable (K : Inst → Bool)

mutual

/-- Every kept instruction of the body binds an instruction that no role names and uses the dropped
ones as values only; `K` holds of every kept `alloc`. -/
def okBody (R : Roles) : List Inst → Bool
  | [] => true
  | i :: rest => match step S f R i with
    | some R' => okBody R' rest
    | none => match proj f R i with
      | some _ => fresh R i.id && okBody ((i.id, .ref i.id) :: R) rest
      | none => okInst R i && okBody R rest
termination_by l => (sizeOf l, 0)

def okInst (R : Roles) (i : Inst) : Bool :=
  fresh R i.id && match _h : i.op with
    | .alloc => K i
    | .block b | .loop b => okBody R b.toList
    | .br t v => ren R t == t && use R v
    | .«repeat» t => ren R t == t
    | .condBr v t e => use R v && (okBody R t.toList && okBody R e.toList)
    | .switchBr v cs e | .loopSwitchBr v cs e => use R v && (okCases R cs.toList && okBody R e.toList)
    | .switchDispatch t v => ren R t == t && use R v
    | .«try» v b | .tryPtr v b => use R v && okBody R b.toList
    | .retLoad p => use R p
    | op => (topVals op).all (use R)
termination_by (sizeOf i, 1)
decreasing_by
  all_goals
    obtain ⟨id, ty, op⟩ := i
    simp only at _h
    subst _h
    simp_wf
    try simp only [sizeOf_toList]
    omega

def okCases (R : Roles) : List SwitchCase → Bool
  | [] => true
  | sc :: more =>
    (sc.items.toList.all (use R) && sc.ranges.toList.all fun (l, h) => use R l && use R h) &&
      (okBody R sc.body.toList && okCases R more)
termination_by cs => (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

end Rewrite

/-! ## The environments -/

/-- What `env` and the environment `env'` after the rewrite hold of the instruction `j` with the role
`r`: a dropped address holds the value that its source has in `env'`, at the source's type, and a
dropped `load` has it. -/
def RoleOk (env env' : Env) (j : InstId) : Option Role → Prop
  | none => env j = env' j
  | some .new => env j = none ∨ ∃ t, env j = some (t, .refNew)
  | some (.ref y) => ∃ u t v, env j = some (u, .ref t v) ∧ env' y = some (t, v) ∧ v.noCell = true
  | some (.val y) => ∃ t v, env j = some (t, v) ∧ env' y = some (t, v) ∧ v.noCell = true
  | some .dead => True

/-- The two environments hold the same but for the dropped instructions. -/
def Inv (R : Roles) (env env' : Env) : Prop := ∀ j, RoleOk env env' j (R.lookup j)

theorem lookup_cons (k : InstId) (r : Role) (R : Roles) (j : InstId) :
    List.lookup j ((k, r) :: R) = if j = k then some r else R.lookup j := by
  simp only [List.lookup]
  by_cases h : j = k
  · subst h; simp
  · simp [h, beq_eq_false_iff_ne.mpr h]

theorem fresh_lookup {R : Roles} {i : InstId} (h : fresh R i = true) :
    R.lookup i = none ∧ ∀ j r, R.lookup j = some r → r.src ≠ some i := by
  induction R with
  | nil => exact ⟨rfl, fun _ _ h => by cases h⟩
  | cons p R ih =>
    obtain ⟨k, r⟩ := p
    simp only [fresh, List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨hk, hr⟩, hR⟩ := h
    obtain ⟨h1, h2⟩ := ih hR
    refine ⟨by rw [lookup_cons, ite_eq_right fun h => hk h.symm]; exact h1, fun j q hq => ?_⟩
    rw [lookup_cons] at hq
    split at hq
    · cases hq; exact hr
    · exact h2 j q hq

/-- A kept instruction binds its value in both environments. -/
theorem Inv.set {R : Roles} {env env' : Env} (h : Inv R env env') {i : InstId}
    (hi : fresh R i = true) (t : TyId) (v : Value) : Inv R (env.set i t v) (env'.set i t v) := by
  obtain ⟨h1, h2⟩ := fresh_lookup hi
  intro j
  have hj := h j
  by_cases hji : j = i
  · subst hji
    rw [h1]
    simp only [RoleOk, Env.set, ↓reduceIte]
  · have hs : ∀ y r, R.lookup j = some r → r.src = some y → env'.set i t v y = env' y := by
      intro y r hr hy
      have : y ≠ i := fun he => h2 j r hr (he ▸ hy)
      simp only [Env.set, this, ↓reduceIte]
    cases hr : R.lookup j with
    | none => rw [hr] at hj; simpa only [RoleOk, Env.set, hji, ↓reduceIte] using hj
    | some r =>
      rw [hr] at hj
      cases r
      case new | dead => simpa only [RoleOk, Env.set, hji, ↓reduceIte] using hj
      case ref y | val y =>
        simp only [RoleOk, hs y _ hr rfl]
        simpa only [RoleOk, Env.set, hji, ↓reduceIte] using hj

/-- A dropped instruction binds its value before the rewrite only. -/
theorem Inv.drop {R : Roles} {env env' : Env} (h : Inv R env env') (i : InstId) (r : Role) {t : TyId}
    {v : Value} (hr : RoleOk (env.set i t v) env' i (some r)) :
    Inv ((i, r) :: R) (env.set i t v) env' := by
  intro j
  rw [lookup_cons]
  by_cases hji : j = i
  · subst hji; simpa only [↓reduceIte] using hr
  · have hj := h j
    simp only [hji, ↓reduceIte]
    cases hR : R.lookup j with
    | none => rw [hR] at hj; simpa only [RoleOk, Env.set, hji, ↓reduceIte] using hj
    | some q => rw [hR] at hj; cases q <;> simpa only [RoleOk, Env.set, hji, ↓reduceIte] using hj

/-- A pointer to a field of a dropped copy binds the address of the field before the rewrite, and the field
after it. -/
theorem Inv.proj {R : Roles} {env env' : Env} (h : Inv R env env') {i : InstId} (hi : fresh R i = true)
    (t c : TyId) {w : Value} (hw : w.noCell = true) :
    Inv ((i, .ref i) :: R) (env.set i t (.ref c w)) (env'.set i c w) := by
  have he : (env.set i c w).set i t (.ref c w) = env.set i t (.ref c w) := by
    funext j
    simp only [Env.set]
    split <;> rfl
  rw [← he]
  refine (h.set hi c w).drop i (.ref i) ⟨t, c, w, ?_, ?_, hw⟩ <;> simp only [Env.set, ↓reduceIte]

/-- The store to a dropped copy `a` gives its address the value of `y`. -/
theorem Inv.dropHold {R : Roles} {env env' : Env} (h : Inv R env env') {a y : InstId} {u t : TyId}
    {w : Value} (ha : env a = some (u, .refNew)) (hy : env' y = some (t, w)) (hw : w.noCell = true) :
    Inv ((a, .ref y) :: R) (env.hold (.inst a) (some (.ref t w))) env' := by
  intro j
  rw [lookup_cons]
  by_cases hja : j = a
  · subst hja
    simp only [RoleOk, Env.hold, ↓reduceIte, ha, Option.map_some]
    exact ⟨u, t, w, rfl, hy, hw⟩
  · have hj := h j
    simp only [hja, ↓reduceIte]
    cases hR : R.lookup j with
    | none => rw [hR] at hj; simpa only [RoleOk, Env.hold, hja, ↓reduceIte] using hj
    | some q => rw [hR] at hj; cases q <;> simpa only [RoleOk, Env.hold, hja, ↓reduceIte] using hj

/-- The store to a kept copy gives its address the value in both environments. -/
theorem Inv.hold {R : Roles} {env env' : Env} (h : Inv R env env') {a : InstId} {u : TyId}
    (ha : env a = some (u, .refNew)) (hR : R.lookup a = none) (w : Value) :
    Inv R (env.hold (.inst a) (some w)) (env'.hold (.inst a) (some w)) := by
  have ha' : env' a = some (u, .refNew) := by
    have := h a; rw [hR] at this; rw [← this]; exact ha
  intro j
  have hj := h j
  by_cases hja : j = a
  · subst hja
    rw [hR]
    simp only [RoleOk, Env.hold, ↓reduceIte, ha, ha']
  · have hs : ∀ y t v, env' y = some (t, v) → v.noCell = true →
        env'.hold (.inst a) (some w) y = env' y := by
      intro y t v hy hv
      have : y ≠ a := by
        intro he
        rw [he, ha'] at hy
        cases hy
        cases hv
      simp only [Env.hold, this, ↓reduceIte]
    cases hr : R.lookup j with
    | none => rw [hr] at hj; simpa only [RoleOk, Env.hold, hja, ↓reduceIte] using hj
    | some r =>
      rw [hr] at hj
      cases r
      case new | dead => simpa only [RoleOk, Env.hold, hja, ↓reduceIte] using hj
      case ref y =>
        obtain ⟨u, t, v, h1, h2, h3⟩ := hj
        exact ⟨u, t, v, by simpa only [Env.hold, hja, ↓reduceIte] using h1, by rw [hs y t v h2 h3]; exact h2, h3⟩
      case val y =>
        obtain ⟨t, v, h1, h2, h3⟩ := hj
        exact ⟨t, v, by simpa only [Env.hold, hja, ↓reduceIte] using h1, by rw [hs y t v h2 h3]; exact h2, h3⟩

/-- After the rewrite, `ren` gives the instruction that holds the value of `j`. -/
theorem Inv.get {R : Roles} {env env' : Env} (h : Inv R env env') {j : InstId}
    (hu : use R (.inst j) = true) : env' (ren R j) = env j := by
  have hj := h j
  simp only [use] at hu
  unfold ren
  split at hu
  · rename_i hR; rw [hR] at hj ⊢; exact hj.symm
  · rename_i y hR
    rw [hR] at hj ⊢
    obtain ⟨t, v, h1, h2, -⟩ := hj
    rw [h1]; exact h2
  · cases hu

/-- An operand that is no dropped address reads the same after the rewrite. -/
theorem Inv.agree {R : Roles} {env env' : Env} (h : Inv R env env') (f : Func) {v : Val}
    (hu : use R v = true) : Agree (ren R) f env' env v := by
  cases v
  case inst j => simp only [Agree, renVal, operand, operandTy, h.get hu, and_self]
  all_goals exact ⟨operand_const_ren _ f _ _ _ (by simp), rfl⟩

theorem Inv.agrees {R : Roles} {env env' : Env} (h : Inv R env env') (f : Func) {op : Op}
    (hu : (topVals op).all (use R) = true) : ∀ v ∈ topVals op, Agree (ren R) f env' env v :=
  fun v hv => h.agree f (List.all_eq_true.mp hu v hv)

/-! ## The steps of a dropped instruction -/

section Steps
variable {S : Inst → Bool} {f : Func} {R R' : Roles} {id : InstId} {ty : TyId}

theorem step_store {p v : Val} (h : step S f R ⟨id, ty, .store p v⟩ = some R') :
    ∃ a s, p = .inst a ∧ v = .inst s ∧ R.lookup a = some .new ∧ use R (.inst s) = true ∧
      R' = (id, .dead) :: (a, .ref (ren R s)) :: R := by
  cases p <;> try (cases h; done)
  cases v <;> try (cases h; done)
  rename_i a s
  simp only [step] at h
  split at h
  · rename_i hR
    by_cases hu : use R (.inst s) = true
    · simp only [hu, ↓reduceIte, Option.some.injEq] at h
      exact ⟨a, s, rfl, rfl, hR, hu, h.symm⟩
    · simp only [hu, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  · cases h

theorem step_cast {safe : Bool} {v : Val} (h : step S f R ⟨id, ty, .bitcast safe v⟩ = some R') :
    ∃ a y, v = .inst a ∧ R.lookup a = some (.ref y) ∧ f.ptrTy ty = true ∧
      R' = (id, .ref y) :: R := by
  cases v <;> try (cases h; done)
  rename_i a
  simp only [step] at h
  split at h
  · rename_i y hR
    by_cases hp : f.ptrTy ty = true
    · simp only [hp, ↓reduceIte, Option.some.injEq] at h
      exact ⟨a, y, rfl, hR, hp, h.symm⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  · cases h

theorem step_load {p : Val} (h : step S f R ⟨id, ty, .load p⟩ = some R') :
    ∃ a y, p = .inst a ∧ R.lookup a = some (.ref y) ∧ R' = (id, .val y) :: R := by
  cases p <;> try (cases h; done)
  rename_i a
  simp only [step] at h
  split at h
  · rename_i y hR
    cases h
    exact ⟨a, y, rfl, hR, rfl⟩
  · cases h

/-- The operation `op` is a pointer to a part of the place `a`, and `op'` is that part of the value of `y`. -/
def PartOf (a y : InstId) (op op' : Op) : Prop :=
  (∃ idx, op = .fieldPtr (.inst a) idx ∧ op' = .structFieldVal (.inst y) idx) ∨
    (op = .sliceFieldPtr true (.inst a) ∧ op' = .sliceLen (.inst y))

theorem proj_part {op : Op} {i' : Inst} (h : proj f R ⟨id, ty, op⟩ = some i') :
    ∃ a y c op', PartOf a y op op' ∧ R.lookup a = some (.ref y) ∧ pointee? f ty = some c ∧ i' = ⟨id, c, op'⟩ := by
  cases op <;> try (cases h; done)
  case fieldPtr p idx =>
    cases p <;> try (cases h; done)
    rename_i a
    simp only [proj] at h
    split at h
    · rename_i y hR
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨a, y, c, _, .inl ⟨idx, rfl, rfl⟩, hR, hc, rfl⟩
    · cases h
  case sliceFieldPtr len p =>
    cases len <;> cases p <;> try (cases h; done)
    rename_i a
    simp only [proj] at h
    split at h
    · rename_i y hR
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨a, y, c, _, .inr ⟨rfl, rfl⟩, hR, hc, rfl⟩
    · cases h

theorem step_dbg {n : Option String} {v : Option Val} (h : step S f R ⟨id, ty, .dbg n v⟩ = some R') :
    R' = R := by
  rcases v with _ | v
  · cases h
  cases v <;> try (cases h; done)
  simp only [step] at h
  split at h <;> cases h
  rfl

end Steps

/-- The type of the field that a pointer to a field of a read-only copy points to. -/
theorem pointee_of_copyField {f : Func} {u rt c : TyId} {idx : Nat} (h : copyField? f u idx rt = some c) :
    pointee? f rt = some c := by
  unfold copyField? at h
  split at h
  · simpa using (Option.filter_eq_some_iff.mp h).2
  · cases h

/-- Only an `extern` or `packed` union has fields that are read from its bytes. -/
theorem rawFieldVal_stuck {f : Func} {t : TyId} {idx : Nat} {v : Value} (h : untaggedUnion f t = false) :
    rawFieldVal f t idx v = stuck := by
  have hn : rawField? f t idx = none := by
    unfold rawField?
    split
    · rename_i layout fields size al ht hl
      simp only [untaggedUnion, tyOf, ht, Option.getD_some, Bool.or_eq_false_iff] at h
      split
      · simp only [h.1, h.2, Bool.false_eq_true, ↓reduceIte]
      · rfl
    · rfl
  simp only [rawFieldVal, hn]

/-- `struct_field_val` reads the field `idx` of its operand (`fieldVal`), where that has a value: a value that is
carried as bytes has parts of its own (`carriedPart`), which `fieldVal` does not read. -/
theorem evalPure_structFieldVal {f : Func} {env : Env} {id y : InstId} {t c : TyId} {v w : Value} {idx : Nat}
    (hy : env y = some (t, v)) (hw : fieldVal f t idx v = pure w) :
    evalPure f env ⟨id, c, .structFieldVal (.inst y) idx⟩ = pure w := by
  have ho : operand f env (.inst y) = pure v := by simp only [operand, hy]
  have hty : operandTy env (.inst y) = some t := by simp only [operandTy, hy, Option.map_some]
  unfold fieldVal at hw
  simp only [evalPure, hty, Option.getD_some, ho, pure_bind]
  split <;> rename_i hs
  · rwa [ite_eq_left hs] at hw
  · rw [ite_eq_right hs] at hw
    split <;> rename_i hu
    · rwa [ite_eq_left hu] at hw
    · rw [ite_eq_right hu] at hw
      split <;> rename_i hr
      · exact hw
      · rw [rawFieldVal_stuck (Bool.eq_false_iff.2 hr)] at hw
        cases hw

/-- A field of the value that a dropped copy holds is the same before the rewrite, as the address of the
field, and after it: of a struct, a tuple or a union, `packed` ones too (`fieldVal`). -/
theorem evalMem_field {f : Func} {env env' : Env} {id a y : InstId} {ty u t c : TyId} {v : Value} {idx : Nat}
    (ha : env a = some (u, .ref t v)) (hy : env' y = some (t, v)) (hc : pointee? f ty = some c) :
    evalMem f env ⟨id, ty, .fieldPtr (.inst a) idx⟩ = StateT.lift stuck ∨ ∃ w, fieldVal f t idx v = pure w ∧
      evalMem f env ⟨id, ty, .fieldPtr (.inst a) idx⟩ = StateT.lift (pure (.ref c w)) ∧
      evalMem f env' ⟨id, c, .structFieldVal (.inst y) idx⟩ = StateT.lift (pure w) := by
  have ho : operand f env (.inst a) = pure (.ref t v) := by simp only [operand, ha]
  have hty : operandTy env (.inst a) = some u := by simp only [operandTy, ha, Option.map_some]
  have e : ∀ g : Value → MemM Value, (StateT.lift (pure (.ref t v) : Result Value) >>= g) = g (.ref t v) :=
    fun _ => rfl
  simp only [evalMem, ho, hty, e, Option.bind_some]
  split
  · rename_i c' hs
    split at hs
    · obtain rfl : c' = c := Option.some.inj ((pointee_of_copyField hs).symm.trans hc)
      rcases copyPart_cases f t idx v with hw | ⟨w, hw, hp⟩
      · exact .inl (by rw [hw]; rfl)
      · refine .inr ⟨w, hw, by rw [hp]; rfl, ?_⟩
        show StateT.lift (evalPure f env' ⟨id, c', .structFieldVal (.inst y) idx⟩) = _
        rw [evalPure_structFieldVal hy hw]
    · cases hs
  · exact .inl rfl

/-- The slice that a pointer to its length points into has a length that `Sem` reads, a `usize` of the target. -/
theorem sliceTy_of_lenPart {f : Func} {u t rt c : TyId} (hu : pointee? f u = some t) (h : lenPart? f u rt = some c) :
    f.sliceTy t = true ∧ (ptrAlignOf f t).isSome = true ∧ pointee? f rt = some c ∧
      intTy? f c = some (false, 8 * f.dialect.ptrBytes) := by
  unfold lenPart? at h
  split at h
  · rename_i hc
    obtain ⟨h, hi⟩ := Option.filter_eq_some_iff.mp h
    simp only [hu, Option.any_some, Bool.and_eq_true] at hc
    exact ⟨hc.1.2.1, hc.1.2.2, h, by simpa using hi⟩
  · cases h

/-- The length of the slice that a dropped copy holds is the same before the rewrite, as the address of the
length, and after it. -/
theorem evalMem_len {f : Func} {env env' : Env} {id a y : InstId} {ty u t c : TyId} {v : Value}
    (ha : env a = some (u, .ref t v)) (hy : env' y = some (t, v)) (hc : pointee? f ty = some c) :
    evalMem f env ⟨id, ty, .sliceFieldPtr true (.inst a)⟩ = StateT.lift stuck ∨ ∃ w, v.lenAs f c = pure w ∧
      evalMem f env ⟨id, ty, .sliceFieldPtr true (.inst a)⟩ = StateT.lift (pure (.ref c w)) ∧
      evalMem f env' ⟨id, c, .sliceLen (.inst y)⟩ = StateT.lift (pure w) := by
  have ho : operand f env (.inst a) = pure (.ref t v) := by simp only [operand, ha]
  have hty : operandTy env (.inst a) = some u := by simp only [operandTy, ha, Option.map_some]
  have ho' : operand f env' (.inst y) = pure v := by simp only [operand, hy]
  have hty' : operandTy env' (.inst y) = some t := by simp only [operandTy, hy, Option.map_some]
  have e : ∀ g : Value → MemM Value, (StateT.lift (pure (.ref t v) : Result Value) >>= g) = g (.ref t v) :=
    fun _ => rfl
  simp only [evalMem, ho, hty, e, Option.bind_some, Bool.true_and]
  split
  · rename_i c' hs
    split at hs
    · rename_i hu
      obtain ⟨hst, hal, hc', hi⟩ := sliceTy_of_lenPart (by simpa using hu) hs
      obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
      obtain ⟨al, hal⟩ := Option.isSome_iff_exists.mp hal
      cases v
      case slice s =>
        have hso : sliceOperand f env' (.inst y) = pure (s, al) := by
          simp only [sliceOperand, hty', hst, hal, ho', pure_bind]
        simp only [Value.lenAs, hso]
        by_cases h64 : intTy? f c' = some (false, 64)
        · refine .inr ⟨.int false 64 s.len, ?_, ?_, ?_⟩ <;> simp only [h64, beq_self_eq_true, ↓reduceIte] <;> rfl
        · by_cases h32 : intTy? f c' = some (false, 32)
          · have hp : f.dialect.ptrBytes = 4 := by
              rw [h32] at hi
              simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hi
              omega
            have hz : usizeOf? f c' = some .w32 := by simp [usizeOf?, h32, hp]
            refine .inr ⟨.int false 32 (s.len.setWidth 32), ?_, ?_, ?_⟩ <;>
              simp only [h32, hz, beq_self_eq_true, ↓reduceIte] <;> rfl
          · exact .inl (by simp only [beq_iff_eq, h64, h32, ↓reduceIte]; rfl)
      all_goals exact .inl rfl
    · cases hs
  · exact .inl rfl

/-- A part of the value that a dropped copy holds is the same before the rewrite, as the address of the part, and
after it. -/
theorem evalMem_proj {f : Func} {env env' : Env} {id a y : InstId} {ty u t c : TyId} {v : Value} {op op' : Op}
    (hop : PartOf a y op op') (ha : env a = some (u, .ref t v)) (hy : env' y = some (t, v)) (hv : v.noCell = true)
    (hc : pointee? f ty = some c) :
    evalMem f env ⟨id, ty, op⟩ = StateT.lift stuck ∨ ∃ w, w.noCell = true ∧
      evalMem f env ⟨id, ty, op⟩ = StateT.lift (pure (.ref c w)) ∧
      evalMem f env' ⟨id, c, op'⟩ = StateT.lift (pure w) := by
  rcases hop with ⟨idx, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (evalMem_field ha hy hc).imp_right fun ⟨w, hw, h⟩ =>
      ⟨w, rok_fieldVal f t idx hv w (by rw [hw]; rfl), h⟩
  · exact (evalMem_len ha hy hc).imp_right fun ⟨w, hw, h⟩ =>
      ⟨w, rok_lenAs f c v w (by rw [hw]; rfl), h⟩

/-! ## The simulation -/

/-- A field pointer from the address of a copy is `evalMem`'s, or stuck: a device has no step there. -/
theorem evalStep_field_ref {M : Type → Type} {Tgt : Type} [Monad M] [BodyMonad M Tgt] {w : ProgramEnv} {f : Func}
    {env : Env} {id : InstId} {ty t : TyId} {base : Val} {idx : Nat} {v : Value} (h : operand f env base = pure (.ref t v)) :
    (evalStep w f env ⟨id, ty, .fieldPtr base idx⟩ : StateT Frame M Value) = liftR stuck ∨
      (evalStep w f env ⟨id, ty, .fieldPtr base idx⟩ : StateT Frame M Value) =
        liftMem (evalMem f env ⟨id, ty, .fieldPtr base idx⟩) := by
  show onEnv w f env _ (liftMem _) = _ ∨ onEnv w f env _ (liftMem _) = _
  unfold onEnv
  split
  · rename_i s hs
    left
    simp only [envStep?] at hs
    unfold deviceStep? at hs
    split at hs
    · split at hs
      · cases hs
        refine congrArg liftMem ?_
        simp only [volatileOperand, h]
        cases ptrAlignOf f _ <;> rfl
      · cases hs
    · cases hs
  · exact .inr rfl

section Sim
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]
variable (c : Ctx M) (b : Array Inst) (S K : Inst → Bool)

/-- The statement for a body in every pair of related environments. -/
abbrev Stmt (l : List Inst) (env : Env) : Prop :=
  ∀ R env', Inv R env env' → okBody S c.func K R l = true →
    Rl .le (execBody c l env) (execBody (Drop.dctx c b) (fwdBody S c.func R l) env')

theorem okBody_kept {S K : Inst → Bool} {f : Func} {R : Roles} {i : Inst} {rest : List Inst}
    (hs : step S f R i = none) (h : okBody S f K R (i :: rest) = true) (hp : proj f R i = none := by rfl) :
    okInst S f K R i = true ∧ okBody S f K R rest = true := by
  rw [okBody, hs] at h
  simp only [hp] at h
  exact (Bool.and_eq_true _ _).mp h

theorem fwdBody_kept {S : Inst → Bool} {f : Func} {R : Roles} {i : Inst} {rest : List Inst}
    (hs : step S f R i = none) (hp : proj f R i = none := by rfl) :
    fwdBody S f R (i :: rest) = fwdInst S f R i :: fwdBody S f R rest := by
  rw [fwdBody, hs]
  simp only [hp]

theorem okBody_proj {S K : Inst → Bool} {f : Func} {R : Roles} {i i' : Inst} {rest : List Inst}
    (hs : step S f R i = none) (hp : proj f R i = some i') (h : okBody S f K R (i :: rest) = true) :
    fresh R i.id = true ∧ okBody S f K ((i.id, .ref i.id) :: R) rest = true := by
  rw [okBody, hs] at h
  simp only [hp] at h
  exact (Bool.and_eq_true _ _).mp h

theorem fwdBody_proj {S : Inst → Bool} {f : Func} {R : Roles} {i i' : Inst} {rest : List Inst}
    (hs : step S f R i = none) (hp : proj f R i = some i') :
    fwdBody S f R (i :: rest) = i' :: fwdBody S f ((i.id, .ref i.id) :: R) rest := by
  rw [fwdBody, hs]
  simp only [hp]

theorem okBody_dropped {S K : Inst → Bool} {f : Func} {R R' : Roles} {i : Inst} {rest : List Inst}
    (hs : step S f R i = some R') (h : okBody S f K R (i :: rest) = true) :
    okBody S f K R' rest = true := by
  rw [okBody, hs] at h
  exact h

theorem fwdBody_dropped {S : Inst → Bool} {f : Func} {R R' : Roles} {i : Inst} {rest : List Inst}
    (hs : step S f R i = some R') : fwdBody S f R (i :: rest) = fwdBody S f R' rest := by
  rw [fwdBody, hs]

theorem okInst_fresh {S K : Inst → Bool} {f : Func} {R : Roles} {i : Inst}
    (h : okInst S f K R i = true) : fresh R i.id = true := by
  unfold okInst at h
  exact ((Bool.and_eq_true _ _).mp h).1

/-- The operand of a case or a range names no dropped address. -/
theorem caseHit_fwd {f : Func} {R : Roles} {env env' : Env} (h : Inv R env env')
    (x : Value) (sc : SwitchCase) (b : Array Inst)
    (hc : (sc.items.toList.all (use R) && sc.ranges.toList.all fun (l, h) => use R l && use R h) = true) :
    caseHit f env' x
        { items := sc.items.map (renVal (ren R)),
          ranges := sc.ranges.map fun (l, h) => (renVal (ren R) l, renVal (ren R) h), body := b } =
      caseHit f env x sc := by
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  exact caseHit_congr (renVal (ren R)) x sc b (fun it hit => h.agree f (hc.1 it hit))
    fun r hr => ⟨h.agree f (hc.2 r hr).1, h.agree f (hc.2 r hr).2⟩

theorem retLoadVal_fwd {f : Func} {R : Roles} {env env' : Env} (h : Inv R env env') (id : InstId)
    {p : Val} (hu : use R p = true) :
    (retLoadVal f env' id (renVal (ren R) p) : StateT Frame M Value) = retLoadVal f env id p := by
  have ha := h.agree f hu
  have hm : ∀ t, evalMem f env' ⟨id, t, .load (renVal (ren R) p)⟩ = evalMem f env ⟨id, t, .load p⟩ :=
    fun t => evalMem_congr (ren R) f env' env id id t (.load p) fun v hv => by
      simp only [topVals, List.mem_singleton] at hv
      exact hv ▸ ha
  simp only [retLoadVal, ha.1, ha.2, hm]

theorem execBody_forward (hreg : ∀ i, S i = true → regAlloc c.func i.id i.ty = false ∧
      copyAlloc c.func i.id i.ty = true)
    (hK : ∀ i, K i = true → regAlloc (c.func.withBody b) i.id i.ty = regAlloc c.func i.id i.ty ∧
      copyAlloc (c.func.withBody b) i.id i.ty = copyAlloc c.func i.id i.ty)
    (hview : ∀ k, c.view k = none) : ∀ l env, Stmt c b S K l env := by
  apply execBody.induct c
    (motive2 := fun i rest env => ∀ R env', Inv R env env' →
      okBody S c.func K R (i :: rest) = true →
      Rl .le (execInst c i rest env) (execBody (Drop.dctx c b) (fwdBody S c.func R (i :: rest)) env'))
    (motive4 := fun x cs el env => ∀ R env', Inv R env env' →
      okCases S c.func K R cs = true → okBody S c.func K R el.toList = true →
      Rl .le (execSwitch c x cs el env)
        (execSwitch (Drop.dctx c b) x (fwdCases S c.func R cs) (fwdBody S c.func R el.toList).toArray env'))
    (motive5 := fun id body env => ∀ R env', Inv R env env' →
      okBody S c.func K R body.toList = true →
      Rl .le (execLoop c id body env)
        (execLoop (Drop.dctx c b) id (fwdBody S c.func R body.toList).toArray env'))
    (motive3 := fun id cs el env => ∀ R env', Inv R env env' →
      okCases S c.func K R cs.toList = true → okBody S c.func K R el.toList = true →
      Rl .le (execDispatch c id cs el env)
        (execDispatch (Drop.dctx c b) id (fwdCases S c.func R cs.toList).toArray
          (fwdBody S c.func R el.toList).toArray env'))
  case case1 => intro env R env' _ _; simp only [fwdBody, execBody]; exact Rl.refl _
  case case2 => intro i rest env ih R env' h hok; simp only [execBody]; exact ih R env' h hok
  case case33 =>
    intro x el env ih R env' h _ hel
    simp only [fwdCases, execSwitch]
    exact ih R env' h hel
  case case34 =>
    intro x sc more el env ihb ihm R env' h hcs hel
    simp only [okCases, Bool.and_eq_true] at hcs
    simp only [fwdCases, execSwitch, Drop.dctx, caseHit_withBody]
    rw [caseHit_fwd h x sc _ ((Bool.and_eq_true _ _).mpr hcs.1)]
    exact Rl.bind_right fun hit => Rl.ite (ihb R env' h hcs.2.1) (ihm R env' h hcs.2.2 hel)
  case case35 =>
    intro id body env ih R env' h hok
    simp only [execLoop]
    exact Rl.loop _ (Rl.iteration c (Drop.dctx c b) rfl rfl (ih R env' h hok))
  case case32 =>
    intro id cs el env ih R env' h hcs hel
    simp only [execDispatch]
    refine Rl.loop _ (Rl.iteration c (Drop.dctx c b) rfl rfl (Rl.bind_right fun fr => ?_))
    cases fr.cells id with
    | none => exact Rl.refl _
    | some x => exact ih x R env' h hcs hel
  case case3 =>
    intro i rest env index hop v hv ih R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hs : step S c.func R ⟨id, ty, .arg index⟩ = none := rfl
    obtain ⟨hi, hrest⟩ := okBody_kept hs hok
    rw [fwdBody_kept hs]
    simp only [fwdInst, renFlat, execBody, execInst, Drop.dctx, hv]
    exact ih _ _ (h.set (okInst_fresh hi) _ _) hrest
  case case4 =>
    intro i rest env index hop hv R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    rw [fwdBody_kept rfl]
    simp only [fwdInst, renFlat, execBody, execInst, Drop.dctx, hv]
    exact Rl.refl _
  case case5 =>
    intro i rest env body hop ihb ihr R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hs : step S c.func R ⟨id, ty, .block body⟩ = none := rfl
    obtain ⟨hi, hrest⟩ := okBody_kept hs hok
    have hf := okInst_fresh hi
    simp only [okInst, Bool.and_eq_true] at hi
    rw [fwdBody_kept hs]
    simp only [fwdInst, execBody, execInst]
    refine Rl.bind (ihb R env' h hi.2) fun e => ?_
    cases e with
    | br t v =>
      by_cases ht : t = id
      · subst ht
        simp only [↓reduceIte]
        exact ihr _ _ rfl _ _ (h.set hf _ _) hrest
      · simp only [ht, ↓reduceIte]
        exact Rl.refl _
    | rep t => exact Rl.refl _
    | ret v => exact Rl.refl _
  case case6 =>
    intro i rest env body hop ih R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hs : step S c.func R ⟨id, ty, .loop body⟩ = none := rfl
    obtain ⟨hi, hrest⟩ := okBody_kept hs hok
    simp only [okInst, Bool.and_eq_true] at hi
    rw [fwdBody_kept hs]
    simp only [fwdInst, execBody, execInst]
    exact ih R env' h hi.2
  case case7 =>
    intro i rest env t v hop R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hs : step S c.func R ⟨id, ty, .br t v⟩ = none := rfl
    obtain ⟨hi, hrest⟩ := okBody_kept hs hok
    simp only [okInst, Bool.and_eq_true, beq_iff_eq] at hi
    rw [fwdBody_kept hs]
    simp only [fwdInst, renFlat, execBody, execInst, Drop.dctx, operand_withBody, hi.2.1,
      (h.agree c.func hi.2.2).1]
    exact Rl.refl _
  case case8 =>
    intro i rest env t hop R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hs : step S c.func R ⟨id, ty, .«repeat» t⟩ = none := rfl
    obtain ⟨hi, hrest⟩ := okBody_kept hs hok
    simp only [okInst, Bool.and_eq_true, beq_iff_eq] at hi
    rw [fwdBody_kept hs]
    simp only [fwdInst, renFlat, execBody, execInst, hi.2]
    exact Rl.refl _
  case case9 =>
    intro i rest env v hop R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hs : step S c.func R ⟨id, ty, .ret v⟩ = none := rfl
    obtain ⟨hi, hrest⟩ := okBody_kept hs hok
    simp only [okInst, topVals, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hi
    rw [fwdBody_kept hs]
    simp only [fwdInst, renFlat, execBody, execInst, Drop.dctx, operand_withBody,
      (h.agree c.func hi.2).1]
    exact Rl.refl _
  case case10 =>
    intro i rest env hop R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    rw [fwdBody_kept rfl]
    simp only [fwdInst, renFlat, execBody, execInst]
    exact Rl.refl _
  case case11 =>
    intro i rest env hop R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    rw [fwdBody_kept rfl]
    simp only [fwdInst, renFlat, execBody, execInst]
    exact Rl.refl _
  case case12 =>
    intro i rest env cv th el hop iht ihe R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hs : step S c.func R ⟨id, ty, .condBr cv th el⟩ = none := rfl
    obtain ⟨hi, hrest⟩ := okBody_kept hs hok
    simp only [okInst, Bool.and_eq_true] at hi
    rw [fwdBody_kept hs]
    simp only [fwdInst, execBody, execInst, Drop.dctx, operand_withBody, (h.agree c.func hi.2.1).1]
    exact Rl.bind_right fun w => Rl.bind_right fun bv =>
      Rl.ite (iht R env' h hi.2.2.1) (ihe R env' h hi.2.2.2)
  case case13 =>
    intro i rest env v cs el hop ih R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hs : step S c.func R ⟨id, ty, .switchBr v cs el⟩ = none := rfl
    obtain ⟨hi, hrest⟩ := okBody_kept hs hok
    simp only [okInst, Bool.and_eq_true] at hi
    rw [fwdBody_kept hs]
    simp only [fwdInst, execBody, execInst, Drop.dctx, selectorOf_withBody,
      selectorOf_congr (h.agree c.func hi.2.1)]
    exact Rl.bind_right fun x => ih x R env' h hi.2.2.1 hi.2.2.2
  case case28 =>
    intro i rest env v cs el hop ih R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hs : step S c.func R ⟨id, ty, .loopSwitchBr v cs el⟩ = none := rfl
    obtain ⟨hi, hrest⟩ := okBody_kept hs hok
    simp only [okInst, Bool.and_eq_true] at hi
    rw [fwdBody_kept hs]
    simp only [fwdInst, execBody, execInst, Drop.dctx, selectorOf_withBody,
      selectorOf_congr (h.agree c.func hi.2.1)]
    exact Rl.bind_right fun _ => Rl.bind_right fun _ => ih R env' h hi.2.2.1 hi.2.2.2
  case case29 =>
    intro i rest env t v hop R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hs : step S c.func R ⟨id, ty, .switchDispatch t v⟩ = none := rfl
    obtain ⟨hi, hrest⟩ := okBody_kept hs hok
    simp only [okInst, Bool.and_eq_true, beq_iff_eq] at hi
    rw [fwdBody_kept hs]
    simp only [fwdInst, renFlat, execBody, execInst, Drop.dctx, selectorOf_withBody, hi.2.1,
      selectorOf_congr (h.agree c.func hi.2.2)]
    exact Rl.refl _
  case case14 =>
    intro i rest env hop hr ih R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hr
    have hS : S ⟨id, ty, .alloc⟩ = false := by
      cases hS : S ⟨id, ty, .alloc⟩
      · rfl
      · rw [(hreg _ hS).1] at hr; cases hr
    have hs : step S c.func R ⟨id, ty, .alloc⟩ = none := by
      simp only [step, hS, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hi, hrest⟩ := okBody_kept hs hok
    have hf := okInst_fresh hi
    simp only [okInst, Bool.and_eq_true] at hi
    rw [fwdBody_kept hs]
    simp only [fwdInst, renFlat, execBody, execInst, Drop.dctx, (hK _ hi.2).1, hr, ↓reduceIte]
    exact Rl.bind_right fun _ => ih _ _ (h.set hf _ _) hrest
  case case15 =>
    intro i rest env hop hr v hv ih R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hr hv
    cases hS : S ⟨id, ty, .alloc⟩
    · have hs : step S c.func R ⟨id, ty, .alloc⟩ = none := by
        simp only [step, hS, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hi, hrest⟩ := okBody_kept hs hok
      have hf := okInst_fresh hi
      simp only [okInst, Bool.and_eq_true] at hi
      rw [fwdBody_kept hs]
      simp only [fwdInst, renFlat, execBody, execInst, Drop.dctx, (hK _ hi.2).1, hr,
        Bool.false_eq_true, ↓reduceIte, allocVal?_withBody b c (i := ⟨id, ty, .alloc⟩) (hK _ hi.2).2, hv]
      exact ih _ _ (h.set hf _ _) hrest
    · have hs : step S c.func R ⟨id, ty, .alloc⟩ = some ((id, .new) :: R) := by
        simp only [step, hS, ↓reduceIte]
      rw [fwdBody_dropped hs]
      simp only [allocVal?, (hreg _ hS).2, ↓reduceIte, Option.some.injEq] at hv
      subst hv
      simp only [execInst, hr, Bool.false_eq_true, ↓reduceIte, allocVal?, (hreg _ hS).2]
      refine ih _ _ (h.drop id .new ?_) (okBody_dropped hs hok)
      exact .inr ⟨ty, by simp only [Env.set, ↓reduceIte]⟩
  case case16 =>
    intro i rest env hop hr hv R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hr hv
    have hst : execInst c ⟨id, ty, .alloc⟩ rest env = liftR stuck := by
      simp only [execInst, hr, Bool.false_eq_true, ↓reduceIte, hv]
    rw [hst]
    exact Rl.bot (by decide) _
  case case17 =>
    intro i rest env p hop ih R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hs : step S c.func R ⟨id, ty, .load p⟩ with
    | none =>
      obtain ⟨hi, hrest⟩ := okBody_kept hs hok
      have hf := okInst_fresh hi
      simp only [okInst, Bool.and_eq_true] at hi
      have hu := hi.2
      simp only [topVals, List.all_cons, List.all_nil, Bool.and_true] at hu
      have hm := evalMem_congr (ren R) c.func env' env id id ty (.load p) (h.agrees c.func hi.2)
      have hd := envStep?_congr (ren R) c.prog.toProgramEnv c.func env' env id id ty (.load p) (h.agrees c.func hi.2)
      simp only [renFlat] at hm hd
      rw [fwdBody_kept hs]
      simp only [fwdInst, renFlat, execBody, execInst, Drop.dctx, operand_withBody, evalMem_withBody,
        tyOf_withBody, (h.agree c.func hu).1, hm, onEnv, envStep?_withBody, hd]
      exact Rl.bind_right fun v => ih v _ _ (h.set hf _ _) hrest
    | some R' =>
      rw [fwdBody_dropped hs]
      have hrest := okBody_dropped hs hok
      obtain ⟨a, y, rfl, hR, rfl⟩ := step_load hs
      have ha := h a
      rw [hR] at ha
      obtain ⟨u, t, v, h1, h2, h3⟩ := ha
      simp only [execInst, operand, h1, liftR_pure_bind]
      by_cases ht : t = ty
      · subst ht
        simp only [↓reduceIte, liftR_pure_bind]
        refine ih v _ _ (h.drop id (.val y) ?_) hrest
        exact ⟨t, v, by simp only [Env.set, ↓reduceIte], h2, h3⟩
      · simp only [ht, ↓reduceIte, liftR_stuck_bind]
        exact Rl.bot (by decide) _
  case case18 =>
    intro i rest env p v hop ih R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hs : step S c.func R ⟨id, ty, .store p v⟩ with
    | none =>
      obtain ⟨hi, hrest⟩ := okBody_kept hs hok
      have hf := okInst_fresh hi
      simp only [okInst, Bool.and_eq_true] at hi
      have hu := hi.2
      simp only [topVals, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hu
      have hp := h.agree c.func hu.1
      have hv := h.agree c.func hu.2
      have hm := evalMem_congr (ren R) c.func env' env id id ty (.store p v) (h.agrees c.func hi.2)
      have hd := envStep?_congr (ren R) c.prog.toProgramEnv c.func env' env id id ty (.store p v) (h.agrees c.func hi.2)
      simp only [renFlat] at hm hd
      rw [fwdBody_kept hs]
      simp only [fwdInst, renFlat, execBody, execInst, Drop.dctx, operand_withBody, evalMem_withBody,
        onEnv, envStep?_withBody, hd, cellVal_withBody, cellWrite_withBody, refStore_withBody, hp.1, hm, refStore_agree hp.2 hv,
        show cellVal c.func env' (renVal (ren R) v) = cellVal c.func env v by
          cases v <;> simp only [Agree, renVal] at hv <;> simp only [renVal, cellVal, hv.1]]
      rcases result_split (operand c.func env p) with hx | ⟨e, hx⟩ | ⟨w, hx⟩
      · simp only [hx, liftR_stuck_bind]; exact Rl.refl _
      · simp only [hx, liftR_throw_bind]; exact Rl.refl _
      · rw [hx]
        cases w
        case refNew =>
          simp only [liftR_pure_bind, map_eq_pure_bind, bind_assoc, pure_bind]
          refine Rl.bind_right fun w => ih (some w) _ _ (Inv.set ?_ hf _ _) hrest
          cases p
          case inst a =>
            cases ha : env a with
            | none => simp only [operand, ha] at hx; cases congrArg ExceptT.run hx
            | some q =>
              obtain ⟨t, u⟩ := q
              simp only [operand, ha] at hx
              have hu' : u = .refNew := by
                have h' := congrArg ExceptT.run hx
                change some (Except.ok u) = some (Except.ok Value.refNew) at h'
                cases h'; rfl
              subst hu'
              have hR : R.lookup a = none := by
                have hj := h a
                have hu1 := hu.1
                simp only [use] at hu1
                split at hu1
                · assumption
                · rename_i y hR
                  rw [hR] at hj
                  obtain ⟨t', v', h1, -, h3⟩ := hj
                  rw [ha] at h1; cases h1; cases h3
                · cases hu1
              have hra : renVal (ren R) (.inst a) = .inst a := by simp only [renVal, ren, hR]
              rw [hra]
              exact h.hold ha hR w
          all_goals exact h
        all_goals
          simp only [liftR_pure_bind, bind_assoc, pure_bind, Env.hold_none]
          repeat first
            | exact ih none _ _ (h.set hf _ _) hrest
            | refine Rl.bind_right fun _ => ?_
    | some R' =>
      rw [fwdBody_dropped hs]
      have hrest := okBody_dropped hs hok
      obtain ⟨a, s, rfl, rfl, hR, hu, rfl⟩ := step_store hs
      have ha := h a
      rw [hR] at ha
      rcases ha with ha | ⟨u, ha⟩
      · simp only [execInst, operand, ha, liftR_stuck_bind]
        exact Rl.bot (by decide) _
      simp only [execInst, operand, ha, liftR_pure_bind, map_eq_pure_bind, bind_assoc, pure_bind]
      cases hsv : env s with
      | none =>
        simp only [refStore, operandTy, ha, hsv, Option.map_none]
        split
        · rename_i hq; cases hq
        · rw [liftR_stuck_bind]; exact Rl.bot (by decide) _
      | some q =>
        obtain ⟨t', w⟩ := q
        have hy : env' (ren R s) = some (t', w) := (h.get hu).trans hsv
        simp only [refStore, operandTy, ha, hsv, operand, Option.map_some, Option.bind_some, pure_bind]
        cases pointee? c.func u with
        | none => simp only [liftR_stuck_bind]; exact Rl.bot (by decide) _
        | some t =>
          simp only
          by_cases hc : (t == t' && valOk (tyOf c.func t) w) = true
          · simp only [hc, ↓reduceIte, liftR_pure_bind]
            obtain ⟨hte, hok'⟩ := (Bool.and_eq_true _ _).mp hc
            have hte := beq_iff_eq.mp hte
            subst hte
            exact ih (some (.ref t w)) _ _ (Inv.drop (h.dropHold ha hy (noCell_of_valOk _ _ hok')) id
              .dead trivial) hrest
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, liftR_stuck_bind]
            exact Rl.bot (by decide) _
  case case19 =>
    intro i rest env name nr sp args hop e he R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    rw [fwdBody_kept rfl]
    simp only [fwdInst, renFlat, renVal, execBody, execInst, he]
    exact Rl.refl _
  case case20 =>
    intro i rest env name nr sp args hop hn ih R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hs : step S c.func R ⟨id, ty, .call (.func name nr sp) args⟩ = none := rfl
    obtain ⟨hi, hrest⟩ := okBody_kept hs hok
    have hf := okInst_fresh hi
    simp only [okInst, Bool.and_eq_true] at hi
    have ha := h.agrees c.func hi.2
    rw [fwdBody_kept hs]
    simp only [fwdInst, renFlat, renVal, execBody, execInst, hn]
    rw [show (callValue (Drop.dctx c b) env' name sp (args.map (renVal (ren R))) : StateT Frame M Value) =
        callValue c env name sp args from
      (callValue_withBody b c env' name sp _).trans <|
        callValue_congr c name sp (renVal (ren R)) args fun v hv => ha v (by simp only [topVals]; exact List.mem_cons_of_mem _ hv)]
    exact Rl.bind_right fun v => ih v _ _ (h.set hf _ _) hrest
  case case30 =>
    intro i rest env callee args hnf hop ih R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hs : step S c.func R ⟨id, ty, .call callee args⟩ = none := rfl
    obtain ⟨hi, hrest⟩ := okBody_kept hs hok
    have hf := okInst_fresh hi
    simp only [okInst, Bool.and_eq_true] at hi
    have ha := h.agrees c.func hi.2
    rw [fwdBody_kept hs]
    simp only [fwdInst, renFlat, execBody]
    rw [execInst_call hnf, execInst_call (renVal_not_func hnf)]
    rw [show (callPtr (Drop.dctx c b) env' (renVal (ren R) callee) (args.map (renVal (ren R))) : StateT Frame M Value) =
        callPtr c env callee args from
      callPtr_congr c (renVal (ren R)) callee args (ha _ (List.mem_cons_self ..)) fun v hv =>
        ha v (List.mem_cons_of_mem _ hv)]
    exact Rl.bind_right fun v => ih v _ _ (h.set hf _ _) hrest
  case case21 =>
    intro i rest env n hop ih R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hs : step S c.func R ⟨id, ty, .line n⟩ = none := rfl
    rw [fwdBody_kept hs]
    simp only [fwdInst, renFlat, execBody, execInst]
    exact ih R env' h (okBody_kept hs hok).2
  case case22 =>
    intro i rest env n v hop ih R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    cases hs : step S c.func R ⟨id, ty, .dbg n v⟩ with
    | none =>
      rw [fwdBody_kept hs]
      simp only [fwdInst, renFlat, execBody, execInst]
      exact ih R env' h (okBody_kept hs hok).2
    | some R' =>
      rw [fwdBody_dropped hs]
      have hrest := okBody_dropped hs hok
      obtain rfl := step_dbg hs
      simp only [execInst]
      exact ih _ env' h hrest
  case case23 =>
    intro i rest env v eb hop ihr ihe R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hs : step S c.func R ⟨id, ty, .«try» v eb⟩ = none := rfl
    obtain ⟨hi, hrest⟩ := okBody_kept hs hok
    have hf := okInst_fresh hi
    simp only [okInst, Bool.and_eq_true] at hi
    have ha := h.agree c.func hi.2.1
    rw [fwdBody_kept hs]
    simp only [fwdInst, execBody, execInst, Drop.dctx, errUnionOperand_withBody]
    rw [show errUnionOperand c.func env' (renVal (ren R) v) = errUnionOperand c.func env v by
      simp only [errUnionOperand, ha.1, ha.2]]
    refine Rl.bind_right fun w => ?_
    cases w
    case errOk x => exact ihr x _ _ (h.set hf _ _) hrest
    case errErr n => exact ihe R env' h hi.2.2
    all_goals exact Rl.refl _
  case case24 =>
    intro i rest env k idx hop items hv
    rw [hview] at hv; cases hv
  case case25 =>
    intro i rest env k idx hop hv ih R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hs : step S c.func R ⟨id, ty, .sliceElemVal (.inst k) idx⟩ = none := rfl
    obtain ⟨hi, hrest⟩ := okBody_kept hs hok
    have hf := okInst_fresh hi
    simp only [okInst, Bool.and_eq_true] at hi
    have hm := evalMem_congr (ren R) c.func env' env id id ty (.sliceElemVal (.inst k) idx)
      (h.agrees c.func hi.2)
    simp only [renFlat, renVal] at hm
    rw [fwdBody_kept hs]
    simp only [fwdInst, renFlat, renVal, execBody, execInst, Drop.dctx, hview, evalMem_withBody, hm]
    exact Rl.bind_right fun v => ih v _ _ (h.set hf _ _) hrest
  case case26 =>
    intro i rest env p hop R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hs : step S c.func R ⟨id, ty, .retLoad p⟩ = none := rfl
    obtain ⟨hi, hrest⟩ := okBody_kept hs hok
    simp only [okInst, Bool.and_eq_true] at hi
    rw [fwdBody_kept hs]
    simp only [fwdInst, renFlat, execBody, execInst, Drop.dctx, retLoadVal_withBody,
      retLoadVal_fwd h id hi.2]
    exact Rl.refl _
  case case27 =>
    intro i rest env p eb hop ihr ihe R env' h hok
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hs : step S c.func R ⟨id, ty, .tryPtr p eb⟩ = none := rfl
    obtain ⟨hi, hrest⟩ := okBody_kept hs hok
    have hf := okInst_fresh hi
    simp only [okInst, Bool.and_eq_true] at hi
    have ha := h.agree c.func hi.2.1
    have hm : ∀ b', evalMem c.func env' ⟨id, ty, .tryPtr (renVal (ren R) p) b'⟩ =
        evalMem c.func env ⟨id, ty, .tryPtr p eb⟩ := fun b' => by
      simp only [evalMem, ptrOperand, ha.1, ha.2]
    rw [fwdBody_kept hs]
    simp only [fwdInst, execBody, execInst, Drop.dctx, evalMem_withBody, hm]
    refine Rl.bind_right fun w => ?_
    cases w
    case errOk x => exact ihr x _ _ (h.set hf _ _) hrest
    case errErr n => exact ihe R env' h hi.2.2
    all_goals exact Rl.refl _
  case case31 =>
    intro i rest env h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 ih R
      env' h
      hok
    obtain ⟨id, ty, op⟩ := i
    rw [execInst_default h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h23 h15 h16 h17 h18 h19 h20 h21 h22]
    cases hs : step S c.func R ⟨id, ty, op⟩ with
    | some R' =>
      rw [fwdBody_dropped hs]
      have hrest := okBody_dropped hs hok
      cases op
      case bitcast safe a =>
        obtain ⟨a, y, rfl, hR, hp, rfl⟩ := step_cast hs
        have ha := h a
        rw [hR] at ha
        obtain ⟨u, t, v, h1, h2, h3⟩ := ha
        rcases evalMem_cast_ref c.func id safe (.inr ⟨t, v, rfl⟩) h1 hp with he | he
        · show Rl .le (liftMem (evalMem c.func env _) >>= _) _
          rw [he]; exact Rl.stuck (by decide) _ _
        · show Rl .le (liftMem (evalMem c.func env _) >>= _) _
          rw [he]
          show Rl .le (liftR (pure (Value.ref t v)) >>= _) _
          rw [liftR_pure_bind]
          refine ih (.ref t v) _ _ (h.drop id (.ref y) ?_) hrest
          exact ⟨ty, t, v, by simp only [Env.set, ↓reduceIte], h2, h3⟩
      all_goals first
        | exact (h11 rfl).elim | exact (h12 _ rfl).elim | exact (h13 _ _ rfl).elim
        | exact (h16 _ _ rfl).elim
        | cases hs
    | none =>
    cases hp : proj c.func R ⟨id, ty, op⟩ with
    | some i' =>
      rw [fwdBody_proj hs hp]
      obtain ⟨hf, hrest⟩ := okBody_proj hs hp hok
      obtain ⟨a, y, ct, op', hop, hR, hct, rfl⟩ := proj_part hp
      have ha := h a
      rw [hR] at ha
      obtain ⟨u, t, v, h1, h2, h3⟩ := ha
      have hev := evalMem_proj (id := id) hop h1 h2 h3 hct
      have ho : operand c.func env (.inst a) = pure (.ref t v) := by simp only [operand, h1]
      -- The address of a copy is no address on a device: there the step before is stuck.
      have hst : (evalStep c.prog.toProgramEnv c.func env ⟨id, ty, op⟩ : StateT Frame M Value) = liftR stuck ∨
          (evalStep c.prog.toProgramEnv c.func env ⟨id, ty, op⟩ : StateT Frame M Value) =
          liftMem (evalMem c.func env ⟨id, ty, op⟩) := by
        rcases hop with ⟨_, rfl, -⟩ | ⟨rfl, -⟩
        · exact evalStep_field_ref ho
        · exact .inr rfl
      rcases hst with hst | hst
      · rw [hst]; exact Rl.stuck (by decide) _ _
      rw [hst]
      rcases hev with he | ⟨w, hw, he, he'⟩
      · rw [he]; exact Rl.stuck (by decide) _ _
      · have hr : execBody (Drop.dctx c b) (⟨id, ct, op'⟩ :: fwdBody S c.func ((id, .ref id) :: R) rest) env' =
            liftMem (evalMem c.func env' ⟨id, ct, op'⟩) >>= fun v =>
              execBody (Drop.dctx c b) (fwdBody S c.func ((id, .ref id) :: R) rest) (env'.set id ct v) := by
          rcases hop with ⟨_, -, rfl⟩ | ⟨-, rfl⟩ <;>
            simp only [execBody, execInst, Drop.dctx, evalStep_withBody] <;> rfl
        rw [hr, he, he']
        show Rl .le (liftR (M := M) (pure (Value.ref ct w)) >>= _) (liftR (M := M) (pure w) >>= _)
        rw [liftR_pure_bind, liftR_pure_bind]
        exact ih (.ref ct w) _ _ (h.proj hf ty ct hw) hrest
    | none =>
      obtain ⟨hi, hrest⟩ := okBody_kept hs hok hp
      have hf := okInst_fresh hi
      have ih' : ∀ v, Rl .le (execBody c rest (env.set id ty v))
          (execBody (Drop.dctx c b) (fwdBody S c.func R rest) (env'.set id ty v)) :=
        fun v => ih v _ _ (h.set hf _ _) hrest
      rw [fwdBody_kept hs hp]
      have hm := evalStep_congr (M := M) (ren R) c.prog.toProgramEnv c.func env' env id id ty op
      clear ih hok hs hrest
      cases op
      case call cv args => exact (h23 _ _ rfl).elim
      case sliceElemVal sv idx =>
        simp only [okInst, Bool.and_eq_true] at hi
        have hm := hm (h.agrees c.func hi.2)
        cases sv <;> first
          | exact (h18 _ _ rfl).elim
          | (simp only [renFlat, renVal] at hm
             simp only [fwdInst, renFlat, renVal, execBody, execInst, Drop.dctx, evalStep_withBody, hm]
             exact Rl.bind_right ih')
      all_goals first
        | exact (h1 _ rfl).elim | exact (h2 _ rfl).elim | exact (h3 _ rfl).elim
        | exact (h4 _ _ rfl).elim | exact (h5 _ rfl).elim | exact (h6 _ rfl).elim | exact (h7 rfl).elim
        | exact (h8 rfl).elim | exact (h9 _ _ _ rfl).elim | exact (h10 _ _ _ rfl).elim
        | exact (h11 rfl).elim | exact (h12 _ rfl).elim | exact (h13 _ _ rfl).elim
        | exact (h15 _ rfl).elim | exact (h16 _ _ rfl).elim | exact (h17 _ _ rfl).elim
        | exact (h19 _ rfl).elim | exact (h20 _ _ rfl).elim | exact (h21 _ _ _ rfl).elim
        | exact (h22 _ _ rfl).elim
        | (simp only [okInst, Bool.and_eq_true] at hi
           have hm := hm (h.agrees c.func hi.2)
           simp only [renFlat] at hm
           simp only [fwdInst, renFlat, execBody, execInst, Drop.dctx, evalStep_withBody, hm]
           exact Rl.bind_right ih')

end Sim

/-! ## Functions -/

/-- `f` with the copies that `D` names forwarded: an `alloc` in `D` that `Sem` gives no block
(`Sem.copyAlloc`). -/
def sel (f : Func) (D : InstId → Bool) (i : Inst) : Bool :=
  D i.id && !regAlloc f i.id i.ty && copyAlloc f i.id i.ty

/-- `Raw.forwardReadOnlyCopies` on the decoded function, for the copies `D`. -/
abbrev fwdFunc (D : InstId → Bool) (f : Func) : Func :=
  f.withBody (fwdBody (sel f D) f [] f.body.toList).toArray

/-- An `alloc` that has the same class in `f` and in `f'`. -/
def keepsAlloc (f f' : Func) (i : Inst) : Bool :=
  regAlloc f' i.id i.ty == regAlloc f i.id i.ty && copyAlloc f' i.id i.ty == copyAlloc f i.id i.ty

/-- The obligation of `execFunc_forward_le`, a check of `f`. -/
def fwdOk (D : InstId → Bool) (f : Func) : Bool :=
  okBody (sel f D) f (keepsAlloc f (fwdFunc D f)) [] f.body.toList && slotsOf (fwdFunc D f) == slotsOf f

/-- **Forwarding read-only copies refines a function's execution** (V02, Canon
`forwardReadOnlyCopies`): for every function `f`, every set `D` of copies that meets the obligation
(`fwdOk`), every argument list, the full memory and every oracle, wherever `f` has a behaviour, `f`
with the copies forwarded has the same one, the memory and the placement of every block included. -/
theorem execFunc_forward_le {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
    [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]
    (D : InstId → Bool) (prog : Prog) (o : Oracle M) (f : Func)
    (hok : fwdOk D f = true) (args : List Value) :
    execFunc prog o f args ⊑ execFunc prog o (fwdFunc D f) args :=
  have hok := (Bool.and_eq_true _ _).mp hok
  execFunc_of_body (r := .le) prog o f _ args (beq_iff_eq.mp hok.2) fun slots =>
    (execBody_forward ⟨prog, f, args, o, fun _ => none, slots⟩ (fwdFunc D f).body (sel f D)
      (keepsAlloc f (fwdFunc D f))
      (fun i h => by
        simp only [sel, Bool.and_eq_true, Bool.not_eq_true'] at h
        exact ⟨h.1.2, h.2⟩)
      (fun i h => by
        simp only [keepsAlloc, Bool.and_eq_true, beq_iff_eq] at h
        exact h)
      (fun _ => rfl) f.body.toList (fun _ => none) [] (fun _ => none) (fun _ => rfl) hok.1).run {}

end Air2Lean.Copies
