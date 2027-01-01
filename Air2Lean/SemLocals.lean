import Air2Lean.SemUb

/-!
# The locals of a function, evaluated by the kernel

`Sem` reads the class of an `alloc` (`regAlloc`, `copyAlloc`) and a function's stack blocks (`slotsOf`)
off the whole body, nested bodies included. Those walks recurse on the size of the body, which the kernel
does not evaluate, and `simp` pays for each of them instruction by instruction. `flat` is the list of all
instructions of a body by recursion on the nesting depth, and each walk is a fold over it
(`walk_flat`). A certificate (`Air2Lean/Certificate.lean`, `localFacts`) states each class of its
function's locals and lets the kernel evaluate the fold.

§Steps through a pointer has the laws by which a certificate opens a `load`, a `store` and a field pointer.
-/

namespace Air2Lean.Sem

/-- The bodies nested in an instruction, in order. -/
def nested (i : Inst) : List (List Inst) :=
  match i.op with
  | .block b | .loop b | .«try» _ b | .tryPtr _ b => [b.toList]
  | .condBr _ t e => [t.toList, e.toList]
  | .switchBr _ cs e | .loopSwitchBr _ cs e => cs.toList.map (·.body.toList) ++ [e.toList]
  | _ => []

/-- The instructions of a body, nested bodies included, each before those nested in it. `none` for a body
whose nesting is deeper than the fuel. -/
def flat : Nat → List Inst → Option (List Inst)
  | 0, _ => none
  | n + 1, l => (l.mapM fun i => ((nested i).mapM (flat n)).map fun bs => i :: bs.flatten).map List.flatten

/-- **A walk of a body is a fold over its instructions.** `F` gives a body the sum of `h` over its
instructions, in order, those of the nested bodies included. -/
theorem walk_flat {α : Type} {add : α → α → α} {zero : α} (hz : ∀ a, add zero a = a)
    (ha : ∀ a b c, add (add a b) c = add a (add b c)) {F : List Inst → α} {h : Inst → α}
    (h0 : F [] = zero)
    (hF : ∀ i l, F (i :: l) = add (h i) (add (((nested i).map F).foldr add zero) (F l))) :
    ∀ {n l xs}, flat n l = some xs → F l = (xs.map h).foldr add zero := by
  have app : ∀ xs ys : List α, (xs ++ ys).foldr add zero = add (xs.foldr add zero) (ys.foldr add zero) := by
    intro xs ys
    induction xs with
    | nil => simp only [List.nil_append, List.foldr_nil, hz]
    | cons x xs ih => simp only [List.cons_append, List.foldr_cons, ih, ha]
  intro n
  induction n with
  | zero => intro l xs hx; cases hx
  | succ n ih =>
    -- The nested bodies of one instruction.
    have bodies : ∀ (bs : List (List Inst)) ys, bs.mapM (flat n) = some ys →
        (bs.map F).foldr add zero = (ys.flatten.map h).foldr add zero := by
      intro bs
      induction bs with
      | nil => intro ys hy; cases hy; rfl
      | cons b bs ihb =>
        intro ys hy
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hy
        obtain ⟨y, hb, ys, hbs, rfl⟩ := hy
        simp only [List.map_cons, List.foldr_cons, List.flatten_cons, List.map_append, app, ih hb, ihb ys hbs]
    intro l
    induction l with
    | nil => intro xs hx; cases hx; simpa using h0
    | cons i l ihl =>
      intro xs hx
      simp only [flat, List.mapM_cons, Option.bind_eq_bind, Option.map_eq_some_iff, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hx
      obtain ⟨_, ⟨_, ⟨ys, hys, rfl⟩, zs, hzs, rfl⟩, rfl⟩ := hx
      rw [hF, ihl (xs := zs.flatten) (by simp only [flat, hzs, Option.map_some]), bodies _ _ hys]
      simp only [List.flatten_cons, List.cons_append, List.map_cons, List.map_append, List.foldr_cons, app]

/-! ## The two walks -/

section
variable {n : Nat} {l xs : List Inst}

theorem allocsBody_flat (hl : flat n l = some xs) :
    allocsBody l = (xs.map fun i => match i.op with | .alloc => [i] | _ => []).foldr (· ++ ·) [] := by
  refine walk_flat List.nil_append List.append_assoc (by simp only [allocsBody]) (fun i l => ?_) hl
  have cases_ : ∀ cs x, allocsCases cs ++ x = (cs.map fun c => allocsBody c.body.toList).foldr (· ++ ·) x := by
    intro cs x
    induction cs with
    | nil => simp only [allocsCases, List.map_nil, List.foldr_nil, List.nil_append]
    | cons c cs ih => simp only [allocsCases, ← ih, List.map_cons, List.foldr_cons, List.append_assoc]
  obtain ⟨id, ty, op⟩ := i
  rw [allocsBody, ← List.append_assoc]
  congr 1
  unfold allocsInst
  cases op <;> simp [nested, cases_, Function.comp_def]

theorem cntBody_flat {P : Inst → Bool} (hl : flat n l = some xs) :
    cntBody P l = (xs.map fun i => if P i then 1 else 0).foldr (· + ·) 0 := by
  refine walk_flat Nat.zero_add Nat.add_assoc (by simp only [cntBody]) (fun i l => ?_) hl
  have cases_ : ∀ cs x, cntCases P cs + x = (cs.map fun c => cntBody P c.body.toList).foldr (· + ·) x := by
    intro cs x
    induction cs with
    | nil => simp only [cntCases, List.map_nil, List.foldr_nil, Nat.zero_add]
    | cons c cs ih => simp only [cntCases, ← ih, List.map_cons, List.foldr_cons, Nat.add_assoc]
  obtain ⟨id, ty, op⟩ := i
  rw [cntBody, ← Nat.add_assoc]
  congr 1
  unfold cntInst
  cases op <;> simp [nested, cases_, Function.comp_def]

end

/-! ## The classes of the locals -/

/-- The number of instructions of the list for which `P` holds. -/
def cntFlat (P : Inst → Bool) (xs : List Inst) : Nat := (xs.map fun i => if P i then 1 else 0).foldr (· + ·) 0

/-- `onlyUses` on the instructions `xs` of the function `f`. -/
def usesFlat (u : Uses) (f : Func) (xs : List Inst) : Nat → InstId → TyId → Bool
  | 0, _, _ => false
  | n + 1, a, t => cntFlat (fun i => !(u.use a i.op || (partStep u f a t i && usesFlat u f xs n i.id i.ty) ||
      (u.read && readStep f a t i && usesFlat u.reads f xs n i.id i.ty))) xs == 0

/-- `copyAlloc` on the instructions `xs` of the function `f`. -/
def copyFlat (f : Func) (xs : List Inst) (a : InstId) (pt : TyId) : Bool :=
  f.plainPtr pt && cntFlat (givesCopy a) xs == 1 && cntFlat (notCopy f a pt) xs == 0 &&
    cntFlat (fun i => copyCast a i.op && !usesFlat readUses f xs (f.types.size + 1) i.id i.ty) xs == 0

/-- `regAlloc` on the instructions `xs` of the function `f`. -/
def regFlat (f : Func) (xs : List Inst) (a : InstId) (t : TyId) : Bool :=
  usesFlat regUses f xs (f.types.size + 1) a t ||
    (!copyFlat f xs a t && usesFlat valueUses f xs (f.types.size + 1) a t)

/-- `slotsOf` on the instructions `xs` of the function `f`. -/
def slotsFlat (f : Func) (xs : List Inst) : List (InstId × Nat × Nat) :=
  ((xs.map fun i => match i.op with | .alloc => [i] | _ => []).foldr (· ++ ·) []).filterMap fun i =>
    if regFlat f xs i.id i.ty || copyFlat f xs i.id i.ty then none
    else match (pointee? f i.ty).bind (layoutOf f), ptrAlignOf f i.ty with
      | some (size, _), some align => some (i.id, size, align)
      | _, _ => none

variable {f : Func} (n : Nat)

theorem onlyUses_flat {n : Nat} {xs : List Inst} (hx : flat n f.body.toList = some xs)
    (u : Uses) : ∀ m a t, onlyUses u f m a t = usesFlat u f xs m a t := by
  intro m
  induction m generalizing u with
  | zero => intro a t; simp only [onlyUses, usesFlat]
  | succ m ih =>
    intro a t
    have hn : notUse u f m a t = fun i => !(u.use a i.op || (partStep u f a t i && usesFlat u f xs m i.id i.ty) ||
        (u.read && readStep f a t i && usesFlat u.reads f xs m i.id i.ty)) :=
      funext fun i => by simp only [notUse, ih]
    simp only [onlyUses, usesFlat, hn, cntBody_flat hx, cntFlat]

theorem copyAlloc_flat {a : InstId} {pt : TyId} {b : Bool}
    (h : (flat n f.body.toList).map (copyFlat f · a pt) = some b) : copyAlloc f a pt = b := by
  obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  have hb : ∀ P, cntBody P f.body.toList = cntFlat P xs := fun _ => cntBody_flat hx
  have hc : castUsed f a = fun i => copyCast a i.op && !usesFlat readUses f xs (f.types.size + 1) i.id i.ty :=
    funext fun i => by simp only [castUsed, onlyUses_flat hx]
  simp only [copyAlloc, copyFlat, hc, hb]

theorem regAlloc_flat {a : InstId} {t : TyId} {b : Bool}
    (h : (flat n f.body.toList).map (regFlat f · a t) = some b) : regAlloc f a t = b := by
  obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [regAlloc, regFlat, onlyUses_flat hx, copyAlloc_flat (b := copyFlat f xs a t) n (by rw [hx]; rfl)]

theorem slotsOf_flat {ss : List (InstId × Nat × Nat)} (h : (flat n f.body.toList).map (slotsFlat f) = some ss) :
    slotsOf f = ss := by
  obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [slotsOf, slotsFlat, allocsBody_flat hx]
  refine congrArg (List.filterMap · _) (funext fun i => ?_)
  rw [slotOf, regAlloc_flat (b := regFlat f xs i.id i.ty) n (by rw [hx]; rfl),
    copyAlloc_flat (b := copyFlat f xs i.id i.ty) n (by rw [hx]; rfl)]
  rfl

/-! ## Steps through a pointer

A `load`, a `store` and a `struct_field_ptr` select their arm by the value of their pointer: a register local or a
part of it, a read-only copy, an address. `simp` normalizes the arms of such a selection once with the value
unknown and again when it is known, and a `store` (which binds what a read-only copy gets, `Env.hold`) does so with
the rest of the body: `n` of them cost `2 ^ n`. Here each selection is a function of its own, with one law for
each value that decides it, so `simp` opens it only then; and `execInst_store` has the rest of the body under no
binder of the store's. -/

namespace Cert
open Zig

/-- The environment after the store of `v` through `p`, as a function of the one before. -/
def _root_.Air2Lean.Sem.Env.held (f : Func) (env : Env) (p v : Val) : Env :=
  match (operand f env p).run with
  | some (.ok .refNew) => match (refStore f env p v).run with
    | some (.ok w) => env.hold p (some w)
    | _ => env
  | _ => env

/-- What an instruction reads after the store that gave the read-only copy `a` its value `w`. -/
theorem hold_inst (env : Env) (a : InstId) (w : Value) (j : InstId) :
    env.hold (.inst a) (some w) j = if j = a then (env a).map fun q => (q.1, w) else env j := rfl

/-- The value of a pointer operand reaches the arm that it selects as soon as it is known. -/
theorem lift_pure {σ α : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (a : α) :
    (StateT.lift (pure a) : StateT σ m α) = pure a := by
  apply StateT.ext; intro s; simp only [StateT.run_lift, StateT.run_pure, pure_bind]

theorem run_pure_result {α : Type} (a : α) : (pure a : Result α).run = some (.ok a) := rfl

theorem cellRead_whole (f : Func) (t : TyId) (v : Value) : cellRead f t (some v) [] =
    if valOk (tyOf f t) v then pure v
    else if valOk (tyOf f t) (v.withUnits f.noBody (f.types.size + 1) t) then pure (v.withUnits f.noBody (f.types.size + 1) t)
    else if v.undefBits f.noBody (f.types.size + 1) t then throw .unspecified else stuck := rfl
theorem cellRead_part (f : Func) (t : TyId) (v : Value) (k : Nat) (path : List Nat) :
    cellRead f t (some v) (k :: path) =
    match v.part f.dialect.ptrBytes (k :: path) with
    | some w => if valOk (tyOf f t) w then pure w
      else if valOk (tyOf f t) (w.withUnits f.noBody (f.types.size + 1) t) then pure (w.withUnits f.noBody (f.types.size + 1) t)
      else if w.undefBits f.noBody (f.types.size + 1) t then throw .unspecified else stuck
    | none => stuck := rfl
theorem cellWrite_whole (f : Func) (pt : TyId) (c x : Option Value) : cellWrite f pt c x [] = pure x := rfl
theorem cellWrite_part (f : Func) (pt : TyId) (c x : Option Value) (k : Nat) (path : List Nat) :
    cellWrite f pt c x (k :: path) =
      match (pointee? f pt).bind fun t => Value.setPart f (x.getD .undef) (k :: path) t (c.getD .undef) with
      | some v => pure (some v)
      | none => stuck := rfl

/-- What `struct_field_ptr` does at the value `w` of its base (`evalMem`), as a function of its own: its laws
below are for a value that is a constructor, so `simp` does not normalize the arms with the value unknown. -/
def fieldPtrAt (f : Func) (env : Env) (base : Val) (idx : Nat) (rt : TyId) (w : Value) : MemM Value :=
  match w with
  | .cell a pt path =>
    if (operandTy env base).any fun t => (cellField? f t idx rt).isSome then pure (.cell a pt (path ++ [idx]))
    else StateT.lift stuck
  | .ref t v => match (operandTy env base).bind fun u => if pointee? f u == some t then copyField? f u idx rt else none with
    | some c => do pure (.ref c (← StateT.lift (copyPart f t idx v)))
    | none => StateT.lift stuck
  | _ => do
    let (q, _) ← StateT.lift (fieldBaseOperand f env base)
    match (operandTy env base).bind (fieldPtrOffset? f · idx rt) with
    | some off => do pure (.ptr (← projectTo f ((operandTy env base).getD 0) rt q (·.add off)))
    | none => StateT.lift (undefField f rt q)

section
variable (f : Func) (env : Env) (id : InstId) (ty : TyId) (base : Val) (idx : Nat)

theorem evalMem_fieldPtr : evalMem f env ⟨id, ty, .fieldPtr base idx⟩ =
    (StateT.lift (operand f env base) : MemM Value) >>= fun w => fieldPtrAt f env base idx ty w := by
  simp only [evalMem]; rfl

theorem fieldPtrAt_cell (a : InstId) (pt : TyId) (path : List Nat) :
    fieldPtrAt f env base idx ty (.cell a pt path) =
      if (operandTy env base).any fun t => (cellField? f t idx ty).isSome then pure (.cell a pt (path ++ [idx]))
      else StateT.lift stuck := rfl

theorem fieldPtrAt_ref (t : TyId) (v : Value) : fieldPtrAt f env base idx ty (.ref t v) =
    match (operandTy env base).bind fun u => if pointee? f u == some t then copyField? f u idx ty else none with
    | some c => do pure (.ref c (← StateT.lift (copyPart f t idx v)))
    | none => StateT.lift stuck := rfl

theorem fieldPtrAt_ptr (p : Zig.Ptr) : fieldPtrAt f env base idx ty (.ptr p) = (do
    let (q, _) ← StateT.lift (fieldBaseOperand f env base)
    match (operandTy env base).bind (fieldPtrOffset? f · idx ty) with
    | some off => do pure (.ptr (← projectTo f ((operandTy env base).getD 0) ty q (·.add off)))
    | none => StateT.lift (undefField f ty q)) := rfl

/-- What `ptr_slice_len_ptr` and `ptr_slice_ptr_ptr` do at the value `w` of their base (`evalMem`), as
`fieldPtrAt`. -/
def slicePartAt (len : Bool) (w : Value) : MemM Value :=
  match w with
  | .ref t v => match (operandTy env base).bind fun u => if pointee? f u == some t then slicePart? f len u ty else none with
    | some c => do pure (.ref c (← StateT.lift (v.slicePart f len c)))
    | none => StateT.lift stuck
  | .cell a pt path =>
    if len && (operandTy env base).any fun t => (lenPart? f t ty).isSome then pure (.cell a pt (path ++ [1]))
    else StateT.lift stuck
  | _ => do
    let (q, _) ← StateT.lift (ptrOperand f env base)
    match (operandTy env base).bind (pointee? f), f.ptrTy ty with
    | some s, true =>
      if f.sliceTy s then do
        pure (.ptr (← projectTo f ((operandTy env base).getD 0) ty q (·.add (if len then (f.dialect.ptrBytes : Int) else 0))))
      else StateT.lift stuck
    | _, _ => StateT.lift stuck

theorem evalMem_slicePart (len : Bool) : evalMem f env ⟨id, ty, .sliceFieldPtr len base⟩ =
    (StateT.lift (operand f env base) : MemM Value) >>= fun w => slicePartAt f env ty base len w := by
  simp only [evalMem]; rfl

theorem slicePartAt_ref (len : Bool) (t : TyId) (v : Value) : slicePartAt f env ty base len (.ref t v) =
    match (operandTy env base).bind fun u => if pointee? f u == some t then slicePart? f len u ty else none with
    | some c => do pure (.ref c (← StateT.lift (v.slicePart f len c)))
    | none => StateT.lift stuck := rfl

theorem slicePartAt_cell (len : Bool) (a : InstId) (pt : TyId) (path : List Nat) :
    slicePartAt f env ty base len (.cell a pt path) =
      if len && (operandTy env base).any fun t => (lenPart? f t ty).isSome then pure (.cell a pt (path ++ [1]))
      else StateT.lift stuck := rfl

theorem slicePartAt_ptr (len : Bool) (p : Zig.Ptr) : slicePartAt f env ty base len (.ptr p) = (do
    let (q, _) ← StateT.lift (ptrOperand f env base)
    match (operandTy env base).bind (pointee? f), f.ptrTy ty with
    | some s, true =>
      if f.sliceTy s then do
        pure (.ptr (← projectTo f ((operandTy env base).getD 0) ty q (·.add (if len then (f.dialect.ptrBytes : Int) else 0))))
      else StateT.lift stuck
    | _, _ => StateT.lift stuck) := rfl

end

section
variable {M : Type → Type} {Tgt : Type} [Monad M] [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M]
  [BodyMonad M Tgt] (c : Ctx M) (env : Env) (id : InstId) (ty : TyId) (p v : Val) (rest : List Inst)

/-- What a `load` does at the value `w` of its pointer (`execInst`). -/
def loadAt (w : Value) : StateT Frame M Value :=
  match w with
  | .cell k _ path => do liftR (cellRead c.func ty ((← get).cells k) path)
  | .ref t v => liftR (if t = ty then pure v else stuck)
  | _ => onEnv c.prog.toProgramEnv c.func env ⟨id, ty, .load p⟩ (liftMem (evalMem c.func env ⟨id, ty, .load p⟩))

theorem execInst_load : execInst c ⟨id, ty, .load p⟩ rest env = (do
    let v ← liftR (operand c.func env p) >>= fun w => loadAt c env id ty p w
    execBody c rest (env.set id ty v)) := by
  simp only [execInst]; rfl

theorem loadAt_cell (k : InstId) (pt : TyId) (path : List Nat) : loadAt c env id ty p (.cell k pt path) =
    (do liftR (cellRead c.func ty ((← get).cells k) path)) := rfl
theorem loadAt_ref (t : TyId) (v : Value) : loadAt c env id ty p (.ref t v) =
    liftR (if t = ty then pure v else stuck) := rfl
theorem loadAt_ptr (q : Zig.Ptr) : loadAt c env id ty p (.ptr q) =
    onEnv c.prog.toProgramEnv c.func env ⟨id, ty, .load p⟩ (liftMem (evalMem c.func env ⟨id, ty, .load p⟩)) := rfl

/-- What a `store` does at the value `w` of its pointer (`execInst`), but for the value that a read-only copy
gets (`Env.held`). -/
def storeAt (w : Value) : StateT Frame M Unit :=
  match w with
  | .cell k pt path => do
    let x ← liftR (cellVal c.func env v)
    let w ← liftR (cellWrite c.func pt ((← get).cells k) x path)
    modify (·.setCell k w)
  | .refNew => do let _ ← liftR (refStore c.func env p v)
  | _ => do
    let _ ← onEnv c.prog.toProgramEnv c.func env ⟨id, ty, .store p v⟩ (liftMem (evalMem c.func env ⟨id, ty, .store p v⟩))

theorem storeAt_cell (k : InstId) (pt : TyId) (path : List Nat) : storeAt c env id ty p v (.cell k pt path) = (do
    let x ← liftR (cellVal c.func env v)
    let w ← liftR (cellWrite c.func pt ((← get).cells k) x path)
    modify (·.setCell k w)) := rfl
theorem storeAt_refNew : storeAt c env id ty p v .refNew = (do let _ ← liftR (refStore c.func env p v)) := rfl
theorem storeAt_ptr (q : Zig.Ptr) : storeAt c env id ty p v (.ptr q) =
    (do let _ ← onEnv c.prog.toProgramEnv c.func env ⟨id, ty, .store p v⟩
          (liftMem (evalMem c.func env ⟨id, ty, .store p v⟩))) := rfl

theorem execInst_store [LawfulMonad M] [MonadExceptOf Zig.Error M] [LawfulBody M] :
    execInst c ⟨id, ty, .store p v⟩ rest env = (do
      liftR (operand c.func env p) >>= fun w => storeAt c env id ty p v w
      execBody c rest ((env.held c.func p v).set id ty .void)) := by
  simp only [execInst, bind_assoc]
  unfold Env.held
  rcases result_split (operand c.func env p) with h | ⟨e, h⟩ | ⟨x, h⟩
  · rw [h, liftR_stuck_bind, liftR_stuck_bind]
  · rw [h, liftR_throw_bind, liftR_throw_bind]
  · rw [h, liftR_pure_bind, liftR_pure_bind]
    cases x
    case refNew =>
      simp only [run_pure_result, storeAt, bind_assoc, map_eq_pure_bind, pure_bind]
      rcases result_split (refStore c.func env p v) with h | ⟨e, h⟩ | ⟨w, h⟩
      · rw [h, liftR_stuck_bind, liftR_stuck_bind]
      · rw [h, liftR_throw_bind, liftR_throw_bind]
      · rw [h, liftR_pure_bind, liftR_pure_bind]; rfl
    all_goals simp only [run_pure_result, storeAt, bind_assoc, pure_bind, Env.hold_none]
end

/-- `ptrProject_elem_zero` at the literal that `simp` writes a constant index as. -/
theorem ptrProject_elem_lit_zero (p : Zig.Ptr) (size : Nat) : Zig.ptrProject p (·.elem size (BitVec.ofNat 64 0)) = pure p :=
  ptrProject_elem_zero p size

attribute [air_sem ↓] evalMem_fieldPtr evalMem_slicePart execInst_load execInst_store
attribute [air_sem] slicePartAt_ref slicePartAt_cell slicePartAt_ptr fieldPtrAt_cell fieldPtrAt_ref fieldPtrAt_ptr loadAt_cell loadAt_ref loadAt_ptr
  storeAt_cell storeAt_refNew storeAt_ptr lift_pure ptrProject_elem_lit_zero Env.held hold_inst run_pure_result
  cellRead_whole cellRead_part cellWrite_whole cellWrite_part Value.part Value.setPart

end Cert

end Air2Lean.Sem
