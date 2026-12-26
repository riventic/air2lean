import Air2Lean.Sem

/-!
# The locals of a function, evaluated by the kernel

`Sem` reads the class of an `alloc` (`regAlloc`, `copyAlloc`) and a function's stack blocks (`slotsOf`)
off the whole body, nested bodies included. Those walks recurse on the size of the body, which the kernel
does not evaluate, and `simp` pays for each of them instruction by instruction. `flat` is the list of all
instructions of a body by recursion on the nesting depth, and each walk is a fold over it
(`walk_flat`). A certificate (`Air2Lean/Certificate.lean`, `localFacts`) states each class of its
function's locals and lets the kernel evaluate the fold.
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

/-! ## The three walks -/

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

theorem regBody_flat {a : InstId} (hl : flat n l = some xs) :
    regBody a l = (xs.map fun i => regUse a i.op).foldr (· && ·) true := by
  refine walk_flat Bool.true_and Bool.and_assoc (by simp only [regBody]) (fun i l => ?_) hl
  have cases_ : ∀ cs x, (regCases a cs && x) = (cs.map fun c => regBody a c.body.toList).foldr (· && ·) x := by
    intro cs x
    induction cs with
    | nil => simp only [regCases, List.map_nil, List.foldr_nil, Bool.true_and]
    | cons c cs ih => simp only [regCases, ← ih, List.map_cons, List.foldr_cons, Bool.and_assoc]
  obtain ⟨id, ty, op⟩ := i
  rw [regBody, ← Bool.and_assoc]
  congr 1
  unfold regInst
  cases op <;> simp [nested, cases_, regUse, Bool.and_assoc, Function.comp_def]

end

/-! ## The classes of the locals -/

/-- The number of instructions of the list for which `P` holds. -/
def cntFlat (P : Inst → Bool) (xs : List Inst) : Nat := (xs.map fun i => if P i then 1 else 0).foldr (· + ·) 0

/-- `regAlloc` on the instructions `xs` of the function. -/
def regFlat (xs : List Inst) (a : InstId) : Bool := (xs.map fun i => regUse a i.op).foldr (· && ·) true

/-- `onlyRead` on the instructions `xs` of the function `f`. -/
def readFlat (f : Func) (xs : List Inst) : Nat → InstId → TyId → Bool
  | 0, _, _ => false
  | n + 1, b, pt => cntFlat (notRead f (readFlat f xs n) b pt) xs == 0

/-- `copyAlloc` on the instructions `xs` of the function `f`. -/
def copyFlat (f : Func) (xs : List Inst) (a : InstId) (pt : TyId) : Bool :=
  f.plainPtr pt && cntFlat (givesCopy a) xs == 1 && cntFlat (notCopy f a pt) xs == 0 &&
    cntFlat (fun i => copyCast a i.op && !readFlat f xs (f.types.size + 1) i.id i.ty) xs == 0
/-- `slotsOf` on the instructions `xs` of the function `f`. -/
def slotsFlat (f : Func) (xs : List Inst) : List (InstId × Nat × Nat) :=
  ((xs.map fun i => match i.op with | .alloc => [i] | _ => []).foldr (· ++ ·) []).filterMap fun i =>
    if regFlat xs i.id || copyFlat f xs i.id i.ty then none
    else match (pointee? f i.ty).bind (layoutOf f), ptrAlignOf f i.ty with
      | some (size, _), some align => some (i.id, size, align)
      | _, _ => none

variable {f : Func} (n : Nat)

theorem regAlloc_flat {a : InstId} {b : Bool} (h : (flat n f.body.toList).map (regFlat · a) = some b) :
    regAlloc f a = b := by
  obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact regBody_flat hx

theorem copyAlloc_flat {a : InstId} {pt : TyId} {b : Bool}
    (h : (flat n f.body.toList).map (copyFlat f · a pt) = some b) : copyAlloc f a pt = b := by
  obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  have hb : ∀ P, cntBody P f.body.toList = cntFlat P xs := fun _ => cntBody_flat hx
  have hr : ∀ n, onlyRead f n = readFlat f xs n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => funext b pt; simp only [onlyRead, readFlat, hb, ih]
  have hc : castUsed f a = fun i => copyCast a i.op && !readFlat f xs (f.types.size + 1) i.id i.ty :=
    funext fun i => by simp only [castUsed, hr]
  simp only [copyAlloc, copyFlat, hc, hb]

theorem slotsOf_flat {ss : List (InstId × Nat × Nat)} (h : (flat n f.body.toList).map (slotsFlat f) = some ss) :
    slotsOf f = ss := by
  obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [slotsOf, slotsFlat, allocsBody_flat hx]
  refine congrArg (List.filterMap · _) (funext fun i => ?_)
  rw [slotOf, regAlloc_flat (b := regFlat xs i.id) n (by rw [hx]; rfl),
    copyAlloc_flat (b := copyFlat f xs i.id i.ty) n (by rw [hx]; rfl)]
  rfl

end Air2Lean.Sem
