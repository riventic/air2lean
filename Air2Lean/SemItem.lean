import Air2Lean.SemUb
import ZigLean.Mem.Lemmas

/-!
# An item pointer and its `load` against the item read (`itemReads`)

`Raw.itemReads` folds `%x = ptr_elem_ptr(p, i)` and the `load(%x)` directly after it into
`ptr_elem_val(p, i)`. This module states the step once, for every function, environment and
memory: the pair before the fold is below the item read after it in the relation that admits
illegal behaviour before (`UbM`, `SemUb`). It is not an equality: the pair forms the item pointer
(`Zig.ptrProject`, `.illegal` for a base outside its block) and the item read does not
(`tests/roadmap/air-semantics/CanonDrop.lean`, `itemReads_adjacent_not_preserved`).

The hypotheses are the step's side conditions, all static facts of the function's types: the
base is a pointer (not a slice), the item pointer's type is a plain or nullable pointer
(`Func.ptrTy`: a C pointer's item pointer is `allowzero`) whose pointee has the size of the loaded
type, and its alignment is the item's behind the base (`Sem.itemLayout`).
`Raw.itemReads` checks only the alignment (`itemPtrAligned`), so the binding of the rewrite checks
all of them (`Drop.foldOk`).

The module also states once that a pointer formation alone (an item pointer, a field pointer,
pointer arithmetic) is a silent step (`evalMem_silent`): what a rewrite that drops an unread one
(`Raw.dropDeadRuntimeLanePtrs`) or moves one needs. So is a pointer cast (`ptrCast`,
`evalMem_ptrCast_silent`), which `Raw.sinkPastChecks` moves too.

These are the per-pattern parts; the body simulation that carries them through a function is
`Drop.execFunc_drop_ub` (`SemDrop`).
-/

namespace Air2Lean.Sem

open Zig

/-- A pointer operand of a type with alignment `a` is stuck or a pointer with that alignment. -/
theorem ptrOperand_cases (f : Func) (env : Env) (v : Val) {t : TyId} {a : Nat}
    (ht : operandTy env v = some t) (ha : ptrAlignOf f t = some a) :
    ptrOperand f env v = stuck ∨ ∃ q, ptrOperand f env v = pure (q, a) := by
  simp only [ptrOperand, ht, ha]
  rcases result_cases (operand_run f env v) with h | ⟨w, h⟩
  · left; rw [h, stuck_bind]
  · rw [h, pure_bind]
    cases f.ptrTy t <;> cases w <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩

/-- A pointer operand never panics. -/
theorem ptrOperand_run (f : Func) (env : Env) (v : Val) :
    (ptrOperand f env v).run = none ∨ ∃ r, (ptrOperand f env v).run = some (.ok r) := by
  simp only [ptrOperand]
  cases operandTy env v with
  | none => exact .inl rfl
  | some t =>
    simp only
    rcases result_cases (operand_run f env v) with h | ⟨w, h⟩
    · left; rw [h, stuck_bind]; rfl
    · rw [h, pure_bind]
      cases f.ptrTy t <;> cases ptrAlignOf f t <;> cases w <;>
        first | exact .inl rfl | exact .inr ⟨_, rfl⟩

/-- The pointer operand of a cast never panics. -/
theorem castOperand_run (f : Func) (env : Env) (v : Val) :
    (castOperand f env v).run = none ∨ ∃ r, (castOperand f env v).run = some (.ok r) := by
  simp only [castOperand]
  cases operandTy env v with
  | none => exact .inl rfl
  | some t =>
    simp only
    rcases result_cases (operand_run f env v) with h | ⟨w, h⟩
    · left; rw [h, stuck_bind]; rfl
    · rw [h, pure_bind]
      cases (f.ptrTy t || f.placeTy t) <;> cases w <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩

/-- The field of a read-only copy's value never panics. -/
theorem copyPart_run (f : Func) (t : TyId) (idx : Nat) (v : Value) :
    (copyPart f t idx v).run = none ∨ ∃ r, (copyPart f t idx v).run = some (.ok r) := by
  unfold copyPart
  split
  · exact .inr ⟨_, rfl⟩
  · exact .inl rfl

/-- A field pointer's base operand never panics. -/
theorem fieldBaseOperand_run (f : Func) (env : Env) (v : Val) :
    (fieldBaseOperand f env v).run = none ∨ ∃ r, (fieldBaseOperand f env v).run = some (.ok r) := by
  simp only [fieldBaseOperand]
  cases operandTy env v with
  | none => exact .inl rfl
  | some t =>
    simp only
    rcases result_cases (operand_run f env v) with h | ⟨w, h⟩
    · left; rw [h, stuck_bind]; rfl
    · rw [h, pure_bind]
      cases (f.ptrTy t || f.placeTy t) <;> cases ptrAlignOf f t <;> cases w <;>
        first | exact .inl rfl | exact .inr ⟨_, rfl⟩

/-- A slice operand never panics. -/
theorem sliceOperand_run (f : Func) (env : Env) (v : Val) :
    (sliceOperand f env v).run = none ∨ ∃ r, (sliceOperand f env v).run = some (.ok r) := by
  simp only [sliceOperand]
  cases operandTy env v with
  | none => exact .inl rfl
  | some t =>
    simp only
    rcases result_cases (operand_run f env v) with h | ⟨w, h⟩
    · left; rw [h, stuck_bind]; rfl
    · rw [h, pure_bind]
      cases f.sliceTy t <;> cases ptrAlignOf f t <;> cases w <;>
        first | exact .inl rfl | exact .inr ⟨_, rfl⟩

/-! ## Pointer formations are silent -/

theorem checkIndex_silent {n : Nat} (len i : BitVec n) : Silent (Zig.checkIndex len i) := by
  unfold Zig.checkIndex
  split
  · exact Silent.pure _
  · exact Silent.illegal

theorem checkSentinelIndex_silent {n : Nat} (len i : BitVec n) :
    Silent (Zig.checkSentinelIndex len i) := by
  unfold Zig.checkSentinelIndex
  split
  · exact Silent.pure _
  · exact Silent.illegal

theorem checkBound_silent (f : Func) (t : TyId) (k : BitVec 64) : Silent (checkBound f t k) := by
  unfold checkBound
  cases countOf? f t with
  | none => exact Silent.pure _
  | some ns =>
    simp only
    split
    · exact checkSentinelIndex_silent _ _
    · exact checkIndex_silent _ _

theorem checkSliceIndex_silent (f : Func) (t : TyId) (len k : BitVec 64) :
    Silent (checkSliceIndex f t len k) := by
  unfold checkSliceIndex
  split
  · exact checkSentinelIndex_silent _ _
  · exact checkIndex_silent _ _

theorem checkCount_silent (f : Func) (t : TyId) (k : BitVec 64) : Silent (checkCount f t k) := by
  unfold checkCount
  split
  · exact checkBound_silent f t k
  · exact Silent.bind (checkBound_silent f t k) fun _ => Silent.lift (.inl rfl)

/-- The base of an item pointer has no behaviour but an index past the count. -/
theorem itemBase_silent (f : Func) (env : Env) (v : Val) (k : BitVec 64) :
    Silent (itemBase f env v k) := by
  unfold itemBase
  cases operandTy env v with
  | none => exact Silent.lift (.inl rfl)
  | some t =>
    simp only
    split
    · exact Silent.bind (Silent.lift (sliceOperand_run f env v)) fun ⟨s, _⟩ =>
        Silent.bind (checkSliceIndex_silent _ _ _ _) fun _ => Silent.pure _
    · exact Silent.bind (Silent.lift (ptrOperand_run f env v)) fun ⟨q, _⟩ =>
        Silent.bind (checkCount_silent f t k) fun _ => Silent.pure _

theorem ptrIsNull_cases (q : Zig.Ptr) (m : Zig.Mem) :
    (∃ b, (Zig.ptrIsNull q).run m = pure (b, m)) ∨
      (Zig.ptrIsNull q).run m = throw q.addrError := by
  have h : (Zig.ptrIsNull q).run m =
      (Zig.ptrAddr q).run m >>= fun r => pure (decide (r.1 = 0), r.2) := rfl
  rw [h, Zig.ptrAddr_run_addrIn]
  cases Zig.addrIn m.blocks q with
  | none => exact .inr rfl
  | some v => exact .inl ⟨_, rfl⟩

/-- `projectTo` is illegal, or the projected pointer or (an `undefined` base) the base itself, and
leaves the memory alone. -/
theorem projectTo_cases (f : Func) (t rt : TyId) (q : Zig.Ptr) (g : Zig.Ptr → Zig.Ptr) (m : Zig.Mem) :
    (∃ r, (r = g q ∨ q.isUndef = true ∧ r = q) ∧ (projectTo f t rt q g).run m = pure (r, m)) ∨
      (projectTo f t rt q g).run m = throw .illegal := by
  unfold projectTo
  split
  · cases hu : q.isUndef with
    | true => exact .inl ⟨q, .inr ⟨rfl, rfl⟩, by simp only [Zig.ptrProjectNonnull, hu]; rfl⟩
    | false =>
      have h : (Zig.ptrProjectNonnull q g).run m =
          (Zig.ptrIsNull q).run m >>= fun r =>
            (if r.1 then throw .illegal else Zig.ptrProject q g : MemM Zig.Ptr).run r.2 := by
        simp only [Zig.ptrProjectNonnull, hu]; rfl
      rw [h, ← hu]
      rcases ptrIsNull_cases q m with ⟨b, hb⟩ | hb
      · rw [hb, pure_bind]
        cases b
        · exact Zig.ptrProject_cases q g m
        · exact .inr rfl
      · rw [hb, Zig.Ptr.addrError, hu]; exact .inr rfl
  · exact Zig.ptrProject_cases q g m

theorem projectTo_silent (f : Func) (t rt : TyId) (q : Zig.Ptr) (g : Zig.Ptr → Zig.Ptr) :
    Silent (projectTo f t rt q g) := by
  intro m
  rcases projectTo_cases f t rt q g m with ⟨r, _, hrun⟩ | hrun
  · exact .inr (.inr ⟨r, by rw [hrun]; rfl⟩)
  · exact .inr (.inl (by rw [hrun]; rfl))

/-- A pointer to a lane has no behaviour but the index past the lanes. -/
theorem lanePtrAt_silent (f : Func) (env : Env) (p : Val) (rt : TyId) (idx : Val) :
    Silent (lanePtrAt f env p rt idx) := by
  unfold lanePtrAt
  split
  · split
    · exact Silent.bind (Silent.lift (ptrOperand_run f env p)) fun _ => Silent.pure _
    · exact Silent.lift (.inl rfl)
  · exact Silent.bind (Silent.lift (indexOperand_run f env idx)) fun k =>
      Silent.bind (Silent.lift (ptrOperand_run f env p)) fun _ =>
        Silent.bind (checkBound_silent _ _ _) fun _ => Silent.pure _
  · exact Silent.lift (.inl rfl)

/-- A pointer formation: an item pointer, a field pointer, pointer arithmetic. `Sem` gives each
the value `projectTo` of its base, after the item pointer's index check; a pointer to a lane of a
vector is the vector's address (`lanePtrAt`). -/
def formation : Op → Bool
  | .elemPtr .. | .fieldPtr .. | .ptrAdd .. => true
  | _ => false

/-- **A pointer formation is silent**: for every function, environment, result type and memory
it is stuck, illegal, or a value with the memory unchanged, whatever its type is. -/
theorem evalMem_silent (f : Func) (env : Env) (id : InstId) (ty : TyId) {op : Op}
    (h : formation op = true) : Silent (evalMem f env ⟨id, ty, op⟩) := by
  cases op
  case elemPtr p idx =>
    simp only [evalMem]
    split
    · exact lanePtrAt_silent _ _ _ _ _
    refine Silent.bind (Silent.lift (indexOperand_run f env idx)) fun k =>
      Silent.bind (itemBase_silent f env p k) fun base => ?_
    split
    · exact Silent.bind (projectTo_silent _ _ _ _ _) fun _ => Silent.pure _
    · exact Silent.lift (.inl rfl)
  case fieldPtr base idx =>
    simp only [evalMem]
    refine Silent.bind (Silent.lift (operand_run f env base)) fun w => ?_
    split
    · split
      · exact Silent.pure _
      · exact Silent.lift (.inl rfl)
    · split
      · exact Silent.bind (Silent.lift (copyPart_run _ _ _ _)) fun _ => Silent.pure _
      · exact Silent.lift (.inl rfl)
    · refine Silent.bind (Silent.lift (fieldBaseOperand_run f env base)) fun qa => ?_
      split
      · exact Silent.bind (projectTo_silent _ _ _ _ _) fun _ => Silent.pure _
      · unfold undefField
        split
        · exact Silent.lift (.inr ⟨_, rfl⟩)
        · exact Silent.lift (.inl rfl)
  case ptrAdd sub p n =>
    simp only [evalMem]
    refine Silent.bind (Silent.lift (ptrOperand_run f env p)) fun qa =>
      Silent.bind (Silent.lift (indexOperand_run f env n)) fun k => ?_
    split
    · exact Silent.bind (projectTo_silent _ _ _ _ _) fun _ => Silent.pure _
    · exact Silent.lift (.inl rfl)
  all_goals simp [formation] at h

theorem volatileOperand_run (f : Func) (env : Env) (t : TyId) (v : Val) :
    (volatileOperand f env t v).run = none ∨ ∃ a, (volatileOperand f env t v).run = some (.ok a) := by
  unfold volatileOperand
  rcases operand_run f env v with h | ⟨a, h⟩
  · left; rw [ExceptT.run_bind, h]; rfl
  · rw [ExceptT.run_bind, h]
    show (match ptrAlignOf f t, a with | some a, .ptr q => pure (q, a) | _, _ => stuck : Result _).run = none ∨
      ∃ b, (match ptrAlignOf f t, a with | some a, .ptr q => pure (q, a) | _, _ => stuck : Result _).run = some (.ok b)
    split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl

theorem deviceProject_silent (d : Zig.Device) (q : Zig.Ptr) (g : Zig.Ptr → Zig.Ptr) : Silent (deviceProject d q g) := by
  have h : Silent (Zig.ptrProjectDevice d q g) := by
    have hp : Silent (Zig.ptrProject q g) := fun m => by
      rcases Zig.ptrProject_cases q g m with ⟨r, _, hrun⟩ | hrun
      · exact .inr (.inr ⟨r, by rw [hrun]; rfl⟩)
      · exact .inr (.inl (by rw [hrun]; rfl))
    intro m
    show (Zig.ptrProjectDevice d q g m).run = none ∨ (Zig.ptrProjectDevice d q g m).run = some (.error .illegal) ∨
      ∃ a, (Zig.ptrProjectDevice d q g m).run = some (.ok (a, m))
    unfold Zig.ptrProjectDevice
    dsimp only
    split
    · split
      · exact .inr (.inr ⟨_, rfl⟩)
      · exact hp m
    · exact hp m
  unfold deviceProject
  rw [map_eq_pure_bind]
  exact Silent.bind h fun _ => Silent.pure _

/-- A pointer formed on the program's device is no event, and is silent too. -/
theorem envStep?_silent {w : ProgramEnv} {f : Func} {env : Env} {id : InstId} {ty : TyId} {op : Op} {s : EnvStep}
    (h : formation op = true) (hs : envStep? w f env ⟨id, ty, op⟩ = some s) :
    s = .address s.mem ∧ Silent s.mem := by
  have hstep : ∀ {p : Val} {step}, deviceStep? w f env p .address step = some s →
      (∀ d g t q a, Silent (step d g t q a)) → s = .address s.mem ∧ Silent s.mem := by
    intro p step h hk
    unfold deviceStep? at h
    split at h
    · split at h
      · cases h
        exact ⟨rfl, Silent.bind (Silent.lift (volatileOperand_run _ _ _ _)) fun _ => hk _ _ _ _ _⟩
      · cases h
    · cases h
  cases op <;> first
    | (simp [formation] at h; done)
    | simp only [envStep?] at hs
  case fieldPtr =>
    refine hstep hs fun _ _ _ _ _ => ?_
    split
    · exact deviceProject_silent _ _ _
    · exact Silent.lift (.inl rfl)
  case ptrAdd =>
    refine hstep hs fun _ _ _ _ _ => Silent.bind (Silent.lift (indexOperand_run _ _ _)) fun _ => ?_
    split
    · exact deviceProject_silent _ _ _
    · exact Silent.lift (.inl rfl)
  case elemPtr =>
    split at hs
    · cases hs
    refine hstep hs fun _ _ _ _ _ => Silent.bind (Silent.lift (indexOperand_run _ _ _)) fun _ =>
      Silent.bind (checkCount_silent _ _ _) fun _ => ?_
    split
    · exact deviceProject_silent _ _ _
    · exact Silent.lift (.inl rfl)

theorem evalOn_silent (w : ProgramEnv) (f : Func) (env : Env) (id : InstId) (ty : TyId) {op : Op}
    (h : formation op = true) : Silent (evalOn w f env ⟨id, ty, op⟩) := by
  unfold evalOn
  split
  · exact (envStep?_silent h ‹_›).2
  · exact evalMem_silent f env id ty h

/-- An operation that is no access and no assembly block runs on the memory (`evalOn`). -/
theorem onEnv_evalOn {M : Type → Type} {Tgt : Type} [Monad M] [BodyMonad M Tgt] (w : ProgramEnv) (f : Func) (env : Env)
    (id : InstId) (ty : TyId) {op : Op} (h : formation op = true ∨ deviceOp op = false) :
    (onEnv w f env ⟨id, ty, op⟩ (liftMem (evalMem f env ⟨id, ty, op⟩)) : StateT Frame M Value) =
      liftMem (evalOn w f env ⟨id, ty, op⟩) := by
  unfold onEnv evalOn
  split
  · rename_i s hs
    rcases h with h | h
    · rw [(envStep?_silent h hs).1]; rfl
    · rw [envStep?_none h] at hs; cases hs
  · rfl

/-- Forming a pointer and continuing is below continuing with the projected pointer, if a
continuation with an `undefined` base is stuck or illegal (`hK`: the base is carried): the
formation only adds illegal behaviour. -/
theorem projectTo_ub {β : Type} (f : Func) (t rt : TyId) (q : Zig.Ptr) (g : Zig.Ptr → Zig.Ptr)
    (K : Zig.Ptr → MemM β)
    (hK : q.isUndef = true → ∀ m, ((K q).run m).run = none ∨
      ((K q).run m).run = some (.error .illegal)) : UbM (projectTo f t rt q g >>= K) (K (g q)) := by
  rw [ubM_memM]
  intro m
  show UbOut ((projectTo f t rt q g >>= K).run m).run ((K (g q)).run m).run
  rw [StateT.run_bind]
  rcases projectTo_cases f t rt q g m with ⟨r, hr, hrun⟩ | hrun
  · rw [hrun, pure_bind]
    rcases hr with rfl | ⟨hu, rfl⟩
    · exact UbOut.refl _
    · rcases hK hu m with h | h
      · exact .inl h
      · exact .inr (.inl h)
  · rw [hrun]
    exact .inr (.inl rfl)

theorem itemLayout_eq (f : Func) {t : TyId} {size al : Nat} (a : Nat)
    (h : layoutOf f t = some (size, al)) : itemLayout f t a = some (size, Nat.min a al) := by
  simp only [itemLayout, h]
  rfl

/-- The `load` of an item pointer that the environment binds at its own type. -/
theorem load_set (f : Func) (env : Env) (x u : InstId) (tx tu : TyId) (q : Zig.Ptr) {a : Nat}
    (hp : f.ptrTy tx = true) (hax : ptrAlignOf f tx = some a) :
    evalMem f (env.set x tx (.ptr q)) ⟨u, tu, .load (.inst x)⟩ = loadAs f tu q a := by
  have hop : ptrOperand f (env.set x tx (.ptr q)) (.inst x) = pure (q, a) := by
    simp only [ptrOperand, operandTy, Env.set, ↓reduceIte, Option.map_some, hp, hax, operand]
    rfl
  have hb : (operandTy (env.set x tx (.ptr q)) (.inst x)).bind (place? f) = none := by
    simp only [operandTy, Env.set, ↓reduceIte, Option.map_some, Option.bind_some, place?_ptrTy hp]
  simp only [evalMem, hb, hop]
  rfl

/-- A load through an `undefined` pointer is stuck or illegal: the pointer has no block. -/
theorem loadAs_undef (f : Func) (t : TyId) {q : Zig.Ptr} (a : Nat) (hu : q.isUndef = true)
    (m : Zig.Mem) :
    ((loadAs f t q a).run m).run = none ∨ ((loadAs f t q a).run m).run = some (.error .illegal) := by
  have hb : q.block = none := by
    cases h : q.block with
    | none => rfl
    | some b => rw [Zig.Ptr.isUndef_of_block h] at hu; cases hu
  have hl : ∀ {α β : Type} (e : Zig.Enc α) (k : α → MemM β),
      ((@Zig.load α e a q >>= k).run m).run = some (.error .illegal) := fun e k => by
    have h : (@Zig.load _ e a q).run m = throw .illegal := by
      obtain ⟨_, _⟩ := q
      cases hb; rfl
    rw [StateT.run_bind, h]; rfl
  have hl' : ∀ {α : Type} (e : Zig.Enc α),
      ((@Zig.load α e a q).run m).run = some (.error .illegal) := fun e => by
    have h := hl e pure
    rwa [bind_pure] at h
  have henc : ((loadEnc f t q a).run m).run = none ∨
      ((loadEnc f t q a).run m).run = some (.error .illegal) := by
    unfold loadEnc
    split
    · exact .inr (hl' _)
    · unfold loadCarried
      split
      · refine .inr ?_
        obtain ⟨_, _⟩ := q
        cases hb
        rfl
      · exact .inl rfl
  unfold loadAs
  split
  · unfold loadInt
    split
    · exact .inr (hl _ _)
    · exact .inl rfl
  · unfold withBoolEnc
    split <;> exact .inr (hl _ _)
  · split
    · exact withPtrEnc_ind (motive := fun x : MemM Value =>
        (x.run m).run = none ∨ (x.run m).run = some (.error .illegal)) (.inl rfl) fun _ => .inr (hl _ _)
    · exact henc
  · exact henc

/-- Forming the item pointer from `q` and loading through it, against the load from the item's
address: the tail of both patterns. -/
theorem itemLoad_ub (f : Func) (env : Env) (x u : InstId) (t tx tu : TyId) (q : Zig.Ptr)
    (g : Zig.Ptr → Zig.Ptr) {a : Nat} (hp : f.ptrTy tx = true) (hax : ptrAlignOf f tx = some a) :
    UbM (projectTo f t tx q g >>= fun q' =>
          evalMem f (env.set x tx (.ptr q')) ⟨u, tu, .load (.inst x)⟩)
      (loadAs f tu (g q) a) := by
  refine UbM.trans (projectTo_ub f t tx q g _ fun hu m => ?_) ?_
  · rw [load_set f env x u tx tu _ hp hax]
    exact loadAs_undef f tu a hu m
  rw [load_set f env x u tx tu _ hp hax]
  exact UbM.refl _

/-- `%x = ptr_elem_ptr(p, idx)` then `load(%x)`, against `ptr_elem_val(p, idx)`, for a pointer
base: the pair is stuck, illegal, or the item read. -/
theorem itemRead_ptr_ub (f : Func) (env : Env) (x u : InstId) (tx tu t : TyId) (p idx : Val)
    {size a al₁ al₂ : Nat} (ht : operandTy env p = some t) (hslice : f.sliceTy t = false)
    (ha : ptrAlignOf f t = some a) (hp : f.ptrTy tx = true)
    (hsz : (pointee? f tx).bind (layoutOf f) = some (size, al₁))
    (hlay : layoutOf f tu = some (size, al₂)) (hax : ptrAlignOf f tx = some (Nat.min a al₂)) :
    UbM (evalMem f env ⟨x, tx, .elemPtr p idx⟩ >>= fun v =>
          evalMem f (env.set x tx v) ⟨u, tu, .load (.inst x)⟩)
      (evalMem f env ⟨u, tu, .ptrElemVal p idx⟩) := by
  simp only [evalMem, laneTy_of_ptrTy hp, itemBase, ht, hslice, hsz, hp, Bool.false_eq_true, ↓reduceIte,
    Option.getD_some, bind_assoc, pure_bind]
  rcases result_cases (indexOperand_run f env idx) with hk | ⟨k, hk⟩
  · rw [hk]
    exact UbM.absorb (fun _ => .inl rfl) _ _
  · rcases ptrOperand_cases f env p ht ha with hq | ⟨q, hq⟩
    · rw [hk, hq]
      simp only [lift_pure_bind]
      exact UbM.absorb (fun _ => .inl rfl) _ _
    · rw [hk, hq]
      simp only [lift_pure_bind, itemLayout_eq f a hlay]
      exact UbM.bind_right fun _ => itemLoad_ub f env x u t tx tu q _ hp hax

/-- A slice operand of a type with alignment `a` is stuck or a slice with that alignment. -/
theorem sliceOperand_cases (f : Func) (env : Env) (v : Val) {t : TyId} {a : Nat}
    (ht : operandTy env v = some t) (ha : ptrAlignOf f t = some a) :
    sliceOperand f env v = stuck ∨ ∃ s, sliceOperand f env v = pure (s, a) := by
  simp only [sliceOperand, ht, ha]
  rcases result_cases (operand_run f env v) with h | ⟨w, h⟩
  · left; rw [h, stuck_bind]
  · rw [h, pure_bind]
    cases f.sliceTy t <;> cases w <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩

/-- The offset of a slice's item is unsigned: a slice is no C pointer. -/
theorem itemPtr_slice {f : Func} {t : TyId} (h : f.sliceTy t = true) (size : Nat) (k : BitVec 64) :
    itemPtr f t false size k = (·.elem size k) := by
  have hs : ∃ c l, f.types[t]? = some (.ptr "slice" c l) := by
    rcases (Bool.or_eq_true_iff).1 h with h | h
    · unfold Func.plainSlice at h
      split at h
      · next ht _ =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨_, _, h.1.1.1 ▸ ht⟩
      · cases h
    · unfold Func.nullSlice at h
      split at h
      · next ht _ =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨_, _, h.1.1.1 ▸ ht⟩
      · cases h
  have hc : cPtrTy f.types t = false := by
    obtain ⟨c, l, ht⟩ := hs
    unfold cPtrTy; rw [ht]; rfl
  funext p
  simp [itemPtr, hc]

/-- `%x = slice_elem_ptr(s, idx)` then `load(%x)`, against `slice_elem_val(s, idx)`: the pair is
stuck, illegal, or the item read. -/
theorem itemRead_slice_ub (f : Func) (env : Env) (x u : InstId) (tx tu t : TyId) (s idx : Val)
    {size a al₁ al₂ : Nat} (ht : operandTy env s = some t) (hslice : f.sliceTy t = true)
    (ha : ptrAlignOf f t = some a) (hp : f.ptrTy tx = true)
    (hsz : (pointee? f tx).bind (layoutOf f) = some (size, al₁))
    (hlay : layoutOf f tu = some (size, al₂)) (hax : ptrAlignOf f tx = some (Nat.min a al₂)) :
    UbM (evalMem f env ⟨x, tx, .elemPtr s idx⟩ >>= fun v =>
          evalMem f (env.set x tx v) ⟨u, tu, .load (.inst x)⟩)
      (evalMem f env ⟨u, tu, .sliceElemVal s idx⟩) := by
  simp only [evalMem, laneTy_of_ptrTy hp, itemBase, ht, hslice, itemPtr_slice hslice, hsz, hp, Bool.false_eq_true,
    Option.getD_some, ↓reduceIte, bind_assoc, pure_bind]
  rcases result_cases (indexOperand_run f env idx) with hk | ⟨k, hk⟩
  · rw [hk]
    exact UbM.absorb (fun _ => .inl rfl) _ _
  · rcases sliceOperand_cases f env s ht ha with hq | ⟨q, hq⟩
    · rw [hk, hq]
      simp only [lift_pure_bind]
      exact UbM.absorb (fun _ => .inl rfl) _ _
    · rw [hk, hq]
      simp only [lift_pure_bind, itemLayout_eq f a hlay]
      exact UbM.bind_right fun _ => itemLoad_ub f env x u t tx tu q.ptr _ hp hax

/-! ## Pointer casts are silent -/

theorem ptrIsNull_silent {q : Zig.Ptr} (h : q.isUndef = false) : Silent (Zig.ptrIsNull q) := by
  intro m
  rcases ptrIsNull_cases q m with ⟨b, hb⟩ | hb
  · exact .inr (.inr ⟨b, by rw [hb]; rfl⟩)
  · exact .inr (.inl (by rw [hb, Zig.Ptr.addrError, h]; rfl))

theorem ptrAddr_silent {q : Zig.Ptr} (h : q.isUndef = false) : Silent (Zig.ptrAddr q) := by
  intro m
  rw [Zig.ptrAddr_run_addrIn]
  cases Zig.addrIn m.blocks q with
  | some v => exact .inr (.inr ⟨v, rfl⟩)
  | none => simp only [Zig.Ptr.addrError, h]; exact .inr (.inl rfl)

theorem checkAlign_silent (b : Nat) (q : Zig.Ptr) : Silent (Zig.checkAlign b q) := by
  unfold Zig.checkAlign
  cases h : q.isUndef with
  | true => exact Silent.pure _
  | false =>
    refine Silent.bind (ptrAddr_silent h) fun n => ?_
    split
    · exact Silent.illegal
    · exact Silent.pure _

theorem checkAddr_silent (a : Nat) (z : Bool) (n : Nat) : Silent (Zig.checkAddr a z n) := by
  unfold Zig.checkAddr
  split
  · exact Silent.illegal
  · exact Silent.pure _

/-- A pointer from an address reads the memory's blocks and always has a value. -/
theorem ptrFromAddr_silent (n : Nat) : Silent (Zig.ptrFromAddr n) := by
  intro m
  refine .inr (.inr ?_)
  simp only [Zig.ptrFromAddr, StateT.run_bind, StateT.run_get, pure_bind]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩

theorem alignTo_silent (a b : Nat) (q : Zig.Ptr) : Silent (alignTo a b q) := by
  unfold alignTo
  split
  · exact Silent.bind (checkAlign_silent b q) fun _ => Silent.pure _
  · exact Silent.pure _

theorem castPtr_silent (f : Func) (env : Env) {a : Val} (h : a.isUndef = false) (b : Nat) :
    Silent (castPtr f env a b) := by
  have hu : undefCast f a b = false := by cases a <;> first | rfl | cases h
  simp only [castPtr, hu, Bool.false_eq_true, ↓reduceIte]
  refine Silent.bind (Silent.lift (operand_run f env a)) fun w => ?_
  split
  · exact Silent.pure _
  · exact Silent.bind (Silent.lift (castOperand_run f env a)) fun _ => alignTo_silent _ _ _

theorem tlsPtr_silent (key : Zig.BlockId) : Silent (Zig.tlsPtr key) := fun m => by
  unfold Zig.tlsPtr
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · exact .inr (.inr ⟨_, rfl⟩)
  · exact .inr (.inl rfl)

theorem ptrRequireNonNull_silent (q : Zig.Ptr) : Silent (Zig.ptrRequireNonNull q) := by
  unfold Zig.ptrRequireNonNull
  cases h : q.isUndef with
  | true => exact Silent.pure _
  | false =>
    refine Silent.bind (ptrIsNull_silent h) fun z => ?_
    cases z
    · exact Silent.pure _
    · exact Silent.illegal

theorem ptrToOptional_silent (q : Zig.Ptr) : Silent (Zig.ptrToOptional q) := by
  unfold Zig.ptrToOptional
  cases h : q.isUndef with
  | true => exact Silent.pure _
  | false =>
    refine Silent.bind (ptrIsNull_silent h) fun z => ?_
    cases z <;> exact Silent.pure _

theorem optPtrUnwrap_run (q : Option Zig.Ptr) : Silent (StateT.lift (Zig.optPtrUnwrap q)) := by
  cases q
  · exact Silent.illegal
  · exact Silent.pure _

/-- A cast to a pointer type is none to `usize`. -/
theorem nullCast?_ptrTy {f : Func} {s t : TyId} {c : NullCast} {b : Nat} (ht : f.ptrTy t = true)
    (h : nullCast? f s t = some (c, b)) (w : PtrWidth) : c ≠ .addr w := by
  rintro rfl
  simp only [Func.ptrTy, Bool.or_eq_true] at ht
  unfold nullCast? at h
  simp only at h
  repeat' split at h
  all_goals simp_all

/-- A cast with a nullable or an optional pointer on one side is silent, but `@intFromPtr` of a
`?*T`, whose address may be unspecified. -/
theorem nullCast_silent (c : NullCast) (a b : Nat) (q : Option Zig.Ptr) (hw : ∀ w, c ≠ .addr w) :
    Silent (nullCast c a b q) := by
  have hc : Silent (nullConv c q) := by
    unfold nullConv
    split
    · exact Silent.pure _
    · exact Silent.bind (ptrRequireNonNull_silent _) fun _ => Silent.pure _
    · exact Silent.bind (ptrToOptional_silent _) fun _ => Silent.pure _
    · exact Silent.lift (.inl rfl)
    · exact Silent.lift (.inl rfl)
    · exact Silent.bind (optPtrUnwrap_run _) fun _ => Silent.pure _
    · exact Silent.pure _
    · exact absurd rfl (hw _)
    · exact absurd rfl (hw _)
  unfold nullCast
  split
  · refine Silent.bind ?_ fun _ => hc
    cases q
    · exact Silent.pure _
    · exact checkAlign_silent _ _
  · exact hc

/-- The pointer or optional operand of a cast never panics. -/
theorem optPtrOperand_run (f : Func) (env : Env) (v : Val) :
    (optPtrOperand f env v).run = none ∨ ∃ r, (optPtrOperand f env v).run = some (.ok r) := by
  unfold optPtrOperand
  split
  · split
    · rcases result_cases (ptrOperand_run f env v) with h | ⟨w, h⟩
      · left; rw [h, stuck_bind]; rfl
      · rw [h, pure_bind]; exact .inr ⟨_, rfl⟩
    · split
      · rcases result_cases (operand_run f env v) with h | ⟨w, h⟩
        · left; rw [h, stuck_bind]; rfl
        · rw [h, pure_bind]
          split <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
      · exact .inl rfl
  · exact .inl rfl

theorem asInt_run (w : Nat) (v : Value) :
    (v.asInt w).run = none ∨ ∃ n, (v.asInt w).run = some (.ok n) := by
  cases v <;> try exact .inl rfl
  simp only [Value.asInt]
  split
  · exact .inr ⟨_, rfl⟩
  · exact .inl rfl

/-- A pointer cast: a `bitcast` to the pointer type `ty` of `f` (`@ptrCast`, `@alignCast`,
`@ptrFromInt`, a nullable pointer to a plain one). Unlike a `formation` it depends on the type: a
`bitcast` to any other type may panic. A cast of an `undefined` pointer is none: it reads a word of the oracle
(`undefCast`). -/
def ptrCast (f : Func) (ty : TyId) : Op → Bool
  | .bitcast _ a => !a.isUndef && f.ptrTy ty
  | _ => false

/-- **A pointer cast is silent**: it checks the address (null, alignment) and reads the blocks, so
on every memory it is stuck, illegal, or a value with the memory unchanged. -/
theorem evalMem_ptrCast_silent (f : Func) (env : Env) (id : InstId) (ty : TyId) {op : Op}
    (h : ptrCast f ty op = true) : Silent (evalMem f env ⟨id, ty, op⟩) := by
  cases op <;> try (simp [ptrCast] at h; done)
  case bitcast safe a =>
    simp only [ptrCast, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hu, h⟩ := h
    simp only [evalMem, laneTy_of_ptrTy h, h, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hc
      obtain ⟨s, _, hs⟩ := Option.bind_eq_some_iff.mp hc
      exact Silent.bind (Silent.lift (optPtrOperand_run f env a)) fun _ =>
        nullCast_silent _ _ _ _ (nullCast?_ptrTy h hs)
    · split
      · exact Silent.lift (.inl rfl)
      · split
        · refine Silent.bind (Silent.lift (operand_run f env a)) fun w =>
            Silent.bind (Silent.lift (asInt_run _ w)) fun n => ?_
          split
          · refine Silent.bind (checkAddr_silent _ _ _) fun _ => Silent.bind ?_ fun _ => Silent.pure _
            unfold Zig.ptrFromAddrNullable
            split
            · exact Silent.pure _
            · exact ptrFromAddr_silent _
          · exact Silent.bind (checkAddr_silent _ _ _) fun _ =>
              Silent.bind (ptrFromAddr_silent _) fun _ => Silent.pure _
        · split
          · exact Silent.pure _
          · exact castPtr_silent _ _ hu _

/-- An instruction of type `ty` in `f` that makes a pointer, which a rewrite may move, or drop where
nothing reads it: a pointer formation or a pointer cast. -/
def makesPtr (f : Func) (ty : TyId) (op : Op) : Bool := formation op || ptrCast f ty op

/-- Making a pointer is silent: stuck, illegal, or a value with the memory unchanged. -/
theorem evalOn_makesPtr (w : ProgramEnv) (f : Func) (env : Env) (id : InstId) (ty : TyId) {op : Op}
    (h : makesPtr f ty op = true) : Silent (evalOn w f env ⟨id, ty, op⟩) := by
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact evalOn_silent w f env id ty h
  · rw [evalOn_plain (by cases op <;> first | rfl | simp [ptrCast] at h)]
    exact evalMem_ptrCast_silent f env id ty h

end Air2Lean.Sem
