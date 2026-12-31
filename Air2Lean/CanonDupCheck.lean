import Air2Lean.SemCheck
import Air2Lean.SemDrop

/-!
# Dropping a safety check that repeats an earlier one

Canon's `dropTrueChecks` drops a safety check and its comparison when an earlier check of the
same body checked the same comparison (same operation, same operands): for `s[a..b]`, Zig 0.15.2
checks `a <= b` twice, and every version checks `i < 3` twice for `table[i] = v; return k[i]`.
This file proves against `Air2Lean.Sem` that the drop keeps every function's execution (an
equality) where only instructions that leave the frame and the memory alone stand between the two
comparisons, and, for a comparison with an operand that is no pointer (an integer constant, or an
instruction whose static type is no plain pointer), past any instruction that binds neither the
comparison nor an operand.

* **Still operations** (`stillOp`, `evalMem_stillOp`): every operation that `execInst` runs by
  its last arm and whose `evalMem` reads and writes no memory: the quiet operations
  (`Sem.quiet`), `slice_len`, `slice_ptr`, and every operation that `evalMem` evaluates by
  `evalPure` (`struct_field_val`, `array_elem_val`, shifts, casts, float operations, ...). Not a
  `load` or an item load (a load records its access in the memory, `Zig.loadBytes`), a pointer
  `bitcast`, a store, an atomic or memory operation, an `alloc`, a call or control flow.
* **A comparison with an operand that is no pointer** (`evalMem_cmp_lifted_of`): it reads no
  memory (`Sem.Lifted`: its step only lifts a result). `Sem`'s comparison reads the memory only
  in its pointer arm, which reads both operands with `ptrVal` first; where either is stuck,
  so is that arm. So where the comparison has a value on one memory, it has that value on every
  memory (`Lifted.run_ok`). `ptrVal` is stuck for an integer constant
  (`Drop.ptrVal_int`, `evalMem_cmp_lifted`, every environment) and for an instruction that
  the environment binds at a type that is no plain pointer: where every binding has its static
  type (`Drop.EnvT`), an instruction whose static type is no plain pointer (`noPtr`,
  `ptrVal_noPtr`).
* **The repetition** (`dupHeadW`, `execBody_dupHeadW`): the head of a list is a comparison `x`;
  after it come instructions that may stand between (`pass`), among which a check of `x`
  (`checkOn`), then the same comparison `y` at the same type (on every path, `wide` or not: a
  comparison at a vector type is lane-wise), its check and a rest that names neither. What may
  stand between binds neither `x` nor an operand and is debug information, a safety check or a
  still operation; for a comparison with an operand in the test `W` of operands that make it
  read no memory (`wide`) it is any instruction (`Sem.execInst_congr`: an instruction runs the
  rest of its list only after binding its own ID, or with the environment unchanged). Both
  comparisons see the same operands, and either the same memory or (`wide`) any memory that the
  comparison does not read, so `y` has `x`'s value, which the check of `x` made `true` where the
  run goes on; `y`'s check then leaves its block (`TrueCheck.execBody_dropCheck`). The list
  without `y` and its check has the same run, on every frame and memory.
* **The walk**: `execFunc_dup` (`dupHead`, `W` the integer constants) is the drop at every suffix
  of every body (`Walk.execFunc_walk` in `=`), with the obligation that every `alloc` keeps its
  register classification (`Walk.keeps`). `execFunc_dupTyped` (`W = noPtr f T`) carries the
  invariant `Drop.EnvT T` (`Walk.execFunc_walk_inv`), with the further obligation that every
  instruction of `f` has its type in `T`; it binds Canon's output (`CanonCertificate.dupBound`).
* **`x <= x + y` after its `add`** (`addLe`, `evalMem_addLe`, `execBody_addHead`): in the same
  walk (`typedHead`), the `add` takes the first comparison's place: after it returned, the
  comparison at `x`'s unsigned static type is `true` on every memory.

Not covered, so `dupHeadW` keeps it and the native binding (`CanonCertificate.dupBound`) rejects
Canon's output: a repetition at another type than the first comparison's, a duplicate whose
first check comes after the repetition, and a duplicate whose
operands are both pointers, or constants other than integers (an enum tag, a float), with an
instruction between that may change the memory (a call, a store, a load), and, past such an
instruction, a duplicate of instructions in a function that binds an ID at two types (the type
table's check of `dupBound` fails; one with an integer constant is still bound through
`execFunc_dup`). A pointer duplicate
there is not even `≼` (`tests/roadmap/air-semantics/CanonCheck.lean`, `dup_not_ub`).

These are compiler-correctness statements about `Sem`, not program judgments or premises.
-/

namespace Air2Lean.DupCheck

open Zig hiding Env
open Sem

/-! ## Operations that leave the frame and the memory alone -/

/-- An operation that `execInst` runs by its last arm (`evalMem`, then the binding) and that
reads and writes no memory there: the value operations (integer, float, vector, optional,
error-union, union and aggregate ones, casts but a `bitcast`), comparisons, the pointer
formations, and `slice_len`, `slice_ptr`, `slice`, `array_to_slice`. A positive list: any other
operation (control flow, `alloc`, loads, stores, calls, debug information, `try`, item loads, a
`bitcast`, atomics, `memset`, `memcpy`, the pointer operations that check against the memory,
and every operation added to `Op` later) is not still until it is listed here, and
`evalMem_stillOp` then has to prove it. -/
def stillOp : Op → Bool
  | .arith .. | .div .. | .divFloat .. | .minMax .. | .withOverflow .. | .shlWithOverflow ..
  | .countBits .. | .permuteBits .. | .splat .. | .select .. | .reduce .. | .shuffle ..
  | .arrayToVector .. | .bit .. | .not .. | .neg .. | .abs .. | .shift .. | .cmp .. | .boolAnd ..
  | .boolOr .. | .intCast .. | .trunc .. | .floatRound .. | .sqrt .. | .mulAdd ..
  | .floatConv .. | .floatFromInt .. | .intFromFloat .. | .isNull .. | .isNonNull ..
  | .optPayload .. | .wrapOptional .. | .isErr .. | .isNonErr .. | .errPayload .. | .errCode ..
  | .wrapErrPayload .. | .wrapErr .. | .isNamedEnum .. | .unionTag .. | .unionInit ..
  | .runtimeNavPtr .. | .fieldPtr .. | .sliceLen .. | .ptrAdd .. | .elemPtr .. | .arrayElemVal ..
  | .slice .. | .slicePtr .. | .arrayToSlice .. | .tagName .. | .errorName .. | .errorsLenLe ..
  | .structFieldVal .. | .aggregateInit .. => true
  | _ => false

theorem evalMem_stillOp (f : Func) (env : Env) (id : InstId) (ty : TyId) {op : Op}
    (h : stillOp op = true) : StillM (evalMem f env ⟨id, ty, op⟩) := by
  cases op
  case cmp o a b => exact evalMem_cmp_still f env id ty o a b
  case elemPtr p idx => exact StillM.of_silent (evalMem_silent f env id ty rfl)
  case fieldPtr p idx => exact StillM.of_silent (evalMem_silent f env id ty rfl)
  case ptrAdd s p n => exact StillM.of_silent (evalMem_silent f env id ty rfl)
  case isNull a => exact evalMem_null_still f env id ty (.inl rfl)
  case isNonNull a => exact evalMem_null_still f env id ty (.inr (.inl rfl))
  case optPayload a => exact evalMem_null_still f env id ty (.inr (.inr rfl))
  case runtimeNavPtr g =>
    simp only [evalMem]
    split
    · exact StillM.of_silent (Silent.bind (tlsPtr_silent _) fun _ => Silent.pure _)
    · exact StillM.lift _
  case sliceLen sv =>
    simp only [evalMem]
    split
    · exact StillM.bind (StillM.lift _) fun _ => StillM.of_silent (Silent.pure _)
    · split
      · exact StillM.bind (StillM.lift _) fun _ => StillM.of_silent (Silent.pure _)
      · exact StillM.lift _
  case slicePtr sv =>
    simp only [evalMem]
    split
    · exact StillM.bind (StillM.lift _) fun _ => StillM.of_silent (Silent.pure _)
    · exact StillM.lift _
  case slice p len =>
    simp only [evalMem]
    split
    · refine StillM.bind (StillM.lift _) fun ⟨o, _⟩ => StillM.bind (StillM.lift _) fun n => ?_
      split
      · exact StillM.of_silent (Silent.pure _)
      · exact StillM.lift _
    refine StillM.bind (StillM.lift _) fun ⟨q, _⟩ => StillM.bind (StillM.lift _) fun n => ?_
    split
    · split
      · exact StillM.of_silent (Silent.bind (ptrRequireNonNull_silent _) fun _ => Silent.pure _)
      · exact StillM.of_silent (Silent.pure _)
    · exact StillM.lift _
  case arrayToSlice p =>
    simp only [evalMem]
    refine StillM.bind (StillM.lift _) fun ⟨q, _⟩ => ?_
    split
    · exact StillM.of_silent (Silent.bind (sameAddr_silent _ _ _ _) fun _ => Silent.pure _)
    · exact StillM.lift _
  all_goals first
    | (simp [stillOp] at h; done)
    | exact StillM.lift (evalLanes f env _)
    | (simp only [evalMem]; exact StillM.lift _)

theorem deviceOp_of_still {op : Op} (h : stillOp op = true) : formation op = true ∨ deviceOp op = false := by
  cases op <;> first | exact .inl rfl | exact .inr rfl | (simp [stillOp] at h; done)

theorem evalOn_stillOp (w : ProgramEnv) (f : Func) (env : Env) (id : InstId) (ty : TyId) {op : Op}
    (h : stillOp op = true) : StillM (evalOn w f env ⟨id, ty, op⟩) := by
  rcases deviceOp_of_still h with hf | hd
  · exact StillM.of_silent (evalOn_silent w f env id ty hf)
  · rw [evalOn_plain hd]; exact evalMem_stillOp f env id ty h

section Steps
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]

/-- A still operation runs by `execInst`'s last arm. -/
theorem execInst_stillOp (c : Ctx M) (id : InstId) (ty : TyId) {op : Op} (rest : List Inst)
    (env : Env) (h : stillOp op = true) :
    execInst c ⟨id, ty, op⟩ rest env =
      liftMem (evalOn c.prog.toProgramEnv c.func env ⟨id, ty, op⟩) >>= fun v => execBody c rest (env.set id ty v) := by
  rw [← onEnv_evalOn _ _ _ _ _ (deviceOp_of_still h)]
  cases op <;> first
    | (simp [stillOp] at h; done)
    | (rw [execInst] <;> rfl)

/-- A memory step that leaves the memory alone, before two continuations that agree wherever it
has a value: the runs agree, on one frame and memory. -/
theorem step_mem {α β : Type} {x : MemM α} (hx : StillM x) {k₁ k₂ : α → StateT Frame M β} (fr : Frame)
    (m : Zig.Mem) (hk : ∀ a, (x.run m).run = some (.ok (a, m)) →
      startAt m ((k₁ a).run fr) = startAt m ((k₂ a).run fr)) :
    startAt m ((liftMem x >>= k₁).run fr) = startAt m ((liftMem x >>= k₂).run fr) := by
  rw [liftMem_bind_run, liftMem_bind_run, startAt_mem, startAt_mem]
  rcases hx m with h | ⟨e, h⟩ | ⟨a, h⟩ <;> rw [h]
  · rfl
  · rfl
  · exact hk a h

end Steps

/-! ## Comparisons that read no memory -/

/-- **A comparison with an operand that is no pointer operand reads no memory**, in every
environment: `Sem`'s pointer arm reads both operands with `ptrVal` before it reads memory, so
where either is stuck, that arm is stuck, and every other arm only lifts a pure result. -/
theorem evalMem_cmp_lifted_of (f : Func) (env : Env) (id : InstId) (ty : TyId) (o : CmpOp)
    {a b : Val} (h : (ptrVal f env a = stuck ∧ optPtrVal f env a = stuck) ∨
      (ptrVal f env b = stuck ∧ optPtrVal f env b = stuck)) :
    Lifted (evalMem f env ⟨id, ty, .cmp o a b⟩) := by
  simp only [evalMem]
  split
  · rcases h with ⟨-, ha⟩ | ⟨-, hb⟩
    · simp only [ha]
      exact Lifted.stuck_bind _
    · simp only [hb]
      refine Lifted.bind (Lifted.lift _) fun _ => ?_
      exact Lifted.stuck_bind _
  refine Lifted.lift_bind fun w _ => ?_
  split
  · rcases h with ⟨ha, -⟩ | ⟨hb, -⟩
    · simp only [ha]
      exact Lifted.stuck_bind _
    · simp only [hb]
      refine Lifted.bind (Lifted.lift _) fun _ => ?_
      exact Lifted.stuck_bind _
  · exact Lifted.lift _

/-- An integer constant: no pointer operand (`Drop.ptrVal_int`). -/
def intConst : Val → Bool
  | .int .. => true
  | _ => false

/-- **A comparison with an integer constant reads no memory**, in every environment
(`evalMem_cmp_lifted_of`, `Drop.ptrVal_int`). -/
theorem evalMem_cmp_lifted (f : Func) (env : Env) (id : InstId) (ty : TyId) (o : CmpOp)
    {a b : Val} (h : (intConst a || intConst b) = true) :
    Lifted (evalMem f env ⟨id, ty, .cmp o a b⟩) := by
  refine evalMem_cmp_lifted_of f env id ty o ?_
  rw [Bool.or_eq_true] at h
  rcases h with ha | hb
  · cases a <;> try (simp [intConst] at ha; done)
    exact .inl ⟨Drop.ptrVal_int .., Drop.optPtrVal_int ..⟩
  · cases b <;> try (simp [intConst] at hb; done)
    exact .inr ⟨Drop.ptrVal_int .., Drop.optPtrVal_int ..⟩

/-! ## A check that the run passes -/

/-- **A check of `x` that the run passes**: the safety check of the condition `x` is stuck or a panic,
or `x` is bound to `true`. -/
theorem checkOf_cases {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
    [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]
    (c : Ctx M) {x i : InstId} {bd : Array Inst}
    (h1 : TrueCheck.checkOf x i bd.toList = true) (h2 : checkBody bd.toList = true) (env : Env) :
    (∃ t, env x = some (t, .bool true)) ∨ execBody c bd.toList env = liftR stuck ∨
      ∃ e, execBody c bd.toList env = liftR (throw e) := by
  rcases hb : bd.toList with _ | ⟨⟨id, ty, op⟩, _ | ⟨j, rest⟩⟩
  · rw [hb] at h1; simp [TrueCheck.checkOf] at h1
  · rw [hb] at h1 h2
    cases op <;> try (simp [TrueCheck.checkOf] at h1; done)
    case condBr cv th el =>
      cases cv <;> try (simp [TrueCheck.checkOf] at h1; done)
      case inst y =>
        simp only [TrueCheck.checkOf, Bool.and_eq_true, beq_iff_eq] at h1
        rw [← h1.1]
        simp only [checkBody, Bool.and_eq_true] at h2
        obtain ⟨_, hel⟩ := h2
        simp only [execBody, execInst]
        cases hy : env y with
        | none =>
          simp only [operand, hy, liftR_stuck_bind]
          exact .inr (.inl trivial)
        | some p =>
          obtain ⟨t, v⟩ := p
          simp only [operand, hy, liftR_pure_bind]
          cases v
          case bool bv =>
            cases bv
            · simp only [Value.asBool, liftR_pure_bind, Bool.false_eq_true, ↓reduceIte]
              exact .inr (.inr (execBody_panicHead c env hel))
            · exact .inl ⟨t, rfl⟩
          all_goals
            simp only [Value.asBool, liftR_stuck_bind]
            exact .inr (.inl trivial)
  · rw [hb] at h1; simp [TrueCheck.checkOf] at h1

/-! ## The repeated comparison -/

/-- `a` and `b` are the same operand: one instruction, or equal integer or `bool` constants. Any
other pair counts as different (the repetition is then kept). -/
def sameVal : Val → Val → Bool
  | .inst p, .inst q => p == q
  | .int t n, .int u k => t == u && n == k
  | .bool p, .bool q => p == q
  | _, _ => false

theorem sameVal_eq {a b : Val} (h : sameVal a b = true) : a = b := by
  unfold sameVal at h
  split at h
  · simp only [beq_iff_eq] at h; subst h; rfl
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  · simp only [beq_iff_eq] at h; subst h; rfl
  · cases h

def sameCmpOp : CmpOp → CmpOp → Bool
  | .lt, .lt | .le, .le | .eq, .eq | .ne, .ne | .ge, .ge | .gt, .gt => true
  | _, _ => false

theorem sameCmpOp_eq {o p : CmpOp} (h : sameCmpOp o p = true) : o = p := by
  cases o <;> cases p <;> first | rfl | (simp [sameCmpOp] at h)

/-- `op` is the comparison `o a b`. -/
def sameCmp (o : CmpOp) (a b : Val) : Op → Bool
  | .cmp o' a' b' => sameCmpOp o' o && sameVal a' a && sameVal b' b
  | _ => false

theorem sameCmp_eq {o : CmpOp} {a b : Val} {op : Op} (h : sameCmp o a b op = true) :
    op = .cmp o a b := by
  cases op <;> try (simp [sameCmp] at h; done)
  case cmp o' a' b' =>
    simp only [sameCmp, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [sameCmpOp_eq h1, sameVal_eq h2, sameVal_eq h3]

/-- A comparison's value does not depend on its instruction's ID. (It depends on its type: at a
vector type it is lane-wise, `evalLanes`.) -/
theorem evalMem_cmp_any (f : Func) (env : Env) (id id' : InstId) (ty : TyId) (o : CmpOp)
    (a b : Val) : evalMem f env ⟨id, ty, .cmp o a b⟩ = evalMem f env ⟨id', ty, .cmp o a b⟩ := by
  simp only [evalMem, evalLanes, laneOf?, evalPure]

/-- What may stand between a comparison and its repetition: debug information, a safety check,
a still operation. -/
def passKind : Op → Bool
  | .line _ | .dbg .. => true
  | .block b => checkBody b.toList
  | op => stillOp op

theorem passKind_cases {op : Op} (h : passKind op = true) :
    (∃ n, op = .line n) ∨ (∃ n v, op = .dbg n v) ∨
      (∃ b, op = .block b ∧ checkBody b.toList = true) ∨ stillOp op = true := by
  cases op
  case line n => exact .inl ⟨n, rfl⟩
  case dbg n v => exact .inr (.inl ⟨n, v, rfl⟩)
  case block b => exact .inr (.inr (.inl ⟨b, rfl, h⟩))
  all_goals exact .inr (.inr (.inr h))

/-- `j` may stand between the comparison `x` of `op` and its repetition: of `passKind`, or any
instruction where the comparison reads no memory (`wide`), binding neither `x` nor an operand of
`op`. -/
def pass (wide : Bool) (x : InstId) (op : Op) (j : Inst) : Bool :=
  (wide || passKind j.op) && j.id != x && freeOp j.id op

/-- `j` is a safety check of `x`. -/
def checkOn (x : InstId) (j : Inst) : Bool :=
  match j.op with
  | .block bd => TrueCheck.checkOf x j.id bd.toList && checkBody bd.toList
  | _ => false

theorem checkOn_block {x : InstId} {j : Inst} (h : checkOn x j = true) :
    ∃ bd, j.op = .block bd ∧ TrueCheck.checkOf x j.id bd.toList = true ∧
      checkBody bd.toList = true := by
  unfold checkOn at h
  split at h
  · rename_i bd hj
    simp only [Bool.and_eq_true] at h
    exact ⟨bd, hj, h.1, h.2⟩
  · cases h

/-- A check is of `passKind`. -/
theorem passKind_of_checkOn {x : InstId} {j : Inst} (h : checkOn x j = true) :
    passKind j.op = true := by
  obtain ⟨bd, hbd, _, hc⟩ := checkOn_block h
  rw [hbd]
  exact hc

/-- After the repeated comparison `y`: `Q`, instructions that may stand between `y` and its
check (`TrueCheck.between`), the check `i` of `y`, in `S`, then `R`, which names neither: the
list `Q ++ R`. -/
def checkTail (S : InstId → Bool) (y : InstId) (r : List Inst) : Option (List Inst) :=
  match r.dropWhile (TrueCheck.between y) with
  | ⟨i, _, .block bd⟩ :: R =>
    if S i && TrueCheck.checkOf y i bd.toList && freeBody y R && freeBody i R
    then some (r.takeWhile (TrueCheck.between y) ++ R) else none
  | _ => none

/-- The list after the comparison `x` of `o a b` at type `t`, without the first instruction in
`S` that repeats the comparison at the same type and its check (`checkTail`), if every
instruction before the repetition may stand between (`pass wide`) and one of them checks `x`
(`seen`). The type is part of the match: a comparison at a vector type is lane-wise. -/
def dupTail (S : InstId → Bool) (wide : Bool) (x : InstId) (t : TyId) (o : CmpOp) (a b : Val) :
    Bool → List Inst → Option (List Inst)
  | _, [] => none
  | seen, j :: r =>
    if S j.id && j.ty == t && sameCmp o a b j.op then
      if seen then checkTail S j.id r else none
    else if pass wide x (.cmp o a b) j then
      (dupTail S wide x t o a b (seen || checkOn x j) r).map (j :: ·)
    else none

/-- The head of `l`, if it is a comparison that its operands do not name, with its first
repetition in `S` and that repetition's check dropped (`dupTail`); past any instruction
(`wide`) if an operand is in `W`, a test of operands whose comparison reads no memory
(`execBody_dupHeadW`'s premise). -/
def dupHeadW (S : InstId → Bool) (W : Val → Bool) : List Inst → List Inst
  | ⟨x, t, .cmp o a b⟩ :: r =>
    if freeOp x (.cmp o a b) then
      match dupTail S (W a || W b) x t o a b false r with
      | some r' => ⟨x, t, .cmp o a b⟩ :: r'
      | none => ⟨x, t, .cmp o a b⟩ :: r
    else ⟨x, t, .cmp o a b⟩ :: r
  | l => l

/-- `dupHeadW` past any instruction for a comparison with an integer constant
(`evalMem_cmp_lifted`): no invariant of the environment needed. -/
abbrev dupHead (S : InstId → Bool) : List Inst → List Inst := dupHeadW S intConst

/-- `f` with each repeated comparison in `S` and its check dropped (`dupHead`), in every body. -/
abbrev dupFunc (S : InstId → Bool) (f : Func) : Func := Walk.func (dupHead S) f

/-- An operand that is no pointer operand in an environment that binds every instruction at its
static type `T` (`Drop.EnvT`, `ptrVal_noPtr`): an integer constant, or an instruction whose
static type is no pointer or optional pointer (or that has no static type, so it is never bound). -/
def noPtr (f : Func) (T : InstId → Option TyId) : Val → Bool
  | .inst p => match T p with
    | some t => !f.ptrTy t && !optPtrTy f t
    | none => true
  | v => intConst v

/-- `i` has its type in the table `T` (`execFunc_dupTyped`'s obligation at every instruction,
which keeps `Drop.EnvT T`). -/
def typedAt (T : InstId → Option TyId) (i : Inst) : Bool := T i.id == some i.ty

/-- A binding of another instruction leaves `x`'s binding alone. -/
theorem set_other {env : Env} {j x : InstId} (h : ¬j = x) (t : TyId) (w : Value) :
    env.set j t w x = env x := by
  simp only [Env.set, show ¬x = j from fun h' => h h'.symm, ↓reduceIte]

section Tail
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]
variable (S : InstId → Bool) (wide : Bool) (x : InstId) (t : TyId) (o : CmpOp) (a b : Val)

/-- What a run knows after the comparison `x` of `o a b` at type `t` on the memory `m` in
`env`: `v` is `true` or `x` is bound to `v`, and the comparison at `t` has the value `v` there,
with the memory unchanged, and, if it reads no memory (`wide`), on every memory. (A comparison
known `true` from what ran before it, not from a first comparison, has no binding: `x <= x + y`
after the `add`, `execBody_addHead`.) -/
def Known (c : Ctx M) (m : Zig.Mem) (env : Env) (v : Value) : Prop :=
  (v = .bool true ∨ ∃ tx, env x = some (tx, v)) ∧
    ∀ m', (wide = true ∨ m' = m) →
      ∀ id, ((evalMem c.func env ⟨id, t, .cmp o a b⟩).run m').run = some (.ok (v, m'))

theorem Known.set {c : Ctx M} {m : Zig.Mem} {env : Env} {v : Value}
    (hk : Known wide x t o a b c m env v) {j : InstId} (hne : ¬j = x)
    (hfree : freeOp j (.cmp o a b) = true) (tj : TyId) (w : Value) :
    Known wide x t o a b c m (env.set j tj w) v := by
  refine ⟨?_, fun m' hm id => ?_⟩
  · rcases hk.1 with hv | ⟨tx, h⟩
    · exact .inl hv
    · exact .inr ⟨tx, by rw [set_other hne]; exact h⟩
  · rw [evalMem_off (EnvOff.unset j env tj w) c.func ⟨id, t, .cmp o a b⟩ hfree]
    exact hk.2 m' hm id

/-- What is known of a comparison that reads no memory is known on every memory. -/
theorem Known.move {c : Ctx M} {m : Zig.Mem} {env : Env} {v : Value} (hw : wide = true)
    (hk : Known wide x t o a b c m env v) (m' : Zig.Mem) : Known wide x t o a b c m' env v :=
  ⟨hk.1, fun m'' _ => hk.2 m'' (.inl hw)⟩

/-! ### A store to a read-only copy

A store that gives a read-only copy its value (`Env.hold`) rebinds the copy's address. A comparison
has no value where an operand is the address of a copy without a value, so what is known of a
comparison (`Known`) stays known after the store. -/

/-- The address of a copy without a value is no value of a packed type. -/
theorem packedVal_refNew {f : Func} {t : TyId} {d : PackedDict} (h : packedVal? f t = some d) :
    d.ok .refNew = false := by
  have hof : ∀ (g : Func) n t d, packedOf g n t = some d → d.ok .refNew = false := by
    intro g n t d h
    cases n with
    | zero => cases h
    | succ n =>
      simp only [packedOf] at h
      repeat' split at h
      all_goals first
        | (cases h; rfl)
        | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl)
        | cases h
  unfold packedVal? at h
  cases hs : packedStruct? f t with
  | some d' =>
    rw [hs] at h
    cases h
    unfold packedStruct? at hs
    repeat' split at hs
    all_goals first
      | exact hof _ _ _ _ hs
      | cases hs
  | none =>
    rw [hs] at h
    change packedUnion? f t = some d at h
    unfold packedUnion? at h
    repeat' split at h
    all_goals first
      | exact hof _ _ _ _ h
      | cases h

theorem okR_run_lift {α : Type} {P : α → Prop} {x : Result α} (h : OkR P x) (m : Zig.Mem) :
    OkR (P ·.1) ((StateT.lift x : MemM α).run m) := by
  rintro ⟨a, m'⟩ ha
  rcases result_split x with rfl | ⟨e, rfl⟩ | ⟨w, rfl⟩
  · cases ha
  · cases ha
  · cases ha; exact h _ rfl

theorem okR_run_lift_bind {α β : Type} {P : β × Zig.Mem → Prop} {x : Result α} {k : α → MemM β}
    {m : Zig.Mem} (h : ∀ a, x = pure a → OkR P ((k a).run m)) :
    OkR P ((StateT.lift x >>= k : MemM β).run m) := by
  intro a ha
  rcases result_split x with rfl | ⟨e, rfl⟩ | ⟨w, rfl⟩
  · cases ha
  · cases ha
  · exact h w rfl a ha

theorem okR_run_map {α β : Type} {P : β → Prop} (x : MemM α) {g : α → β} (h : ∀ a, P (g a))
    (m : Zig.Mem) : OkR (P ·.1) ((do pure (g (← x)) : MemM β).run m) := by
  rw [StateT.run_bind]
  exact okR_bind fun a => okR_pure (h a.1)

/-- The value of a comparison is no address of a copy without a value. -/
theorem evalMem_cmp_ne (f : Func) (env : Env) (id : InstId) (ty : TyId) (o : CmpOp) (a b : Val)
    (m : Zig.Mem) : OkR (·.1 ≠ .refNew) ((evalMem f env ⟨id, ty, .cmp o a b⟩).run m) := by
  have hlanes : OkR (· ≠ .refNew) (evalLanes f env ⟨id, ty, .cmp o a b⟩) := by
    simp only [evalLanes, laneOf?]
    split
    · refine okR_bind fun _ => okR_bind fun l => okR_pure ?_
      cases l <;> exact fun h => by cases h
    · simp only [evalPure]
      repeat' first
        | exact okR_stuck
        | exact okR_pure fun h => by cases h
        | refine okR_bind fun _ => ?_
        | split
  simp only [evalMem]
  split
  · refine okR_run_lift_bind fun _ _ => okR_run_lift_bind fun _ _ => ?_
    split <;> first
      | exact okR_run_map (P := (· ≠ Value.refNew)) _ (fun _ h => by cases h) m
      | exact okR_run_lift (P := (· ≠ Value.refNew)) okR_stuck m
  · refine okR_run_lift_bind fun w _ => ?_
    split
    · refine okR_run_lift_bind fun _ _ => okR_run_lift_bind fun _ _ => ?_
      split <;> exact okR_run_map (P := (· ≠ Value.refNew)) _ (fun _ h => by cases h) m
    · exact okR_run_lift hlanes m

theorem plainEq_refNew_left (y : Value) : plainEq .refNew y = stuck := by
  cases y <;> first | rfl | simp only [plainEq]

theorem plainEq_refNew (x : Value) : plainEq x .refNew = stuck := by
  cases x <;> first | rfl | simp only [plainEq] | (rename_i w; cases w <;> first | rfl | simp only [plainEq])

/-- A comparison with the address of a read-only copy without a value has no value. -/
theorem evalMem_cmp_refNew (f : Func) {env : Env} (id : InstId) (ty : TyId) (o : CmpOp) {a b : Val}
    {p : InstId} {t : TyId} (hp : env p = some (t, .refNew)) (ht : (pointee? f t).isSome = true)
    (h : a = .inst p ∨ b = .inst p) (m : Zig.Mem) :
    OkR (fun _ => False) ((evalMem f env ⟨id, ty, .cmp o a b⟩).run m) := by
  have ho : operand f env (.inst p) = pure .refNew := by simp only [operand, hp]
  have hty : operandTy env (.inst p) = some t := by simp only [operandTy, hp, Option.map_some]
  obtain ⟨q, k, c, hc⟩ : ∃ q k c, f.types[t]? = some (.ptr q k c) := by
    unfold pointee? tyOf at ht
    cases hq : f.types[t]? with
    | none => simp [hq] at ht
    | some u =>
      cases u
      case ptr q k c => exact ⟨q, k, c, rfl⟩
      all_goals simp [hq] at ht
  have hopt : optPtrTy f t = false := by simp only [optPtrTy, hc]
  have hcmp : cmpTy? f t = none := by simp only [cmpTy?, tyOf, hc, Option.getD_some]
  have hvec : vecTy? f t = none := by simp only [vecTy?, tyOf, hc, Option.getD_some]
  have hpk : packedVal? f t = none := by
    simp only [packedVal?, packedStruct?, packedUnion?, hc]; rfl
  have hpo : ptrVal f env (.inst p) = stuck := by
    simp only [ptrVal, hty, ho, pure_bind]
    split <;> first | rfl | (rename_i h; cases h)
  have hop : optPtrVal f env (.inst p) = stuck := by
    simp only [optPtrVal, hty, Option.bind_some, hc]
  have hl : ∀ n, laneOperand f env n (.inst p) = stuck := by
    intro n; simp only [laneOperand, hty, Option.bind_some, hvec]
  have hlanes : OkR (fun _ => False) (evalLanes f env ⟨id, ty, .cmp o a b⟩) := by
    simp only [evalLanes, laneOf?]
    split
    · refine okR_bind' (Q := fun _ => False) ?_ fun _ h => h.elim
      simp only [List.mapM_cons]
      rcases h with rfl | rfl
      · rw [hl]; exact okR_stuck
      · refine okR_bind fun _ => ?_
        rw [hl]; exact okR_stuck
    · simp only [evalPure]
      rcases h with rfl | rfl
      · simp only [hty, Option.bind_some, hcmp, ho, pure_bind, hpk]
        cases o <;> first
          | exact okR_stuck
          | (refine okR_bind fun _ => ?_; rw [plainEq_refNew_left]; exact okR_stuck)
      · simp only [ho, pure_bind]
        split
        · refine okR_bind fun _ => okR_bind fun _ => ?_
          exact okR_stuck
        · refine okR_bind fun w => ?_
          split
          · split <;> exact okR_stuck
          · exact okR_stuck
          · split
            · rename_i d _ hd
              obtain ⟨u, -, hd⟩ := Option.bind_eq_some_iff.mp hd
              simp only [packedEq, packedVal_refNew hd, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              exact okR_stuck
            · rename_i d _ hd
              obtain ⟨u, -, hd⟩ := Option.bind_eq_some_iff.mp hd
              simp only [packedEq, packedVal_refNew hd, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              exact okR_stuck
            · rw [plainEq_refNew]; exact okR_stuck
            · rw [plainEq_refNew]; exact okR_stuck
            · exact okR_stuck
  simp only [evalMem]
  split
  · rename_i hoa
    rcases h with rfl | rfl
    · simp only [hty, Option.any_some, hopt, Bool.false_eq_true] at hoa
    · refine okR_run_lift_bind fun _ _ => ?_
      rw [hop]; exact okR_run_lift_bind fun _ h => by cases congrArg ExceptT.run h
  · refine okR_run_lift_bind fun w hw => ?_
    split
    · rcases h with rfl | rfl
      · rw [ho] at hw; cases congrArg ExceptT.run hw
      · refine okR_run_lift_bind fun _ _ => ?_
        rw [hpo]; exact okR_run_lift_bind fun _ h => by cases congrArg ExceptT.run h
    · exact okR_run_lift hlanes m

/-- What is known of a comparison stays known after a store to a read-only copy. -/
theorem Known.held {c : Ctx M} {m : Zig.Mem} {env env' : Env} {v : Value}
    (hk : Known wide x t o a b c m env v) (h : Held c.func env env') :
    Known wide x t o a b c m env' v := by
  rcases h with rfl | ⟨p, tp, w, hp, htp, rfl⟩
  · exact hk
  have hv := hk.2 m (.inr rfl) x
  have hoff : EnvOff p env (env.hold (.inst p) (some w)) := fun d hd => by
    simp only [Env.hold, hd, ↓reduceIte]
  have hf : freeOp p (.cmp o a b) = true := by
    cases hf : freeOp p (.cmp o a b)
    · refine (evalMem_cmp_refNew c.func x t o hp htp ?_ m ⟨v, m⟩ hv).elim
      have hi : ∀ u, freeVal p u = false → u = .inst p := by
        intro u hu
        cases u <;> simp_all [freeVal]
      simp only [freeOp, opVals, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_false_iff] at hf
      exact hf.imp (hi a) (hi b)
    · rfl
  refine ⟨?_, fun m' hm id => by rw [← evalMem_off hoff c.func ⟨id, t, .cmp o a b⟩ hf]; exact hk.2 m' hm id⟩
  rcases hk.1 with hv' | ⟨tx, hx⟩
  · exact .inl hv'
  · by_cases hxp : x = p
    · rw [hxp, hp] at hx
      cases hx
      exact absurd rfl (evalMem_cmp_ne c.func env x t o a b m ⟨_, m⟩ hv)
    · exact .inr ⟨tx, by rw [← hoff x hxp]; exact hx⟩

/-- **The list after the first comparison**: where `x` is known (`Known`) and, once a check of
`x` has passed (`seen`), `true`, the list and the list without the repetition (`dupTail`) have
the same run, on every frame and memory. -/
theorem execBody_dupTail (c : Ctx M) :
    ∀ (r r' : List Inst) (seen : Bool) (env : Env) (v : Value) (m : Zig.Mem),
      dupTail S wide x t o a b seen r = some r' → Known wide x t o a b c m env v →
      (seen = true → v = .bool true) → ∀ fr : Frame,
        startAt m ((execBody c r env).run fr) = startAt m ((execBody c r' env).run fr) := by
  intro r
  induction r with
  | nil => intro r' seen env v m hd; simp [dupTail] at hd
  | cons j r ih =>
    intro r' seen env v m hd hk hs fr
    simp only [dupTail] at hd
    split at hd
    · -- `j` repeats the comparison.
      rename_i hrep
      simp only [Bool.and_eq_true, beq_iff_eq] at hrep
      split at hd
      · rename_i hseen
        have hv := hs hseen
        subst hv
        obtain ⟨y, ty, op⟩ := j
        obtain ⟨⟨_, hty⟩, hsc⟩ := hrep
        have hop : op = .cmp o a b := sameCmp_eq hsc
        subst hop
        dsimp only at hty
        subst hty
        simp only [checkTail] at hd
        split at hd
        next i ti bd R hdrop =>
          split at hd
          next hcond =>
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨⟨⟨_, hck⟩, hfy⟩, hfi⟩ := hcond
            cases hd
            have hr : r = r.takeWhile (TrueCheck.between y) ++ ⟨i, ti, .block bd⟩ :: R := by
              rw [← hdrop, List.takeWhile_append_dropWhile]
            rw [show execBody c (⟨y, ty, .cmp o a b⟩ :: r) env = execBody c (⟨y, ty, .cmp o a b⟩ ::
              (r.takeWhile (TrueCheck.between y) ++ ⟨i, ti, .block bd⟩ :: R)) env from by rw [← hr]]
            simp only [execBody]
            rw [execInst_quiet c y ty _ env (op := .cmp o a b) rfl, evalOn_plain rfl, liftMem_bind_run,
              startAt_mem, hk.2 m (.inr rfl) y]
            show startAt m ((execBody c (r.takeWhile (TrueCheck.between y) ++ ⟨i, ti, .block bd⟩ :: R)
              (env.set y ty (.bool true))).run fr) = _
            exact TrueCheck.execBody_dropCheck c y ty i ti hck hfy hfi _
              (List.all_eq_true.mp List.all_takeWhile) env fr m
          · cases hd
        · cases hd
      · cases hd
    · -- `j` stands between.
      split at hd
      · rename_i _ hpass
        cases hdt : dupTail S wide x t o a b (seen || checkOn x j) r with
        | none => simp [hdt, Option.map] at hd
        | some r₀ =>
          simp only [hdt, Option.map, Option.some.injEq] at hd
          subst hd
          obtain ⟨jid, jty, jop⟩ := j
          simp only [pass, Bool.and_eq_true, bne_iff_ne, ne_eq] at hpass
          obtain ⟨⟨hkind, hne⟩, hfree⟩ := hpass
          simp only [execBody]
          by_cases hpk : passKind jop = false
          · -- Past any instruction, where the comparison reads no memory: the instruction runs
            -- the rest only in its own binding (`execInst_congr`), on whatever memory.
            have hw : wide = true := by
              rw [hpk, Bool.or_false] at hkind
              exact hkind
            have hc : checkOn x ⟨jid, jty, jop⟩ = false := by
              cases hc : checkOn x ⟨jid, jty, jop⟩
              · rfl
              · have h : passKind jop = true := passKind_of_checkOn hc
                rw [hpk] at h
                cases h
            rw [hc, Bool.or_false] at hdt
            have hrest : ∀ env' w, Held c.func env env' →
                execBody c r (env'.set jid jty w) = execBody c r₀ (env'.set jid jty w) := by
              intro env' w hh
              apply StateT.ext; intro fr'; refine ext_startAt fun m' => ?_
              exact ih r₀ seen (env'.set jid jty w) v m' hdt
                (((hk.held wide x t o a b hh).set wide x t o a b hne hfree jty w).move wide x t o a b hw m') hs fr'
            have h0 : execBody c r env = execBody c r₀ env := by
              apply StateT.ext; intro fr'; refine ext_startAt fun m' => ?_
              exact ih r₀ seen env v m' hdt (hk.move wide x t o a b hw m') hs fr'
            rw [execInst_congr c jid jty jop hrest h0]
          have hkind : passKind jop = true := by
            cases h : passKind jop
            · exact absurd h hpk
            · rfl
          have hseen : ∀ env' : Env, (v = .bool true ∨ ∃ t, env' x = some (t, v)) →
              (checkOn x ⟨jid, jty, jop⟩ = true → ∃ t, env' x = some (t, .bool true)) →
              (seen || checkOn x ⟨jid, jty, jop⟩) = true → v = .bool true := by
            intro env' hb hcheck h
            simp only [Bool.or_eq_true] at h
            rcases hb with hv | ⟨tx, hx⟩
            · exact hv
            rcases h with h | h
            · exact hs h
            · obtain ⟨t', ht'⟩ := hcheck h
              rw [hx] at ht'
              cases ht'
              rfl
          rcases passKind_cases hkind with ⟨n, rfl⟩ | ⟨n, dv, rfl⟩ | ⟨bd, rfl, hck⟩ | hst
          · simp only [execInst]
            exact ih r₀ _ env v m hdt hk (hseen env hk.1 (fun h => by simp [checkOn] at h)) fr
          · simp only [execInst]
            exact ih r₀ _ env v m hdt hk (hseen env hk.1 (fun h => by simp [checkOn] at h)) fr
          · simp only [execInst]
            have hpass : (checkOn x ⟨jid, jty, .block bd⟩ = true → ∃ t, env x = some (t, .bool true)) ∨
                ∀ k₁ k₂ : Exit → StateT Frame M Exit,
                  execBody c bd.toList env >>= k₁ = execBody c bd.toList env >>= k₂ := by
              cases h : checkOn x ⟨jid, jty, .block bd⟩
              · exact .inl nofun
              obtain ⟨bd', hbd, hc1, hc2⟩ := checkOn_block h
              have hb : Op.block bd = Op.block bd' := hbd
              injection hb with hb
              subst hb
              rcases checkOf_cases c hc1 hc2 env with ht | he | ⟨e, he⟩
              · exact .inl fun _ => ht
              · exact .inr fun _ _ => by rw [he, liftR_stuck_bind, liftR_stuck_bind]
              · exact .inr fun _ _ => by rw [he, liftR_throw_bind, liftR_throw_bind]
            rcases hpass with hpass | hpass
            case inr => rw [hpass]
            refine (execBody_check c env hck).step_eq fr m fun e => ?_
            cases e with
            | br tg u =>
              by_cases ht : tg = jid
              · subst ht
                simp only [↓reduceIte]
                have hk' := hk.set wide x t o a b hne hfree jty u
                refine ih r₀ _ _ v m hdt hk' (hseen _ hk'.1 fun h => ?_) fr
                obtain ⟨t', ht'⟩ := hpass h
                exact ⟨t', by rw [set_other hne]; exact ht'⟩
              · simp only [ht, ↓reduceIte]
            | rep _ => rfl
            | ret u => rfl
          · rw [execInst_stillOp c jid jty r env hst, execInst_stillOp c jid jty r₀ env hst]
            refine step_mem (evalOn_stillOp _ c.func env jid jty hst) fr m fun w _ => ?_
            refine ih r₀ _ (env.set jid jty w) v m hdt (hk.set wide x t o a b hne hfree jty w)
              (hseen _ (hk.set wide x t o a b hne hfree jty w).1 fun h => ?_) fr
            obtain ⟨bd', hbd, _, _⟩ := checkOn_block h
            have hj : jop = .block bd' := hbd
            subst hj
            simp [stillOp] at hst
      · cases hd

end Tail

section Function
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]

/-- **Dropping a repeated comparison and its check keeps a list's run**, in every context and
environment. -/
theorem execBody_dupHeadW (S : InstId → Bool) (W : Val → Bool) (c : Ctx M) (l : List Inst)
    (env : Env)
    (hW : ∀ (o : CmpOp) (a b : Val) (id : InstId) (ty : TyId), (W a || W b) = true →
      Lifted (evalMem c.func env ⟨id, ty, .cmp o a b⟩)) :
    execBody c l env = execBody c (dupHeadW S W l) env := by
  rcases l with _ | ⟨⟨x, t, op⟩, r⟩
  · rfl
  cases op <;> try rfl
  case cmp o a b =>
    simp only [dupHeadW]
    by_cases hfx : freeOp x (.cmp o a b) = true
    · simp only [hfx, ↓reduceIte]
      cases hdt : dupTail S (W a || W b) x t o a b false r with
      | none => rfl
      | some r' =>
        show execBody c (⟨x, t, .cmp o a b⟩ :: r) env = execBody c (⟨x, t, .cmp o a b⟩ :: r') env
        apply StateT.ext; intro fr; refine ext_startAt fun m => ?_
        simp only [execBody]
        rw [execInst_quiet c x t r env (op := .cmp o a b) rfl,
          execInst_quiet c x t r' env (op := .cmp o a b) rfl, evalOn_plain rfl]
        refine step_mem (evalMem_cmp_still c.func env x t o a b) fr m fun v hv => ?_
        refine execBody_dupTail S (W a || W b) x t o a b c r r' false (env.set x t v) v
          m hdt ⟨.inr ⟨t, by simp only [Env.set, ↓reduceIte]⟩, fun m' hm id => ?_⟩
          (fun h => by cases h) fr
        rw [evalMem_off (EnvOff.unset x env t v) c.func ⟨id, t, .cmp o a b⟩ hfx,
          evalMem_cmp_any c.func env id x t o a b]
        rcases hm with hw | rfl
        · exact (hW o a b x t hw).run_ok hv m'
        · exact hv
    · simp only [hfx, Bool.false_eq_true, ↓reduceIte]

/-- **Dropping a repeated comparison with an integer constant past any instruction keeps a
list's run**, in every context and environment. -/
theorem execBody_dupHead (S : InstId → Bool) (c : Ctx M) (l : List Inst) (env : Env) :
    execBody c l env = execBody c (dupHead S l) env :=
  execBody_dupHeadW S intConst c l env fun o _ _ id ty hw => evalMem_cmp_lifted c.func env id ty o hw

/-- **Dropping repeated comparisons and their checks keeps a function's execution** (V02, Canon
`dropTrueChecks`, the case of a duplicate): for every function `f`, every set `S` of instruction
IDs whose drop keeps the register classification of `f`'s `alloc`s (`Walk.keeps`, a check of
`f`), every argument list, the full memory and every oracle, `f` and `f` without each repeated
comparison in `S` and its check (`dupFunc`) have the same execution. -/
theorem execFunc_dup (S : InstId → Bool) (prog : Prog) (o : Oracle M) (f : Func)
    (hreg : Walk.keeps (dupHead S) f = true) (args : List Value) :
    execFunc prog o f args = execFunc prog o (dupFunc S f) args :=
  Walk.execFunc_walk (r := .eq) (dupHead S) f (fun c _ l env => execBody_dupHead S c l env) hreg
    prog o args

/-- **An operand that is `noPtr` is no pointer operand** where every binding has its static type
(`Drop.EnvT`): `ptrVal` reads the type that the environment records for an instruction. -/
theorem ptrVal_noPtr {f : Func} {T : InstId → Option TyId} {env : Env} (hT : Drop.EnvT T env)
    {a : Val} (h : noPtr f T a = true) :
    ptrVal f env a = stuck ∧ optPtrVal f env a = stuck := by
  cases a
  case int t n => exact ⟨Drop.ptrVal_int f env t n, Drop.optPtrVal_int f env t n⟩
  case inst p =>
    cases he : env p with
    | none => exact ⟨Drop.ptrVal_unbound f he, Drop.optPtrVal_unbound f he⟩
    | some tv =>
      obtain ⟨t, v⟩ := tv
      obtain ⟨hp, ho⟩ : f.ptrTy t = false ∧ optPtrTy f t = false := by
        simpa only [noPtr, hT p t v he, Bool.and_eq_true, Bool.not_eq_true'] using h
      constructor
      · simp only [ptrVal, operandTy, he, Option.map_some, operand, hp]
        -- The `do` block's match on `false` is left for `rfl`.
        rfl
      · simp only [optPtrVal, operandTy, he, Option.map_some, Option.bind_some, operand]
        split
        · next c ht =>
          have hc : f.ptrTy c = false := by simpa only [optPtrTy, ht] using ho
          rw [hc]; rfl
        · rfl
  all_goals simp only [noPtr, intConst, Bool.false_eq_true] at h

/-! ## `x <= x + y` after the `add`

0.15.2 checks `s[x..][0..y]` with `x <= x + y` after the `add` (`slices.copyWithin`). An `add`
with an overflow check that returned did not wrap, so at its unsigned type `x <= x + y`. `Sem`'s
comparison takes its signedness and width from the static type of `x` that the environment
records (`Sem.cmpTy?`): where every binding has its static type `T` (`Drop.EnvT`), the comparison
is unsigned at the `add`'s width exactly when `x`'s type in `T` is (`addLe`). Then the `add` is
what the comparison repeats: after it the comparison is `true` on every memory
(`evalMem_addLe`), and `dupTail` drops the comparison and its check past any instruction that
binds neither `x` nor the sum. An equality: no value typing of `Sem`, no premise. With a signed
`x` the drop is in no relation (`tests/roadmap/air-semantics/CanonCheck.lean`, `add_not_ub`). -/

/-- A type that a comparison reads as integers is no optional pointer. -/
theorem optPtrTy_cmpTy {f : Func} {t : TyId} {p : Bool × Nat} (h : cmpTy? f t = some p) :
    optPtrTy f t = false := by
  unfold optPtrTy
  split
  · next ht => simp [cmpTy?, tyOf, ht] at h
  · rfl

/-- An overflow mode that checks: `add_safe` (a panic), or plain `add` (illegal); `Sem.arithFn`'s
`Zig.add` with `safe` true or false. -/
def checkedMode : Mode → Bool
  | .checked | .unchecked => true
  | _ => false

/-- `op` adds to `x` with an overflow check at the type `ta`, an unsigned integer type of some
width `w`, and `x`'s static type in `T` compares unsigned at `w` (`Sem.cmpTy?`). -/
def addLe (f : Func) (T : InstId → Option TyId) (ta : TyId) : Op → Bool
  | .arith .add md (.inst x) _ =>
    checkedMode md && (match intTy? f ta, (T x).bind (cmpTy? f) with
      | some (false, w), some (false, w') => w == w'
      | _, _ => false)
  | _ => false

/-- An unsigned sum that does not overflow is at least its first summand. -/
theorem le_add_of_not_overflow {w : Nat} {k d : BitVec w} (h : k.uaddOverflow d = false) :
    cmpFn .le false k (k + d) = true := by
  simp only [BitVec.uaddOverflow, decide_eq_false_iff_not, Nat.not_le] at h
  simp only [cmpFn, Zig.le, Bool.false_eq_true, ↓reduceIte, BitVec.ule, BitVec.toNat_add,
    Nat.mod_eq_of_lt h, decide_eq_true_eq]
  omega

/-- **After an `add` of `x` that returned, `x <= x + y` is `true`**, on every memory, at every
type that is no vector, where every binding has its static type (`Drop.EnvT`) and the `add` and
`x`'s static type meet `addLe`. -/
theorem evalMem_addLe (f : Func) {T : InstId → Option TyId} {env : Env} (hI : Drop.EnvT T env)
    {a : InstId} {ta : TyId} {md : Mode} {x : InstId} {y : Val}
    (hle : addLe f T ta (.arith .add md (.inst x) y) = true) (hxa : x ≠ a) {m : Zig.Mem}
    {v : Value}
    (hv : ((evalMem f env ⟨a, ta, .arith .add md (.inst x) y⟩).run m).run = some (.ok (v, m)))
    {t : TyId} (ht : vecTy? f t = none) (id : InstId) (m' : Zig.Mem) :
    ((evalMem f (env.set a ta v) ⟨id, t, .cmp .le (.inst x) (.inst a)⟩).run m').run =
      some (.ok (.bool true, m')) := by
  simp only [addLe, Bool.and_eq_true] at hle
  obtain ⟨hmd, hw⟩ := hle
  split at hw
  next w w' hta hcx =>
    have hww : w = w' := beq_iff_eq.mp hw
    subst hww
    cases htf : tyOf f ta <;> simp only [intTy?, htf, reduceCtorEq] at hta
    case int s w0 =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hta
    obtain ⟨rfl, rfl⟩ := hta
    have hvec : vecTy? f ta = none := by simp only [vecTy?, htf]
    have hfl : floatTy? f ta = none := by simp only [floatTy?, htf]
    have hint : intTy? f ta = some (false, w0) := by simp only [intTy?, htf]
    simp only [evalMem, evalLanes, laneOf?, hvec, evalPure, hfl, intBin, hint] at hv
    cases hxe : env x with
    | none =>
      have hxo : operand f env (.inst x) = stuck := by simp only [operand, hxe]
      simp [hxo, stuck_bind] at hv; obtain ⟨_, h, _⟩ := hv; cases h
    | some p =>
      obtain ⟨tx, vx⟩ := p
      have hxo : operand f env (.inst x) = pure vx := by simp only [operand, hxe]
      rcases asInt_cases w0 vx with hk | ⟨k, hk⟩
      · simp [hxo, hk, stuck_bind] at hv; obtain ⟨_, h, _⟩ := hv; cases h
      · rcases result_cases (operand_run f env y) with hy | ⟨yv, hy⟩
        · simp [hxo, hk, hy, stuck_bind] at hv; obtain ⟨_, h, _⟩ := hv; cases h
        · rcases asInt_cases w0 yv with hd | ⟨d, hd⟩
          · simp [hxo, hk, hy, hd, stuck_bind] at hv; obtain ⟨_, h, _⟩ := hv; cases h
          · cases hov : k.uaddOverflow d
            · have hv' : v = .int false w0 (k + d) := by
                cases md <;> simp [checkedMode] at hmd <;>
                  simp [hxo, hk, hy, hd, arithFn, Zig.add, hov] at hv <;> exact hv.symm
              subst hv'
              have hT : T x = some tx := hI x tx vx hxe
              rw [hT] at hcx
              have hcmp : cmpTy? f tx = some (false, w0) := hcx
              have hopt := optPtrTy_cmpTy hcmp
              have hx' : (env.set a ta (.int false w0 (k + d))) x = some (tx, vx) := by
                rw [set_other (Ne.symm hxa)]; exact hxe
              have ha' : (env.set a ta (.int false w0 (k + d))) a =
                  some (ta, .int false w0 (k + d)) := by simp only [Env.set, ↓reduceIte]
              cases vx
              case int s w1 z =>
                by_cases hw1 : w1 = w0
                · subst hw1
                  simp only [Value.asInt, ↓reduceDIte, BitVec.cast_eq] at hk
                  have hz : z = k := by cases hk; rfl
                  subst hz
                  simp [evalMem, hopt, operand, hx', ha', evalLanes, laneOf?, ht, evalPure, operandTy,
                    hcmp, Value.asInt, le_add_of_not_overflow hov]
                · simp [Value.asInt, hw1] at hk; cases hk
              all_goals (simp [Value.asInt] at hk; cases hk)
            · cases md <;> simp [checkedMode] at hmd <;>
                simp [hxo, hk, hy, hd, arithFn, Zig.add, hov] at hv
  next => simp at hw

/-- The list after `a = x + y` at the type `ta` (`addLe`), without the first comparison
`x <= a` in `S` at a type that is no vector and its check: `dupTail` with the comparison known
`true` and past any instruction. -/
def addTail (f : Func) (T : InstId → Option TyId) (S : InstId → Bool) (a : InstId) (ta : TyId) :
    Op → List Inst → Option (List Inst)
  | .arith .add md (.inst x) y, r =>
    if addLe f T ta (.arith .add md (.inst x) y) && x != a then
      (r.find? fun j => sameCmp .le (.inst x) (.inst a) j.op).bind fun j =>
        if (vecTy? f j.ty).isNone then dupTail S true a j.ty .le (.inst x) (.inst a) true r
        else none
    else none
  | _, _ => none

/-- The head of `l`, if it is such an `add`, with its comparison in `S` and that comparison's
check dropped (`addTail`). -/
def addHead (f : Func) (T : InstId → Option TyId) (S : InstId → Bool) : List Inst → List Inst
  | [] => []
  | h :: r => match addTail f T S h.id h.ty h.op r with
    | some r' => h :: r'
    | none => h :: r

/-- **Dropping `x <= x + y` and its check after the `add` keeps a list's run**, in every context
of `f` and environment that binds every instruction at its static type. -/
theorem execBody_addHead (f : Func) (T : InstId → Option TyId) (S : InstId → Bool) (c : Ctx M)
    (hc : ∃ b, c.func = f.withBody b) (l : List Inst) (env : Env) (hI : Drop.EnvT T env) :
    execBody c l env = execBody c (addHead f T S l) env := by
  rcases l with _ | ⟨⟨a, ta, op⟩, r⟩
  · rfl
  simp only [addHead]
  cases hat : addTail f T S a ta op r with
  | none => rfl
  | some r' =>
    obtain ⟨b, hb⟩ := hc
    unfold addTail at hat
    split at hat
    next md x y =>
      split at hat
      next hcond =>
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
        obtain ⟨hle, hxa⟩ := hcond
        cases hj : r.find? (fun j => sameCmp .le (.inst x) (.inst a) j.op) with
        | none => simp [hj] at hat
        | some j =>
          simp only [hj, Option.bind_some] at hat
          split at hat
          next hvec =>
            have ht : vecTy? f j.ty = none := Option.isNone_iff_eq_none.mp hvec
            apply StateT.ext; intro fr; refine ext_startAt fun m => ?_
            simp only [execBody]
            rw [execInst_stillOp c a ta r env rfl, execInst_stillOp c a ta r' env rfl, evalOn_plain rfl]
            refine step_mem (evalMem_stillOp c.func env a ta rfl) fr m fun v hv => ?_
            refine execBody_dupTail S true a j.ty .le (.inst x) (.inst a) c r r' true
              (env.set a ta v) (.bool true) m hat ⟨.inl rfl, fun m' _ id => ?_⟩ (fun _ => rfl) fr
            rw [hb, evalMem_withBody] at hv ⊢
            exact evalMem_addLe f hI hle hxa hv ht id m'
          next => cases hat
      next => cases hat
    next => cases hat

/-- Both true checks that need the environment's typing: `x <= x + y` after its `add`
(`addHead`), then a repeated comparison past any instruction where an operand is `noPtr`
(`dupHeadW`). -/
def typedHead (f : Func) (T : InstId → Option TyId) (S : InstId → Bool) (l : List Inst) :
    List Inst :=
  dupHeadW S (noPtr f T) (addHead f T S l)

/-- `f` with each comparison in `S` that `typedHead` drops and its check dropped, in every body
(`execFunc_dupTyped`). -/
abbrev dupTypedFunc (S : InstId → Bool) (T : InstId → Option TyId) (f : Func) : Func :=
  Walk.func (typedHead f T S) f

/-- **Dropping repeated comparisons past any instruction where an operand is no pointer, and
`x <= x + y` after its `add`, with their checks, keeps a function's execution** (V02, Canon
`dropTrueChecks`, the cases of a duplicate past a call, a store or a load, and of `x <= x + y`):
for every function `f`, every table `T` of static types that gives every instruction of `f` its
type (a check of `f`), every set `S` of instruction IDs whose drop keeps the register
classification of `f`'s `alloc`s (`Walk.keeps`, a check of `f`), every argument list, the full
memory and every oracle, `f` and `f` without each such comparison in `S` and its check
(`dupTypedFunc`) have the same execution. The walk carries `Drop.EnvT T`
(`Walk.execFunc_walk_inv`): a comparison with an operand whose static type is no plain pointer
reads no memory (`ptrVal_noPtr`, `evalMem_cmp_lifted_of`), so it has its value past any
instruction; `x <= x + y` compares at `x`'s static type, so it is `true` after the `add`
(`evalMem_addLe`). -/
theorem execFunc_dupTyped (S : InstId → Bool) (T : InstId → Option TyId) (prog : Prog)
    (o : Oracle M) (f : Func)
    (hT : Walk.everyBody (typedAt T) f.body.toList = true)
    (hreg : Walk.keeps (typedHead f T S) f = true) (args : List Value) :
    execFunc prog o f args = execFunc prog o (dupTypedFunc S T f) args :=
  Walk.execFunc_walk_inv (r := .eq) (typedHead f T S) f (Drop.EnvT T)
    (typedAt T) (fun _ _ _ h => by cases h)
    (fun _ _ v h hI => hI.set (beq_iff_eq.mp h) v) (fun _ p held hI => hI.hold p held) hT
    (fun c hc l env hI => by
      obtain ⟨b, hb⟩ := hc
      rw [execBody_addHead f T S c ⟨b, hb⟩ l env hI]
      exact execBody_dupHeadW S (noPtr f T) c _ env fun o a b' id ty hw => by
        rw [hb, evalMem_withBody]
        refine evalMem_cmp_lifted_of f env id ty o ?_
        rcases (Bool.or_eq_true _ _).mp hw with ha | hb
        · exact .inl (ptrVal_noPtr hI ha)
        · exact .inr (ptrVal_noPtr hI hb))
    hreg prog o args

open Lean.Order in
/-- **Dropping checks of both kinds in one rewrite** (V02, Canon `dropTrueChecks`: a function with a
`0 <= x` and a repeated comparison): the `0 <= x` checks in `S` go first
(`TrueCheck.execFunc_zeroLe`), and what then has the execution of `g` (`execFunc_dupTyped`,
`execFunc_dup`, or `g` itself) is refined by `g`. No equality: `TrueCheck.execFunc_zeroLe` is
none. -/
theorem execFunc_trueChecks (S : InstId → Bool) (prog : Prog) (o : Oracle M) (f g : Func)
    (args : List Value) (hreg : Walk.keeps (TrueCheck.trueHead (TrueCheck.zeroLe f) S) f = true)
    (h : execFunc prog o (TrueCheck.zeroLeFunc S f) args = execFunc prog o g args) :
    execFunc prog o f args ⊑ execFunc prog o g args :=
  h ▸ TrueCheck.execFunc_zeroLe S prog o f hreg args

end Function

end Air2Lean.DupCheck
