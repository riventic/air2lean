import Air2Lean.SemCheck

/-!
# Dropping a safety check that repeats an earlier one

Canon's `dropTrueChecks` drops a safety check and its comparison when an earlier check of the
same body checked the same comparison (same operation, same operands): for `s[a..b]`, Zig 0.15.2
checks `a <= b` twice. This file proves against `Air2Lean.Sem` that the drop keeps every
function's execution (an equality) where only instructions that leave the frame and the memory
alone stand between the two comparisons.

* **Still operations** (`stillOp`, `evalMem_stillOp`): every operation that `execInst` runs by
  its last arm and whose `evalMem` reads and writes no memory: the quiet operations
  (`Sem.quiet`), `slice_len`, `slice_ptr`, and every operation that `evalMem` evaluates by
  `evalPure` (`struct_field_val`, `array_elem_val`, shifts, casts, float operations, ...). Not a
  `load` or an item load (a load records its access in the memory, `Zig.loadBytes`), a pointer
  `bitcast`, a store, an atomic or memory operation, an `alloc`, a call or control flow.
* **The repetition** (`dupHead`, `execBody_dupHead`): the head of a list is a comparison `x`;
  after it come instructions that may stand between (`pass`: debug information, a safety check,
  a still operation, none binding `x` or an operand) among which a check of `x` (`checkOn`), then
  the same comparison `y`, its check and a rest that names neither. Both comparisons see the same
  operands and the same memory, so `y` has `x`'s value, which the check of `x` made `true` where
  the run goes on; `y`'s check then leaves its block (`TrueCheck.execBody_dropCheck`). The list
  without `y` and its check has the same run, on every frame and memory.
* **The walk** (`execFunc_dup`): the drop at every suffix of every body (`Walk.execFunc_walk`
  in `=`), with the obligation that every `alloc` keeps its register classification
  (`Walk.keeps`).

A duplicate with an instruction between that may change the memory (a call, a store, a load) or
whose first check comes after the repetition is not covered: `dupHead` keeps it, and the native
binding (`CanonCertificate.dupBound`) then rejects Canon's output. An integer duplicate past a call
or a store is equal in `Sem` only where its operands are bound to integers, which needs a typing
invariant of the environment (docs/air-semantics.md §Dropping a check that is true).

These are compiler-correctness statements about `Sem`, not program judgments or premises.
-/

namespace Air2Lean.DupCheck

open Zig Sem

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
  | .boolOr .. | .intCast .. | .trunc .. | .floatRound .. | .sqrt .. | .libm .. | .mulAdd ..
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
  case sliceLen sv =>
    simp only [evalMem]
    split
    · exact StillM.bind (StillM.lift _) fun _ => StillM.of_silent (Silent.pure _)
    · exact StillM.lift _
  case slicePtr sv =>
    simp only [evalMem]
    split
    · exact StillM.bind (StillM.lift _) fun _ => StillM.of_silent (Silent.pure _)
    · exact StillM.lift _
  case slice p len =>
    simp only [evalMem]
    refine StillM.bind (StillM.lift _) fun ⟨q, _⟩ => StillM.bind (StillM.lift _) fun n => ?_
    split
    · exact StillM.of_silent (Silent.pure _)
    · exact StillM.lift _
  case arrayToSlice p =>
    simp only [evalMem]
    refine StillM.bind (StillM.lift _) fun ⟨q, _⟩ => ?_
    split
    · exact StillM.of_silent (Silent.pure _)
    · exact StillM.lift _
  all_goals first
    | (simp [stillOp] at h; done)
    | exact StillM.lift (evalLanes f env _)

/-- A still operation runs by `execInst`'s last arm. -/
theorem execInst_stillOp (c : Ctx) (id : InstId) (ty : TyId) {op : Op} (rest : List Inst)
    (env : Env) (h : stillOp op = true) :
    execInst c ⟨id, ty, op⟩ rest env =
      liftMem (evalMem c.func env ⟨id, ty, op⟩) >>= fun v => execBody c rest (env.set id ty v) := by
  cases op <;> first
    | (simp [stillOp] at h; done)
    | (rw [execInst] <;> rfl)

/-- A memory step that leaves the memory alone, before two continuations that agree wherever it
has a value: the runs agree, on one frame and memory. -/
theorem step_mem {α β : Type} {x : MemM α} (hx : StillM x) {k₁ k₂ : α → SM β} (fr : Frame)
    (m : Zig.Mem) (hk : ∀ a, (x.run m).run = some (.ok (a, m)) →
      (((k₁ a).run fr).run m).run = (((k₂ a).run fr).run m).run) :
    (((liftMem x >>= k₁).run fr).run m).run = (((liftMem x >>= k₂).run fr).run m).run := by
  rw [liftMem_bind_run, liftMem_bind_run]
  simp only [StateT.run_bind, ExceptT.run_bind]
  rcases hx m with h | ⟨e, h⟩ | ⟨a, h⟩
  · simp only [h]; rfl
  · simp only [h]; rfl
  · simp only [h]; exact hk a h

/-- A step of a body that leaves the frame and the memory alone, before two continuations that
agree wherever it has a value: the runs agree, on one frame and memory. -/
theorem step_still {α β : Type} {x : SM α} (hx : Still x) {k₁ k₂ : α → SM β} (fr : Frame)
    (m : Zig.Mem) (hk : ∀ a, ((x.run fr).run m).run = some (.ok ((a, fr), m)) →
      (((k₁ a).run fr).run m).run = (((k₂ a).run fr).run m).run) :
    (((x >>= k₁).run fr).run m).run = (((x >>= k₂).run fr).run m).run := by
  simp only [StateT.run_bind, ExceptT.run_bind]
  rcases hx fr m with h | ⟨e, h⟩ | ⟨a, h⟩
  · simp only [h]; rfl
  · simp only [h]; rfl
  · simp only [h]; exact hk a h

/-! ## A check that the run passes -/

/-- A panic has no value. -/
theorem throw_not_ok {α : Type} (e : Zig.Error) (fr : Frame) (m : Zig.Mem) (a : α × Frame)
    (m' : Zig.Mem) : (((liftR (throw e : Result α)).run fr).run m).run ≠ some (.ok (a, m')) := by
  intro h
  have h' : (some (.error e) : Option (Except Zig.Error ((α × Frame) × Zig.Mem))) =
    some (.ok (a, m')) := h
  cases h'

/-- A body that starts with a panic never has a value. -/
theorem panicHead_not_ok (c : Ctx) {l : List Inst} (env : Env) (h : panicHead l = true)
    (fr : Frame) (m : Zig.Mem) (a : Exit × Frame) (m' : Zig.Mem) :
    (((execBody c l env).run fr).run m).run ≠ some (.ok (a, m')) := by
  rcases l with _ | ⟨⟨id, ty, op⟩, rest⟩
  · simp [panicHead] at h
  · cases op <;> try (simp [panicHead] at h; done)
    case unreach => simp only [execBody, execInst]; exact throw_not_ok _ fr m a m'
    case trap => simp only [execBody, execInst]; exact throw_not_ok _ fr m a m'
    case call cv args =>
      cases cv <;> try (simp [panicHead] at h; done)
      case func name nr sp =>
        simp only [panicHead] at h
        cases he : panicOf? name with
        | none => rw [he] at h; cases h
        | some e => simp only [execBody, execInst, he]; exact throw_not_ok _ fr m a m'

/-- A step that is stuck has no value, whatever follows it. -/
theorem stuck_not_ok {α β : Type} (k : α → SM β) (fr : Frame) (m : Zig.Mem) (a : β × Frame)
    (m' : Zig.Mem) : (((liftR (stuck : Result α) >>= k).run fr).run m).run ≠ some (.ok (a, m')) := by
  intro h
  have h' : (none : Option (Except Zig.Error ((β × Frame) × Zig.Mem))) = some (.ok (a, m')) := h
  cases h'

/-- **A check of `x` that the run passes**: where the safety check of the condition `x` has a
value, `x` is bound to `true` (its `else` body panics). -/
theorem checkOf_ok (c : Ctx) {x i : InstId} {bd : Array Inst}
    (h1 : TrueCheck.checkOf x i bd.toList = true) (h2 : checkBody bd.toList = true) (env : Env)
    (fr : Frame) (m : Zig.Mem) {a : Exit × Frame} {m' : Zig.Mem}
    (h : (((execBody c bd.toList env).run fr).run m).run = some (.ok (a, m'))) :
    ∃ t, env x = some (t, .bool true) := by
  rcases hb : bd.toList with _ | ⟨⟨id, ty, op⟩, _ | ⟨j, rest⟩⟩
  · rw [hb] at h1; simp [TrueCheck.checkOf] at h1
  · rw [hb] at h1 h2 h
    cases op <;> try (simp [TrueCheck.checkOf] at h1; done)
    case condBr cv th el =>
      cases cv <;> try (simp [TrueCheck.checkOf] at h1; done)
      case inst y =>
        simp only [TrueCheck.checkOf, Bool.and_eq_true, beq_iff_eq] at h1
        rw [← h1.1]
        simp only [checkBody, Bool.and_eq_true] at h2
        obtain ⟨_, hel⟩ := h2
        simp only [execBody, execInst] at h
        cases hy : env y with
        | none =>
          simp only [operand, hy] at h
          exact absurd h (stuck_not_ok _ fr m a m')
        | some p =>
          obtain ⟨t, v⟩ := p
          simp only [operand, hy, liftR_pure_bind] at h
          cases v
          case bool bv =>
            cases bv
            · simp only [Value.asBool, liftR_pure_bind, Bool.false_eq_true, ↓reduceIte] at h
              exact absurd h (panicHead_not_ok c env hel fr m a m')
            · exact ⟨t, rfl⟩
          all_goals
            simp only [Value.asBool] at h
            exact absurd h (stuck_not_ok _ fr m a m')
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

/-- `j` may stand between the comparison `x` of `op` and its repetition: of `passKind`, binding
neither `x` nor an operand of `op`. -/
def pass (x : InstId) (op : Op) (j : Inst) : Bool :=
  passKind j.op && j.id != x && freeOp j.id op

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
instruction before the repetition may stand between (`pass`) and one of them checks `x`
(`seen`). The type is part of the match: a comparison at a vector type is lane-wise. -/
def dupTail (S : InstId → Bool) (x : InstId) (t : TyId) (o : CmpOp) (a b : Val) :
    Bool → List Inst → Option (List Inst)
  | _, [] => none
  | seen, j :: r =>
    if S j.id && j.ty == t && sameCmp o a b j.op then
      if seen then checkTail S j.id r else none
    else if pass x (.cmp o a b) j then
      (dupTail S x t o a b (seen || checkOn x j) r).map (j :: ·)
    else none

/-- The head of `l`, if it is a comparison that its operands do not name, with its first
repetition in `S` and that repetition's check dropped (`dupTail`). -/
def dupHead (S : InstId → Bool) : List Inst → List Inst
  | ⟨x, t, .cmp o a b⟩ :: r =>
    if freeOp x (.cmp o a b) then
      match dupTail S x t o a b false r with
      | some r' => ⟨x, t, .cmp o a b⟩ :: r'
      | none => ⟨x, t, .cmp o a b⟩ :: r
    else ⟨x, t, .cmp o a b⟩ :: r
  | l => l

/-- `f` with each repeated comparison in `S` and its check dropped (`dupHead`), in every body. -/
abbrev dupFunc (S : InstId → Bool) (f : Func) : Func := Walk.func (dupHead S) f

/-- A binding of another instruction leaves `x`'s binding alone. -/
theorem set_other {env : Env} {j x : InstId} (h : ¬j = x) (t : TyId) (w : Value) :
    env.set j t w x = env x := by
  simp only [Env.set, show ¬x = j from fun h' => h h'.symm, ↓reduceIte]

section Tail
variable (S : InstId → Bool) (x : InstId) (t : TyId) (o : CmpOp) (a b : Val)

/-- What a run knows after the comparison `x` of `o a b` at type `t` on the memory `m` in `env`:
`x` is bound to `v`, and the comparison at `t` has the value `v` there, with the memory
unchanged. -/
def Known (c : Ctx) (m : Zig.Mem) (env : Env) (v : Value) : Prop :=
  (∃ tx, env x = some (tx, v)) ∧
    ∀ id, ((evalMem c.func env ⟨id, t, .cmp o a b⟩).run m).run = some (.ok (v, m))

theorem Known.set {c : Ctx} {m : Zig.Mem} {env : Env} {v : Value} (hk : Known x t o a b c m env v)
    {j : InstId} (hne : ¬j = x) (hfree : freeOp j (.cmp o a b) = true) (tj : TyId) (w : Value) :
    Known x t o a b c m (env.set j tj w) v := by
  refine ⟨?_, fun id => ?_⟩
  · obtain ⟨tx, h⟩ := hk.1
    exact ⟨tx, by rw [set_other hne]; exact h⟩
  · rw [evalMem_off (EnvOff.unset j env tj w) c.func ⟨id, t, .cmp o a b⟩ hfree]
    exact hk.2 id

/-- **The list after the first comparison**: where `x` is known (`Known`) and, once a check of
`x` has passed (`seen`), `true`, the list and the list without the repetition (`dupTail`) have
the same run on the memory `m`, on every frame. -/
theorem execBody_dupTail (c : Ctx) (m : Zig.Mem) :
    ∀ (r r' : List Inst) (seen : Bool) (env : Env) (v : Value),
      dupTail S x t o a b seen r = some r' → Known x t o a b c m env v →
      (seen = true → v = .bool true) → ∀ fr : Frame,
        (((execBody c r env).run fr).run m).run = (((execBody c r' env).run fr).run m).run := by
  intro r
  induction r with
  | nil => intro r' seen env v hd; simp [dupTail] at hd
  | cons j r ih =>
    intro r' seen env v hd hk hs fr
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
            rw [execInst_quiet c y ty _ env (op := .cmp o a b) rfl, liftMem_bind_run,
              StateT.run_bind, ExceptT.run_bind, hk.2 y]
            show (((execBody c (r.takeWhile (TrueCheck.between y) ++ ⟨i, ti, .block bd⟩ :: R)
              (env.set y ty (.bool true))).run fr).run m).run = _
            exact TrueCheck.execBody_dropCheck c y ty i ti hck hfy hfi _
              (List.all_eq_true.mp List.all_takeWhile) env fr m
          · cases hd
        · cases hd
      · cases hd
    · -- `j` stands between.
      split at hd
      · rename_i _ hpass
        cases hdt : dupTail S x t o a b (seen || checkOn x j) r with
        | none => simp [hdt, Option.map] at hd
        | some r₀ =>
          simp only [hdt, Option.map, Option.some.injEq] at hd
          subst hd
          obtain ⟨jid, jty, jop⟩ := j
          simp only [pass, Bool.and_eq_true, bne_iff_ne, ne_eq] at hpass
          obtain ⟨⟨hkind, hne⟩, hfree⟩ := hpass
          have hseen : ∀ env' : Env, (∃ t, env' x = some (t, v)) →
              (checkOn x ⟨jid, jty, jop⟩ = true → ∃ t, env' x = some (t, .bool true)) →
              (seen || checkOn x ⟨jid, jty, jop⟩) = true → v = .bool true := by
            intro env' ⟨tx, hx⟩ hcheck h
            simp only [Bool.or_eq_true] at h
            rcases h with h | h
            · exact hs h
            · obtain ⟨t', ht'⟩ := hcheck h
              rw [hx] at ht'
              cases ht'
              rfl
          simp only [execBody]
          rcases passKind_cases hkind with ⟨n, rfl⟩ | ⟨n, dv, rfl⟩ | ⟨bd, rfl, hck⟩ | hst
          · simp only [execInst]
            exact ih r₀ _ env v hdt hk (hseen env hk.1 (fun h => by simp [checkOn] at h)) fr
          · simp only [execInst]
            exact ih r₀ _ env v hdt hk (hseen env hk.1 (fun h => by simp [checkOn] at h)) fr
          · simp only [execInst]
            refine step_still (execBody_check c env hck) fr m fun e he => ?_
            cases e with
            | br tg u =>
              by_cases ht : tg = jid
              · subst ht
                simp only [↓reduceIte]
                have hk' := hk.set x t o a b hne hfree jty u
                refine ih r₀ _ _ v hdt hk' (hseen _ hk'.1 fun h => ?_) fr
                obtain ⟨bd', hbd, hc1, hc2⟩ := checkOn_block h
                have hb : Op.block bd = Op.block bd' := hbd
                injection hb with hb
                subst hb
                obtain ⟨t', ht'⟩ := checkOf_ok c hc1 hc2 env fr m he
                exact ⟨t', by rw [set_other hne]; exact ht'⟩
              · simp only [ht, ↓reduceIte]
            | rep _ => rfl
            | ret u => rfl
          · rw [execInst_stillOp c jid jty r env hst, execInst_stillOp c jid jty r₀ env hst]
            refine step_mem (evalMem_stillOp c.func env jid jty hst) fr m fun w _ => ?_
            refine ih r₀ _ (env.set jid jty w) v hdt (hk.set x t o a b hne hfree jty w)
              (hseen _ (hk.set x t o a b hne hfree jty w).1 fun h => ?_) fr
            obtain ⟨bd', hbd, _, _⟩ := checkOn_block h
            have hj : jop = .block bd' := hbd
            subst hj
            simp [stillOp] at hst
      · cases hd

end Tail

/-- **Dropping a repeated comparison and its check keeps a list's run**, in every context and
environment. -/
theorem execBody_dupHead (S : InstId → Bool) (c : Ctx) (l : List Inst) (env : Env) :
    execBody c l env = execBody c (dupHead S l) env := by
  rcases l with _ | ⟨⟨x, t, op⟩, r⟩
  · rfl
  cases op <;> try rfl
  case cmp o a b =>
    simp only [dupHead]
    by_cases hfx : freeOp x (.cmp o a b) = true
    · simp only [hfx, ↓reduceIte]
      cases hdt : dupTail S x t o a b false r with
      | none => rfl
      | some r' =>
        show execBody c (⟨x, t, .cmp o a b⟩ :: r) env = execBody c (⟨x, t, .cmp o a b⟩ :: r') env
        apply StateT.ext; intro fr; apply StateT.ext; intro m; apply ExceptT.ext
        simp only [execBody]
        rw [execInst_quiet c x t r env (op := .cmp o a b) rfl,
          execInst_quiet c x t r' env (op := .cmp o a b) rfl]
        refine step_mem (evalMem_cmp_still c.func env x t o a b) fr m fun v hv => ?_
        refine execBody_dupTail S x t o a b c m r r' false (env.set x t v) v hdt
          ⟨⟨t, by simp only [Env.set, ↓reduceIte]⟩, fun id => ?_⟩ (fun h => by cases h) fr
        rw [evalMem_off (EnvOff.unset x env t v) c.func ⟨id, t, .cmp o a b⟩ hfx,
          evalMem_cmp_any c.func env id x t o a b]
        exact hv
    · simp only [hfx, Bool.false_eq_true, ↓reduceIte]

/-- **Dropping repeated comparisons and their checks keeps a function's execution** (V02, Canon
`dropTrueChecks`, the case of a duplicate): for every function `f`, every set `S` of instruction
IDs whose drop keeps the register classification of `f`'s `alloc`s (`Walk.keeps`, a check of
`f`), every argument list, the full memory and every oracle, `f` and `f` without each repeated
comparison in `S` and its check (`dupFunc`) have the same execution. -/
theorem execFunc_dup (S : InstId → Bool) (prog : Prog) (o : Oracle) (f : Func)
    (hreg : Walk.keeps (dupHead S) f = true) (args : List Value) :
    execFunc prog o f args = execFunc prog o (dupFunc S f) args :=
  Walk.execFunc_walk (r := .eq) (dupHead S) f (fun c _ l env => execBody_dupHead S c l env) hreg
    prog o args

end Air2Lean.DupCheck
