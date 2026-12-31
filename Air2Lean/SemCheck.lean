import Air2Lean.SemSink

/-!
# Dropping a safety check whose condition is true

Canon's `dropTrueChecks` drops a safety check and its comparison when the comparison is always
true: `0 <= x` with an unsigned constant, a comparison that an earlier check of the same body
already made, and `x <= x + y` after the `add`. This file proves against `Air2Lean.Sem` the part
that all three share, the rewrite for a comparison that is true in every environment, and
`0 <= x` as its instance.

* **The check** (`execBody_dropCheck`): where the condition `x` is bound to `true`, the body
  that runs instructions that leave the state alone (`between`), then the check of `x`
  (`checkOf`), then a rest that names neither `x` nor the check, has on every frame and memory
  the run of the body without the check, in the environment without `x`. An equality of runs:
  the `else` body does not run.
* **A comparison that is true in every environment** (`AlwaysTrue`, `trueHead`,
  `execFunc_trueCheck`): an operation that is stuck or `true` wherever it runs goes with its
  check, and the function after has every behaviour of the function before (`⊑`).
* **`0 <= x`** (`zeroLe`, `execFunc_zeroLe`): a comparison `0 <= x` whose constant has an
  unsigned integer type is such an operation (`evalMem_zeroLe`). The refinement is no equality:
  the comparison is stuck for an `x` that is no integer of the constant's width, and the rewrite
  reads only the constant's type (`tests/roadmap/air-semantics/CanonCheck.lean`).

The other two cases are true only after what ran before them, not in every environment: their
theorem is `DupCheck.execFunc_dupTyped` (`CanonDupCheck`; docs/architecture-audit/canon-true-checks.md).

The rewrite is a list rewrite for `Walk` (`SemSink`). Unlike a move, a drop removes uses, and a
use can be what keeps an `alloc` in the memory (`Sem.regAlloc`): the function theorem has that
as its obligation (`Walk.keeps`, a check of the function), as `Drop.dropOk` has for the dropping
rewrites.

These are compiler-correctness statements about `Sem`, not program judgments or premises.
-/

namespace Air2Lean.TrueCheck

open Zig hiding Env
open Sem Lean.Order

/-! ## A check of a true condition -/

/-- The body of a safety check of the condition `x` in the block `i`: one `cond_br` on `x` whose
`then` body is `br(i, void)`. -/
def checkOf (x i : InstId) : List Inst → Bool
  | [⟨_, _, .condBr (.inst y) th _⟩] =>
    y == x && (match th.toList with
      | [⟨_, _, .br t .void⟩] => t == i
      | _ => false)
  | _ => false

/-- The instruction `j` may stand between the comparison `x` and its check: it leaves the frame
and the memory alone, is not `x` and does not read it. -/
def between (x : InstId) (j : Inst) : Bool :=
  Sink.passOp j.op && j.id != x && freeInst x j

section Run
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]

/-- The check of a condition that is `true` leaves its block with `void`. -/
theorem execBody_checkOf (c : Ctx M) {x i : InstId} {bd : List Inst} (h : checkOf x i bd = true)
    (env : Env) (tx : TyId) :
    execBody c bd (env.set x tx (.bool true)) = pure (.br i .void) := by
  rcases bd with _ | ⟨⟨id, ty, op⟩, _ | ⟨j, rest⟩⟩
  · simp [checkOf] at h
  · cases op <;> try (simp [checkOf] at h; done)
    case condBr cv th el =>
      cases cv <;> try (simp [checkOf] at h; done)
      case inst y =>
        simp only [checkOf, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hth⟩ := h
        rcases hl : th.toList with _ | ⟨⟨bi, bt, bop⟩, _ | ⟨_, _⟩⟩ <;> rw [hl] at hth <;>
          try (simp at hth; done)
        cases bop <;> try (simp at hth; done)
        case br t u =>
          cases u <;> try (simp at hth; done)
          case void =>
            simp only [beq_iff_eq] at hth
            subst hth
            simp only [execBody, execInst, liftR_pure_bind, Value.asBool, hl, operand, constVal]
            simp only [Env.set, ↓reduceIte, liftR_pure_bind]
  · simp [checkOf] at h

/-- **A check of a true condition goes**: with `x` bound to `true`, the instructions `Q` that
may stand between, the check `i` of `x`, then `R`, run as `Q` then `R` without the binding. -/
theorem execBody_dropCheck (c : Ctx M) (x : InstId) (tx : TyId) (i : InstId) (ti : TyId)
    {bd : Array Inst} (hbd : checkOf x i bd.toList = true) {R : List Inst}
    (hx : freeBody x R = true) (hi : freeBody i R = true) :
    ∀ (Q : List Inst), (∀ j ∈ Q, between x j = true) → ∀ (env : Env) (fr : Frame) (m : Zig.Mem),
      startAt m ((execBody c (Q ++ ⟨i, ti, .block bd⟩ :: R) (env.set x tx (.bool true))).run fr) =
        startAt m ((execBody c (Q ++ R) env).run fr) := by
  intro Q
  induction Q with
  | nil =>
    intro _ env fr m
    simp only [List.nil_append, execBody, execInst]
    rw [execBody_checkOf c hbd env tx]
    simp only [pure_bind, ↓reduceIte]
    rw [execBody_off c i R _ _ (EnvOff.unset i _ ti .void) hi,
      execBody_off c x R _ _ (EnvOff.unset x env tx (.bool true)) hx]
  | cons j Q ih =>
    intro hQ env fr m
    have hj := hQ j (List.mem_cons_self ..)
    have hQ' : ∀ j' ∈ Q, between x j' = true := fun j' h' => hQ j' (List.mem_cons_of_mem _ h')
    obtain ⟨jid, jty, jop⟩ := j
    simp only [between, Bool.and_eq_true, bne_iff_ne, ne_eq] at hj
    obtain ⟨⟨hpass, hne⟩, hfree⟩ := hj
    simp only [List.cons_append, execBody]
    rcases Sink.passOp_cases hpass with ⟨n, rfl⟩ | ⟨n, dv, rfl⟩ | ⟨b', rfl, hck⟩ | hq
    · simp only [execInst]
      exact ih hQ' env fr m
    · simp only [execInst]
      exact ih hQ' env fr m
    · have hfb : freeBody x b'.toList = true := by
        unfold freeInst at hfree
        simp only [Bool.and_eq_true] at hfree
        exact hfree.2
      simp only [execInst]
      rw [execBody_off c x _ _ _ (EnvOff.unset x env tx (.bool true)) hfb]
      refine Still.step_eq (execBody_check c env hck) fr m fun e => ?_
      cases e with
      | br t u =>
        by_cases ht : t = jid
        · subst ht
          simp only [↓reduceIte]
          rw [Sink.set_comm env hne]
          exact ih hQ' _ fr m
        · simp only [ht, ↓reduceIte]
      | rep t => rfl
      | ret u => rfl
    · rw [execInst_quiet c jid jty _ _ hq, execInst_quiet c jid jty _ _ hq,
        evalOn_off (EnvOff.unset x env tx (.bool true)) c.func _ ⟨jid, jty, jop⟩ (freeInst_op hfree)]
      refine Still.step_eq (Still.liftMem (evalOn_still _ c.func env jid jty hq)) fr m fun w => ?_
      rw [Sink.set_comm env hne]
      exact ih hQ' _ fr m

end Run

/-! ## A comparison that is true in every environment -/

/-- The operation `op` is quiet and, in every environment, of the program too, and on every memory of `f`, stuck or
`true` with the memory unchanged. -/
def AlwaysTrue (f : Func) (op : Op) : Prop :=
  quiet op = true ∧ ∀ (w : ProgramEnv) (env : Env) (x : InstId) (tx : TyId) (m : Zig.Mem),
    ((evalOn w f env ⟨x, tx, op⟩).run m).run = none ∨
      ((evalOn w f env ⟨x, tx, op⟩).run m).run = some (.ok (.bool true, m))

theorem AlwaysTrue.withBody {f : Func} {op : Op} (h : AlwaysTrue f op) (b : Array Inst) :
    AlwaysTrue (f.withBody b) op :=
  ⟨h.1, fun w env x tx m => by rw [evalOn_withBody]; exact h.2 w env x tx m⟩

/-- The head of `l`, if it is in `S`, its operation is in `T`, it is followed, after
instructions that may stand between, by its check in `S`, and nothing after the check names
either: `l` without the two. -/
def trueHead (T : Op → Bool) (S : InstId → Bool) : List Inst → List Inst
  | [] => []
  | h :: r =>
    if S h.id && T h.op then
      match r.dropWhile (between h.id) with
      | ⟨i, _, .block bd⟩ :: R =>
        if S i && checkOf h.id i bd.toList && freeBody h.id R && freeBody i R
        then r.takeWhile (between h.id) ++ R else h :: r
      | _ => h :: r
    else h :: r

/-- `f` without each instruction in `S` whose operation is in `T` and its check (`trueHead`), in
every body. -/
abbrev trueFunc (T : Op → Bool) (S : InstId → Bool) (f : Func) : Func :=
  Walk.func (trueHead T S) f

section Lift
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]

/-- **Dropping a comparison that is always true and its check**: the list before is stuck or
has the run of the list after, in every environment. -/
theorem execBody_trueHead (T : Op → Bool) (S : InstId → Bool) (c : Ctx M)
    (hT : ∀ op, T op = true → AlwaysTrue c.func op) (l : List Inst) (env : Env) :
    execBody c l env ⊑ execBody c (trueHead T S l) env := by
  rcases l with _ | ⟨⟨x, tx, xop⟩, r⟩
  · exact PartialOrder.rel_refl
  · simp only [trueHead]
    by_cases hhead : (S x && T xop) = true
    · simp only [hhead, ↓reduceIte]
      simp only [Bool.and_eq_true] at hhead
      obtain ⟨hq, htrue⟩ := hT xop hhead.2
      split
      · next i ti bd R hdrop =>
        split
        · next hcond =>
          simp only [Bool.and_eq_true] at hcond
          obtain ⟨⟨⟨_, hck⟩, hfx⟩, hfi⟩ := hcond
          have hr : r = r.takeWhile (between x) ++ ⟨i, ti, .block bd⟩ :: R := by
            rw [← hdrop, List.takeWhile_append_dropWhile]
          refine fun fr => le_startAt (x := (execBody c (⟨x, tx, xop⟩ :: r) env).run fr)
            (y := (execBody c (r.takeWhile (between x) ++ R) env).run fr) fun m => ?_
          rw [show execBody c (⟨x, tx, xop⟩ :: r) env = execBody c (⟨x, tx, xop⟩ ::
            (r.takeWhile (between x) ++ ⟨i, ti, .block bd⟩ :: R)) env from by rw [← hr]]
          simp only [execBody]
          rw [execInst_quiet c x tx _ env hq, liftMem_bind_run, startAt_mem]
          rcases htrue c.prog.toProgramEnv env x tx m with he | he
          · rw [he]
            exact LawfulBody.stuck_le _
          · rw [he]
            show startAt m ((execBody c (r.takeWhile (between x) ++ ⟨i, ti, .block bd⟩ :: R)
              (env.set x tx (.bool true))).run fr) ⊑ _
            rw [execBody_dropCheck c x tx i ti hck hfx hfi _
              (List.all_eq_true.mp List.all_takeWhile) env fr m]
        · exact PartialOrder.rel_refl
      · exact PartialOrder.rel_refl
    · simp only [hhead, Bool.false_eq_true, ↓reduceIte]
      exact PartialOrder.rel_refl

/-- **Dropping comparisons that are always true refines a function's execution**: for every
function `f`, every test `T` of operations that are stuck or `true` in every environment of `f`
(`AlwaysTrue`), every set `S` of instruction IDs whose drop keeps the register classification of
`f`'s `alloc`s (`Walk.keeps`, a check of `f`), every argument list, the full memory and every
oracle, the function without the instructions in `S` whose operation is in `T`, and their
checks, has every behaviour of `f`. -/
theorem execFunc_trueCheck (T : Op → Bool) (S : InstId → Bool) (prog : Prog) (o : Oracle M)
    (f : Func) (hT : ∀ op, T op = true → AlwaysTrue f op)
    (hreg : Walk.keeps (trueHead T S) f = true) (args : List Value) :
    execFunc prog o f args ⊑ execFunc prog o (trueFunc T S f) args :=
  Walk.execFunc_walk (r := .le) (trueHead T S) f
    (fun c hc l env => execBody_trueHead T S c
      (fun op h => by obtain ⟨b, hb⟩ := hc; rw [hb]; exact (hT op h).withBody b) l env)
    hreg prog o args

end Lift

/-! ## `0 <= x` -/

/-- `0 <= x` whose constant has an unsigned integer type of `f`. -/
def zeroLe (f : Func) : Op → Bool
  | .cmp .le (.int t n) _ =>
    n == 0 && (match tyOf f t with
      | .int false _ => true
      | _ => false)
  | _ => false

/-- No unsigned integer is below 0. -/
theorem zero_le (w : Nat) (k : BitVec w) : cmpFn .le false (litBV w 0) k = true := by
  simp [cmpFn, Zig.le, litBV, BitVec.ule]

/-- `0 <= x` with an unsigned constant is stuck (an `x` that is no integer of the constant's
width) or `true`, and leaves the memory alone. -/
theorem evalMem_zeroLe (f : Func) (env : Env) (x : InstId) (tx : TyId) {op : Op}
    (h : zeroLe f op = true) (m : Zig.Mem) :
    ((evalMem f env ⟨x, tx, op⟩).run m).run = none ∨
      ((evalMem f env ⟨x, tx, op⟩).run m).run = some (.ok (.bool true, m)) := by
  cases op <;> try (simp [zeroLe] at h; done)
  case cmp o a b =>
    cases o <;> try (simp [zeroLe] at h; done)
    cases a <;> try (simp [zeroLe] at h; done)
    case le.int t n =>
      simp only [zeroLe, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, ht⟩ := h
      cases hty : tyOf f t <;> rw [hty] at ht <;> try (simp at ht; done)
      case int s w =>
        cases s <;> try (simp at ht; done)
        have hop : operand f env (.int t 0) = pure (.int false w (litBV w 0)) := by
          simp only [operand, constVal, hty]
        have hopt : (operandTy env (.int t 0)).any (optPtrTy f) = false := by
          simp only [operandTy, Val.constTy?, Option.any_some]
          unfold optPtrTy
          split
          · next ht' => simp [tyOf, ht'] at hty
          · rfl
        simp only [evalMem, hopt, Bool.false_eq_true, ↓reduceIte, hop, lift_pure_bind, evalLanes,
          laneOf?]
        -- A vector comparison is stuck: the constant is no vector.
        cases hvt : vecTy? f tx with
        | some nc =>
          obtain ⟨n, c⟩ := nc
          left
          have hl : laneOperand f env n (.int t 0) = stuck := by
            simp only [laneOperand, operandTy, Val.constTy?, Option.bind_some, vecTy?, hty]
          simp only [List.mapM_cons, hl, stuck_bind]
          rfl
        | none =>
          -- The comparison is at the constant's static type: unsigned, of width `w`.
          have hc : (operandTy env (.int t 0)).bind (cmpTy? f) = some (false, w) := by
            simp only [operandTy, Val.constTy?, Option.bind_some, cmpTy?, hty]
          have hx : Value.asInt w (.int false w (litBV w 0)) = pure (litBV w 0) := by
            simp [Value.asInt]
          simp only [evalPure, hc, hop, hx, pure_bind]
          rcases result_cases (operand_run f env b) with hb | ⟨v, hb⟩
          · rw [hb]
            exact .inl rfl
          · rw [hb, pure_bind]
            rcases asInt_cases w v with hv | ⟨k, hv⟩
            · rw [hv]
              exact .inl rfl
            · rw [hv, pure_bind, zero_le]
              exact .inr rfl

theorem zeroLe_true {f : Func} {op : Op} (h : zeroLe f op = true) : AlwaysTrue f op :=
  ⟨by cases op <;> first | rfl | (simp [zeroLe] at h; done), fun w env x tx m => by
    rw [evalOn_plain (by cases op <;> first | rfl | (simp [zeroLe] at h; done))]
    exact evalMem_zeroLe f env x tx h m⟩

/-- `f` without each comparison `0 <= x` in `S` and its check, in every body. -/
abbrev zeroLeFunc (S : InstId → Bool) (f : Func) : Func := trueFunc (zeroLe f) S f

/-- **Dropping `0 <= x` checks refines a function's execution** (V02, Canon `dropTrueChecks`,
the case of an unsigned constant 0): the instance of `execFunc_trueCheck` for `zeroLe`. It is no
equality: `f` is stuck at a comparison whose `x` is no integer of the constant's width. -/
theorem execFunc_zeroLe {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M]
    [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt]
    [LawfulBody M] (S : InstId → Bool) (prog : Prog) (o : Oracle M) (f : Func)
    (hreg : Walk.keeps (trueHead (zeroLe f) S) f = true) (args : List Value) :
    execFunc prog o f args ⊑ execFunc prog o (zeroLeFunc S f) args :=
  execFunc_trueCheck (zeroLe f) S prog o f (fun _ h => zeroLe_true h) hreg args

end Air2Lean.TrueCheck
