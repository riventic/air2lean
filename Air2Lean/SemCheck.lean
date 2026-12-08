import Air2Lean.SemSink

/-!
# Dropping a safety check whose condition is true

Canon's `dropTrueChecks` drops a safety check and its comparison when the comparison is always
true: `0 <= x` with an unsigned constant, a comparison that an earlier check of the same body
already made, and `x <= x + y` after the `add`. This file proves the part that all three share
and the first of them against `Air2Lean.Sem`.

* **The check** (`execBody_dropCheck`): where the condition `x` is bound to `true`, the body
  that runs instructions that leave the state alone (`between`), then the check of `x`
  (`checkOf`: `cond_br(x) { br(i, void) } else { … }`), then a rest that names neither `x` nor
  the check, has on every frame and memory the run of the body without the check, in the
  environment without `x`. An equality of runs: the `else` body does not run.
* **`0 <= x`** (`zeroLeHead`, `execFunc_zeroLe`): a comparison `0 <= x` whose constant has an
  unsigned integer type is stuck or `true` (`evalMem_zeroLe`), so dropping it and its check is a
  refinement in `⊑`: wherever the function before has a behaviour, the function after has the
  same. It is no equality: the comparison is stuck for an `x` that is no integer of the
  constant's width, and the rewrite reads only the constant's type
  (`tests/roadmap/air-semantics/CanonCheck.lean`).

The rewrite is a list rewrite for `Walk` (`SemSink`). Unlike a move, a drop removes uses, and a
use can be what keeps an `alloc` in the memory (`Sem.regAlloc`): the function theorem has that
as its obligation (`Walk.keeps`, a check of the function), as `Drop.dropOk` has for the dropping
rewrites.

These are compiler-correctness statements about `Sem`, not program judgments or premises.
-/

namespace Air2Lean.TrueCheck

open Zig Sem Lean.Order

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

theorem operand_set (f : Func) (env : Env) (x : InstId) (t : TyId) (v : Value) :
    operand f (env.set x t v) (.inst x) = pure v := by
  simp only [operand, Env.set, ↓reduceIte]

/-- The check of a condition that is `true` leaves its block with `void`. -/
theorem execBody_checkOf (c : Ctx) {x i : InstId} {bd : List Inst} (h : checkOf x i bd = true)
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
theorem execBody_dropCheck (c : Ctx) (x : InstId) (tx : TyId) (i : InstId) (ti : TyId)
    {bd : Array Inst} (hbd : checkOf x i bd.toList = true) {R : List Inst}
    (hx : freeBody x R = true) (hi : freeBody i R = true) :
    ∀ (Q : List Inst), (∀ j ∈ Q, between x j = true) → ∀ (env : Env) (fr : Frame) (m : Zig.Mem),
      (((execBody c (Q ++ ⟨i, ti, .block bd⟩ :: R) (env.set x tx (.bool true))).run fr).run m).run =
        (((execBody c (Q ++ R) env).run fr).run m).run := by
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
        evalMem_off (EnvOff.unset x env tx (.bool true)) c.func ⟨jid, jty, jop⟩ (freeInst_op hfree)]
      refine Still.step_eq (Still.liftMem (evalMem_still c.func env jid jty hq)) fr m fun w => ?_
      rw [Sink.set_comm env hne]
      exact ih hQ' _ fr m

/-! ## `0 <= x` -/

/-- `0 <= x` whose constant has an unsigned integer type of `f`. -/
def zeroLe (f : Func) : Op → Bool
  | .cmp .le (.int t n) _ =>
    n == 0 && (match tyOf f t with
      | .int false _ => true
      | _ => false)
  | _ => false

/-- An integer view never panics: it has a value or is stuck. -/
theorem asInt_cases (w : Nat) (v : Value) : v.asInt w = stuck ∨ ∃ k, v.asInt w = pure k := by
  cases v
  case int s w' x =>
    by_cases h : w' = w
    · exact .inr ⟨x.cast h, dite_eq_left h⟩
    · exact .inl (dite_eq_right h)
  all_goals exact .inl rfl

/-- An operand never panics: it has a value or is stuck (`operand_run`, as an equation). -/
theorem operand_cases (f : Func) (env : Env) (v : Val) :
    operand f env v = stuck ∨ ∃ w, operand f env v = pure w := by
  rcases operand_run f env v with h | ⟨w, h⟩
  · exact .inl (ExceptT.ext h)
  · exact .inr ⟨w, ExceptT.ext h⟩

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
        simp only [evalMem, hop, lift_pure_bind, evalPure, pure_bind]
        rcases operand_cases f env b with hb | ⟨v, hb⟩
        · rw [hb]
          exact .inl rfl
        · rw [hb, pure_bind]
          rcases asInt_cases w v with hv | ⟨k, hv⟩
          · rw [hv]
            exact .inl rfl
          · rw [hv, pure_bind, zero_le]
            exact .inr rfl

/-- The head of `l`, if it is a comparison `0 <= x` in `S` that is followed, after instructions
that may stand between, by its check in `S`, and nothing after the check names either: `l`
without the two. -/
def zeroLeHead (f : Func) (S : InstId → Bool) : List Inst → List Inst
  | [] => []
  | h :: r =>
    match r.dropWhile (between h.id) with
    | ⟨i, _, .block bd⟩ :: R =>
      if S h.id && S i && zeroLe f h.op && checkOf h.id i bd.toList && freeBody h.id R &&
          freeBody i R
      then r.takeWhile (between h.id) ++ R else h :: r
    | _ => h :: r

/-- `f` without each comparison `0 <= x` in `S` and its check (`zeroLeHead`), in every body. -/
abbrev zeroLeFunc (S : InstId → Bool) (f : Func) : Func := Walk.func (zeroLeHead f S) f

/-- **Dropping `0 <= x` and its check**: the list before is stuck or has the run of the list
after, in every environment and every context that runs `f`'s types. -/
theorem execBody_zeroLeHead (f : Func) (S : InstId → Bool) (c : Ctx)
    (hc : ∃ b, c.func = f.withBody b) (l : List Inst) (env : Env) :
    execBody c l env ⊑ execBody c (zeroLeHead f S l) env := by
  obtain ⟨b, hb⟩ := hc
  rcases l with _ | ⟨⟨x, tx, xop⟩, r⟩
  · exact PartialOrder.rel_refl
  · simp only [zeroLeHead]
    split
    · next i ti bd R hdrop =>
      split
      · next hcond =>
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨⟨⟨⟨_, _⟩, hz⟩, hck⟩, hfx⟩, hfi⟩ := hcond
        have hq : quiet xop = true := by
          cases xop <;> first | rfl | (simp [zeroLe] at hz; done)
        have hr : r = r.takeWhile (between x) ++ ⟨i, ti, .block bd⟩ :: R := by
          rw [← hdrop, List.takeWhile_append_dropWhile]
        intro fr m
        show FlatOrder.rel (b := (none : Option (Except Zig.Error ((Exit × Frame) × Zig.Mem))))
          (((execBody c (⟨x, tx, xop⟩ :: r) env).run fr).run m).run
          (((execBody c (r.takeWhile (between x) ++ R) env).run fr).run m).run
        rw [show execBody c (⟨x, tx, xop⟩ :: r) env = execBody c (⟨x, tx, xop⟩ ::
          (r.takeWhile (between x) ++ ⟨i, ti, .block bd⟩ :: R)) env from by rw [← hr]]
        simp only [execBody]
        rw [execInst_quiet c x tx _ env hq, liftMem_bind_run, StateT.run_bind, ExceptT.run_bind]
        have hz' : zeroLe c.func xop = true := by rw [hb]; exact hz
        rcases evalMem_zeroLe c.func env x tx hz' m with he | he
        · rw [he]
          exact FlatOrder.rel.bot
        · rw [he]
          show FlatOrder.rel (b := (none : Option (Except Zig.Error ((Exit × Frame) × Zig.Mem))))
            (((execBody c (r.takeWhile (between x) ++ ⟨i, ti, .block bd⟩ :: R)
              (env.set x tx (.bool true))).run fr).run m).run _
          rw [execBody_dropCheck c x tx i ti hck hfx hfi _
            (List.all_eq_true.mp List.all_takeWhile) env fr m]
          exact FlatOrder.rel.refl
      · exact PartialOrder.rel_refl
    · exact PartialOrder.rel_refl

/-- **Dropping `0 <= x` checks refines a function's execution** (V02, Canon `dropTrueChecks`,
the case of an unsigned constant 0): for every function `f`, every set `S` of instruction IDs
whose drop keeps the register classification of `f`'s `alloc`s (`Walk.keeps`, a check of `f`),
every argument list, the full memory and every oracle, the function without the comparisons
`0 <= x` in `S` and their checks has every behaviour of `f`. It is no equality: `f` is stuck at
a comparison whose `x` is no integer of the constant's width. -/
theorem execFunc_zeroLe (S : InstId → Bool) (prog : Prog) (o : Oracle) (f : Func)
    (hreg : Walk.keeps (zeroLeHead f S) f = true) (args : List Value) :
    execFunc prog o f args ⊑ execFunc prog o (zeroLeFunc S f) args :=
  Walk.execFunc_walk (r := .le) (zeroLeHead f S) f
    (fun c hc l env => execBody_zeroLeHead f S c hc l env) hreg prog o args

end Air2Lean.TrueCheck
