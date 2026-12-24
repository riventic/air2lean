import Air2Lean.SemSink

/-!
# `bit_and`/`bit_or` of `bool` type as `bool_and`/`bool_or`

Zig 0.17.0 dropped the AIR tags `bool_and`/`bool_or`: Sema combines the conditions of its safety
checks with `bit_and`/`bit_or` on `bool` operands. Canon's `boolOps` renames these to
`bool_and`/`bool_or`, so a Zig 0.17.1 function decodes to the `Func` of 0.16.0. This file proves
against `Air2Lean.Sem` that the rename keeps every function's execution (an equality).

* **The operation** (`evalMem_boolOp`): `Sem.evalPure`'s `bit` arm on a `bool` result type
  computes `&&`/`||` of its two operands' booleans, as `boolAnd`/`boolOr` do, in every
  environment and on every memory.
* **The walk** (`execFunc_boolOps`): the rename of every such instruction, in every body
  (`Walk.execFunc_walk` in `=`, with a rewrite that keeps every `alloc`'s register
  classification).

Only a `bool` result type: for a `bool` vector, `bit` is stuck (`Sem.intBin` has no vector), and
`boolAnd` has a value where its operands are bound to booleans, so that rename is a refinement in
`⊑`, not an equality; `boolFunc` leaves it, and the native binding
(`CanonCertificate.boolOpsBound`) then rejects Canon's output.

These are compiler-correctness statements about `Sem`, not program judgments or premises.
-/

namespace Air2Lean.BoolOps

open Zig hiding Env
open Sem

/-- The operation of an instruction of type `t` in `f`: a `bit_and`/`bit_or` of `bool` type as
`bool_and`/`bool_or`, any other unchanged. -/
def boolOp (f : Func) (t : TyId) : Op → Op
  | .bit .and a b => match tyOf f t with
    | .bool => .boolAnd a b
    | _ => .bit .and a b
  | .bit .or a b => match tyOf f t with
    | .bool => .boolOr a b
    | _ => .bit .or a b
  | op => op

/-- The head of `l` with its operation renamed (`boolOp`). -/
def boolHead (f : Func) : List Inst → List Inst
  | [] => []
  | ⟨x, t, op⟩ :: r => ⟨x, t, boolOp f t op⟩ :: r

/-- `f` with every `bit_and`/`bit_or` of `bool` type as `bool_and`/`bool_or`, in every body. -/
abbrev boolFunc (f : Func) : Func := Walk.func (boolHead f) f

section Run
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]

/-- The renamed instruction runs as the instruction did, in every context whose function has the
types of `f`. -/
theorem execInst_boolOp (f : Func) (c : Ctx M) (hc : ∃ b, c.func = f.withBody b) (x : InstId)
    (t : TyId) (op : Op) (rest : List Inst) (env : Env) :
    execInst c ⟨x, t, op⟩ rest env = execInst c ⟨x, t, boolOp f t op⟩ rest env := by
  obtain ⟨b, hb⟩ := hc
  have hty : tyOf c.func t = tyOf f t := by rw [hb]; rfl
  cases op <;> try rfl
  case bit bo a₁ b₁ =>
    cases bo <;> try rfl
    case and =>
      cases hT : tyOf f t <;> simp only [boolOp, hT]
      rw [execInst_quiet c x t rest env (op := .bit .and a₁ b₁) rfl,
        execInst_quiet c x t rest env (op := .boolAnd a₁ b₁) rfl]
      simp only [evalMem, evalLanes, laneOf?, vecTy?, evalPure, hty, hT]
    case or =>
      cases hT : tyOf f t <;> simp only [boolOp, hT]
      rw [execInst_quiet c x t rest env (op := .bit .or a₁ b₁) rfl,
        execInst_quiet c x t rest env (op := .boolOr a₁ b₁) rfl]
      simp only [evalMem, evalLanes, laneOf?, vecTy?, evalPure, hty, hT]

/-- **The rename of the head keeps a list's run**, in every context that runs `f` with some
body and every environment. -/
theorem execBody_boolHead (f : Func) (c : Ctx M) (hc : ∃ b, c.func = f.withBody b) (l : List Inst)
    (env : Env) : execBody c l env = execBody c (boolHead f l) env := by
  rcases l with _ | ⟨⟨x, t, op⟩, r⟩
  · rfl
  · simp only [boolHead, execBody]
    exact execInst_boolOp f c hc x t op r env

end Run

/-- The rename keeps a list's register classification: `bool_and`/`bool_or` use their operands
as `bit_and`/`bit_or` do. -/
theorem regBody_boolHead (f : Func) (a : InstId) (l : List Inst) :
    regBody a (boolHead f l) = regBody a l := by
  rcases l with _ | ⟨⟨x, t, op⟩, r⟩
  · rfl
  · simp only [boolHead, regBody]
    congr 1
    unfold boolOp
    split
    · split <;> (unfold regInst; simp only [regUse])
    · split <;> (unfold regInst; simp only [regUse])
    · rfl

/-- The rename keeps every count of a test of the uses of locals (`Walk.UseTest`). -/
theorem cntBody_boolHead (f : Func) (P : Inst → Bool) (hP : Walk.UseTest P) (l : List Inst) :
    cntBody P (boolHead f l) = cntBody P l := by
  rcases l with _ | ⟨⟨x, t, op⟩, r⟩
  · rfl
  · have h : P ⟨x, t, boolOp f t op⟩ = P ⟨x, t, op⟩ := hP _ _ rfl rfl fun a => by
      unfold boolOp
      split
      · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
    simp only [boolHead, cntBody]
    congr 1
    unfold cntInst
    rw [h]
    congr 1
    cases op <;> try rfl
    case bit o a b =>
      cases o <;> simp only [boolOp] <;> try rfl
      all_goals generalize tyOf f t = u; cases u <;> rfl

/-- **Renaming `bit_and`/`bit_or` of `bool` type keeps a function's execution** (V02, Canon
`boolOps`): for every function `f`, every argument list, the full memory and every oracle, `f`
and `f` with every `bit_and`/`bit_or` of `bool` type as `bool_and`/`bool_or`, in every body, have
the same execution. -/
theorem execFunc_boolOps {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M]
    [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt]
    [LawfulBody M] (prog : Prog) (o : Oracle M) (f : Func) (args : List Value) :
    execFunc prog o f args = execFunc prog o (boolFunc f) args :=
  Walk.execFunc_walk (r := .eq) (boolHead f) f (execBody_boolHead f)
    (Walk.keeps_of_reg _ f (regBody_boolHead f) (cntBody_boolHead f)) prog o args

end Air2Lean.BoolOps
