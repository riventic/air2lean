import Air2Lean.SemSink

/-!
# `bit_and`/`bit_or` of `bool` or `bool` vector type as `bool_and`/`bool_or`

Zig 0.17.0 dropped the AIR tags `bool_and`/`bool_or`: Sema combines the conditions of its safety
checks with `bit_and`/`bit_or` on `bool` operands, or on vectors of them. Canon's `boolOps` renames
these to `bool_and`/`bool_or`, so a Zig 0.17.1 function decodes to the `Func` of 0.16.0. This file
proves against `Air2Lean.Sem` that the rename keeps every function's execution (an equality).

* **The operation** (`evalMem_boolTy`): `Sem.evalPure`'s `bit` arm on a `bool` result type
  computes `&&`/`||` of its two operands' booleans, as `boolAnd`/`boolOr` do, in every
  environment and on every memory. On a `bool` vector `Sem.evalLanes` runs either operation on
  each lane at the lane type, so the same arm decides.
* **The walk** (`execFunc_boolOps`): the rename of every such instruction, in every body
  (`Walk.execFunc_walk` in `=`, with a rewrite that keeps every `alloc`'s register
  classification).

A rename at any other type (`boolTy`), an integer's say, is not the theorem's: `boolFunc` leaves
the operation, and the native binding (`CanonCertificate.boolOpsBound`) rejects the pair.

These are compiler-correctness statements about `Sem`, not program judgments or premises.
-/

namespace Air2Lean.BoolOps

open Zig hiding Env
open Sem

/-- `bool`, or a vector of `bool` lanes. -/
def boolTy (f : Func) (t : TyId) : Bool :=
  match tyOf f t with
  | .bool => true
  | .vector _ c => (f.types[c]? matches some .bool)
  | _ => false

/-- The operation of an instruction of type `t` in `f`: a `bit_and`/`bit_or` of `bool` or `bool`
vector type as `bool_and`/`bool_or`, any other unchanged. -/
def boolOp (f : Func) (t : TyId) : Op → Op
  | .bit .and a b => if boolTy f t then .boolAnd a b else .bit .and a b
  | .bit .or a b => if boolTy f t then .boolOr a b else .bit .or a b
  | op => op

/-- The head of `l` with its operation renamed (`boolOp`). -/
def boolHead (f : Func) : List Inst → List Inst
  | [] => []
  | ⟨x, t, op⟩ :: r => ⟨x, t, boolOp f t op⟩ :: r

/-- `f` with every `bit_and`/`bit_or` of `bool` or `bool` vector type as `bool_and`/`bool_or`, in
every body. -/
abbrev boolFunc (f : Func) : Func := Walk.func (boolHead f) f

/-- At a `bool` type both operations compute the same boolean; at a `bool` vector type they do on
each lane. -/
theorem evalMem_boolTy {f : Func} {t : TyId} (h : boolTy f t = true) (env : Env) (x : InstId)
    (a b : Val) :
    evalMem f env ⟨x, t, .bit .and a b⟩ = evalMem f env ⟨x, t, .boolAnd a b⟩ ∧
      evalMem f env ⟨x, t, .bit .or a b⟩ = evalMem f env ⟨x, t, .boolOr a b⟩ := by
  unfold boolTy at h
  split at h
  · rename_i hT
    simp only [evalMem, evalLanes, laneOf?, vecTy?, evalPure, hT, and_self]
  · rename_i n c hT
    have hc : f.types[c]? = some .bool := by
      cases hc : f.types[c]? with
      | none => rw [hc] at h; cases h
      | some u => rw [hc] at h; cases u <;> first | rfl | cases h
    have hl : tyOf f c = .bool := by simp only [tyOf, hc, Option.getD_some]
    simp only [evalMem, evalLanes, laneOf?, vecTy?, hT, vecLane, hc, evalPure, hl, List.mapM_cons,
      Bool.or_true, ↓reduceIte, and_self]
  · cases h

section Run
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]

/-- The renamed instruction runs as the instruction did, in every context whose function has the
types of `f`. -/
theorem execInst_boolOp (f : Func) (c : Ctx M) (hc : ∃ b, c.func = f.withBody b) (x : InstId)
    (t : TyId) (op : Op) (rest : List Inst) (env : Env) :
    execInst c ⟨x, t, op⟩ rest env = execInst c ⟨x, t, boolOp f t op⟩ rest env := by
  obtain ⟨b, hb⟩ := hc
  have hty : boolTy c.func t = boolTy f t := by rw [hb]; rfl
  cases op <;> try rfl
  case bit bo a₁ b₁ =>
    cases bo <;> try rfl
    case and =>
      simp only [boolOp]
      split
      · rename_i h
        rw [execInst_quiet c x t rest env (op := .bit .and a₁ b₁) rfl,
          execInst_quiet c x t rest env (op := .boolAnd a₁ b₁) rfl,
          (evalMem_boolTy (hty.trans h) env x a₁ b₁).1]
      · rfl
    case or =>
      simp only [boolOp]
      split
      · rename_i h
        rw [execInst_quiet c x t rest env (op := .bit .or a₁ b₁) rfl,
          execInst_quiet c x t rest env (op := .boolOr a₁ b₁) rfl,
          (evalMem_boolTy (hty.trans h) env x a₁ b₁).2]
      · rfl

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
      · split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
      · split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
    simp only [boolHead, cntBody]
    congr 1
    unfold cntInst
    rw [h]
    congr 1
    cases op <;> try rfl
    case bit o a b =>
      cases o <;> simp only [boolOp] <;> try rfl
      all_goals generalize boolTy f t = u; cases u <;> rfl

/-- The rename keeps the `alloc`s and their order. -/
theorem allocsBody_boolHead (f : Func) (l : List Inst) : allocsBody (boolHead f l) = allocsBody l := by
  rcases l with _ | ⟨⟨x, t, op⟩, r⟩
  · rfl
  · simp only [boolHead, allocsBody]
    congr 1
    unfold boolOp
    split
    · split <;> (unfold allocsInst; rfl)
    · split <;> (unfold allocsInst; rfl)
    · rfl

/-- **Renaming `bit_and`/`bit_or` of `bool` or `bool` vector type keeps a function's execution**
(V02, Canon `boolOps`): for every function `f`, every argument list, the full memory and every
oracle, `f` and `f` with every such `bit_and`/`bit_or` as `bool_and`/`bool_or`, in every body, have
the same execution. -/
theorem execFunc_boolOps {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M]
    [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt]
    [LawfulBody M] (prog : Prog) (o : Oracle M) (f : Func) (args : List Value) :
    execFunc prog o f args = execFunc prog o (boolFunc f) args :=
  Walk.execFunc_walk (r := .eq) (boolHead f) f (execBody_boolHead f)
    (Walk.keeps_of_reg _ f (regBody_boolHead f) (cntBody_boolHead f)
      (allocsBody_boolHead f)) prog o args

end Air2Lean.BoolOps
