import Air2Lean.SemSink

/-!
# A cast to a lane pointer as `ptr_elem_ptr`

Zig 0.17.1 writes `&v[i]`, for a comptime-known lane `i`, as a cast of the vector pointer to the type
of a pointer to that lane, and 0.16.0 as `ptr_elem_ptr`. Canon's `laneElemPtrs` gives the first the
form of the second, with the index `{}`: the type names the lane. This file proves against
`Air2Lean.Sem` that the rewrite keeps every function's execution (an equality).

* **The operation** (`evalMem_lane`): `Sem` gives both the vector's address (`Sem.lanePtrAt`), in
  every environment and on every memory.
* **The walk** (`execFunc_lanes`): the rewrite of every such cast in a set `S`, in every body
  (`Walk.execFunc_walk` in `=`). A cast and an item pointer count differently in the tests that give a
  local its class (`Sem.copyAlloc`), so that the classes stay is an obligation (`Walk.keeps`).

A cast to any other type is not the theorem's: `laneFunc` leaves it, and the native binding
(`CanonCertificate.lanesBound`) rejects the pair.

These are compiler-correctness statements about `Sem`, not program judgments or premises.
-/

namespace Air2Lean.Lanes

open Zig hiding Env
open Sem

/-- The operation of an instruction of type `t` in `f`: a cast to the type of a pointer to a lane as the
item pointer whose type names the lane, any other unchanged. -/
def laneOp (f : Func) (t : TyId) : Op → Op
  | .bitcast s a => if f.laneTy t then .elemPtr a .void else .bitcast s a
  | op => op

/-- The head of `l` with its operation rewritten (`laneOp`), if `S` has it. -/
def laneHead (f : Func) (S : InstId → Bool) : List Inst → List Inst
  | [] => []
  | ⟨x, t, op⟩ :: r => ⟨x, t, if S x then laneOp f t op else op⟩ :: r

/-- `f` with every cast in `S` to the type of a pointer to a lane as an item pointer, in every body. -/
abbrev laneFunc (S : InstId → Bool) (f : Func) : Func := Walk.func (laneHead f S) f

/-- A cast to the type of a pointer to a lane is the item pointer to the lane that the type names. -/
theorem evalMem_lane {f : Func} {t : TyId} (h : f.laneTy t = true) (env : Env) (x : InstId) (s : Bool)
    (a : Val) : evalMem f env ⟨x, t, .bitcast s a⟩ = evalMem f env ⟨x, t, .elemPtr a .void⟩ := by
  simp only [evalMem, h, ↓reduceIte]

section Run
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]

/-- The rewritten instruction runs as the instruction did, in every context whose function has the
types of `f`. -/
theorem execInst_laneOp (f : Func) (c : Ctx M) (hc : ∃ b, c.func = f.withBody b) (x : InstId)
    (t : TyId) (op : Op) (rest : List Inst) (env : Env) :
    execInst c ⟨x, t, op⟩ rest env = execInst c ⟨x, t, laneOp f t op⟩ rest env := by
  obtain ⟨b, hb⟩ := hc
  cases op <;> try rfl
  case bitcast s a =>
    simp only [laneOp]
    split
    · rename_i h
      have hc : execInst c ⟨x, t, .bitcast s a⟩ rest env =
          liftMem (evalMem c.func env ⟨x, t, .bitcast s a⟩) >>= fun v => execBody c rest (env.set x t v) := by
        rw [execInst] <;> rfl
      have hl : c.func.laneTy t = true := by rw [hb]; exact h
      have he : envStep? c.prog.toProgramEnv c.func env ⟨x, t, .elemPtr a .void⟩ = none := if_pos hl
      rw [hc, evalMem_lane hl, execInst_quiet c x t rest env (op := .elemPtr a .void) rfl, evalOn, he]
    · rfl

/-- **The rewrite of the head keeps a list's run**, in every context that runs `f` with some
body and every environment. -/
theorem execBody_laneHead (f : Func) (S : InstId → Bool) (c : Ctx M) (hc : ∃ b, c.func = f.withBody b)
    (l : List Inst) (env : Env) : execBody c l env = execBody c (laneHead f S l) env := by
  rcases l with _ | ⟨⟨x, t, op⟩, r⟩
  · rfl
  · simp only [laneHead, execBody]
    split
    · exact execInst_laneOp f c hc x t op r env
    · rfl

/-- **A cast to a lane pointer as an item pointer keeps a function's execution** (V02, Canon
`laneElemPtrs`): for every function `f`, every set of casts, every argument list, the full memory and
every oracle, `f` and `f` with those casts as `ptr_elem_ptr`, in every body, have the same execution,
where the rewrite keeps the class of every local (`Walk.keeps`). -/
theorem execFunc_lanes (prog : Prog) (o : Oracle M) (f : Func) (S : InstId → Bool) (args : List Value)
    (hok : Walk.keeps (laneHead f S) f = true) :
    execFunc prog o f args = execFunc prog o (laneFunc S f) args :=
  Walk.execFunc_walk (r := .eq) (laneHead f S) f (execBody_laneHead f S) hok prog o args

end Run

end Air2Lean.Lanes
