import Air2Lean.Sem
import ZigLean.Sep.Fsym.AutoConc

/-!
# The semantics of concurrent AIR functions

`Sem.execFunc` runs a function in the monad `M` of its body (`Sem.BodyMonad`). This file is the
program semantics of the functions in `Zig.ConcM`, the monad of the generated concurrent
functions: a run is a tree that stops at each sync op (`ZigLean/Conc/Basic.lean`), and what other
threads do between two stops is the scheduler's part (`Sched.run`), outside both sides of a
certificate. So a certificate of a concurrent function is an equation of trees
(`docs/air-semantics.md` §Concurrent functions): for every scheduler, every memory at each stop and
every choice of the oracle, the AIR's run and the generated function's are the same.
`Sched.soloRun` and `CTriple` are functions of the tree, so each statement about one side is a
statement about the other.

No arm spawns, joins or waits on a futex: these are calls of `std` functions that the translator
replaces (`Zig.spawnC`, `Zig.joinC`, `Zig.futexWaitC`), and a call of a name outside the program is
stuck.
-/

namespace Air2Lean.Sem

open Zig (ConcM MemM Result)
open Lean.Order

variable {Tgt : Type}

/-- The semantics of a program's functions, with those named in `conc` in `ConcM`: their
concurrent callees run by this oracle; every other name is `runOn`'s, a run with no stop (as
`Zig.callMC` calls it). An atomic op of a function that is not in `conc` is stuck there
(`Sem.evalStep_memM`). `Tgt`: the program's spawn targets (`Emit.lean`); no arm spawns. -/
def runConc (Tgt : Type) (p : Prog) (names conc : List String) (name : String) (args : List Value) :
    ConcM Tgt Value :=
  if conc.contains name then
    match p.lookup name with
    | some f => execFunc p (runConc Tgt p names conc) f args
    | none => ConcM.liftMem (StateT.lift stuck)
  else ConcM.liftMem (runOn p names name args)
partial_fixpoint

theorem liftMem_stuck_le {α : Type} (y : ConcM Tgt α) :
    (ConcM.liftMem (StateT.lift (stuck : Result α)) : ConcM Tgt α) ⊑ y :=
  fun _ _ => Zig.CoN.le.bot _

/-- Soundness of any fixpoint, as `runOn_le_of_fixpoint`: `G` answers the names in `conc` with a
solution of their equations and the others with `H`, which is above their semantics. -/
theorem runConc_le_of_fixpoint (p : Prog) (names conc : List String) (G : Oracle (ConcM Tgt))
    (H : Oracle) (hH : runOn p names ⊑ H)
    (hG : ∀ name f args, name ∈ conc → p.lookup name = some f →
      argsOk f f.params.toList args = true → execFunc p G f args = G name args)
    (hm : ∀ name args, name ∉ conc → G name args = ConcM.liftMem (H name args)) :
    runConc Tgt p names conc ⊑ G := by
  apply runConc.fixpoint_induct Tgt p names conc (motive := fun r => r ⊑ G)
  · exact fun c hc h => csup_le hc h
  · intro r hr name args
    show (if conc.contains name then
      match p.lookup name with | some f => execFunc p r f args | none => ConcM.liftMem (StateT.lift stuck)
      else ConcM.liftMem (runOn p names name args)) ⊑ G name args
    split
    · rename_i hn
      split
      · rename_i f hf
        by_cases ht : argsOk f f.params.toList args = true
        · rw [← hG name f args (List.contains_iff_mem.mp hn) hf ht]
          exact execFunc_mono p (fun o : Oracle (ConcM Tgt) => o) monotone_id f args _ _ hr
        · simp only [execFunc, ht]
          exact liftMem_stuck_le _
      · exact liftMem_stuck_le _
    · rename_i hn
      rw [hm name args fun h => hn (List.contains_iff_mem.mpr h)]
      exact ConcM.monotone_liftMem (fun x : MemM Value => x) monotone_id _ _ (hH name args)

theorem runConc_of_lookup {p : Prog} {names conc : List String} {name : String} {f : Func}
    (hn : name ∈ conc) (hf : p.lookup name = some f) (args : List Value) :
    runConc Tgt p names conc name args = execFunc p (runConc Tgt p names conc) f args := by
  rw [runConc]
  simp only [List.contains_iff_mem.mpr hn, ite_true, hf]

/-- Every selected concurrent function satisfies its equation under `G` on well-typed arguments. -/
def FixpointC (p : Prog) (G : Oracle (ConcM Tgt)) : Table → Prop
  | [] => True
  | n :: t =>
    (∀ f args, p.lookup n = some f → argsOk f f.params.toList args = true →
      execFunc p G f args = G n args) ∧ FixpointC p G t

theorem runConc_le_of_table {p : Prog} {names conc : Table} {G : Oracle (ConcM Tgt)} {H : Oracle}
    (hH : runOn p names ⊑ H) (h : FixpointC p G conc)
    (hm : ∀ name args, name ∉ conc → G name args = ConcM.liftMem (H name args)) :
    runConc Tgt p names conc ⊑ G := by
  refine runConc_le_of_fixpoint p names conc G H hH (fun name f args hmem hp => ?_) hm
  clear hm hH
  induction conc with
  | nil => cases hmem
  | cons n t ih =>
    obtain ⟨hn, ht⟩ := h
    rcases List.mem_cons.mp hmem with he | he
    · subst name; exact hn f args hp
    · exact ih ht he

/-! ## Normal form

A certificate brings both trees to one form: `sync` and `ConcM.liftMem` of single memory steps,
their binds associated to the right (`fsym_norm`'s lemmas, as `fsym` walks a concurrent body), with
the interpreter's values as encodings of the generated ones. -/

namespace Cert

variable {α β σ : Type}

theorem run_liftMemC (x : MemM α) (fr : Frame) :
    (liftMem x : StateT Frame (ConcM Tgt) α).run fr = ConcM.liftMem x >>= fun a => pure (a, fr) := rfl

theorem run_liftRC (x : Result α) (fr : Frame) :
    (liftR x : StateT Frame (ConcM Tgt) α).run fr =
      ConcM.liftMem (StateT.lift x) >>= fun a => pure (a, fr) := rfl

theorem liftC_concM (x : Zig.CM Tgt Frame α) : (liftC x : StateT Frame (ConcM Tgt) α) = x := rfl

theorem evalStep_atomic {M : Type → Type} [Monad M] [BodyMonad M Tgt] (f : Func) (env : Env) (i : Inst)
    (h : atomicOp i.op = true) : (evalStep f env i : StateT Frame M Value) = liftC (evalAtomic f env i) := by
  simp only [evalStep, h, ite_true]

theorem evalStep_plain {M : Type → Type} [Monad M] [BodyMonad M Tgt] (f : Func) (env : Env) (i : Inst)
    (h : atomicOp i.op = false) : (evalStep f env i : StateT Frame M Value) = liftMem (evalMem f env i) := by
  simp only [evalStep, h, Bool.false_eq_true, ite_false]

theorem liftMem_map (f : α → β) (x : MemM α) :
    (ConcM.liftMem (f <$> x) : ConcM Tgt β) = f <$> ConcM.liftMem x := by
  rw [map_eq_pure_bind, map_eq_pure_bind, Zig.liftMem_bind]; rfl

/-- A pure call's encoded result, in a concurrent body. -/
theorem liftMem_lift_map (f : α → β) (x : Result α) :
    (ConcM.liftMem (StateT.lift (f <$> x)) : ConcM Tgt β) = f <$> ConcM.liftMem (StateT.lift x) := by
  rw [← liftMem_map]
  congr 1
  apply StateT.ext; intro m
  simp only [StateT.run_lift, StateT.run_map, map_eq_pure_bind, bind_assoc, pure_bind]

end Cert

end Air2Lean.Sem
