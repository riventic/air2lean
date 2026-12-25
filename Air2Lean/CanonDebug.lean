import Air2Lean.SemDrop

/-!
# A Canon rewrite, bound without debug information

The rewrites skip debug instructions (`Raw.isDbgTag`): `Raw.itemReads` folds an item pointer with
its `load` also where a source line or a variable's name stands between the two. `Sem` gives debug
information no effect, so where it stands decides nothing. This module states that once for every
rewrite and relation: a rewrite relates two functions as it relates them without their debug
information (`execFunc_noDebug`). A theorem about a rewrite therefore states its pattern on
neighbouring instructions only.

`CanonCertificate.boundRel` evaluates the obligation (`Drop.dropOk .eq`) for both functions.
-/

namespace Air2Lean.Drop

open Zig Air2Lean.Sem

/-- `f` without the instructions of `D`; `D` names its debug information. -/
abbrev noDebug (D : InstId → Bool) (f : Func) : Func := dropFunc D (fun _ => none) f

/-- `D` names only debug information of `f`, and each `alloc` keeps its class without it. -/
abbrev noDebugOk (D : InstId → Bool) (f : Func) : Bool :=
  dropOk .eq D (fun _ => none) (fun _ => none) f

/-- **A relation between two functions without their debug information holds between the
functions**: in each of the three relations, for every two functions, program, oracle and argument
lists and the full memory, in every body monad. -/
theorem execFunc_noDebug {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M]
    [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt]
    [LawfulBody M]
    {r : Rel} {D D' : InstId → Bool} (prog : Prog) (o : Oracle M) (f f' : Func)
    (args args' : List Value) (hok : noDebugOk D f = true) (hok' : noDebugOk D' f' = true)
    (h : RlM r (execFunc prog o (noDebug D f) args) (execFunc prog o (noDebug D' f') args')) :
    RlM r (execFunc prog o f args) (execFunc prog o f' args') := by
  rwa [execFunc_dropDebug prog o f args hok, execFunc_dropDebug prog o f' args' hok'] at h

end Air2Lean.Drop
