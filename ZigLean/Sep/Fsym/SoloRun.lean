import ZigLean.Sep.Fsym.AutoConc

/-!
# Total statements about a concurrent call that stays in its thread

A `CTriple` is partial correctness. `Sched.soloRun k x` is the run of a concurrent call `x` in one
thread, a plain memory computation, so a total triple (`FTotalTriple`) can state that it returns.
These equations move `soloRun` over the steps of `x` that need no other thread. `fsym` uses them
(`fsym_norm`), and it walks such a statement after `simp only [zig_run]` has put the called
functions in place.
-/

namespace Zig.Sched

variable {Tgt α β : Type}

@[fsym_norm] theorem soloRun_pure (k : Nat) (v : α) :
    soloRun k (pure v : ConcM Tgt α) = pure v := rfl

@[fsym_norm] theorem soloRun_liftMem (k : Nat) (x : MemM α) :
    soloRun k (ConcM.liftMem x : ConcM Tgt α) = x := rfl

@[fsym_norm] theorem soloRun_liftMem_bind (k : Nat) (x : MemM β) (f : β → ConcM Tgt α) :
    soloRun k (ConcM.liftMem x >>= f) = x >>= fun b => soloRun k (f b) := by
  funext m
  show ExceptT.mk (m := Option) (ε := Error) (soloTree (CoN.bind (.leaf (x m).run) _)) =
    ExceptT.bind (m := Option) (x m) fun p => soloRun k (f p.1) p.2
  rcases hx : x m with _ | e | ⟨b, m'⟩ <;> rfl

@[fsym_norm] theorem soloRun_throw (k : Nat) (e : Error) :
    soloRun k (throw e : ConcM Tgt α) = throw e := rfl

@[fsym_norm] theorem soloRun_ite (k : Nat) {c : Prop} [Decidable c] (x y : ConcM Tgt α) :
    soloRun k (if c then x else y) = if c then soloRun k x else soloRun k y := by
  split <;> rfl

end Zig.Sched
