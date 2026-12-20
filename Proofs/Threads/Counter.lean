import Proofs.Threads.Gen
import Proofs.Threads.CounterCode

/-!
# `parallelCounter` over all schedules

`parallelCounter n` spawns 4 threads; each one does `n` atomic `fetchAdd(1, .seq_cst)` on a
shared counter; `main` joins the 4 threads and loads the counter. The result is `4 * n` under
every schedule (`parallelCounter_spec`), and no schedule gives an error (`parallelCounter_safe`).

The proof is stated once over the counter's code structure (`CounterCode`,
`Proofs/Threads/CounterCode.lean`); here the public translation is its instance (`code`: names and
code equations) and the theorems are its results. `Proofs/Threads/CounterCases.lean` has the same
block for each golden case with its own translation.
-/

open Zig Zig.Conc Zig.Conc.Proto Threads

namespace Threads.Counter

-- BEGIN case instances
/-- `parallelCounter`'s generated code is the counter's (`CounterCode`). -/
def code : CounterCode Tgt where
  sw := .bump
  bumpOf
    | .bump p => some p
    | _ => none
  σb := bumpLocals
  iOf s := s.i
  setI v s := { s with i := v }
  Eb := bumpExit
  bret := .ret
  bstop := .br3
  brep := .rep4
  bagain := bump.again4
  bbody := bump.loop4
  bbody_eq _ := by
    simp only [bump.loop4, CounterCode.bumpBodyOf, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  bk
    | .br3 => pure .ret
    | e => pure e
  bfin
    | .ret => pure ()
    | _ => throw .panic
  bump := bump
  bump_eq _ := by simp only [bump, CounterCode.bumpFn, bind_assoc, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; rfl
  AV := atomic_Value_u32
  avInit := atomic_Value_u32_init
  av0 := ⟨0⟩
  avInit_zero := rfl
  av0_bytes := by decide +kernel
  CC := CounterCtx
  ctxs_size := rfl
  σ := parallelCounterLocals
  init a b c := { (default : parallelCounterLocals) with ctxs := a, counter := b, handles := c }
  cOf l := l.counter
  xOf l := l.ctxs
  hOf l := l.handles
  l6 l := l.local6
  st l := l.started
  l29 l := l.local29
  l85 l := l.local85
  set6 v l := { l with local6 := v }
  setSt v l := { l with started := v }
  set29 v l := { l with local29 := v }
  set44 v l := { l with local44 := v }
  set85 v l := { l with local85 := v }
  E := parallelCounterExit
  ret := .ret
  rep9 := .rep9
  stop9 := .br8
  rep32 := .rep32
  stop32 := .br31
  stop34 := .br34
  rep88 := .rep88
  stop88 := .br87
  again9 := parallelCounter.again9
  again32 := parallelCounter.again32
  again88 := parallelCounter.again88
  l9 := parallelCounter.loop9
  l9_eq _ _ _ := by
    simp only [parallelCounter.loop9, CounterCode.loop9Of, bind_assoc, pure_bind, Norm.ite_bind]
    rfl
  l59 := parallelCounter.loop59
  again59 := parallelCounter.again59
  k58 x e := match e with
    | .br58 => x
    | e => pure e
  k34 x e := match e with
    | .br34 => x
    | e => pure e
  l32 := parallelCounter.loop32
  l32_eq _ _ := by
    simp only [parallelCounter.loop32, CounterCode.loop32Of, bind_assoc, pure_bind, Norm.ite_bind]
    rfl
  l88 := parallelCounter.loop88
  l88_eq _ := by
    simp only [parallelCounter.loop88, CounterCode.loop88Of, bind_assoc, pure_bind, Norm.ite_bind]
    rfl
  k9 x e := match e with
    | .br8 => x
    | e => pure e
  k32 x e := match e with
    | .br31 => x
    | e => pure e
  k88 x e := match e with
    | .br87 => x
    | e => pure e
  fin
    | .ret v => pure v
    | _ => throw .panic
  main := parallelCounter
  main_eq _ := by
    simp only [parallelCounter, CounterCode.mainOf, bind_assoc, pure_bind, Norm.ite_bind]; rfl

variable (n : BitVec 32)

/-- **`parallelCounter n` gives `4 * n` under every schedule** (every oracle `o`, every
`fuel`). -/
theorem parallelCounter_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)}
    {m : Mem} (h : (Sched.run env dispatch fuel o (parallelCounter n) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok (4 * n) :=
  code.run_spec n env henv h

/-- **No run of `parallelCounter n` gives an error**, under any schedule: no data race, no
deadlock, no overflow, no other illegal behaviour. -/
theorem parallelCounter_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (parallelCounter n) (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe n env henv
-- END case instances

/-- One schedule completes: under the oracle that always picks option 0, `parallelCounter 1` returns 4 within
fuel 1000, from `mem0` with the translation's spawn policy. The kernel computes the run once the
loops on its path are unfolded by their defining equation (`docs/proof-tools.md`, concrete runs of
programs with loops; the loops over the 4 threads run 5 times). -/
theorem parallelCounter_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) (parallelCounter 1) (mem0 σ)) = some 4 := by
  refine ⟨.fresh, ?_⟩
  iterate 9 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end Threads.Counter
