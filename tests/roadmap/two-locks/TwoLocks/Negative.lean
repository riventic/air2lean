import TwoLocks.Code

/-!
# Wrong clients of two locks, for every mutex

- `not_holdsA`, `not_holdsB`: **a thread out of a lock cannot claim it.** In a state of a program
  with two locks (`TwoLock`, any program and any resources) in which `t` is outside a lock, the
  invariant with `t` holding that lock is false. That claim is the premise `hi` of the lock's
  release (`Of.unlockA_wp`, `Of.unlockB_wp`) and of a step on its resource (`Of.holdA_wp`,
  `Of.holdB_wp`), so neither the release of the wrong lock nor a use of the other lock's resource
  has a proof with these rules.
- For every `TwoLockCode` three wrong walks fail with the rules that walk the right ones
  (`inner_control`, `nest_control`): the holder of `b` unlocks `a`; `y` is read under `a`; `a` is
  taken while `b` is held (the inverted lock order has no rule).

The same mistakes in Zig are the fixture's mutants (`mutants/*.zig`), each with a schedule on
which the translated program fails (`TwoLocks/Mutant/*/Fails.lean`).
-/

namespace Zig
namespace TwoLocksClient

open Conc Conc.Proto Zig Zig.FAssn Zig.TwoLock

/-! ## A thread out of a lock cannot claim it -/

/-- The lock's word tells its holder from a thread outside it. -/
theorem WInv.not_held {L : LockWord} {p : ThreadId → LPh} {m : Mem} {t : ThreadId} {a b : LPh}
    (h : L.WInv (upd p t a) m) (h' : L.WInv (upd p t b) m) (ha : a.held = false) :
    b.held = false := by
  refine Bool.eq_false_iff.mpr fun hb => ?_
  have := h'.hasWord (u := t) (by rw [upd_self]; exact LPh.busy_of_held hb)
  obtain ⟨w, hw, hu, -⟩ := h.word
  have hfree : LockWord.Free (upd p t a) := by
    intro u hu'
    by_cases e : u = t
    · subst e; rw [upd_self, ha] at hu'; cases hu'
    · refine e (h'.one u t ?_ (by rw [upd_self]; exact hb))
      rwa [upd_ne _ _ e] at hu' ⊢
  exact (h'.free_iff hw hu).mp ((h.free_iff hw hu).mpr hfree) t (by rw [upd_self]; exact hb)

section

variable {X Tgt : Type} {T : TwoLock X} {P : Proto Tgt (FLG2 × X)} {G : ThreadId → FLG2 × X}
  {m : Mem} {t : ThreadId} {g : FLG2 × X}

/-- A place read from the ghost values, with thread `t`'s named. -/
theorem pl_upd {f : FLG2 × X → LPh} (g : FLG2 × X) :
    (fun u => f (upd G t g u)) = upd (fun u => f (G u)) t (f g) := by
  funext u
  by_cases e : u = t
  · subst e; rw [upd_self, upd_self]
  · rw [upd_ne _ _ e, upd_ne _ _ e]

/-- **A thread out of the outer lock cannot claim it** (module doc). -/
theorem not_holdsA (hP : T.Of P) (hi : P.inv (upd G t g) m) (hg : g.1.phA.held = false)
    (g' : FLG2 × X) (hg' : g'.1.phA = .holds) : ¬ P.inv (upd G t g') m := fun hi' => by
  obtain ⟨_, h, -⟩ := (hP.inv _ _).mp hi
  obtain ⟨_, h', -⟩ := (hP.inv _ _).mp hi'
  have e : ∀ g, T.A.pl (upd G t g) = upd (fun u => (G u).1.phA) t g.1.phA :=
    pl_upd (f := fun g => g.1.phA)
  have hw := h.w; have hw' := h'.w
  rw [e] at hw hw'
  have := WInv.not_held hw hw' hg
  rw [hg'] at this; cases this

/-- **A thread out of the inner lock cannot claim it** (module doc). -/
theorem not_holdsB (hP : T.Of P) (hi : P.inv (upd G t g) m) (hg : g.1.phB.held = false)
    (g' : FLG2 × X) (hg' : g'.1.phB = .holds) : ¬ P.inv (upd G t g') m := fun hi' => by
  obtain ⟨_, h, -⟩ := (hP.fits.2.inv _ _).mp hi
  obtain ⟨_, h', -⟩ := (hP.fits.2.inv _ _).mp hi'
  have e : ∀ g, T.B.pl (upd G t g) = upd (fun u => (G u).1.phB) t g.1.phB :=
    pl_upd (f := fun g => g.1.phB)
  have hw := h.w; have hw' := h'.w
  rw [e] at hw hw'
  have := WInv.not_held hw hw' hg
  rw [hg'] at this; cases this

end

/-! ## The wrong walks -/

section Walks

variable [StructSite] {Tgt : Type} (K : TwoLockCode Tgt) {G : ThreadId → Gh} {m : Mem}
  {t : ThreadId} {rp : Res} {d : Nat}

/-- `y += 1` under the lock at `p + o₁`, and the release of the one at `p + o₂`: `inner` at
`24 24`. -/
def innerAt (lk ul : Ptr → Io → ConcM Tgt Unit) (o₁ o₂ : Int) (F : Frame Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let pl ← callMC (ptrProject p (·.add o₁))
      let io ← Zig.load Io 8 p
      let _ ← callC (lk pl io)
      let py ← callMC (ptrProject p (·.add 28))
      let y ← Zig.load (BitVec 32) 4 py
      let y' ← Zig.add false y (1 : BitVec 32)
      Zig.store (α := BitVec 32) 4 py y'
      let pl ← callMC (ptrProject p (·.add o₂))
      let io ← Zig.load Io 8 p
      let _ ← callC (ul pl io)
      pure (F.ret ())) : CM Tgt F.σ F.E) default
  F.fin e

/-- The locks at `p + o₁` and `p + o₂`, nested, and nothing else: the lock order at `16 24`. -/
def nestAt (lk ul : Ptr → Io → ConcM Tgt Unit) (o₁ o₂ : Int) (F : Frame Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let p₁ ← callMC (ptrProject p (·.add o₁))
      let io ← Zig.load Io 8 p
      let _ ← callC (lk p₁ io)
      let p₂ ← callMC (ptrProject p (·.add o₂))
      let io ← Zig.load Io 8 p
      let _ ← callC (lk p₂ io)
      let p₂ ← callMC (ptrProject p (·.add o₂))
      let io ← Zig.load Io 8 p
      let _ ← callC (ul p₂ io)
      let p₁ ← callMC (ptrProject p (·.add o₁))
      let io ← Zig.load Io 8 p
      let _ ← callC (ul p₁ io)
      pure (F.ret ())) : CM Tgt F.σ F.E) default
  F.fin e

/-- The right `inner` walks, with both locks' rules (the control of the next two). -/
theorem inner_control (hgv : K.P.Gives (K.M.env ⟨⟩)) (hp : rp.Plain)
    (hi : K.P.inv (upd G t (gO rp (.work 1 1))) m) (hc : m.current = t) :
    K.P.WP t (innerAt K.M.lock K.M.unlock 24 24 K.Fi sPtr) (fun _ G' m' _ => m'.current = t ∧
      K.P.inv (upd G' t (gO rp (.work 1 2))) m') G m d := by
  rw [innerAt]
  fsym [WP.liftMem_pure (projI (hc := K.hM) (wOf := K.wOf) _ _) rfl,
    wp_io (hc := K.hM) (wOf := K.wOf),
    (isP (hc := K.hM) (wOf := K.wOf)).lockA_wp K.M rfl rfl hp _ hgv,
    (isP (hc := K.hM) (wOf := K.wOf)).lockB_wp K.M rfl rfl hp _ hgv,
    (isP (hc := K.hM) (wOf := K.wOf)).unlockB_wp K.M rfl rfl hp _ hgv,
    (isP (hc := K.hM) (wOf := K.wOf)).unlockA_wp K.M rfl rfl hp _ hgv,
    wp_loadX (hc := K.hM) (wOf := K.wOf), wp_loadY (hc := K.hM) (wOf := K.wOf),
    wp_storeX (hc := K.hM) (wOf := K.wOf), wp_storeY (hc := K.hM) (wOf := K.wOf), K.Fi.fin_ret]

/-- **The wrong release**: the holder of `b` unlocks `a`. The walk stops at that `unlock`. -/
example : True := by
  fail_if_success
    have (hgv : K.P.Gives (K.M.env ⟨⟩)) (hp : rp.Plain)
        (hi : K.P.inv (upd G t (gO rp (.work 1 1))) m) (hc : m.current = t) :
        K.P.WP t (innerAt K.M.lock K.M.unlock 24 16 K.Fi sPtr) (fun _ G' m' _ =>
        m'.current = t ∧ K.P.inv (upd G' t (gO rp (.work 1 2))) m') G m d := by
      rw [innerAt]
      fsym [WP.liftMem_pure (projI (hc := K.hM) (wOf := K.wOf) _ _) rfl,
        wp_io (hc := K.hM) (wOf := K.wOf),
        (isP (hc := K.hM) (wOf := K.wOf)).lockA_wp K.M rfl rfl hp _ hgv,
        (isP (hc := K.hM) (wOf := K.wOf)).lockB_wp K.M rfl rfl hp _ hgv,
        (isP (hc := K.hM) (wOf := K.wOf)).unlockB_wp K.M rfl rfl hp _ hgv,
        (isP (hc := K.hM) (wOf := K.wOf)).unlockA_wp K.M rfl rfl hp _ hgv,
        wp_loadX (hc := K.hM) (wOf := K.wOf), wp_loadY (hc := K.hM) (wOf := K.wOf),
        wp_storeX (hc := K.hM) (wOf := K.wOf), wp_storeY (hc := K.hM) (wOf := K.wOf),
        K.Fi.fin_ret]
  trivial

/-- **The other lock's resource**: `y`, which `b` protects, under `a`. The walk stops at the load
of `y`. -/
example : True := by
  fail_if_success
    have (hgv : K.P.Gives (K.M.env ⟨⟩)) (hp : rp.Plain)
        (hi : K.P.inv (upd G t (gO rp (.work 1 1))) m) (hc : m.current = t) :
        K.P.WP t (innerAt K.M.lock K.M.unlock 16 16 K.Fi sPtr) (fun _ G' m' _ =>
        m'.current = t ∧ K.P.inv (upd G' t (gO rp (.work 1 2))) m') G m d := by
      rw [innerAt]
      fsym [WP.liftMem_pure (projI (hc := K.hM) (wOf := K.wOf) _ _) rfl,
        wp_io (hc := K.hM) (wOf := K.wOf),
        (isP (hc := K.hM) (wOf := K.wOf)).lockA_wp K.M rfl rfl hp _ hgv,
        (isP (hc := K.hM) (wOf := K.wOf)).lockB_wp K.M rfl rfl hp _ hgv,
        (isP (hc := K.hM) (wOf := K.wOf)).unlockB_wp K.M rfl rfl hp _ hgv,
        (isP (hc := K.hM) (wOf := K.wOf)).unlockA_wp K.M rfl rfl hp _ hgv,
        wp_loadX (hc := K.hM) (wOf := K.wOf), wp_loadY (hc := K.hM) (wOf := K.wOf),
        wp_storeX (hc := K.hM) (wOf := K.wOf), wp_storeY (hc := K.hM) (wOf := K.wOf),
        K.Fi.fin_ret]
  trivial

/-- The lock order walks: `b` nested in `a` (the control of the next one). -/
theorem nest_control (hgv : K.P.Gives (K.M.env ⟨⟩)) (hp : rp.Plain)
    (hi : K.P.inv (upd G t (gO rp (.work 1 1))) m) (hc : m.current = t) :
    K.P.WP t (nestAt K.M.lock K.M.unlock 16 24 K.Fi sPtr) (fun _ G' m' _ => m'.current = t ∧
      K.P.inv (upd G' t (gO rp (.work 1 1))) m') G m d := by
  rw [nestAt]
  fsym [WP.liftMem_pure (projI (hc := K.hM) (wOf := K.wOf) _ _) rfl,
    wp_io (hc := K.hM) (wOf := K.wOf),
    (isP (hc := K.hM) (wOf := K.wOf)).lockA_wp K.M rfl rfl hp _ hgv,
    (isP (hc := K.hM) (wOf := K.wOf)).lockB_wp K.M rfl rfl hp _ hgv,
    (isP (hc := K.hM) (wOf := K.wOf)).unlockB_wp K.M rfl rfl hp _ hgv,
    (isP (hc := K.hM) (wOf := K.wOf)).unlockA_wp K.M rfl rfl hp _ hgv, K.Fi.fin_ret]

/-- **The inverted lock order**: `a` nested in `b`. The walk stops at the `lock` of `a`. -/
example : True := by
  fail_if_success
    have (hgv : K.P.Gives (K.M.env ⟨⟩)) (hp : rp.Plain)
        (hi : K.P.inv (upd G t (gO rp (.work 1 1))) m) (hc : m.current = t) :
        K.P.WP t (nestAt K.M.lock K.M.unlock 24 16 K.Fi sPtr) (fun _ G' m' _ =>
        m'.current = t ∧ K.P.inv (upd G' t (gO rp (.work 1 1))) m') G m d := by
      rw [nestAt]
      fsym [WP.liftMem_pure (projI (hc := K.hM) (wOf := K.wOf) _ _) rfl,
        wp_io (hc := K.hM) (wOf := K.wOf),
        (isP (hc := K.hM) (wOf := K.wOf)).lockA_wp K.M rfl rfl hp _ hgv,
        (isP (hc := K.hM) (wOf := K.wOf)).lockB_wp K.M rfl rfl hp _ hgv,
        (isP (hc := K.hM) (wOf := K.wOf)).unlockB_wp K.M rfl rfl hp _ hgv,
        (isP (hc := K.hM) (wOf := K.wOf)).unlockA_wp K.M rfl rfl hp _ hgv, K.Fi.fin_ret]
  trivial

end Walks

end TwoLocksClient
end Zig
