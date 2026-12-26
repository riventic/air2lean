import ThreadRwLock.Client

/-!
# Clients that break the lock's protocol have no proof (check.sh)

`readBare_wp` and `readLeaky_wp` claim for `readBare` and `readLeaky`, over every lock that meets the
contract, what the client proof shows for `readShared` (`RwReadCode.At.readShared_wp`): from outside the lock
and back, the protocol kept. Both must fail:

* `readBare` loads `n` before it takes the lock. `n` is then the lock's, so no rule admits the load.
* `readLeaky` returns without `unlockShared`. It still has its share (`readLeaky_holds`), and the one open
  goal is that it is back outside the lock.

`readBare_code` and `readLeaky_code` say that the claims are about the program's code. Both claims are false:
`Runs.lean`, `bare_race` and `leaky_deadlock`.
-/

namespace ThreadRwLock.Client

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.RwRead Zig.Os Counted

variable {σ E : Type} [Inhabited σ] (K : RwReadCode Tgt) (ret : BitVec 32 → E)
  (fin : E → ConcM Tgt (BitVec 32)) (p : Ptr)

/-- `readBare` in normal form: the load of `n`, then the lock and the unlock. -/
def bareOf (so : Nat) : ConcM Tgt (BitVec 32) := do
  let e ← StateT.run' ((do
      let pn ← callMC (ptrProject p (·.add ((so + 40 : Nat) : Int)))
      let v ← Zig.load (BitVec 32) 4 pn
      let pl ← callMC (objPtr so p)
      let _ ← callC (K.Lk.lockShared pl ⟨⟩)
      let pl ← callMC (objPtr so p)
      let _ ← callC (K.Lk.unlockShared pl ⟨⟩)
      pure (ret v)) : CM Tgt σ E) default
  fin e

/-- `readLeaky` in normal form: the lock and the load of `n`. -/
def leakyOf (so : Nat) : ConcM Tgt (BitVec 32) := do
  let e ← StateT.run' ((do
      let pl ← callMC (objPtr so p)
      let _ ← callC (K.Lk.lockShared pl ⟨⟩)
      let pn ← callMC (ptrProject p (·.add ((so + 40 : Nat) : Int)))
      let v ← Zig.load (BitVec 32) 4 pn
      pure (ret v)) : CM Tgt σ E) default
  fin e

theorem readBare_code [HasEnv] : readBare p =
    bareOf (σ := readBareLocals) rwCode readBareExit.ret (fun | .ret v => pure v) p 0 := by
  simp only [readBare, bareOf, pure_bind]; rfl

theorem readLeaky_code [HasEnv] : readLeaky p =
    leakyOf (σ := readLeakyLocals) rwCode readLeakyExit.ret (fun | .ret v => pure v) p 0 := by
  simp only [readLeaky, leakyOf, pure_bind]; rfl

/-- Thread `t` is at `rd`: it holds the lock shared, with a share next to its part `rp`. -/
def Holding [Site] (K : RwReadCode Tgt) (rp : Res) (t : ThreadId) (y : Ph) (G : ThreadId → Gh) (m : Mem) :
    Prop :=
  ∃ q H, (proto K.wOf).inv (upd G t (gR (rsum rp (shareRes H q)) q H y)) m

theorem Holding.intro [Site] {K : RwReadCode Tgt} {rp : Res} {t : ThreadId} {y : Ph} {G : ThreadId → Gh}
    {m : Mem} {q : Frac} {H : FHeap}
    (hi : (proto K.wOf).inv (upd G t (gR (rsum rp (shareRes H q)) q H y)) m) : Holding K rp t y G m :=
  ⟨q, H, hi⟩

variable {K} {ret fin} [Site] (hS : K.At) (hfin : ∀ v, fin (ret v) = pure v) (rp : Res) (hp : rp.Plain)
  (t : ThreadId) (y : Ph) (G : ThreadId → Gh) (m : Mem) (d : Nat)
  (hi : (proto K.wOf).inv (upd G t (gO rp y)) m) (hc : m.current = t)

include hS hfin hp hi hc

theorem readBare_wp : (proto K.wOf).WP t (bareOf (σ := σ) K ret fin cPtr Site.so) (fun _ G' m' _ =>
    m'.current = t ∧ (proto K.wOf).inv (upd G' t (gO rp y)) m') G m d := by
  rw [bareOf]
  fsym [WP.liftMem_pure (projI (wOf := K.wOf) _ _) rfl,
    WP.liftMem_pure (objI (wOf := K.wOf) _) rfl,
    wp_lockShared (wOf := K.wOf) K.Lk hS.c_eq hS.gives rfl _ hp,
    wp_loadShare (wOf := K.wOf),
    wp_unlockShared (wOf := K.wOf) K.Lk hS.c_eq hS.gives rfl _ hp, hfin]

/-- What holds at the end of `readLeaky`: the thread is at `rd`, with its share. -/
theorem readLeaky_holds : (proto K.wOf).WP t (leakyOf (σ := σ) K ret fin cPtr Site.so)
    (fun _ G' m' _ => m'.current = t ∧ Holding K rp t y G' m') G m d := by
  rw [leakyOf]
  fsym [WP.liftMem_pure (projI (wOf := K.wOf) _ _) rfl,
    WP.liftMem_pure (objI (wOf := K.wOf) _) rfl,
    wp_lockShared (wOf := K.wOf) K.Lk hS.c_eq hS.gives rfl _ hp,
    wp_loadShare (wOf := K.wOf), Holding.intro, hfin]

theorem readLeaky_wp : (proto K.wOf).WP t (leakyOf (σ := σ) K ret fin cPtr Site.so) (fun _ G' m' _ =>
    m'.current = t ∧ (proto K.wOf).inv (upd G' t (gO rp y)) m') G m d := by
  refine WP.mono (fun _ G' m' d' h => ?_) (readLeaky_holds hS hfin rp hp t y G m d hi hc)
  obtain ⟨hc', q, H, hi'⟩ := h
  refine ⟨hc', ?_⟩

end ThreadRwLock.Client
