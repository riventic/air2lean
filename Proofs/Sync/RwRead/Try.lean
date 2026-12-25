import Proofs.Sync.RwRead.Code
import ZigLean.Sep.Std.ThreadRwLock

/-!
# A client of `tryLockShared`, once for every translation and every implementation

`rwLockTryRead` is `rwLockRead` with a first read that does not wait: `tryRead` takes the shared
lock by `tryLockShared` and gives no value when it is refused, and the `main` goes on with 3 then.
The code structure `RwTryCode` is `RwReadCode` with the two functions, over `Thread.RwLock`'s code
with `tryLockShared` (`ThreadRwLockTryCode`), whose rule it uses. The result is `10 * first + 2`
with `first` at most 3, and no run gives an error: the read under the tried lock is no race, and the
refusal leaves the reader out of the lock (`try_spec`, `try_safe`).
-/

namespace Zig
namespace RwRead

open Conc Conc.Proto Zig Zig.FAssn Counted

/-- `rwLockTryRead`'s post: the first read gave `k ≤ 2`, or 3 for none; the last read 2. -/
def QTry : Except ErrName (BitVec 32) → (ThreadId → Gh) → Mem → Nat → Prop :=
  fun v _ m _ => (∃ k : Nat, k ≤ 3 ∧ v = .ok (BitVec.ofNat 32 (10 * k + 2))) ∧ joinedAll 0 m

/-- `rwLockTryRead`'s post from the value of its result, after a first read of `k`. -/
theorem QTry.of_toNat {r : BitVec 32} {k : Nat} {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hr : r.toNat = 10 * k + 2) (hk : k ≤ 2) (hj : joinedAll 0 m) : QTry (.ok r) G m d :=
  ⟨⟨k, by omega, by rw [← hr]; simp⟩, hj⟩

/-- `rwLockTryRead`'s post from the value of its result, after a refusal. -/
theorem QTry.of_refused {r : BitVec 32} {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (hr : r.toNat = 32) (hj : joinedAll 0 m) : QTry (.ok r) G m d :=
  ⟨⟨3, by omega, by rw [show r = 32 from BitVec.eq_of_toNat_eq hr]; rfl⟩, hj⟩

/-- `rwLockTryRead` gives 2, 12, 22 or 32. -/
theorem QTry.result {v : Except ErrName (BitVec 32)} {G : ThreadId → Gh} {m : Mem} {d : Nat}
    (h : QTry v G m d) : v = .ok 2 ∨ v = .ok 12 ∨ v = .ok 22 ∨ v = .ok 32 := by
  obtain ⟨⟨k, hk, rfl⟩, -⟩ := h
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))

/-- **`tryLockShared`** of a thread at the place `y` (`ThreadRwLockTryCode.tryLockShared_wp`): it is a
reader (`Shared`), or it is where it was. -/
theorem wp_tryLockShared [Site] {Tgt : Type} {wOf : Tgt → Option Ptr}
    (I : ThreadRwLockTryCode Tgt) (hIc : I.M.c = Site.c)
    (hgv : (proto wOf).Gives (I.env ⟨⟩)) {p : Ptr} (hp : p = cPtr.add (Site.so : Int))
    (t : ThreadId) {y : Ph} {rp : Res} (hpl : rp.Plain) (io : Io)
    (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hi : (proto wOf).inv (upd G t (gO rp y)) m) :
    (proto wOf).WP t (I.tryLockShared p io) (fun r G' m' d' => d' < d ∧ m'.current = t ∧
      ((r = true ∧ Shared wOf t y rp G' m') ∨
       (r = false ∧ (proto wOf).inv (upd G' t (gO rp y)) m'))) G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc', h⟩ => ⟨hd, hc', h.imp_left
      fun ⟨he, _, _, hq, hR, hi'⟩ => ⟨he, .of_rd hq hR hi'⟩⟩)
    (I.tryLockShared_wp (fits (wOf := wOf)) rfl hIc.symm hIc.symm (hp.trans pW) t (gO rp y)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ trivial ⟨rfl, .inl rfl⟩ hpl.unmetered
      (fun _ _ hi _ => nrd_room hi) io hgv G m d hi)

namespace RwTryCode

variable {Tgt σ E : Type}

/-- `tryRead` in normal form: `tryLockShared`; refused, it returns no value; else the load of `n` and
the shared unlock. -/
def tryReadOf [Inhabited σ] (so : Nat) (tryLockShared : Ptr → Io → ConcM Tgt Bool)
    (unlockShared : Ptr → Io → ConcM Tgt Unit) (ret : Option (BitVec 32) → E)
    (fin : E → ConcM Tgt (Option (BitVec 32))) (p : Ptr) : ConcM Tgt (Option (BitVec 32)) := do
  let e ← StateT.run' ((do
      let pl ← callMC (objPtr so p)
      let io ← callMC (ioOf so p)
      let b ← callC (tryLockShared pl io)
      if !b then pure (ret none)
      else (do
        let pn ← callMC (ptrProject p (·.add ((so + 40 : Nat) : Int)))
        let v ← Zig.load (BitVec 32) 4 pn
        let pl ← callMC (objPtr so p)
        let io ← callMC (ioOf so p)
        let _ ← callC (unlockShared pl io)
        pure (ret (some v)))) : CM Tgt σ E) default
  fin e

/-- `rwLockTryRead`'s `main` after its first read `a`: the join, the read after it. -/
def tryEndOf (readShared : Ptr → ConcM Tgt (BitVec 32)) (ret : Except ErrName (BitVec 32) → E)
    (p : Ptr) (tid : ThreadId) (a : BitVec 32) : CM Tgt σ E := do
  let _ ← joinC tid
  let x ← Zig.mul false (10 : BitVec 32) a
  let b ← callC (readShared p)
  let y ← Zig.add false x b
  pure (ret (.ok y))

/-- `rwLockTryRead`'s `main` after its spawn, in normal form: `tryRead` while the writer runs, 3 when
it is refused, then `tryEndOf`. -/
def tryTailOf (tryRead : Ptr → ConcM Tgt (Option (BitVec 32)))
    (readShared : Ptr → ConcM Tgt (BitVec 32)) (ret : Except ErrName (BitVec 32) → E) (_ : Io)
    (p : Ptr) (tid : ThreadId) : CM Tgt σ E := do
  let a ← callC (tryRead p)
  if a.isSome then (do
    let v ← Zig.optPayload a
    tryEndOf readShared ret p tid v)
  else tryEndOf readShared ret p tid 3

end RwTryCode

/-- The code of `rwLockTryRead` in a program's generated code, next to `rwLockRead`'s (module
doc). -/
structure RwTryCode (Tgt : Type) extends RwReadCode Tgt where
  /-- The lock with its `tryLockShared`. -/
  LT : ThreadRwLockTryCode Tgt
  hLT : LT.impl = Lk := by rfl
  /-- `tryRead`: its locals and exit, the generated match on its exit. -/
  σt : Type
  [inht : Inhabited σt]
  Et : Type
  tret : Option (BitVec 32) → Et
  tfin : Et → ConcM Tgt (Option (BitVec 32))
  tfin_ret : ∀ v, tfin (tret v) = pure v := by intros; rfl
  tryRead : Ptr → ConcM Tgt (Option (BitVec 32))
  tryRead_eq : ∀ p, tryRead p =
    RwTryCode.tryReadOf (σ := σt) so LT.tryLockShared Lk.unlockShared tret tfin p
  T : Counted.Main Tgt (so + 48) so ((so + 40 : Nat) : Int) 8 sw zL
    (RwTryCode.tryTailOf tryRead readShared)

namespace RwTryCode

attribute [instance] RwTryCode.inht

variable {Tgt : Type} {K : RwTryCode Tgt} [Site]

/-- **`tryRead`** by `main` while the writer runs: no value, or 0, 1 or 2; `main` is where it
was. -/
theorem tryRead_run (hS : K.toRwReadCode.At) (rp : Res) (hp : rp.Plain)
    (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hi : (proto K.wOf).inv (upd G 0 (gO rp .run)) m) (hc : m.current = 0) :
    (proto K.wOf).WP 0 (K.tryRead cPtr) (fun v G' m' _ => m'.current = 0 ∧
      (v = none ∨ ∃ x : BitVec 32, v = some x ∧ x.toNat ≤ 2) ∧
      (proto K.wOf).inv (upd G' 0 (gO rp .run)) m') G m d := by
  have hLc : K.LT.M.c = Site.c := (congrArg RwLockImpl.c K.hLT).trans hS.c_eq
  have hgv : (proto K.wOf).Gives (K.LT.env ⟨⟩) := by
    rw [show K.LT.env = K.Lk.env from congrArg RwLockImpl.env K.hLT]; exact hS.gives
  rw [K.tryRead_eq, tryReadOf, ← hS.so_eq]
  fsym [WP.liftMem_pure (projI (wOf := K.wOf) _ _) rfl,
    WP.liftMem_pure (objI (wOf := K.wOf) _) rfl,
    wp_ioAt (wOf := K.wOf) (gO_live _ _), wp_ioAt (wOf := K.wOf) (gR_live _ _ _ _),
    wp_tryLockShared (wOf := K.wOf) K.LT hLc hgv rfl _ hp,
    wp_loadShare (wOf := K.wOf), Thr.cnt_toNat_le,
    wp_unlockShared (wOf := K.wOf) K.Lk hS.c_eq hS.gives rfl _ hp, K.tfin_ret]

/-- **`rwLockTryRead`'s `main`**: as `At.read_wp`, with `tryRead` first. -/
theorem try_wp (hS : K.toRwReadCode.At) {σ₀ : Placement}
    {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
    (hgs : gs.length = StructSite.b) (hE : (Mem.ofGlobals σ₀ gs).Knows StructSite.env) {m₀ : Mem}
    (hm₀ : m₀ = Mem.ofGlobals σ₀ gs) (io : Io) (d : Nat) :
    (proto K.wOf).WP 0 (K.T.main io) QTry G0 { m₀ with current := 0 } d := by
  cases io
  obtain ⟨rG, hrG, ho, hpl, hth, hat, hq, hb⟩ := FOwned.start_globals hfit hE hm₀
  rw [hgs] at hb
  clear hm₀ hE
  have hzL := K.zL_size
  have hzB := K.zL_bytes
  rw [← hS.so_eq] at hzL hzB
  rcases Site.so_ok with h | h <;> rw [h] at hzL hzB <;>
  rw [K.T.main_eq_at (by rw [← hS.so_eq, h]) (hS.so_eq.symm.trans h) (by rw [← hS.so_eq, h]) rfl,
    Counted.mainOf] <;>
  fsym [FTriple.allocStack', inv_start (wOf := K.wOf) h (hrG := hrG), inv_spawn (wOf := K.wOf),
    tryRead_run hS, inv_joins (wOf := K.wOf), wp_join (wOf := K.wOf), WP.liftMem_mul,
    hS.readShared_done, freeable_done (wOf := K.wOf), joined_free (wOf := K.wOf), QTry.of_toNat,
    QTry.of_refused, K.hsw, K.T.c_init, hzB, K.T.fin_ret, tryTailOf, tryEndOf, hb]

section Results

omit [Site]

variable (K) (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} (io : Io) {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  (hE : (Mem.ofGlobals σ₀ gs).Knows (K.Lk.env ⟨⟩))

include henv hfit hE

/-- **`rwLockTryRead` gives 2, 12, 22 or 32 under every schedule** (every oracle `o`, every `fuel`):
the first read sees 0, 1 or 2 increments or is refused, the read after the join sees both. -/
theorem try_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.T.main io) (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 2 ∨ v = .ok 12 ∨ v = .ok 22 ∨ v = .ok 32 := by
  letI := K.site gs.length
  obtain ⟨_, _, hq⟩ := (proto K.wOf).run_sound env (Proto.of_available henv) K.dispatch G0
    (RwReadCode.At.dispatch_wp ⟨rfl, K.hLk, gives⟩) (fun _ _ _ _ _ hq => hq.2)
    (by rw [Mem.ofGlobals_threads]; rfl) (try_wp ⟨rfl, K.hLk, gives⟩ hfit rfl hE rfl io) h
  exact QTry.result hq

/-- **No run of `rwLockTryRead` gives an error**: no data race on `n`, no deadlock, no panic. -/
theorem try_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o (K.T.main io) (Mem.ofGlobals σ₀ gs)).run ≠
      some (.error e) :=
  letI := K.site gs.length
  (proto K.wOf).run_safe env (Proto.of_available henv) K.dispatch G0 rfl
    (RwReadCode.At.dispatch_wp ⟨rfl, K.hLk, gives⟩) (fun _ _ _ _ hq => hq.2)
    (by rw [Mem.ofGlobals_threads]; rfl) (try_wp ⟨rfl, K.hLk, gives⟩ hfit rfl hE rfl io)

end Results

end RwTryCode

end RwRead
end Zig
