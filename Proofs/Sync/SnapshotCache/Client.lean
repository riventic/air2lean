import ZigLean
import ZigLean.Sep.Sync.Mutex
import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Thread.WPSteps
import ZigLean.Sep.Sync.LockSteps
import ZigLean.Conc.RunResult
import ZigLean.Sep.Sync.StructRest

/-!
# A snapshot cache against the mutex contract (C14 client)

A model client written in Lean (it is not a Zig export): the cache is a block with a mutex word
(bytes 0..4) and two `u32` fields `a` (4..8) and `b` (8..12), with the invariant `a + b = 10`.
A writer thread does two updates `a += 1; b -= 1`, each under the mutex; between its two stores
the invariant is broken. `main` takes the mutex once, reads `a` and `b`, releases it, joins the
writer and returns `a + b`. The result is 10 under every schedule (`cache_spec`) and no schedule
gives an error (`cache_safe`): the reader always sees a consistent snapshot, never the half-done
update.

The client code takes the lock operations as parameters (`lk`, `ul`) and the translation's spawn
targets as parameters too: `wk p` is the target that runs the writer on `p`, `wkOf` reads `p` back
from a target (`hwk : ∀ p, wkOf (wk p) = some p`). Its proof is in the full-state concurrent
separation logic (`docs/sep-threads.md`) and holds for **every mutex implementation** with the
contended value 2 (`mi : MutexImpl Tgt`, `mi.c = 2`) and every translation's spawn targets: it uses
only the contract's two rules (`MutexImpl.lock_wp`, `unlock_wp`) and never unfolds an
implementation. This module imports no translation; the results (`run_spec`, `run_safe`) are
stated once, from a start memory whose globals hold the mutex's environment (no globals for a mutex
that asks for nothing). The instances give a translation's spawn target
and its translated `Io.Mutex`: `Proofs/Sync/SnapshotCache.lean` (the public translation,
`Sync.ioMutex`) and `Proofs/Sync/SnapshotCacheCases.lean` (the golden cases' translations).

- **The lock** (`L`, `FLock.prod`): the mutex owns `a` and `b`; `R`: `a = k (+1 while
  mid-update)`, `b = 10 - k`, with `k` the writer's finished updates. It depends only on the
  writer's ghost place.
- **Mid-update** (`U.mid`): a thread in the middle of an update holds the mutex, and such a
  thread runs no lock code (`ok`, `FLock.Fits.ofLock`). So the holder `main` sees `mid = false`.
- **Ownership transfer**: `lock` moves the cache's fields into the holder's resource, `unlock`
  moves them back (the contract); `main` frees the block only after the join. The block's full
  extent is in the protocol's rest (`U.rest`, `st.IoRest`: the library's struct on the stack,
  `StructLo`, with no `io` prefix and no words in the rest), which pins the block for every
  thread (`StructLo.blk_ofG`).
- **The writer's update** (`update_spec`) and `main`'s snapshot are walked by `fsym`, with the
  contract's rules and the lock holder's step (`FLock.Fits.wp_hold`) at the holder's places;
  the protocol supplies `U_hold` and the shape at the next place (`shape_mid`, `shape_done`).

Scope: one reader, one writer, two updates; no fairness, no termination claim (partial
correctness and strict safety under every schedule of the model).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace Zig.SnapshotCache

/-! ## The code -/

section Code

variable {Tgt : Type} (wk : Ptr → Tgt) (wkOf : Tgt → Option Ptr) (lk ul : Ptr → Io → ConcM Tgt Unit)

/-- One update of the cache under the mutex at `p`: `a += 1`, then `b -= 1`. -/
def update (p : Ptr) : CM Tgt Unit Unit := do
  callC (lk p ⟨⟩)
  let a ← Zig.load (BitVec 32) 4 (p.add 4)
  Zig.store (α := BitVec 32) 4 (p.add 4) (a + 1)
  let b ← Zig.load (BitVec 32) 4 (p.add 8)
  Zig.store (α := BitVec 32) 4 (p.add 8) (b - 1)
  callC (ul p ⟨⟩)

/-- The writer: two updates. -/
def writer (p : Ptr) : ConcM Tgt Unit :=
  (do update lk ul p; update lk ul p : CM Tgt Unit Unit).run' ()

/-- The spawn targets: the writer's target (`wkOf`) runs the writer. -/
def dispatch (tgt : Tgt) : ConcM Tgt Unit :=
  match wkOf tgt with
  | some p => writer lk ul p
  | none => pure ()

/-- `main`: build the cache (`a = 0`, `b = 10`), spawn the writer, read a snapshot under the
mutex, join, free, and return `a + b`. -/
def cacheMain (io : Io) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 12 4
  let e ← ((do
    Zig.store (α := BitVec 32) 4 (s1.add 0) 0
    Zig.store (α := BitVec 32) 4 (s1.add 4) 0
    Zig.store (α := BitVec 32) 4 (s1.add 8) 10
    let t ← Zig.spawnC (wk s1)
    match t with
    | .error e => pure (.error e)
    | .ok tid => do
      callC (lk s1 io)
      let x ← Zig.load (BitVec 32) 4 (s1.add 4)
      let y ← Zig.load (BitVec 32) 4 (s1.add 8)
      callC (ul s1 io)
      Zig.joinC tid
      pure (.ok (x + y))) : CM Tgt Unit (Except ErrName (BitVec 32))).run' ()
  Zig.free s1
  pure e

end Code

/-! ## The protocol -/

/-- Where a thread is, outside the lock's code. -/
inductive Ph where
  | none
  /-- `main` before its spawn. -/
  | pre
  /-- `main` after its spawn, before its join. -/
  | run
  /-- `main` at its join. -/
  | joins
  /-- The writer after `k` updates; `mid`: it stored `a` of the next update, not yet `b`. -/
  | wk (k : Nat) (mid : Bool)
  /-- The writer has ended. -/
  | fin

/-- The writer's joiner while `main` is there: `main` from its join call on. -/
def Ph.joiner : Ph → Option ThreadId
  | .joins => some 0
  | _ => Option.none

/-- The writer's finished updates. -/
def Ph.cnt : Ph → Nat
  | .wk k _ => k
  | .fin => 2
  | _ => 0

/-- In the middle of an update. -/
def Ph.mid : Ph → Bool
  | .wk _ b => b
  | _ => false

abbrev Gh := FLG × Ph

/-- The value of `a`. -/
def aVal (x : Ph) : Nat := x.cnt + if x.mid then 1 else 0

/-- Only a thread that is not in the middle of an update runs the lock's code. -/
def ok (g : Gh) : Prop := g.2.mid = false

/-- The threads: `main` alone before its spawn; then `main` and the writer. -/
def Shape (X : ThreadId → Ph) (m : Mem) : Prop :=
  m.threads[0]? = some { spawner := 0, joined := true } ∧
  ((m.threads.size = 1 ∧ X 0 = .pre ∧ ∀ u, 1 ≤ u → X u = .none) ∨
   (m.threads.size = 2 ∧ m.threads[1]? = some { spawner := 0, joined := false, joiner := (X 0).joiner } ∧
    (X 0 = .run ∨ X 0 = .joins) ∧
    (X 1 = .fin ∨ ∃ k ≤ 2, ∃ b, X 1 = .wk k b ∧ (b = true → k < 2)) ∧
    ∀ u, 2 ≤ u → X u = .none))

/-- `main`'s post: the result. -/
def QM : Except ErrName (BitVec 32) → (ThreadId → Gh) → Mem → Nat → Prop :=
  fun v _ m _ => v = .ok 10 ∧ allConsumed m

variable [StructSite]

/-- The lock's resource: `a = k (+1 mid-update)`, `b = 10 - k`, `k` the writer's updates. -/
def R (X : ThreadId → Ph) : FAssn :=
  up (pts (sPtr.add 4) 4 (BitVec.ofNat 32 (aVal (X 1)))) ⋆
    up (pts (sPtr.add 8) 4 (BitVec.ofNat 32 (10 - (X 1).cnt)))

/-- The mutex: bytes 0..4 of the cache. It owns `a` and `b`. -/
abbrev L : FLock Gh := FLock.prod StructSite.b 0 R

/-- The cache as a struct on the stack (`sPtr`): 12 bytes, align 4, no `io` prefix and no words in
the protocol's rest, which is the extent and the globals (`StructLo`). -/
def st : StructLo where
  size := 12
  align := 4
  io := 0
  b := StructSite.b
  env := StructSite.env
  W _ := False
  dec _ := instDecidableFalse
  w_in _ h := h.elim

/-- The rest of the invariant; the protocol's rest `rX` is the cache's full extent and the
program's globals. -/
structure U (G : ThreadId → Gh) (rX : Res) (m : Mem) : Prop where
  shape : Shape (fun u => (G u).2) m
  rest : st.IoRest rX
  mid : ∀ u, (G u).2.mid = true → (G u).1.ph = .holds

/-- The protocol, in strict mode: the writer starts with a plain part; `wkOf` reads the writer's
argument from a spawn target. -/
def proto {Tgt : Type} (wkOf : Tgt → Option Ptr) : Proto Tgt Gh where
  inv G m := ∃ rX, L.Inv G rX m ∧ U G rX m
  init tgt g := wkOf tgt = some sPtr ∧ ∃ rp, plain rp ∧ g = (⟨.out, rp, rnil⟩, .wk 0 false)
  fin g := g.1.ph = .gone ∧ g.2 = .fin
  strict := true
  joins g := g.1.ph = .out ∧ g.2 = .joins

/-- **The protocol gives the mutex's environment**, from the globals in its rest. -/
theorem gives {Tgt : Type} {wkOf : Tgt → Option Ptr} : (proto wkOf).Gives StructSite.env :=
  fun _ _ ⟨_, hi, hu⟩ => hu.rest.knows hi

/-! ## The protocol has the lock -/

theorem stable (G : ThreadId → Gh) (rX : Res) (m m' : Mem) (t : ThreadId) (p : LPh) (h : Res)
    (hok : ok (G t)) (_ : (L.ph (G t)).next p = true) (_ : L.Inv G rX m) (hu : U G rX m)
    (hs : L.Step t m m')
    (_ : L.ph (G t) = .holds → p ≠ .holds → L.Before m' (m.clocks[t]!))
    (_ : L.Transfer G rX m m' t p h) : U (upd G t (L.set (G t) p h)) rX m' := by
  obtain ⟨hsh, hrest, hmid⟩ := hu
  refine ⟨?_, hrest, fun u hu' => ?_⟩
  · rw [FLock.snd_set]; unfold Shape at hsh ⊢; rw [hs.threads]; exact hsh
  · by_cases e : u = t
    · subst e
      rw [upd_self] at hu'
      exact absurd hu' (by change (G u).2.mid ≠ true; rw [show (G u).2.mid = false from hok]; decide)
    · rw [upd_ne _ _ e] at hu' ⊢; exact hmid u hu'

/-- Caller ghost fragments are owned by `Zig.Inv`; changing them leaves the cache observations
and the requirement that a mid-update thread holds the mutex unchanged. -/
theorem U_part {G : ThreadId → Gh} {rX : Res} {m : Mem} {t : ThreadId} {r : Res}
    (hu : U G rX m) : U (upd G t (L.setPart (G t) r)) rX m := by
  have hx : (fun u => (upd G t (L.setPart (G t) r) u).2) = fun u => (G u).2 := by
    rw [upd_snd]; exact upd_same _ _
  refine ⟨by rw [hx]; exact hu.shape, hu.rest, fun u hm => ?_⟩
  by_cases e : u = t
  · subst e; rw [upd_self] at hm ⊢; exact hu.mid u hm
  · rw [upd_ne _ _ e] at hm ⊢; exact hu.mid u hm

/-- **A step on a thread's own part keeps `U`** (`FLock.PartStep`, `Fits.pstep`) at the same
rest: the threads stay (`U_part` at the new memory). -/
theorem partStable (t : ThreadId) (G : ThreadId → Gh) (rX : Res) (m : Mem)
    (G' : ThreadId → Gh) (m' : Mem) (hs : L.PartStep t G rX m G' m') (hu : U G rX m) :
    ∃ rX', Res.Sim rX' rX ∧ U G' rX' m' := by
  have hfs := hs.fstep
  obtain ⟨-, -, -, r, _, -, -, rfl, -⟩ := hs
  obtain ⟨hsh, hrest, hmid⟩ := U_part (t := t) (r := r) hu
  exact ⟨rX, .refl _, by unfold Shape at hsh ⊢; rw [hfs.threads]; exact hsh, hrest, hmid⟩

variable {Tgt : Type} {wkOf : Tgt → Option Ptr}

variable (wkOf) in
theorem fits : L.Fits (FPrim.empty Gh) (proto wkOf) U ok :=
  .ofLock (fun _ _ => Iff.rfl) (fun _ h => h.1) (fun _ h => h.1) (fun _ _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) stable (fun _ _ _ _ _ hu => ⟨hu.shape, hu.rest, hu.mid⟩) partStable
    (.of_R fun _ => .sep (.up _) (.up _))

instance : (proto wkOf).ErrnoStable := (fits wkOf).errnoStable

/-! ## The threads -/

omit [StructSite] in
theorem shape_wk {X : ThreadId → Ph} {m : Mem} {t k : Nat} {b : Bool} (h : Shape X m)
    (hx : X t = .wk k b) : t = 1 ∧ m.threads.size = 2 ∧ k ≤ 2 ∧ (b = true → k < 2) := by
  obtain ⟨-, ⟨-, h0, h1⟩ | ⟨hs, -, h0, h1, h2⟩⟩ := h
  · by_cases ht : t = 0
    · subst ht; rw [h0] at hx; cases hx
    · rw [h1 t (Nat.pos_of_ne_zero ht)] at hx; cases hx
  · have ht : t = 1 := by
      by_cases ht0 : t = 0
      · subst ht0; rcases h0 with h0 | h0 <;> rw [h0] at hx <;> cases hx
      · by_cases ht2 : 2 ≤ t
        · rw [h2 t ht2] at hx; cases hx
        · omega
    subst ht
    rcases h1 with h1 | ⟨k', hk, b', h1, hb⟩ <;> rw [h1] at hx <;> cases hx
    exact ⟨rfl, hs, hk, hb⟩

omit [StructSite] in
/-- The writer goes to `wk k' b'`, or to `fin`. -/
theorem shape_set {X : ThreadId → Ph} {m : Mem} {k : Nat} {b : Bool} (h : Shape X m)
    (hx : X 1 = .wk k b) (p : Ph)
    (hp : (∃ k' ≤ 2, ∃ b', p = .wk k' b' ∧ (b' = true → k' < 2)) ∨ p = .fin) :
    Shape (upd X 1 p) m := by
  obtain ⟨h00, ⟨-, -, h1⟩ | ⟨hs, hr, h0, -, h2⟩⟩ := h
  · rw [h1 1 (Nat.le_refl _)] at hx; cases hx
  refine ⟨h00, .inr ⟨hs, by rw [upd_ne _ _ (by decide)]; exact hr, ?_, ?_, fun u hu => ?_⟩⟩
  · rw [upd_ne _ _ (by decide)]; exact h0
  · rw [upd_self]
    rcases hp with ⟨k', hk, b', rfl, hb⟩ | rfl
    · exact .inr ⟨k', hk, b', rfl, hb⟩
    · exact .inl rfl
  · rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact h2 u hu

omit [StructSite] in
/-- `main` stays at `run`, or makes its join call (`run` to `joins`). -/
theorem shape_main {X : ThreadId → Ph} {m m' : Mem} (h : Shape X m) (hx : X 0 = .run ∨ X 0 = .joins)
    (p : Ph) (hp : p = .run ∨ p = .joins) (hj : JoinCall 1 (X 0).joiner p.joiner m m') :
    Shape (upd X 0 p) m' := by
  obtain ⟨h00, ⟨-, h0, -⟩ | ⟨hs, hr, -, h1, h2⟩⟩ := h
  · rw [h0] at hx; rcases hx with hx | hx <;> cases hx
  refine ⟨(hj.ne (by decide)).trans h00,
    .inr ⟨hj.size.trans hs, by rw [upd_self]; exact hj.row hr, ?_, ?_, fun u hu => ?_⟩⟩
  · rw [upd_self]; exact hp
  · rw [upd_ne _ _ (by decide)]; exact h1
  · rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact h2 u hu

/-- The lock's resource reads only the writer's `a` and `b`. -/
theorem R_congr {X Y : ThreadId → Ph} {r : Res} (ha : aVal (X 1) = aVal (Y 1))
    (hc : (X 1).cnt = (Y 1).cnt) (h : R Y r) : R X r := by
  unfold R; rw [ha, hc]; exact h

/-! ## The holder's steps on the cache -/

omit [StructSite] in
/-- A thread out of the lock's code at place `x`. -/
def gOut (rp : Res) (x : Ph) : Gh := (⟨.out, rp, rnil⟩, x)

omit [StructSite] in
/-- A thread that holds the mutex, at place `x`, with the cache's fields `rL`. -/
def gH (rp : Res) (x : Ph) (rL : Res) : Gh := (⟨.holds, rp, rL⟩, x)

/-! The ghost values of the lock's product (`rfl`), for the walks. -/
theorem set_out (rp : Res) (x : Ph) (rL : Res) : L.set (gOut rp x) .holds rL = gH rp x rL := rfl
theorem set_hold (rp : Res) (x : Ph) (rL : Res) : L.set (gH rp x rL) .out rnil = gOut rp x := rfl
theorem ph_out (rp : Res) (x : Ph) : L.ph (gOut rp x) = .out := rfl
theorem ph_hold (rp : Res) (x : Ph) (rL : Res) : L.ph (gH rp x rL) = .holds := rfl
omit [StructSite] in
theorem ok_out (rp : Res) (k : Nat) : ok (gOut rp (.wk k false)) := rfl
omit [StructSite] in
theorem ok_hold (rp : Res) (k : Nat) (rL : Res) : ok (gH rp (.wk k false) rL) := rfl

/-- A step of thread `t` that keeps the threads keeps `U`, with `t`'s new ghost value `g`
(mid-update only while it holds the mutex) and the shape `hsh`. -/
theorem U_step {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {t : ThreadId} {g : Gh}
    (hu : U G rX m) (hth : m'.threads = m.threads)
    (hmid : g.2.mid = true → g.1.ph = .holds) (hsh : Shape (upd (fun u => (G u).2) t g.2) m) :
    U (upd G t g) rX m' := by
  refine ⟨?_, hu.rest, fun u hu' => ?_⟩
  · rw [upd_snd]; unfold Shape at hsh ⊢; rw [hth]; exact hsh
  · by_cases e : u = t
    · subst e; rw [upd_self] at hu' ⊢; exact hmid hu'
    · rw [upd_ne _ _ e] at hu' ⊢; exact hu.mid u hu'

/-- The holder's step keeps `U` (the obligation of `FLock.Fits.wp_hold`): holding, the
shape at its new place `x₁`. -/
theorem U_hold {G : ThreadId → Gh} {t : ThreadId} {x₀ x₁ : Ph} {rp rL r rX : Res} {m m' : Mem}
    (hsh : Shape (upd (fun u => (G u).2) t x₁) m) (hu : U (upd G t (gH rp x₀ rL)) rX m)
    (hth : m'.threads = m.threads) : U (upd (upd G t (gH rp x₀ rL)) t (gH rp x₁ r)) rX m' :=
  U_step hu hth (fun _ => rfl) (by rw [upd_snd, upd_upd]; exact hsh)

omit [StructSite] in
/-- The writer's shape after its store of `a` in an update `k < 2`: mid-update. -/
theorem shape_mid {X : ThreadId → Ph} {m : Mem} {k : Nat} (h : Shape (upd X 1 (.wk k false)) m)
    (hk : k < 2) : Shape (upd X 1 (.wk k true)) m := by
  have := shape_set h (upd_self _ _ _) (.wk k true) (.inl ⟨k, by omega, true, rfl, fun _ => hk⟩)
  rwa [upd_upd] at this

omit [StructSite] in
/-- The writer's shape after its store of `b`:the update done. -/
theorem shape_done {X : ThreadId → Ph} {m : Mem} {k : Nat} (h : Shape (upd X 1 (.wk k true)) m) :
    Shape (upd X 1 (.wk (k + 1) false)) m := by
  obtain ⟨-, -, -, hb⟩ := shape_wk h (upd_self _ _ _)
  have := shape_set h (upd_self _ _ _) (.wk (k + 1) false)
    (.inl ⟨k + 1, by have := hb rfl; omega, false, rfl, fun h => by cases h⟩)
  rwa [upd_upd] at this

/-! ## The writer -/

section Proofs

/-! The walks are at any site whose protocol gives the mutex's environment (`gives`). -/

variable (mi : MutexImpl Tgt) (hmc : mi.c = 2) (hgv : (proto wkOf).Gives (mi.env ⟨⟩))

include hmc hgv in
/-- **One update by the writer** (thread 1), through the mutex contract only: walked by `fsym`,
with the contract's rules and the lock holder's step (`FLock.Fits.wp_hold`) at the writer's
places (the store of `a` goes mid-update, the store of `b` ends the update); the shape at the
new place is `shape_mid` or `shape_done`, `U` is kept by `U_hold`. -/
theorem update_spec (rp : Res) (hp : rp.Plain) {k : Nat} (hk : k < 2)
    (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hi : (proto wkOf).inv (upd G 1 (gOut rp (.wk k false))) m) :
    (proto wkOf).WP 1 ((update mi.lock mi.unlock sPtr).run ()) (fun _ G' m' _ => m'.current = 1 ∧
      (proto wkOf).inv (upd G' 1 (gOut rp (.wk (k + 1) false))) m') G m d := by
  unfold update
  fsym [mi.lock_wp (fits wkOf) rfl rfl hmc.symm _ (gOut rp (.wk k false)) _ _ trivial hp
      (hgv := hgv),
    mi.unlock_wp (fits wkOf) rfl rfl hmc.symm _ (gH rp (.wk (k + 1) false) _) _ _
      (mi.unlock_unmetered_pre _ _ hp.unmetered) _ hgv,
    (fits wkOf).wp_hold (g' := gH rp (.wk k false)), (fits wkOf).wp_hold (g' := gH rp (.wk k true)),
    (fits wkOf).wp_hold (g' := gH rp (.wk (k + 1) false)), U_hold, shape_mid, shape_done,
    set_out, set_hold, ph_out, ph_hold, ok_out, ok_hold, aVal, Ph.cnt, Ph.mid]

include hmc hgv in
theorem writer_spec (rp : Res) (hp : rp.Plain) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hi : (proto wkOf).inv (upd G 1 (gOut rp (.wk 0 false))) m) :
    (proto wkOf).WP 1 (writer mi.lock mi.unlock sPtr) (fun _ G' m' _ => m'.current = 1 ∧
      (proto wkOf).inv (upd G' 1 (gOut rp (.wk 2 false))) m') G m d := by
  unfold writer
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind]
  refine WP.bind (WP.mono ?_ (update_spec mi hmc hgv rp hp (by decide) G m d hi))
  rintro _ G₁ m₁ d₁ ⟨-, hi₁⟩
  exact update_spec mi hmc hgv rp hp (by decide) G₁ m₁ d₁ hi₁

end Proofs

/-- The writer's end: it goes to `fin` and `gone`. -/
theorem kid_end {G : ThreadId → Gh} {m : Mem} {rp : Res}
    (hi : (proto wkOf).inv (upd G 1 (gOut rp (.wk 2 false))) m) :
    (proto wkOf).inv (upd G 1 (⟨.gone, rp, rnil⟩, .fin)) m := by
  obtain ⟨rX, hiL, hU⟩ := hi
  have hl := hiL.ghost (t := 1) (g := (⟨.gone, rp, rnil⟩, .fin)) (by rw [upd_self]; rfl)
    (.inr (.inl rfl)) (by rw [upd_self]; rfl) rfl (fun h => absurd rfl h) (fun r hR => by
      show R (fun u => (upd (upd G 1 (gOut rp (.wk 2 false))) 1 _ u).2) r
      rw [upd_upd]
      exact R_congr (Y := fun u => (upd G 1 (gOut rp (.wk 2 false)) u).2)
        (by simp [upd_self, gOut, aVal, Ph.cnt, Ph.mid]) (by simp [upd_self, gOut, Ph.cnt]) hR)
  rw [upd_upd] at hl
  have hsh := shape_set hU.shape (by show (upd G 1 _ 1).2 = _; rw [upd_self]; rfl) .fin (.inr rfl)
  have hU' := U_step (t := 1) (g := (⟨.gone, rp, rnil⟩, .fin)) hU rfl (fun h => by cases h) hsh
  rw [upd_upd] at hU'
  exact ⟨rX, hl, hU'⟩

section Proofs

variable (mi : MutexImpl Tgt) (hmc : mi.c = 2) (hgv : (proto wkOf).Gives (mi.env ⟨⟩))

include hmc hgv in
/-- The spawned writer keeps the protocol. -/
theorem dispatch_spec (tgt : Tgt) (g : Gh) (hg : (proto wkOf).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g)
    (hi : (proto wkOf).inv G m) :
    (proto wkOf).WP u (dispatch wkOf mi.lock mi.unlock tgt) ((proto wkOf).QKid u) G
      { m with current := u } d := by
  obtain ⟨htgt, rp, hplain, rfl⟩ := hg
  obtain rfl : u = 1 := by
    obtain ⟨rX, -, hU⟩ := id hi
    exact (shape_wk hU.shape (t := u) (k := 0) (b := false) (by show (G u).2 = _; rw [hgu])).1
  have hd : dispatch wkOf mi.lock mi.unlock tgt = writer mi.lock mi.unlock sPtr := by
    unfold dispatch; rw [htgt]
  rw [hd]
  refine WP.mono ?_ (writer_spec mi hmc hgv rp (Res.plain_of hplain) G _ d (by
    rw [show gOut rp (.wk 0 false) = G 1 from hgu.symm, upd_same]
    exact (fits wkOf).inv_cur 1 hi (by rw [hgu]; nofun)))
  rintro _ G' m' _ ⟨-, hi'⟩
  exact ⟨_, kid_end hi', rfl, rfl⟩

end Proofs

/-! ## `main` -/

omit [StructSite] in
/-- The start: no thread. -/
def G0 : ThreadId → Gh := fun _ => (⟨.gone, rnil, rnil⟩, .none)

omit [StructSite] in
/-- `main` before its spawn. -/
def gPre (rp : Res) : Gh := gOut rp .pre
omit [StructSite] in
/-- `main` after its spawn. -/
def gRun (rp : Res) : Gh := gOut rp .run

theorem part_gOut {rp : Res} {x : Ph} : L.part (gOut rp x) = rp := rfl
omit [StructSite] in
/-- `main` at its join. -/
def gJoin (rp : Res) : Gh := gOut rp .joins

/-- The cache's bytes `bs` in three parts: the mutex's word, `a`, `b`. -/
theorem split3 {A : Nat} {bs : Array Byte} {r : Res} (hs : bs.size = 12)
    (h : up (bytesAt sPtr A 12 .stack bs) r) :
    (up (bytesAt sPtr A 12 .stack (bs.extract 0 4)) ⋆
      (up (bytesAt (sPtr.add 4) A 12 .stack ((bs.extract 4 bs.size).extract 0 4)) ⋆
       up (bytesAt ((sPtr.add 4).add 4) A 12 .stack
        ((bs.extract 4 bs.size).extract 4 (bs.extract 4 bs.size).size)))) r :=
  sep_mono_right (fun _ h => up_sep ⟨bytesAt_split h.1 (k := 4) (by simp; omega), h.2⟩)
    (up_sep ⟨bytesAt_split h.1 (k := 4) (by omega), h.2⟩)

omit [StructSite] in
theorem sep_start {W A B E pl : FAssn} {r : Res} (h : (((W ⋆ (A ⋆ B)) ⋆ E) ⋆ pl) r) :
    ((pl ⋆ ((A ⋆ B) ⋆ W)) ⋆ E) r := by
  have e : (((W ⋆ (A ⋆ B)) ⋆ E) ⋆ pl) = ((pl ⋆ ((A ⋆ B) ⋆ W)) ⋆ E) := by ac_rfl
  rw [e] at h; exact h

omit [StructSite] in
theorem sep_word {W A B E pl : FAssn} {r : Res} (h : ((pl ⋆ ((A ⋆ B) ⋆ W)) ⋆ E) r) :
    ((W ⋆ E) ⋆ (pl ⋆ (A ⋆ B))) r := by
  have e : ((pl ⋆ ((A ⋆ B) ⋆ W)) ⋆ E) = ((W ⋆ E) ⋆ (pl ⋆ (A ⋆ B))) := by ac_rfl
  rw [e] at h; exact h

/-- A field of the cache as the lock's resource holds it (`pts`). -/
theorem pts_of {r : Res} {k A : Nat} {v : BitVec 32} (hA : A % 4 = 0) (hk : k % 4 = 0)
    (h : up (bytesAt (sPtr.add k) A 12 .stack (Enc.encode v)) r) :
    up (pts (sPtr.add k) 4 v) r :=
  ⟨⟨A, 12, .stack, Enc.encode v, by simp [sPtr, Ptr.add]; omega, LawfulEnc.size_encode _,
    LawfulEnc.decode_encode _, h.1, by decide⟩, h.2.1, h.2.2⟩

/-- **Before the spawn**: `main` owns the cache after its stores (the bytes `bs`: the mutex and
`a` are 0, `b` is 10) with its extent. It gives the extent to the protocol's rest, next to the
globals (`StructLo.IoRest.start`), and the mutex and the fields to the lock (`FLock.Inv.make`),
retaining its real plain resource in the caller part. -/
theorem inv_start {m : Mem} {r rG : Res} {A : Nat} {bs : Array Byte}
    (hG : Backdrop StructSite.env rG) (ho : FOwned (upd (fun _ => rnil) 0 r) rG m)
    (hF : ((up (bytesAt sPtr A 12 .stack bs) ⋆ bext StructSite.b 12 .stack) ⋆ plain) r)
    (hs : bs.size = 12)
    (hW : bs.extract 0 4 = Enc.encode (0 : BitVec 32))
    (ha : (bs.extract 4 bs.size).extract 0 4 = Enc.encode (0 : BitVec 32))
    (hb : (bs.extract 4 bs.size).extract 4 (bs.extract 4 bs.size).size =
      Enc.encode (10 : BitVec 32))
    (hA : A % 4 = 0) (hth : m.threads = #[{ spawner := 0, joined := true }])
    (hat : m.atomics = #[]) (hq : m.waiters = #[]) :
    ∃ rp, rp.Plain ∧ (proto wkOf).inv (upd G0 0 (gPre rp)) m := by
  have h1 : m.threads.size = 1 := by rw [hth]; rfl
  have ht : 0 < m.threads.size := by rw [h1]; decide
  have hs4 : (Enc.encode (0 : BitVec 32)).size = 4 := LawfulEnc.size_encode _
  have hpB : (sPtr.add 4).add 4 = sPtr.add 8 := by simp only [sPtr, Ptr.add]; congr 1
  have hF' := sep_start (sep_mono_left (fun _ h => sep_mono_left (fun _ h => split3 hs h) h) hF)
  rw [hW, ha, hb, hpB] at hF'
  have hown0 := sep_word hF'
  obtain ⟨_, rE, hd, rfl, ⟨rp, _, hdP, rfl, hp, ⟨rAB, rW, hdW, rfl, hAB, hW₁⟩⟩, hE⟩ := hF'
  refine ⟨rp, Res.plain_of hp, ?_⟩
  -- the word's block and bytes
  obtain ⟨blk, hblk, hl, hA', hS', hK', hx⟩ :=
    ho.bytesOf ht (rfl : sPtr.block = some StructSite.b) (by rw [hs4]; decide)
      (by rw [upd_self]; exact hown0)
  have hoff : sPtr.off.toNat = 0 := rfl
  rw [hoff, hs4] at hx
  have h0 : L.U32 m 0 := by
    show (intOfBytes 32 (curBytes m StructSite.b 0 4)).run = _
    unfold curBytes; rw [hblk]
    simp only [Option.map_some, Option.getD_some]
    rw [hx]; exact intOfBytes_rmw 0
  -- the extent to the rest
  obtain ⟨hrest, ho'⟩ := StructLo.IoRest.start (S := st) ht ho hd (.of_bext rfl hA hE) hG
  have hGu : ∀ u, u ≠ 0 → upd G0 0 (gPre rp) u = G0 u := fun u h => upd_ne _ _ h
  have hjb : ∀ u, joinedB m u = false := by
    intro u; unfold joinedB
    by_cases hu : u = 0
    · subst hu; rw [hth]; rfl
    · have : m.threads.size ≤ u := by rw [h1]; unfold ThreadId at *; omega
      simp [Array.getElem?_eq_none this]
  refine ⟨_, FLock.Inv.make (t := 0) (rL := rAB) (rW := rW) ho' (hjb 0) ht (fun u hu => ?_)
    (by rw [upd_self, upd_self]; rfl)
    (by rw [upd_self]; exact hdP)
    hdW (fun l => ?_) hW₁.2.1 hW₁.2.2
    (fun u => ?_) (fun u => ?_) ?_ ⟨blk, hblk, hl, by rw [hS']; show 0 + 4 ≤ 12; decide,
      by show (blk.addr + 0) % 4 = 0; rw [hA']; omega, by rw [hK']; decide,
      by rw [hK']; simp [BlockKind.mappedLo]⟩ h0 (by rw [hat]; simp)
      (LockWord.waiters_empty hq) ((allLe_of_one h1 (VClock.le_refl _)).on _), ?_⟩
  · rw [upd_ne _ _ hu]
    unfold FLock.own; rw [hGu u hu]; split <;> simp [G0, FLock.prod, rnil_rsum]
  · rw [up_bytesAt_some hW₁ rfl l, hoff, hs4]
    show _ ↔ l.1 = StructSite.b ∧ 0 ≤ l.2 ∧ l.2 < 0 + 4
    rfl
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; exact .inl ⟨.inl rfl, ht, hjb 0⟩
    · rw [hGu u hu]; exact .inr rfl
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; rfl
    · rw [hGu u hu]; rfl
  · -- `a = 0`, `b = 10`
    change R (fun u => (upd G0 0 (gPre rp) u).2) rAB
    have e1 : (upd G0 0 (gPre rp) 1).2 = .none := by rw [hGu 1 (by decide)]; rfl
    unfold R; simp only [e1]
    obtain ⟨rA, rB, dAB, eAB, hA₁, hB₁⟩ := hAB
    exact ⟨rA, rB, dAB, eAB, pts_of hA (by decide) hA₁, pts_of hA (by decide) hB₁⟩
  · refine ⟨⟨by rw [hth]; rfl, .inl ⟨h1, by show (upd G0 0 (gPre rp) 0).2 = _; rw [upd_self]; rfl,
      fun u hu => ?_⟩⟩, hrest, fun u hu => ?_⟩
    · show (upd G0 0 (gPre rp) u).2 = _; rw [hGu u (by unfold ThreadId at *; omega)]; rfl
    · by_cases h0 : u = 0
      · subst h0; rw [upd_self] at hu; cases hu
      · rw [hGu u h0] at hu; cases hu

/-- **The spawn** after copying plain mode: `main` keeps its part and goes to `run`; the writer
starts at `wk 0 false` with its actual copy. -/
theorem inv_spawnParts {G : ThreadId → Gh} {m m' : Mem} {c : ThreadId} {rM rP : Res}
    (hP : plain rP) (hi : (proto wkOf).inv G m) (hg : G 0 = gPre (rsum rM rP))
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 1 ∧ m'.current = 0 ∧
      (proto wkOf).inv (upd (upd G 1 (gOut rP (.wk 0 false))) 0 (gRun rM)) m' := by
  obtain ⟨rX, hL, hu⟩ := hi
  obtain ⟨h00, ⟨hs1, -, hnone⟩ | ⟨-, -, h0, -⟩⟩ := hu.shape
  rotate_left
  · exfalso
    have e : (G 0).2 = .pre := by rw [hg]; rfl
    rcases h0 with h0 | h0 <;> (change (G 0).2 = _ at h0; rw [e] at h0; cases h0)
  have hG1 : (G 1).2 = .none := hnone 1 (Nat.le_refl _)
  have hf' := hf
  rw [Proto.fork_run] at hf'
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf'
  obtain ⟨rfl, rfl⟩ := hf'
  have hX : ∀ u, (upd (upd G 1 (gOut rP (.wk 0 false))) 0 (gRun rM) u).2 =
      if u = 0 then .run else if u = 1 then .wk 0 false else (G u).2 := fun u => by
    unfold upd; split
    · rfl
    · split <;> rfl
  have hL' := hL.fork (t := 0) (g₁ := gRun rM) (g₀ := gOut rP (.wk 0 false)) (gt := false)
    (by rw [hg]; rfl) hf (by rw [hg]; rfl)
    (by show rM.heap.Disjoint rP.heap; rw [(plain_ghost hP).1]; exact FHeap.disjoint_empty _) rfl rfl
    rfl rfl fun r hR => by
      show R (fun u => (upd (upd G m.threads.size (gOut rP (.wk 0 false))) 0 (gRun rM) u).2) r
      rw [hs1]
      exact R_congr (Y := fun u => (G u).2) (by rw [hX, hG1]; rfl) (by rw [hX, hG1]; rfl) hR
  rw [hs1] at hL' ⊢
  refine ⟨rfl, rfl, rX, hL', ⟨⟨?_, .inr ⟨by simp [hs1], ?_,
      .inl (by dsimp only; rw [hX]; rfl),
      .inr ⟨0, by decide, false, by dsimp only; rw [hX]; rfl, fun h => by cases h⟩,
      fun u hu => ?_⟩⟩, hu.rest, fun u hu' => ?_⟩⟩
  · simp only [Array.getElem?_push]; rw [ite_eq_right (by omega)]; exact h00
  · simp only [Array.getElem?_push, hs1, ↓reduceIte]; rw [hX]; rfl
  · dsimp only
    rw [hX, ite_eq_right (by unfold ThreadId at *; omega),
      ite_eq_right (by unfold ThreadId at *; omega)]
    exact hnone u (by unfold ThreadId at *; omega)
  · rw [hX] at hu'; unfold upd
    split at hu'
    · cases hu'
    · split at hu'
      · cases hu'
      · rename_i h0 h1; simp only [h0, h1, ↓reduceIte]; exact hu.mid u hu'

/-- Copy the parent's actual plain fragments before the native fork, keeping the entire
original caller part in `main` and framing the whole protected resource and rest. -/
theorem inv_spawn {G : ThreadId → Gh} {m m' : Mem} {c : ThreadId} {rM : Res}
    (hp : rM.Plain) (hi : (proto wkOf).inv G m) (hg : G 0 = gPre rM)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 1 ∧ m'.current = 0 ∧ ∃ rP, plain rP ∧
      (proto wkOf).inv (upd (upd G 1 (gOut rP (.wk 0 false))) 0 (gRun rM)) m' := by
  obtain ⟨rX, hL, hu⟩ := hi
  have hL₀ : L.Inv (upd G 0 (G 0)) rX { m with current := 0 } := by
    rw [upd_same]; exact hL.cur 0
  obtain ⟨r, ⟨r₁, rP, hd, rfl, hr₁, hpP⟩, hL'⟩ := hL₀.eupdPart (proto wkOf) rfl
    (by rw [hg]; exact fun h => nomatch h) (EUpd.plain_split (P := fun r => r = L.part (G 0))
      fun r hr => by rw [hr, hg]; exact hp)
  have hrM : rM = r₁ := by rw [hr₁, hg]; rfl
  subst hrM
  have hu₀ : U G rX { m with current := 0 } := ⟨hu.shape, hu.rest, hu.mid⟩
  have hG' : upd G 0 (L.setPart (G 0) (rsum rM rP)) 0 = gPre (rsum rM rP) := by
    rw [upd_self, hg]; rfl
  obtain ⟨hc, hcur, hi'⟩ := inv_spawnParts hpP
    ⟨rX, by simpa only [upd_same] using hL', U_part hu₀⟩ hG' hf
  refine ⟨hc, hcur, rP, hpP, ?_⟩
  have he : upd (upd (upd G 0 (L.setPart (G 0) (rsum rM rP))) 1 (gOut rP (.wk 0 false)))
      0 (gRun rM) = upd (upd G 1 (gOut rP (.wk 0 false))) 0 (gRun rM) := by
    rw [upd_comm G _ _ (by decide : (0 : ThreadId) ≠ 1), upd_upd]
  rwa [he] at hi'

/-- **`main`'s join call** (out of the lock's code): it consumes the writer's handle and waits. -/
theorem main_join {G : ThreadId → Gh} {m : Mem} {rp : Res} {rec : ThreadRec}
    (hi : (proto wkOf).inv (upd G 0 (gRun rp)) m) (hc : m.current = 0)
    (hr : m.threads[1]? = some rec) :
    (proto wkOf).inv (upd G 0 (gJoin rp)) (m.claimed 1 rec) := by
  obtain ⟨rX, hiL, hU⟩ := hi
  have hl := hiL.ghost (t := 0) (g := gJoin rp) (by rw [upd_self]; rfl) (.inl rfl)
    (by rw [upd_self]; rfl) rfl
    (fun _ => hiL.ht (by rw [upd_self]; exact (by decide : LPh.out ≠ LPh.gone)))
    (fun r hR => by
      show R (fun u => (upd (upd G 0 (gRun rp)) 0 (gJoin rp) u).2) r
      rw [upd_upd]
      have e : ∀ g : Gh, (upd G 0 g 1).2 = (G 1).2 := fun _ => by rw [upd_ne _ _ (by decide)]
      exact R_congr (Y := fun u => (upd G 0 (gRun rp) u).2) (by rw [e, e]) (by rw [e, e]) hR)
  rw [upd_upd] at hl
  have hsh := shape_main hU.shape (by show (upd G 0 _ 0).2 = _ ∨ _; rw [upd_self]; exact .inl rfl)
    .joins (.inr rfl) (.call hr (by rw [hc]; rfl))
  rw [upd_snd, upd_upd] at hsh
  refine ⟨rX, hl.claim hr, by rw [upd_snd]; exact hsh, hU.rest, fun u h => ?_⟩
  by_cases e : u = 0
  · subst e; rw [upd_self] at h; cases h
  · rw [upd_ne _ _ e] at h ⊢; have := hU.mid u; rw [upd_ne _ _ e] at this; exact this h

/-- While `main` holds the mutex, the writer is not in the middle of an update, and its
finished updates are at most 2. -/
theorem snapshot_ok {G : ThreadId → Gh} {m : Mem} {rp hL : Res}
    (hi : (proto wkOf).inv (upd G 0 (gH rp .run hL)) m) :
    (G 1).2.mid = false ∧ (G 1).2.cnt ≤ 2 := by
  obtain ⟨rX, hiL, hU⟩ := hi
  have h10 : upd G 0 (gH rp .run hL) 1 = G 1 := upd_ne _ _ (by decide)
  refine ⟨?_, ?_⟩
  · cases hm : (G 1).2.mid
    · rfl
    · exfalso
      have hh := hU.mid 1 (by rw [h10]; exact hm)
      exact absurd (hiL.w.one 1 0 (LPh.held_of_holds hh)
          (LPh.held_of_holds (by show L.ph (upd G 0 _ 0) = _; rw [upd_self]; rfl)))
        (by decide)
  · obtain ⟨-, ⟨-, h0, -⟩ | ⟨-, -, -, h1, -⟩⟩ := hU.shape
    · change (upd G 0 _ 0).2 = _ at h0; rw [upd_self] at h0; cases h0
    · rcases h1 with h1 | ⟨k, hk, b, h1, -⟩ <;> simp only [h10] at h1 <;> rw [h1]
      · exact Nat.le_refl _
      · exact hk

/-! ## `main`'s join and free -/

/-- **`main`'s join of the writer** after its snapshot: then every thread is joined, the cache's
block is live and every clock is below `main`'s. -/
theorem wp_join {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {rp : Res}
    (hi : (proto wkOf).inv (upd G 0 (gRun rp)) m) (hcur : m.current = 0)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m', n = k + 1 → m'.current = 0 → st.BlkOk m' → m'.ClocksLe → allConsumed m' →
      Q ((), s) G₁ m' k) :
    (proto wkOf).WP 0 ((joinC 1 : CM Tgt σ Unit).run s) Q G m n := by
  have hr : m.threads[1]? = some { spawner := 0, joined := false } := by
    obtain ⟨_, -, hu⟩ := hi
    have hx : (fun u => (upd G 0 (gRun rp) u).2) 0 = .run := by dsimp only; rw [upd_self]; rfl
    obtain ⟨-, ⟨-, h, -⟩ | ⟨-, h, -⟩⟩ := hu.shape
    · rw [h] at hx; cases hx
    · rw [h, hx]; rfl
  refine WP.joinC hr (handleOpen_own hr hcur.symm rfl) (by rw [hcur]; decide) fun k hk =>
    ⟨_, main_join hi hcur hr, fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨rX, hL, hu⟩ := hi₁
  obtain ⟨h00, ⟨-, h0, -⟩ | ⟨hs2, hr1, -⟩⟩ := hu.shape
  · exfalso; change (G₁ 0).2 = _ at h0; rw [hg] at h0; cases h0
  refine ⟨fun _ => ⟨by show (0 : Nat) < 1; decide, by rw [hs2]; decide, ⟨rfl, rfl⟩,
    joinValid_main h00 rfl (hr1.trans (by dsimp only; rw [hg]; rfl))⟩, fun _ m' hj => ?_⟩
  have hcs : m₁.clocks.size = 2 := by rw [hL.w.csize, hs2]
  obtain ⟨rec, -, -, hm'⟩ := join_eq hj
  obtain ⟨blk, h1, h2, h3, h4⟩ := StructLo.blk_ofG hL hu.rest rfl
  refine h k G₁ m' hk (by rw [hm']) ⟨blk, by rw [hm']; exact h1, h2, h3, h4⟩
    (Mem.ClocksLe.join2 hj hcs) (allConsumed_join hj fun i hi hne => ⟨_, by
      obtain rfl : i = 0 := by unfold ThreadId at *; omega
      exact h00, rfl⟩)

section Proofs

variable (mi : MutexImpl Tgt) (hmc : mi.c = 2) (hgv : (proto wkOf).Gives (mi.env ⟨⟩))

include hmc hgv in
/-- **`main`**, from the start memory `m₀` of a translation with the globals `gs`, which hold the
site's environment. -/
theorem main_spec (wk : Ptr → Tgt) (hwk : ∀ p, wkOf (wk p) = some p) {σ : Placement}
    {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
    (hgs : gs.length = StructSite.b) (hE : (Mem.ofGlobals σ gs).Knows StructSite.env) {m₀ : Mem}
    (hm₀ : m₀ = Mem.ofGlobals σ gs) (io : Io) (d : Nat) :
    (proto wkOf).WP 0 (cacheMain wk mi.lock mi.unlock io) QM G0 { m₀ with current := 0 } d := by
  obtain ⟨rG, hG, ho, hpl, hth, hat, hq, hb⟩ := FOwned.start_globals hfit hE hm₀
  rw [hgs] at hb
  clear hm₀ hE
  unfold cacheMain
  -- the cache (the block after the globals, a stack block) and its stores in the plain mode; the
  -- protocol's start at the spawn; `lock`; the snapshot (`a`, then `b`, in one hold: the lock holder's step; the
  -- writer is not mid-update, `snapshot_ok`), `unlock`, the join of the writer and the free of
  -- the cache. The holder's step names `main`'s caller part `?rp` in both `G'` and `g'`, so the
  -- invariant's hypothesis fixes it before the post's obligations (`hR`) mention it.
  fsym [FTriple.allocStack', inv_start (wkOf := wkOf) hG, inv_spawn (wkOf := wkOf),
    (fun {w : Res} (hw : w.Plain) =>
      mi.lock_wp (fits wkOf) rfl rfl hmc.symm 0 (gRun w) rfl rfl trivial hw io hgv),
    snapshot_ok (wkOf := wkOf),
    (fits wkOf).wp_hold (G' := upd _ 0 (gH ?rp .run _)) (g' := gH ?rp .run), U_hold,
    (fun {w r : Res} (hw : w.Plain) =>
      mi.unlock_wp (fits wkOf) rfl rfl hmc.symm 0 (gH w .run r) rfl rfl
        (mi.unlock_unmetered_pre _ _ hw.unmetered) io hgv), wp_join (wkOf := wkOf),
    StructLo.BlkOk.freeable, allConsumed_of_threads, set_out, set_hold, ph_hold, part_gOut, gRun,
    gJoin, aVal, hwk, hb]

end Proofs

/-! ## The results, for every translation and every mutex implementation -/

section Results

omit [StructSite]

variable (wkOf)

variable (wk : Ptr → Tgt) (hwk : ∀ p, wkOf (wk p) = some p) (mi : MutexImpl Tgt)
  (hmc : mi.c = 2) (env : Env) (henv : env.spawn = .available)
  {σ : Placement} {fuel : Nat} {o : Nat → Nat} (io : Io)
  {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  (hE : (Mem.ofGlobals σ gs).Knows (mi.env ⟨⟩))

include hwk hmc henv hfit hE

/-- **The reader sees a consistent snapshot under every schedule**: every completed run of the
cache client returns `a + b = 10` (every oracle, every fuel), from globals that hold the mutex's
environment. -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env (dispatch wkOf mi.lock mi.unlock) fuel o (cacheMain wk mi.lock mi.unlock io)
      (Mem.ofGlobals σ gs)).run = some (.ok (v, m))) : v = .ok 10 := by
  letI : StructSite := ⟨gs.length, mi.env ⟨⟩⟩
  obtain ⟨_, _, hv, -⟩ := (proto wkOf).run_sound env (Proto.of_available henv)
    (dispatch wkOf mi.lock mi.unlock) G0 (dispatch_spec mi hmc gives) (fun _ _ _ _ _ hq => hq.2)
    (by rw [Mem.ofGlobals_threads]; rfl) (main_spec mi hmc gives wk hwk hfit rfl hE rfl io) h
  exact hv

/-- **No run of the cache client gives an error**, from such globals: no data race on `a` or `b`,
no deadlock at the futex, no lifetime error at the free, under every schedule. -/
theorem run_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env (dispatch wkOf mi.lock mi.unlock) fuel o (cacheMain wk mi.lock mi.unlock io)
      (Mem.ofGlobals σ gs)).run ≠ some (.error e) :=
  letI : StructSite := ⟨gs.length, mi.env ⟨⟩⟩
  (proto wkOf).run_safe env (Proto.of_available henv) (dispatch wkOf mi.lock mi.unlock) G0 rfl
    (dispatch_spec mi hmc gives) (fun _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (main_spec mi hmc gives wk hwk hfit rfl hE rfl io)

end Results

end Zig.SnapshotCache
