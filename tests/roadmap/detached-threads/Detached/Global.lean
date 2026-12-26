import Detached.Gen
import ZigLean.Conc.Detach
import ZigLean.Sep.Thread.ThreadOwned
import ZigLean.Sep.Thread.ThreadTls
import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Sep.Fsym.AutoWP

/-!
# A detached worker that owns a global, on the translated code (C07)

`detachGlobal v` (the retained 0.17.1 translation of `detached.detachGlobal`,
`tests/roadmap/detached-threads/detached.zig`) spawns `writeSlot(v)`, detaches it and returns
`7`; the worker stores `v` in the global `slot`. For every placement, every schedule and every
fuel, in an environment where a spawn succeeds:

- no run gives an error (`detachGlobal_safe`): no data race, no invalid handle, and `main` may end
  without joining the worker (the leak check at `main`'s end passes with the worker detached);
- a run that ends returns `7`, and the worker's handle was consumed by the detach (`released`: no
  join edge) (`detachGlobal_result`).

The proof is in the full-state concurrent separation logic (`docs/sep-threads.md`), as
`Proofs/Models/Detach/Worker.lean`, over the translated code: `main` owns both globals from the start
(`FOwned.one` with the start memory's globals, `initRes_holds_plain`) and hands `slot` (block 1)
to the worker at the spawn (`FOwned.fork`); the worker stores into the block it owns (one `fsym`
walk) and keeps it: a detached thread is never joined, so its part never returns.
The negative side (a detached reader of a stack local whose frame exits, a join after a detach)
is in `Witness.lean`.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Conc.Detach Zig.FAssn

namespace Detached.Global

/-! ## `slot` -/

/-- `slot` (block 1) at the address `A`, holding `v`: its bytes, the knowledge of its address and
its full extent. -/
def SlotAt (A : Nat) (v : BitVec 32) : FAssn :=
  (up (bytesAt ⟨some 1, 0⟩ A 4 .global (Enc.encode v)) ⋆ bext 1 4 .global) ⋆ known 1 A

/-- `slot` at some 4-aligned address, holding some value. -/
def Slot : FAssn := FAssn.ex fun A => FAssn.ex fun v : BitVec 32 => ⟪A % 4 = 0⟫ ⋆ SlotAt A v

theorem wr (v w : BitVec 32) : writeBytes (Enc.encode v) 0 (Enc.encode w) = Enc.encode w :=
  writeBytes_all (by rw [LawfulEnc.size_encode_u32, LawfulEnc.size_encode_u32])

theorem writeSlot_eq (a : BitVec 32) :
    writeSlot a = store (α := BitVec 32) 4 (⟨some 1, 0⟩ : Ptr) a := by
  unfold writeSlot
  simp [StateT.run'_eq, StateT.run_monadLift]

/-- The worker: a store into the `slot` it owns. -/
theorem writeSlot_spec {A : Nat} (hA : A % 4 = 0) (v a : BitVec 32) :
    FTTriple (SlotAt A v) (writeSlot a) (fun _ => SlotAt A a) := by
  rw [writeSlot_eq]
  refine (by fsym : FTTriple (up (bytesAt ⟨some 1, 0⟩ A 4 .global (Enc.encode v)) ⋆
    bext 1 4 .global) _ _).frame.post fun _ _ h => ?_
  rwa [wr] at h

/-! ## Protocol -/

/-- Ghost values: `main` before the spawn (it owns `rM` and `slot`'s part `rK`) and after it
(it owns `rM`); the worker with its part and whether it is done. -/
inductive Gh where
  | none
  | pre (rM rK : Res)
  | post (rM : Res)
  | wk (r : Res) (done : Bool)

/-- The part of a thread. -/
def Gh.res : Gh → Res
  | .pre rM rK => rsum rM rK
  | .post rM | .wk rM _ => rM
  | .none => rnil

abbrev R (s : ThreadId) (j : Bool) : ThreadRec := { spawner := s, joined := j }

/-- The detached worker's record: consumed and released (no join edge). -/
abbrev Rd : ThreadRec := { spawner := 0, joined := true, released := true }

/-- The thread table: before the spawn, `main` alone; after it, the worker, detached. -/
def Shape (G : ThreadId → Gh) (ts : Array ThreadRec) : Prop :=
  ts[0]? = some (R 0 true) ∧
  ((∃ rM rK, G 0 = .pre rM rK ∧ ts.size = 1 ∧ ∀ u, 1 ≤ u → G u = .none) ∨
   (∃ rM, G 0 = .post rM ∧ ts.size = 2 ∧ ts[1]? = some Rd ∧ (∃ r d, G 1 = .wk r d) ∧
     ∀ u, 2 ≤ u → G u = .none))

/-- The invariant: the parts (`FOwned`), the worker's `slot`, and the threads. -/
structure Inv (G : ThreadId → Gh) (m : Mem) : Prop where
  own : ∃ rO, FOwned (fun u => (G u).res) rO m
  kid : ∀ u r d, G u = .wk r d → Slot r
  shape : Shape G m.threads

def proto : Proto Tgt Gh where
  inv := Inv
  init tgt g := match tgt with
    | .writeSlot _ => ∃ r, g = .wk r false
    | .readLocal _ => False
  fin g := (∃ rM, g = .post rM) ∨ ∃ r, g = .wk r true
  strict := true

instance : proto.ErrnoStable :=
  .of_fowned fun _ _ _ _ _ hi ho => ⟨hi.own.imp fun _ => ho _ _, hi.kid, hi.shape⟩

/-- No handle is left: each thread is joined or detached. -/
def NoHandle (m : Mem) : Prop := ∀ r ∈ m.threads, r.joined = true

/-- `main`'s post: the result, and the worker's handle consumed by the detach; the worker may run
on. -/
def QM (v : BitVec 32) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  v = 7 ∧ proto.MainEnd G m ∧ NoHandle m ∧ m.threads[1]? = some Rd

/-- Every thread record is consumed: `main`'s own, and the detached worker's. -/
theorem noHandle_of {G : ThreadId → Gh} {m : Mem} (hs : Shape G m.threads) : NoHandle m := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hr
  have hget := Array.getElem?_eq_getElem hi
  obtain ⟨h0, ⟨_, _, -, hsz, -⟩ | ⟨-, -, hsz, h1, -⟩⟩ := hs
  · have : i = 0 := by omega
    subst this; rw [rec_eq h0 hget]
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [rec_eq h0 hget]
    · rw [rec_eq h1 hget]

/-! ## The worker

What changes the protocol at the worker's step is a lemma about the invariant; the walk is
`fsym`'s (`dispatch_spec`). -/

/-- The worker is thread 1 and owns `slot`. -/
theorem kid_facts {G : ThreadId → Gh} {m : Mem} {u : ThreadId} {r : Res} {d : Bool}
    (hi : proto.inv G m) (hu : 0 < u) (hgu : G u = .wk r d) :
    u = 1 ∧ 1 < m.threads.size ∧ ∃ rO A v, FOwned (upd (fun u => (G u).res) 1 r) rO
      { m with current := 1 } ∧ A % 4 = 0 ∧ SlotAt A v r := by
  have hi : Inv G m := hi
  obtain ⟨-, ⟨_, _, -, -, hn⟩ | ⟨-, -, hsz, -, -, hn⟩⟩ := hi.shape
  · rw [hn u (by unfold ThreadId at *; omega)] at hgu; cases hgu
  have hu1 : u = 1 := by
    by_cases h2 : 2 ≤ u
    · rw [hn u h2] at hgu; cases hgu
    · unfold ThreadId at *; omega
  subst hu1
  obtain ⟨rO, ho⟩ := hi.own
  obtain ⟨A, v, hs⟩ := hi.kid 1 r d hgu
  obtain ⟨hA, hs⟩ := sep_lift.mp hs
  have hown : upd (fun u => (G u).res) 1 r = fun u => (G u).res := by
    rw [show r = (G 1).res by rw [hgu]; rfl, upd_same]
  exact ⟨rfl, by rw [hsz]; decide, rO, A, v, by rw [hown]; exact ho.current 1, hA, hs⟩

/-- The worker's end: it keeps `slot`, now holding its value. -/
theorem kid_done {G : ThreadId → Gh} {m m' : Mem} {r r' rO : Res} {d : Bool} {A : Nat}
    {a : BitVec 32} (hi : proto.inv G m) (hgu : G 1 = .wk r d)
    (ho : FOwned (upd (fun u => (G u).res) 1 r') rO m') (hA : A % 4 = 0) (hq : SlotAt A a r')
    (hth : m'.threads = m.threads) :
    proto.inv (upd G 1 (.wk r' true)) m' := by
  have hi : Inv G m := hi
  obtain ⟨h0, ⟨_, _, g0, -, hn⟩ | ⟨rM, g0, hsz, h1, -, hn⟩⟩ := hi.shape
  · rw [hn 1 (by decide)] at hgu; cases hgu
  have hown : (fun w => (upd G 1 (.wk r' true) w).res) = upd (fun u => (G u).res) 1 r' := by
    funext w; by_cases hw : w = 1
    · subst hw; simp [Gh.res]
    · simp [upd, hw]
  refine ⟨⟨rO, by rw [hown]; exact ho⟩, fun w r₁ d₁ hw => ?_, ?_⟩
  · by_cases hw1 : w = 1
    · subst hw1; rw [upd_self] at hw; cases hw
      exact ⟨A, a, sep_lift.mpr ⟨hA, hq⟩⟩
    · rw [upd_ne _ _ hw1] at hw; exact hi.kid w r₁ d₁ hw
  · show Shape _ m'.threads
    rw [hth]
    exact ⟨h0, .inr ⟨rM, by rw [upd_ne _ _ (by decide)]; exact g0, hsz, h1, ⟨_, _, upd_self _ _ _⟩,
      fun w hw => by rw [upd_ne _ _ (by unfold ThreadId at *; omega)]; exact hn w hw⟩⟩

theorem dispatch_spec (tgt : Tgt) (g : Gh) (hg : proto.init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (n : Nat) (hu : 0 < u) (hgu : G u = g) (hi : proto.inv G m) :
    proto.WP u (dispatch tgt) (proto.QKid u) G { m with current := u } n := by
  cases tgt with
  | readLocal _ => exact hg.elim
  | writeSlot a =>
    obtain ⟨r, rfl⟩ := hg
    obtain ⟨rfl, hlt, rO, A, v, ho, hA, hs⟩ := kid_facts hi hu hgu
    unfold dispatch
    fsym [writeSlot_spec hA v a, kid_done hi hgu, Proto.QKid]

/-! ## `main` -/

/-- The globals of `mem0`: `sink` (block 0) and `slot` (block 1). -/
abbrev gs0 : List (Array Byte × Nat × BlockKind) :=
  [(Enc.encode (0 : BitVec 32), 4, .global), (Enc.encode (0 : BitVec 32), 4, .global)]

theorem mem0_size (σ : Placement) : (mem0 σ).threads.size = 1 := rfl

theorem mem0_t0 (σ : Placement) : (mem0 σ).threads[0]? = some (R 0 true) := rfl

/-- **`main` owns both globals from the start** (`initRes_holds_plain`); `slot` is the part `rK`
that it hands to the worker. -/
theorem start (σ : Placement) : ∃ rO rM rK, FHeap.Disjoint rM.heap rK.heap ∧ Slot rK ∧
    FOwned (upd (fun _ => rnil) 0 (rsum rM rK)) rO { mem0 σ with current := 0 } := by
  obtain ⟨hh, hsep⟩ :=
    initRes_holds_plain σ gs0 (by intro g hg; simp at hg; rcases hg with rfl | rfl <;> rfl)
  have hs := Mem.init_fseq σ gs0 (by simp [Mem.GlobalsFit, gs0, LawfulEnc.size_encode_u32])
  have ho := FOwned.one (m := { mem0 σ with current := 0 })
    (Holds.congrMem (m := Mem.ofGlobals σ gs0) rfl rfl hh) rfl rfl rfl hs.2.1 hs.2.2
    (Mem.MsgCov.of_atomics rfl) (fun v => by simp [Ghost.plain]) (fun _ => rfl)
  -- `globals gs0` is `slot ⋆ (sink ⋆ emp)`: `main` keeps `sink` and the plain mode.
  have hsep' : ((gblock 1 (Enc.encode (0 : BitVec 32)) 4 .global ⋆
      (gblock 0 (Enc.encode (0 : BitVec 32)) 4 .global ⋆ emp)) ⋆ plain) _ := hsep
  obtain ⟨rM, rK, hd, e, -, hK⟩ := sep_comm (sep_assoc hsep')
  obtain ⟨A, hK⟩ := hK
  obtain ⟨hA, hK⟩ := sep_lift.mp hK
  rw [LawfulEnc.size_encode_u32, gext, if_pos (by decide : (0 : Nat) < 4)] at hK
  exact ⟨_, rM, rK, hd,
    ⟨A, 0, sep_lift.mpr ⟨hA.2 (by decide), sep_assoc' (sep_mono_right (fun _ h => sep_comm h) hK)⟩⟩,
    e ▸ ho⟩

theorem main_spec (σ : Placement) (v : BitVec 32) (n : Nat) :
    proto.WP 0 (detachGlobal v) QM (fun _ => .none) { mem0 σ with current := 0 } n := by
  obtain ⟨rO, rM, rK, hd, hK, ho₀⟩ := start σ
  unfold detachGlobal
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind, pure_bind]
  refine WP.bind ?_
  refine WP.bind ?_
  -- The spawn, `main`'s one stop: it gives `slot` to the worker.
  refine WP.spawnC (P := proto) (tgt := Tgt.writeSlot v) fun k _ => ⟨Gh.pre rM rK, ?_, fun G₁ m₁ hg₁ hi₁ =>
    ⟨Gh.wk rK false, ⟨rK, rfl⟩, fun child m' hf => ?_⟩⟩
  · have hown : (fun u => (upd (fun _ => Gh.none) 0 (.pre rM rK) u).res) =
        upd (fun _ => rnil) 0 (rsum rM rK) := by
      funext u; by_cases hu : u = 0
      · subst hu; simp [Gh.res]
      · simp [upd, hu, Gh.res]
    refine ⟨⟨rO, by rw [hown]; exact ho₀⟩, fun u r d hu => ?_, ?_⟩
    · by_cases hu0 : u = 0
      · subst hu0; rw [upd_self] at hu; cases hu
      · rw [upd_ne _ _ hu0] at hu; cases hu
    · exact ⟨mem0_t0 σ, .inl ⟨rM, rK, upd_self _ _ _, mem0_size σ, fun u hu => by
        rw [upd_ne _ _ (by unfold ThreadId at *; omega)]⟩⟩
  have hi₁ : Inv G₁ m₁ := hi₁
  obtain ⟨h0₁, ⟨rM', rK', g0, hs₁, hn₁⟩ | ⟨rM', g0, -⟩⟩ := hi₁.shape
  rotate_left
  · rw [hg₁] at g0; cases g0
  have hcur : m'.current = 0 := congrArg Mem.current (fork_eq hf).2
  obtain ⟨hc, hth⟩ := fork_threads hf
  rw [hs₁] at hc
  subst hc
  have h1 : m'.threads[1]? = some (R 0 false) := by
    rw [hth, Array.getElem?_push, ite_eq_left hs₁.symm]
  dsimp only
  simp only [show isNonErr (Except.ok 1 : Except ErrName ThreadId) = true from rfl, ↓reduceIte,
    StateT.run_bind, StateT.run_pure]
  refine WP.bind (WP.callRC_ok (v := 1) rfl ?_)
  dsimp only
  refine WP.pure' ?_
  dsimp only
  simp only [StateT.run_bind, StateT.run_pure]
  -- The detach consumes the worker's handle; `main` ends without a stop.
  refine WP.bind (WP.detachC h1 hcur.symm rfl ?_)
  dsimp only
  refine WP.pure' ?_
  dsimp only
  have hlt : 1 < m'.threads.size := by simp [hth, hs₁]
  have hs : Shape (upd (upd G₁ 1 (.wk rK false)) 0 (.post rM))
      (m'.threads.set! 1 { R 0 false with joined := true, released := true }) := by
    rw [Array.set!_eq_setIfInBounds]
    refine ⟨?_, .inr ⟨rM, upd_self _ _ _, by simp [hth, hs₁], ?_, ⟨rK, false, ?_⟩, fun u hu => ?_⟩⟩
    · rw [Array.getElem?_setIfInBounds_ne (by decide), hth, Array.getElem?_push,
        ite_eq_right (by omega)]
      exact h0₁
    · simp [Array.getElem?_setIfInBounds_self_of_lt hlt]
    · rw [upd_ne _ _ (by decide), upd_self]
    · rw [upd_ne _ _ (by unfold ThreadId at *; omega), upd_ne _ _ (by unfold ThreadId at *; omega)]
      exact hn₁ u (by unfold ThreadId at *; omega)
  -- The worker runs on with `slot`: `main` ends with the invariant.
  refine WP.pure' ⟨rfl, .inr ⟨⟨.post rM, ⟨?_, fun u r d hu => ?_, hs⟩, .inl ⟨rM, rfl⟩⟩,
    fun _ => .inl (noHandle_of hs)⟩, noHandle_of hs, ?_⟩
  · obtain ⟨rO₁, ho₁⟩ := hi₁.own
    have hf' := FOwned.fork (r₁ := rM) (r₂ := rK) (ho₁.current 0)
      (by show 0 < m₁.threads.size; rw [hs₁]; decide) (by simp only [hg₁]; rfl) hd hf
    refine ⟨rO₁, ?_⟩
    rw [show (fun u => (upd (upd G₁ 1 (.wk rK false)) 0 (.post rM) u).res) =
      upd (upd (fun u => (G₁ u).res) 0 rM) 1 rK from funext fun u => by
        by_cases hu0 : u = 0
        · subst hu0; simp [upd, Gh.res]
        · by_cases hu1 : u = 1
          · subst hu1; simp [upd, Gh.res]
          · simp [upd, hu0, hu1]]
    exact FOwned.setThread hf' _ _ (by simp [Mem.tlsOf, hth, hs₁, Array.getElem_push])
  · by_cases hu0 : u = 0
    · subst hu0; rw [upd_self] at hu; cases hu
    rw [upd_ne _ _ hu0] at hu
    by_cases hu1 : u = 1
    · subst hu1; rw [upd_self] at hu; cases hu; exact hK
    · rw [upd_ne _ _ hu1] at hu; exact hi₁.kid u r d hu
  · simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hlt]

/-! ## Over all schedules -/

theorem detachGlobal_run (env : Env) (henv : env.spawn = .available) {σ : Placement} {v : BitVec 32}
    {fuel : Nat} {o : Nat → Nat} {r : Except Error (BitVec 32 × Mem)}
    (h : (Sched.run env dispatch fuel o (detachGlobal v) (mem0 σ)).run = some r) : proto.Good QM r :=
  run_spec_end env (Proto.of_available henv) dispatch (fun _ => .none)
    (fun tgt g hg u G m n hu hgu hi => dispatch_spec tgt g hg u G m n hu hgu hi)
    (fun _ _ _ _ _ h => h.2.1) (mem0_size σ) (fun n => main_spec σ v n) h

/-- **No error.** Under every placement, schedule and fuel, in an environment where a spawn
succeeds, no run of `detachGlobal v` gives an error: the worker's store into `slot` does not race,
also after `main`'s end, and `main` may end without joining the detached worker. -/
theorem detachGlobal_safe (env : Env) (henv : env.spawn = .available) (σ : Placement) (v : BitVec 32)
    (fuel : Nat) (o : Nat → Nat) (e : Error) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (detachGlobal v) (mem0 σ)).run ≠ some (.error e) :=
  fun he h => (detachGlobal_run env henv h).2 rfl e he rfl

/-- A run of `detachGlobal v` that ends returns `7`, and the worker's handle was consumed by the
detach (`released`: no join edge). -/
theorem detachGlobal_result (env : Env) (henv : env.spawn = .available) {σ : Placement} {v r : BitVec 32}
    {fuel : Nat} {o : Nat → Nat} {m : Mem}
    (h : (Sched.run env dispatch fuel o (detachGlobal v) (mem0 σ)).run = some (.ok (r, m))) :
    r = 7 ∧ NoHandle m ∧ m.threads[1]? = some Rd :=
  let ⟨_, _, hv, _, hj, h1⟩ := (detachGlobal_run env henv h).1 r m rfl
  ⟨hv, hj, h1⟩

end Detached.Global
