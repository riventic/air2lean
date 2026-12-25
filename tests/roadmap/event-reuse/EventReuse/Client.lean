import EventReuse.Spec
import EventReuse.Ops
import ZigLean.Sep.Fsym.AutoWP

/-!
# A client that uses std's `Io.Event` twice, for every `std.Io`

`twice` of `event_reuse.zig`: `main` waits on the event, resets it and waits on it again.
`twice_spec`: the result is 36 under every schedule, so the first wait returned after the first
task's store and before the second one's, and the second wait after the second's. `twice_safe`: no
schedule gives an error (no race, no deadlock, no failed assertion on `isSet`, no panic). Both hold
for **every implementation `F` of the futex contract** (`IoFutexImpl`) and every `Io` whose vtable
meets it.

The proof uses the contracts of the mutex and the event only (`Spec.lean`): `ops_eq` names the
calls, and the walks apply the lemmas of `Ops.lean`.
-/

namespace EventReuse.Client

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn EventReuse.Spec EventReuse.Reuse

variable [Ext] (F : IoFutexImpl Tgt) (io : EventReuse.Io)

open Classical in
/-- A task's argument, for a target that captured `main`'s `io`. -/
noncomputable def taskOf : Tgt → Option Ptr
  | .add (p, v) => if v = io then some p else none

/-- The sync functions that the client calls are their contracts' operations. -/
theorem ops_eq :
    Io_Mutex_lockUncancelable = (ioMutex F).lock ∧ Io_Mutex_unlock = (ioMutex F).unlock ∧
    Io_Event_set = (ioEvent F).set ∧ Io_Event_waitUncancelable = (ioEvent F).wait ∧
    Io_Event_reset = (ioEvent F).reset ∧ Io_Event_isSet = (ioEvent F).isSet :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The `Box`'s start value, which `main` stores. -/
abbrev box : Box := { m := { state := { raw := .unlocked } }, ev := .unset, v := 0#32 }

/-- The `Box`'s block after `main`'s store. -/
abbrev bs0 : Array Byte := writeBytes (Array.replicate 12 Byte.undef) 0 (Enc.encode box)

section Walks

variable [StructSite]

/-- The client's protocol. -/
noncomputable abbrev P : Proto Tgt Gh := proto (taskOf io)

variable (hF : (P io).Gives (F.Env slots io))

include hF

/-! ## The tasks -/

set_option maxHeartbeats 800000 in
/-- **A task** (thread 1 or 2), from `lk` to its end. -/
theorem add_wp {u : ThreadId} (G : ThreadId → Gh) (m : Mem) (d : Nat) {rp : Res} (hp : rp.Plain)
    (hi : (P io).inv (upd G u (gO rp { ph := .lk })) m) (_hu : u = 1 ∨ u = 2)
    (_ : m.current = u) :
    (P io).WP u (add sPtr io) (fun _ G' m' _ => m'.current = u ∧
      (P io).inv (upd G' u (⟨.gone, rp, rnil⟩, { ph := .fin })) m') G m d := by
  unfold add
  simp only [ops_eq F]
  fsym [WP.liftMem_pure (projI (taskOf := taskOf io) _ _) rfl,
    wp_lockT (taskOf := taskOf io) (ioMutex F) rfl rfl io hF hp,
    wp_unlock (taskOf := taskOf io) (ioMutex F) rfl rfl io hF _ hp,
    wp_set (taskOf := taskOf io) (ioEvent F) io hF rfl hp,
    (fitsL (taskOf := taskOf io)).wp_hold (g' := fun r => gH rp r { ph := .hl }),
    (fitsL (taskOf := taskOf io)).wp_hold (g' := fun r => gH rp r { ph := .un }),
    U_hold, cnt1_le, cnt2_le, cnt_un_l, cnt_un_r, cnt_hl, Nat.zero_add, Nat.add_zero]

/-- **The spawn targets**: a target the protocol admits is a task's on the `Box`. -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : (P io).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g)
    (hi : (P io).inv G m) :
    (P io).WP u (dispatch tgt) ((P io).QKid u) G { m with current := u } d := by
  obtain ⟨hp, rp, hpP, rfl⟩ := hg
  have hu12 : u = 1 ∨ u = 2 := task12 hi (by rw [hgu]; rfl)
  obtain ⟨p, v⟩ := tgt
  obtain ⟨rfl, rfl⟩ : v = io ∧ p = sPtr := by
    simp only [taskOf] at hp; split at hp <;> simp_all
  show (P v).WP u ((fun _ => ()) <$> add sPtr v) _ _ _ _
  refine WP.map (WP.mono ?_ (add_wp F v hF G _ d (Res.plain_of hpP)
    (by rw [show gO rp { ph := .lk } = G u from hgu.symm, upd_same]
        exact fitsL.inv_cur u hi (by rw [hgu]; nofun)) hu12 rfl))
  rintro _ G' m' _ ⟨-, hi'⟩
  exact qkid_fin hu ⟨rfl, rfl, rfl, FAssn.Unshared.plain rp hpP⟩ hi'

/-! ## `main` -/

/-- **`next`** in a round: `main` waits for the round's task and reads the value. -/
theorem next_wp {q₀ q₁ : Ph} (hq : Waits q₀ q₁) {rM : Res} (hpl : rM.Plain) {G : ThreadId → Gh}
    {m : Mem} {d : Nat} (hi : (P io).inv (upd G 0 (gO rM { ph := q₀ })) m) :
    (P io).WP 0 (next sPtr io) (fun r G' m' _ => r = BitVec.ofNat 32 q₁.val ∧ m'.current = 0 ∧
      (P io).inv (upd G' 0 (gO rM { ph := q₁ })) m') G m d := by
  have ha : AfterWait q₁ := hq.imp (·.2) (·.2)
  have hl : q₁ ≠ .hl := by rcases ha with rfl | rfl <;> decide
  unfold next debug_assert
  simp only [ops_eq F]
  fsym [WP.liftMem_pure (projI (taskOf := taskOf io) _ _) rfl,
    wp_ewait (taskOf := taskOf io) (ioEvent F) io hF rfl hq hpl,
    wp_isSetT (taskOf := taskOf io) (ioEvent F) rfl ha,
    wp_lockM (taskOf := taskOf io) (ioMutex F) rfl rfl io hF ha hpl,
    wp_unlock (taskOf := taskOf io) (ioMutex F) rfl rfl io hF hl hpl,
    (fitsL (taskOf := taskOf io)).wp_hold (g' := fun r => gH rM r { ph := q₁ }), U_hold]

omit hF [Ext] [StructSite] in
/-- The `Box`'s bytes after `main`'s store: the mutex unlocked, the event unset, the value 0. -/
theorem bs0_facts : bs0.size = 12 ∧ bs0.extract 0 4 = Enc.encode (0 : BitVec 32) ∧
    bs0.extract 4 8 = Enc.encode (0 : BitVec 32) ∧
    bs0.extract 8 12 = Enc.encode (0 : BitVec 32) := by decide +kernel

set_option maxHeartbeats 800000 in
/-- **`main`**, from the start memory of a translation with the globals `gs`, which hold the
vtable. -/
theorem twice_wp {σ₀ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) (hgs : gs.length = StructSite.b)
    (hE : (Mem.ofGlobals σ₀ gs).Knows StructSite.env) {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ gs)
    (d : Nat) : (P io).WP 0 (twice io) QM G0 { m₀ with current := 0 } d := by
  obtain ⟨rG, hG, ho, hpl, hth, hat, hq, hb⟩ := FOwned.start_globals hfit hE hm₀
  rw [hgs] at hb
  clear hm₀ hE
  have hzB : (Enc.encode box).size = 12 := by decide +kernel
  obtain ⟨hs, hM, hE, hN⟩ := bs0_facts
  have hsw : taskOf io (.add (sPtr, io)) = some sPtr := by simp only [taskOf, ↓reduceIte]
  unfold twice debug_assert
  simp only [ops_eq F]
  fsym [inv_of_box (taskOf := taskOf io) hG (hs := hs) (hM := hM) (hE := hE) (hN := hN),
    inv_spawn1 (taskOf := taskOf io), inv_spawn2 (taskOf := taskOf io),
    WP.liftMem_pure (projI (taskOf := taskOf io) _ _) rfl,
    next_wp F io hF (.inl ⟨rfl, rfl⟩), next_wp F io hF (.inr ⟨rfl, rfl⟩), Ph.val,
    wp_reset (taskOf := taskOf io) (ioEvent F) rfl, wp_isSetF (taskOf := taskOf io) (ioEvent F) rfl,
    wp_join1 (taskOf := taskOf io), wp_join2 (taskOf := taskOf io),
    StructLo.BlkOk.freeable_races (S := st) (b := StructSite.b) (hb := rfl), joinedAll_of_threads,
    hsw, hb]

end Walks

/-! ## The results, for every `Io` -/

section Results

variable {F} (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  {io} (hE : (Mem.ofGlobals σ₀ gs).Knows (F.Env slots io))

include henv hfit hE

/-- **`twice` gives 36 under every schedule**: the first wait returned after the first task's
store, the second after both. -/
theorem twice_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o (twice io) (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 36 := by
  letI : StructSite := ⟨gs.length, F.Env slots io⟩
  obtain ⟨_, _, hv, -⟩ := (P io).run_sound env (Proto.of_available henv)
    dispatch G0 (dispatch_wp F io gives) (fun _ _ _ _ _ hq => hq.2)
    (by rw [Mem.ofGlobals_threads]; rfl) (twice_wp F io gives hfit rfl hE rfl) h
  exact hv

/-- **No run of `twice` gives an error**: no data race, no deadlock, no failed assertion. -/
theorem twice_safe {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o (twice io) (Mem.ofGlobals σ₀ gs)).run ≠ some (.error e) :=
  letI : StructSite := ⟨gs.length, F.Env slots io⟩
  (P io).run_safe env (Proto.of_available henv) dispatch G0 rfl
    (dispatch_wp F io gives) (fun _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (twice_wp F io gives hfit rfl hE rfl) he

end Results

end EventReuse.Client
