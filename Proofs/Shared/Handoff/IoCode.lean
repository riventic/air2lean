import Proofs.Shared.Handoff.IoInv
import ZigLean.Sep.Inv.Protocol
import ZigLean.Sep.Fsym.AutoWP

/-!
# The walks of the `Io` hand-off's code (`IoHandoffCode`, `Proofs/Shared/Handoff/IoForms.lean`)

The producer (`producer_wp`), `main` (`main_wp`, whose `ready` loop has the generated invariant of
`Proofs/Shared/Handoff/IoInv.lean`) and the results (`run_spec`, `run_safe`), for every instance.
-/

namespace Zig
namespace Handoff

open Conc Conc.Proto Zig Zig.FAssn

namespace IoHandoffCode

attribute [instance] IoBoxObjs.encM IoBoxObjs.encC IoBoxObjs.encE IoHandoffCode.inhp

variable {Tgt : Type} (K : IoHandoffCode Tgt) (b : BlockId)

/-- The `Box`'s layout of the instance in the block `b`: the environments of its sync objects, its
`bool` encoding. -/
abbrev lo : Layout := ioLo b (K.M.env ⟨⟩ ⋆ (K.C.env ⟨⟩ ⋆ K.Ev.env ⟨⟩)) K.eb

/-- The instance's protocol. -/
abbrev P : Proto Tgt Gh := proto (K.lo b) K.prodOf

/-! The environment is each sync object's, and the protocol gives each (`gives`). -/

theorem knows {m : Mem} (hM : m.Knows (K.M.env ⟨⟩)) (hC : m.Knows (K.C.env ⟨⟩))
    (hE : m.Knows (K.Ev.env ⟨⟩)) : m.Knows (K.lo b).env :=
  .sep (K.M.env_persistent _) hM (.sep (K.C.env_persistent _) hC hE)

theorem givesM : (K.P b).Gives (K.M.env ⟨⟩) := (gives (Lo := K.lo b)).left
theorem givesC : (K.P b).Gives (K.C.env ⟨⟩) := (gives (Lo := K.lo b)).right.left
theorem givesE : (K.P b).Gives (K.Ev.env ⟨⟩) := (gives (Lo := K.lo b)).right.right

/-! ## The producer -/

/-- **The producer**: from its start at `lk` to its end. -/
theorem producer_wp (G : ThreadId → Gh) (m : Mem) (d : Nat) {rp : Res} (hp : rp.Plain)
    (hi : (K.P b).inv (upd G 1 (gO rp { ph := .lk })) m) (hc : m.current = 1) :
    (K.P b).WP 1 (K.producer (K.lo b).st.ptr) (fun _ G' m' _ => m'.current = 1 ∧
      (K.P b).inv (upd G' 1 (⟨.gone, rp, rnil⟩, { ph := .fin })) m') G m d := by
  rw [K.producer_eq, producerOf]
  -- the wake-up is the contract's `signal` or its `broadcast`
  have hw : ∀ (p : Ptr), p = (K.lo b).WS.ptr → ∀ {G : ThreadId → Gh} {m : Mem} {d : Nat},
      (K.P b).inv (upd G 1 (gO rp { ph := .sg })) m →
      (K.P b).WP 1 (K.wake p ⟨⟩) (fun _ G' m' d' => d' < d ∧ m'.current = 1 ∧
        (K.P b).inv (upd G' 1 (gO rp { ph := .st })) m') G m d := by
    intro p hp' G m d hi
    obtain h | h := K.hwake <;> rw [h]
    · exact wp_signal K.C hp' ⟨⟩ (K.givesC b) hp hi
    · exact wp_broadcast K.C hp' ⟨⟩ (K.givesC b) hp hi
  fsym [WP.liftMem_pure (projI (Lo := K.lo b) (prodOf := K.prodOf) _ _) rfl,
    (fitsL (Lo := K.lo b) (prodOf := K.prodOf)).wp_tick_plain,
    (fitsL (Lo := K.lo b) (prodOf := K.prodOf)).wp_readIo (K.lo b).st (a := 8) rfl
      (by show 8 ∣ 8; decide) (fun _ _ _ hu => hu.rest.ioPart) (fun _ _ _ hu => hu.io)
      (fun _ _ _ hu ht _ hcs => U_rec hu hcs rfl ht (by decide)
        (by show Enc.size Io ≤ 16; decide)),
    wp_lockP (Lo := K.lo b) (prodOf := K.prodOf) K.M K.hM rfl ⟨⟩ (K.givesM b) hp,
    wp_unlockP (Lo := K.lo b) (prodOf := K.prodOf) K.M K.hM rfl ⟨⟩ (K.givesM b) hp,
    hw _ rfl,
    wp_set (Lo := K.lo b) (prodOf := K.prodOf) K.Ev rfl ⟨⟩ (K.givesE b) hp,
    (fitsL (Lo := K.lo b) (prodOf := K.prodOf)).wp_hold (g' := fun r => gH rp r { ph := .v7 }),
    (fitsL (Lo := K.lo b) (prodOf := K.prodOf)).wp_hold (g' := fun r => gH rp r { ph := .rdy }),
    U_storeHeld (Lo := K.lo b), vOf, Ph.hasV, Ph.hasR, K.pfin_ret]

/-- **The spawn targets**: a target the protocol admits is the producer's on the `Box`, so
`dispatch` runs the producer, then its end (`qkid`). -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : (K.P b).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (hu : 0 < u) (hgu : G u = g)
    (hi : (K.P b).inv G m) :
    (K.P b).WP u (K.dispatch tgt) ((K.P b).QKid u) G
      { m with current := u } d := by
  obtain ⟨hp, rp, hpP, rfl⟩ := hg
  have hu1 : u = 1 := by
    obtain ⟨rX, -, hU⟩ := id hi
    exact hU.shape.one (u := u) (by show (G u).2.ph.isProd = true; rw [hgu]; rfl)
  subst hu1
  rw [K.dispatch_eq tgt _ hp]
  refine WP.map (WP.mono ?_ (K.producer_wp b G _ d (Res.plain_of hpP)
    (by rw [show gO rp { ph := .lk } = G 1 from hgu.symm, upd_same]
        exact fitsL.inv_cur 1 hi (by rw [hgu]; nofun)) rfl))
  rintro _ G' m' _ ⟨-, hi'⟩
  exact qkid hi'

/-! ## `main` -/

set_option maxHeartbeats 400000 in
/-- **`main`**, from the start memory `m₀` of a translation with the globals `gs`, which hold the
sync objects' environments: the `Box` (the block after the globals, a stack block in the plain
mode, which `main` keeps) and its fields' stores; the protocol's start with `main`'s part
(`inv_of_box`) and the spawn; `lock`, the `ready` loop, `v` (the lock holder's step,
`FLock.Fits.wp_hold`: the producer stored 7, `vOf_ready`), `unlock`, the event wait, the join of
the producer, the free of the `Box`. -/
theorem main_wp {σ₀ : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    (hfit : Mem.GlobalsFit gs) (hgs : gs.length = b) (hE : (Mem.ofGlobals σ₀ gs).Knows (K.lo b).env)
    {m₀ : Mem} (hm₀ : m₀ = Mem.ofGlobals σ₀ gs) (io : Io) (d : Nat) :
    (K.P b).WP 0 (K.main io) QM G0 { m₀ with current := 0 } d := by
  cases io
  obtain ⟨rG, hG, ho, hpl, hth, hat, hq, hb⟩ := FOwned.start_globals hfit hE hm₀
  rw [hgs] at hb
  clear hm₀ hE
  have hzM : (Enc.encode K.zM).size = 4 := by rw [K.zM_bytes]; decide +kernel
  have hzC : (Enc.encode K.zC).size = 8 := by rw [K.zC_bytes]; decide +kernel
  have hzE : (Enc.encode K.zE).size = 4 := by rw [K.zE_bytes]; decide +kernel
  rw [K.main_eq, mainOf]
  fsym [inv_of_box (Lo := K.lo b) (prodOf := K.prodOf) hG,
    inv_spawn (Lo := K.lo b) (prodOf := K.prodOf),
    WP.liftMem_pure (projI (Lo := K.lo b) (prodOf := K.prodOf) _ _) rfl,
    wp_lockM (Lo := K.lo b) (prodOf := K.prodOf) K.M K.hM rfl ⟨⟩ (K.givesM b) _,
    (fitsL (Lo := K.lo b) (prodOf := K.prodOf)).wp_tick_plain,
    WP.loop_on _ _ (IoHandoffCode.body.inv (K.lo b) K.prodOf _),
    wp_cwait (Lo := K.lo b) (prodOf := K.prodOf) K.C K.hC rfl rfl ⟨⟩ (K.givesC b) _,
    (fitsL (Lo := K.lo b) (prodOf := K.prodOf)).wp_hold
      (g' := (fun rM r => gH rM r { ph := .run }) _),
    U_holdStep (Lo := K.lo b), vOf_ready,
    wp_unlockM (Lo := K.lo b) (prodOf := K.prodOf) K.M K.hM rfl ⟨⟩ (K.givesM b) _,
    wp_ewait (Lo := K.lo b) (prodOf := K.prodOf) K.Ev rfl ⟨⟩ (K.givesE b) _,
    wp_join (Lo := K.lo b) (prodOf := K.prodOf), StructLo.BlkOk.freeable, StructLo.BlkOk.of_blocks,
    allConsumed_of_threads, K.hsw, K.b_init, K.zM_bytes, K.zC_bytes, K.zE_bytes, K.body_eq, bodyOf,
    K.again_rep, K.again_stop, K.k_stop, tailOf, K.fin_ret, IoHandoffCode.body.inv, hb]

/-! ## The results, for every instance -/

section Results

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} (io : Io) {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  (hM : (Mem.ofGlobals σ₀ gs).Knows (K.M.env ⟨⟩)) (hC : (Mem.ofGlobals σ₀ gs).Knows (K.C.env ⟨⟩))
  (hE : (Mem.ofGlobals σ₀ gs).Knows (K.Ev.env ⟨⟩))

include henv hfit hM hC hE

/-- **The hand-off gives 7 under every schedule** (every oracle `o`, every `fuel`), from globals
that hold the sync objects' environments. -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.main io) (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 7 := by
  obtain ⟨_, _, hv, -⟩ := (K.P gs.length).run_sound env (Proto.of_available henv)
    K.dispatch G0 (K.dispatch_wp _) (fun _ _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (K.main_wp _ hfit rfl (K.knows _ hM hC hE) rfl io) h
  exact hv

/-- **No run of the hand-off gives an error**, from such globals: no data race, no deadlock at a
futex, no `unreachable`, under every schedule. -/
theorem run_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o (K.main io) (Mem.ofGlobals σ₀ gs)).run ≠ some (.error e) :=
  (K.P gs.length).run_safe env (Proto.of_available henv) K.dispatch G0 rfl (K.dispatch_wp _)
    (fun _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (K.main_wp _ hfit rfl (K.knows _ hM hC hE) rfl io)

end Results

end IoHandoffCode

end Handoff
end Zig
