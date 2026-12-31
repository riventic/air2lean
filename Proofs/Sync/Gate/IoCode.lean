import Proofs.Sync.Gate.IoInv
import ZigLean.Sep.Inv.Protocol
import ZigLean.Sep.Fsym.AutoWP

/-!
# The walks of the `Io` gate's code (`IoGateCode`, `Proofs/Sync/Gate/IoForms.lean`)

The waiters (`waiter_wp`, whose `open` loop has the generated invariant of `Proofs/Sync/Gate/IoInv.lean`),
`gateOpen` (`open_wp`), `main` (`main_wp`) and the results (`run_spec`, `run_safe`), for every instance.
-/

namespace Zig
namespace Gate

open Conc Conc.Proto Zig Zig.FAssn

namespace IoGateCode

attribute [instance] IoGateCode.encM IoGateCode.encC IoGateCode.inhw IoGateCode.inho

variable {Tgt : Type} (K : IoGateCode Tgt) (b : BlockId)

/-- The `Gate`'s layout of the instance in the block `b`: the environments of its sync objects, its
`bool` encoding. -/
abbrev lo : Layout := ioLo b (K.M.env ⟨⟩ ⋆ K.C.env ⟨⟩) K.eb

/-- The instance's protocol. -/
abbrev P : Proto Tgt Gh := proto (K.lo b) K.kidOf

/-! The environment is each sync object's, and the protocol gives each (`gives`). -/

theorem knows {m : Mem} (hM : m.Knows (K.M.env ⟨⟩)) (hC : m.Knows (K.C.env ⟨⟩)) :
    m.Knows (K.lo b).env :=
  .sep (K.M.env_persistent _) hM hC

theorem givesM : (K.P b).Gives (K.M.env ⟨⟩) := (gives (Lo := K.lo b)).left
theorem givesC : (K.P b).Gives (K.C.env ⟨⟩) := (gives (Lo := K.lo b)).right

/-! ## A waiter -/

set_option maxHeartbeats 400000 in
/-- **A waiter**: from its start at `lk` to its end. -/
theorem waiter_wp (G : ThreadId → Gh) (m : Mem) (d : Nat) {rK : Res} (hp : rK.Plain)
    {t : ThreadId} (ht : t = 1 ∨ t = 2)
    (hi : (K.P b).inv (upd G t (gO rK { ph := .lk })) m) (hc : m.current = t) :
    (K.P b).WP t (K.waiter (K.lo b).st.ptr) (fun _ G' m' _ => m'.current = t ∧
      (K.P b).inv (upd G' t (⟨.gone, rK, rnil⟩, { ph := .fin })) m') G m d := by
  rw [K.waiter_eq, waiterOf]
  fsym [WP.liftMem_pure (projI (Lo := K.lo b) (kidOf := K.kidOf) _ _) rfl,
    (fitsL (Lo := K.lo b) (kidOf := K.kidOf)).wp_readIo (K.lo b).st (a := 8) rfl
      (by show 8 ∣ 8; decide) (fun _ _ _ hu => hu.rest.ioPart) (fun _ _ _ hu => hu.io)
      (fun _ _ _ hu ht hj hcs => U_rec hu hcs rfl ht hj (by show Enc.size Io ≤ 16; decide)),
    wp_lockK (Lo := K.lo b) (kidOf := K.kidOf) K.M K.hM rfl ⟨⟩ (K.givesM b) ht hp,
    (fitsL (Lo := K.lo b) (kidOf := K.kidOf)).wp_tick_plain,
    WP.loop_on _ _ (IoGateCode.body.inv (K.lo b) K.kidOf t rK),
    wp_cwait (Lo := K.lo b) (kidOf := K.kidOf) K.C K.hC rfl rfl ⟨⟩ (K.givesC b) ht hp,
    upd0_ne _ _ (kid_ne ht), K.body_eq, bodyOf, K.wagain_rep, K.wagain_stop,
    (fitsL (Lo := K.lo b) (kidOf := K.kidOf)).wp_hold (g' := fun r => gH rK r { ph := .wl }),
    (fitsL (Lo := K.lo b) (kidOf := K.kidOf)).wp_hold (g' := fun r => gH rK r { ph := .cnt }),
    U_cntStore (Lo := K.lo b), U_holdStep (Lo := K.lo b), nOf_cnt,
    wp_unlockK (Lo := K.lo b) (kidOf := K.kidOf) K.M K.hM rfl ⟨⟩ (K.givesM b) ht hp,
    K.wk_stop, cntOf, K.wfin_ret, IoGateCode.body.inv]

/-- **The spawn targets**: a target the protocol admits is a waiter's on the `Gate`, so
`dispatch` runs a waiter, then its end (`qkid`). -/
theorem dispatch_wp (tgt : Tgt) (g : Gh) (hg : (K.P b).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (_hu : 0 < u) (hgu : G u = g)
    (hi : (K.P b).inv G m) :
    (K.P b).WP u (K.dispatch tgt) ((K.P b).QKid u) G
      { m with current := u } d := by
  obtain ⟨hp, rp, hpP, rfl⟩ := hg
  have hu12 : u = 1 ∨ u = 2 := by
    obtain ⟨rX, -, hU⟩ := id hi
    exact hU.shape.kid (u := u) (by show (G u).2.ph.isKid = true; rw [hgu]; rfl)
  rw [K.dispatch_eq tgt _ hp]
  refine WP.map (WP.mono ?_ (K.waiter_wp b G _ d (Res.plain_of hpP) hu12
    (by rw [show gO rp { ph := .lk } = G u from hgu.symm, upd_same]
        exact fitsL.inv_cur u hi (by rw [hgu]; nofun)) rfl))
  rintro _ G' m' _ ⟨-, hi'⟩
  exact qkid hu12 (FAssn.Unshared.plain rp hpP) hi'

/-! ## `main` -/

/-- **`gateOpen`** by `main` at `run`: `lock`, `open = true` (the lock holder's step,
`U_openStore`), `unlock`, the `broadcast`; then `main` is at its joins (`jn`). -/
theorem open_wp (G : ThreadId → Gh) (m : Mem) (d : Nat) {rM : Res} (hp : rM.Plain)
    (hi : (K.P b).inv (upd G 0 (gO rM { ph := .run })) m) (hc : m.current = 0) :
    (K.P b).WP 0 (K.gopen (K.lo b).st.ptr) (fun _ G' m' _ => m'.current = 0 ∧
      (K.P b).inv (upd G' 0 (gO rM { ph := .jn })) m') G m d := by
  rw [K.gopen_eq, openOf]
  fsym [WP.liftMem_pure (projI (Lo := K.lo b) (kidOf := K.kidOf) _ _) rfl,
    (fitsL (Lo := K.lo b) (kidOf := K.kidOf)).wp_readIo (K.lo b).st (a := 8) rfl
      (by show 8 ∣ 8; decide) (fun _ _ _ hu => hu.rest.ioPart) (fun _ _ _ hu => hu.io)
      (fun _ _ _ hu ht hj hcs => U_rec hu hcs rfl ht hj (by show Enc.size Io ≤ 16; decide)),
    wp_lockM (Lo := K.lo b) (kidOf := K.kidOf) K.M K.hM rfl ⟨⟩ (K.givesM b) hp,
    (fitsL (Lo := K.lo b) (kidOf := K.kidOf)).wp_hold (g' := fun r => gH rM r { ph := .opn }),
    U_openStore (Lo := K.lo b),
    wp_unlockM (Lo := K.lo b) (kidOf := K.kidOf) K.M K.hM rfl ⟨⟩ (K.givesM b) hp,
    wp_broadcast (Lo := K.lo b) (kidOf := K.kidOf) K.C rfl ⟨⟩ (K.givesC b) hp, K.ofin_ret]

/-- **`main`**, from the start memory `m₀` of a translation with the globals `gs`, which hold the
sync objects' environments: the `Gate` (the block after the globals, a stack block in the plain
mode, which `main` keeps) and its fields' stores; the protocol's start with `main`'s part
(`inv_of_box`) and the two spawns (`inv_spawn1`, `inv_spawn2`); `gateOpen`; the joins of both
waiters (`wp_join1`, `wp_join2`: then `main` owns `n`, 2); the load of `n`, the free of the
`Gate`. -/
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
  rw [K.main_eq, mainOf]
  fsym [inv_of_box (Lo := K.lo b) (kidOf := K.kidOf) hG,
    inv_spawn1 (Lo := K.lo b) (kidOf := K.kidOf),
    inv_spawn2 (Lo := K.lo b) (kidOf := K.kidOf),
    WP.liftMem_pure (projI (Lo := K.lo b) (kidOf := K.kidOf) _ _) rfl,
    K.open_wp b, wp_join1 (Lo := K.lo b) (kidOf := K.kidOf), wp_join2 (Lo := K.lo b) (kidOf := K.kidOf),
    StructLo.BlkOk.freeable, StructLo.BlkOk.of_blocks, allConsumed_of_threads, K.hsw, K.b_init,
    K.zM_bytes, K.zC_bytes, K.k_br, tailOf, K.fin_ret, hb]

/-! ## The results, for every instance -/

section Results

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} (io : Io) {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  (hM : (Mem.ofGlobals σ₀ gs).Knows (K.M.env ⟨⟩)) (hC : (Mem.ofGlobals σ₀ gs).Knows (K.C.env ⟨⟩))

include henv hfit hM hC

/-- **The gate gives 2 under every schedule** (every oracle `o`, every `fuel`), from globals that
hold the sync objects' environments: both waiters counted themselves. -/
theorem run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.main io) (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 2 := by
  obtain ⟨_, _, hv, -⟩ := (K.P gs.length).run_sound env (Proto.of_available henv)
    K.dispatch G0 (K.dispatch_wp _) (fun _ _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (K.main_wp _ hfit rfl (K.knows _ hM hC) rfl io) h
  exact hv

/-- **No run of the gate gives an error**, from such globals: no data race, no deadlock at a
futex, no `unreachable`, under every schedule. -/
theorem run_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o (K.main io) (Mem.ofGlobals σ₀ gs)).run ≠ some (.error e) :=
  (K.P gs.length).run_safe env (Proto.of_available henv) K.dispatch G0 rfl (K.dispatch_wp _)
    (fun _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (K.main_wp _ hfit rfl (K.knows _ hM hC) rfl io)

end Results

end IoGateCode

end Gate
end Zig
