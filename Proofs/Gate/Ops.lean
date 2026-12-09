import Proofs.Gate.Steps
import ZigLean.Sep.Full.Local
import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.LockSteps

/-!
# The operations of `gatePair`, once for every version

Each version's walk of `main` and the two waiters is its generated code; every step of it is a
lemma here, for every layout (`Layout`) and every implementation of the sync objects
(`MutexImpl`, `CondImpl`), as `Proofs/Handoff/Ops.lean` for the one-waiter hand-off:

- **`io`**: a read of the `Gate`'s `io` prefix, read-shared in the protocol's rest (`U_rec`,
  `io_rest`, `io_cov`; `StructLo.io_rest`).
- **Field pointers** (`projI`): the `Gate` is block 0 (`StructLo.proj`).
- **The sync objects**: `main`'s and a waiter's `lock` and `unlock`, a waiter's condition wait
  (`wp_cwait`, with the contract's client premises `cwait_ok`, `cwait_live`), `main`'s
  `broadcast` (`wp_broadcast`: the call snapshot `inv_bc`, the contract's history post and
  `bc_sated`).
- **`open` and `n`**: the holder's loads and stores, on the mutex's resource: the library's
  `FLock.Fits.wp_hold`, which the walks apply, with `U_holdStep`, `U_openStore` and
  `U_cntStore` (`nOf_cnt`: a waiter's store of `n + 1`).
- **A waiter's end** (`qkid`), **`main`'s joins** (`wp_join1`: it takes waiter 1's part,
  `U_join1`; `wp_join2`: waiter 2's part and the mutex's free resource, `FLock.Inv.take`, so
  `main` reads `n = 2` after the joins without the mutex; every clock is below `main`'s, waiter
  1's by `U.jc`) and **`main`'s free** (`wp_free`).
-/

namespace Zig
namespace Gate

open Conc Conc.Proto Full Full.FAssn

variable {Lo : Layout} {Tgt : Type} {kidOf : Tgt → Option Ptr}

/-! ## A read of `io` -/

/-- **A read of `n` bytes of `io`** (`n ≤ io`) by the current thread `t` keeps `U`: `io` is
read-shared, the condition's words and the futex queue stay. -/
theorem U_rec {G : ThreadId → Gh} {rX : Res} {m : Mem} {t : ThreadId} {n : Nat}
    (hu : U Lo G rX m) (hcs : m.clocks.size = m.threads.size) (hc : m.current = t)
    (ht : t < m.threads.size) (hj : joinedB m t = false) (hio : n ≤ Lo.io) :
    U Lo G rX (m.recordAt 0 0 n .read) := by
  have hok := Lo.ok
  have hclk := Conc.recordAt_le m 0 0 n .read
  have hoth : ∀ u, u ≠ t → (m.recordAt 0 0 n .read).clocks[u]! = m.clocks[u]! := fun u hu => by
    simp only [Mem.recordAt]; rw [Proto.getElem!_set!_ite, if_neg fun h => hu (h.1.trans hc)]
  obtain ⟨hwS, hhS⟩ := hu.ws.record_apart_native (b := 0) (o := 0) (len := n) (k := .read)
    (.inr (.inl (show 0 + n ≤ Lo.so by omega)))
  obtain ⟨hwE, hhE⟩ := hu.we.record_apart_native (b := 0) (o := 0) (len := n) (k := .read)
    (.inr (.inl (show 0 + n ≤ Lo.so + 4 by omega)))
  refine hu.congrHist (fun _ => rfl) hhS hhE hu.shape (hu.io.read (hc ▸ ht) hcs 0 0 n)
    (hu.rest.congr fun _ _ => rfl) hu.blk hwS hwE
    (hu.cinv.stay hhS hhE rfl rfl rfl (fun _ hw _ => hw) (fun _ _ h => h) (Nat.le_refl _) hclk)
    hu.hold (fun h0 j hj hr => ?_) hu.q rfl (hu.jc_step hj hoth (hclk 0))
  rcases hu.reg h0 j hj hr with h' | ⟨hlk, h'⟩
  · exact .inl (VClock.le_trans h' (hclk 0))
  · refine .inr ⟨hlk, ?_⟩
    rcases h' with ⟨u, hh, hle⟩ | hb
    · exact .inl ⟨u, hh, VClock.le_trans hle (hclk u)⟩
    · exact .inr (LockWord.before_atomics rfl hb)

/-- **`io` is in the protocol's rest** (the obligation of `FLock.Fits.wp_readRest`), for a layout
with an `io` prefix of `Io`'s size whose load alignment `a` divides the `Gate`'s. -/
theorem io_rest {a : Nat} (hio : Lo.io = Enc.size Io) (ha : a ∣ Lo.align) (G : ThreadId → Gh)
    (rX : Res) (m : Mem) (hu : U Lo G rX m) :
    ∃ r A S K' bs, up (bytesAt sPtr A S K' bs) r ∧
      (∀ l fc, r.heap l = some fc → rX.heap l = some fc) ∧ bs.size = Enc.size Io ∧
      Enc.decode bs = pure (⟨⟩ : Io) ∧ (A + sPtr.off.toNat) % a = 0 ∧ K' ≠ .constGlobal :=
  StructLo.io_rest (S := Lo.st) hio ha hu.rest

/-- `io`'s accesses cover its bytes (`FLock.Fits.wp_readRest`). -/
theorem io_cov (hio : Lo.io = Enc.size Io) :
    Conc.Covers Lo.st.IoR 0 sPtr.off.toNat (Enc.size Io) :=
  StructLo.io_cov (S := Lo.st) hio

/-! ## Field pointers and the threads -/

/-- A field pointer of the `Gate` from the protocol's invariant. -/
theorem projI {G : ThreadId → Gh} {m : Mem} (hi : (proto Lo kidOf).inv G m) {k : Nat}
    (hk : k ≤ Lo.size) : (ptrProject sPtr (·.add k)).run m = pure (sPtr.add k, m) := by
  obtain ⟨rX, -, hu⟩ := hi
  exact StructLo.proj (S := Lo.st) hu.blk hk

/-- The invariant at a stop of a live thread `t`. -/
theorem inv_cur {G : ThreadId → Gh} {m : Mem} (t : ThreadId) (hi : (proto Lo kidOf).inv G m)
    (hph : (G t).1.ph ≠ .gone) : (proto Lo kidOf).inv G { m with current := t } := by
  obtain ⟨-, -, -, h⟩ := (fitsL (Lo := Lo) (kidOf := kidOf)).cur t hi hph
  exact h

/-- `main` spawned every thread. -/
theorem spawners {Y : ThreadId → X} {m : Mem} (h : Shape Y m) : ∀ r ∈ m.threads, r.spawner = 0 :=
  spawners_of_getElem fun i hi => by
    have hk : ∀ u, Kid Y m u → u = i → m.threads[i].spawner = 0 := fun u ⟨j, hj, _⟩ e => by
      subst e; rw [Array.getElem?_eq_getElem hi] at hj; rw [Option.some.inj hj]
    have h0 : i = 0 → m.threads[i].spawner = 0 := fun e => by
      subst e; have h00 := h.1
      rw [Array.getElem?_eq_getElem hi] at h00; rw [Option.some.inj h00]
    obtain ⟨-, ⟨hs, -⟩ | ⟨hs, -, hk1, -⟩ | ⟨hs, -, -, -, hk1, hk2, -⟩⟩ := h
    · exact h0 (by omega)
    · rcases (by omega : i = 0 ∨ i = 1) with e | e
      · exact h0 e
      · exact hk 1 hk1 e.symm
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with e | e | e
      · exact h0 e
      · exact hk 1 hk1 e.symm
      · exact hk 2 hk2 e.symm

/-! ## The sync objects -/

section Sync

variable (mi : MutexImpl Tgt) (ci : CondImpl Tgt)

/-- **`main`'s `lock`** in `gateOpen` at `run`: it holds the mutex, at `hl`. -/
theorem wp_lockM (hLc : Lo.c = mi.c) {p : Ptr} (hp : p = (L Lo).ptr) (io : Io)
    {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res} (hpl : rM.Plain)
    (hi : (proto Lo kidOf).inv (upd G 0 (gO rM { ph := .run })) m) :
    (proto Lo kidOf).WP 0 (mi.lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      ∃ rL, (proto Lo kidOf).inv (upd G' 0 (gH rM rL { ph := .hl })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc, rL, hi'⟩ => ⟨hd, hc, rL, inv_hl hi'⟩)
    (mi.lock_wp fitsL rfl hp hLc 0 (gO rM { ph := .run }) rfl ⟨rfl, nofun⟩ trivial
      hpl.unmetered io G m d hi)

/-- **`main`'s `unlock`** at `opn`: out of the mutex, before its `broadcast`. -/
theorem wp_unlockM (hLc : Lo.c = mi.c) {p : Ptr} (hp : p = (L Lo).ptr) (io : Io)
    {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM rL : Res}
    (hi : (proto Lo kidOf).inv (upd G 0 (gH rM rL { ph := .opn })) m) (hc : m.current = 0) :
    (proto Lo kidOf).WP 0 (mi.unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = 0 ∧
      (proto Lo kidOf).inv (upd G' 0 (gO rM { ph := .out })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc', hi'⟩ => ⟨hd, hc', inv_out hi'⟩)
    (mi.unlock_wp fitsL rfl hp hLc 0 (gH rM rL { ph := .opn }) rfl ⟨rfl, nofun⟩ io G m d hi hc)

/-- **A waiter's `lock`** at `lk`: it holds the mutex, in its loop (`wl`). -/
theorem wp_lockK (hLc : Lo.c = mi.c) {p : Ptr} (hp : p = (L Lo).ptr) (io : Io) {t : ThreadId}
    (ht : t = 1 ∨ t = 2) {G : ThreadId → Gh} {m : Mem} {d : Nat} {rK : Res} (hpl : rK.Plain)
    (hi : (proto Lo kidOf).inv (upd G t (gO rK { ph := .lk })) m) :
    (proto Lo kidOf).WP t (mi.lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ rL, (proto Lo kidOf).inv (upd G' t (gH rK rL { ph := .wl })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc, rL, hi'⟩ => ⟨hd, hc, rL, inv_wl ht hi'⟩)
    (mi.lock_wp fitsL rfl hp hLc t (gO rK { ph := .lk }) rfl ⟨rfl, nofun⟩ trivial
      hpl.unmetered io G m d hi)

/-- **A waiter's `unlock`** at `cnt`: its end (`gone`, `fin`). -/
theorem wp_unlockK (hLc : Lo.c = mi.c) {p : Ptr} (hp : p = (L Lo).ptr) (io : Io) {t : ThreadId}
    (ht : t = 1 ∨ t = 2) {G : ThreadId → Gh} {m : Mem} {d : Nat} {rK rL : Res}
    (hi : (proto Lo kidOf).inv (upd G t (gH rK rL { ph := .cnt })) m) (hc : m.current = t) :
    (proto Lo kidOf).WP t (mi.unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      (proto Lo kidOf).inv (upd G' t (⟨.gone, rK, rnil⟩, { ph := .fin })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc', hi'⟩ => ⟨hd, hc', inv_fin ht hi'⟩)
    (mi.unlock_wp fitsL rfl hp hLc t (gH rK rL { ph := .cnt }) rfl ⟨rfl, nofun⟩ io G m d hi hc)

/-- **A waiter's condition wait**, holding the mutex in its loop after it read `open = false`:
the contract's client premises are `cwait_ok` and `cwait_live`. -/
theorem wp_cwait (hLc : Lo.c = ci.c) {p q : Ptr} (hp : p = Lo.WS.ptr) (hq : q = (L Lo).ptr)
    (io : Io) {t : ThreadId} (ht : t = 1 ∨ t = 2) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    {rK rL : Res} (hpl : rK.Plain)
    (hi : (proto Lo kidOf).inv (upd G t (gH rK rL { ph := .wl })) m) (hc : m.current = t)
    (ho : (G 0).2.ph.hasOpen = false) :
    (proto Lo kidOf).WP t (ci.wait p io q) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ rL', (proto Lo kidOf).inv (upd G' t (gH rK rL' { ph := .wl })) m') G m d := by
  obtain ⟨hroom, hent⟩ := cwait_ok (kid_ne ht) hi ho
  exact ci.wait_wp fitsC rfl hp hq hLc t (gH rK rL { ph := .wl }) rfl rfl ⟨rfl, nofun⟩ io G m d
    hroom hent (cwait_live t) hpl hi hc

/-- **`main`'s `broadcast`** at `out`, with its call snapshot (`inv_bc`): the contract's history
post (`CondImpl.broadcast_wp`, for every implementation) sates the state (`bc_sated`); to its
joins. -/
theorem wp_broadcast {p : Ptr} (hp : p = Lo.WS.ptr) (io : Io) {G : ThreadId → Gh} {m : Mem}
    {d : Nat} {rM : Res} (hpl : rM.Plain)
    (hi : (proto Lo kidOf).inv (upd G 0 (gO rM { ph := .out })) m) :
    (proto Lo kidOf).WP 0 (ci.broadcast p io) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      (proto Lo kidOf).inv (upd G' 0 (gO rM { ph := .jn })) m') G m d := by
  obtain ⟨_, -, hu⟩ := id hi
  exact WP.mono (fun _ _ _ _ ⟨hd, hc, hi', hs⟩ => ⟨hd, hc, inv_jn hi' (by
      obtain ⟨_, -, hu'⟩ := id hi'
      exact bc_sated hu (by rw [upd_self]; rfl) hu' (by rw [upd_self]; rfl) hs)⟩)
    (ci.broadcast_wp fitsC rfl hp 0 (gO rM { ph := .bc, sz := some ((C Lo).S.hist m).size }) rfl
      (.inl rfl) rfl io G m d hpl.unmetered (inv_bc hi))

end Sync

/-! ## `open` and `n` -/

/-! The mutex's holder steps on `open` and `n` are the library's `FLock.Fits.wp_hold`, which the
walks apply with the holder's new place: the loads keep `U` by `U_holdStep`, `main`'s store of
`open` moves it by `U_openStore`, a waiter's store of `n + 1` by `U_cntStore`. -/

/-- **A step of the mutex's holder `t` on its resource** keeps `U` at its places `x₀` (the frame
of the library's `FLock.Fits.wp_hold`). -/
theorem U_holdStep {G G' : ThreadId → Gh} {rX : Res} {hO : Heap} {m m' : Mem} {t : ThreadId}
    {rp rL r : Res} {x₀ : X} (hiL : (L Lo).Inv (upd G t (gH rp rL x₀)) rX m)
    (hu : U Lo (upd G t (gH rp rL x₀)) rX m)
    (hs : FStepIn (rsum ((L Lo).wordR m) rX).owned m m'
      ((rsum ((L Lo).wordR m) rX).shared.inter hO))
    (hL : (L Lo).Inv G' rX m') (hc : m.current = t) :
    U Lo (upd G t (gH rp r x₀)) rX m' := by
  have := U_stepIn (g := gH rp r x₀) hu hiL hs.cells hL (by rw [upd_self]; rfl)
    (by rw [upd_self]; rfl) (by rw [hc]; exact (hiL.ht (by rw [upd_self]; exact (by decide : LPh.holds ≠ LPh.gone))).2)
  rwa [upd_upd] at this

/-- **`main`'s store of `open`** holding the mutex (`hl → opn`). -/
theorem U_openStore {G G' : ThreadId → Gh} {rX : Res} {hO : Heap} {m m' : Mem} {rM rL r : Res}
    (hiL : (L Lo).Inv (upd G 0 (gH rM rL { ph := .hl })) rX m)
    (hu : U Lo (upd G 0 (gH rM rL { ph := .hl })) rX m)
    (hs : FStepIn (rsum ((L Lo).wordR m) rX).owned m m'
      ((rsum ((L Lo).wordR m) rX).shared.inter hO))
    (hL : (L Lo).Inv G' rX m') (hc : m.current = 0) :
    U Lo (upd G 0 (gH rM r { ph := .opn })) rX m' :=
  U_opn (U_holdStep hiL hu hs hL hc)

/-- **A waiter's store of `n + 1`** holding the mutex (`wl → cnt`). -/
theorem U_cntStore {G G' : ThreadId → Gh} {rX : Res} {hO : Heap} {m m' : Mem} {t : ThreadId}
    {rK rL r : Res} (ht : t = 1 ∨ t = 2)
    (hiL : (L Lo).Inv (upd G t (gH rK rL { ph := .wl })) rX m)
    (hu : U Lo (upd G t (gH rK rL { ph := .wl })) rX m)
    (hs : FStepIn (rsum ((L Lo).wordR m) rX).owned m m'
      ((rsum ((L Lo).wordR m) rX).shared.inter hO))
    (hL : (L Lo).Inv G' rX m') (hc : m.current = t) :
    U Lo (upd G t (gH rK r { ph := .cnt })) rX m' :=
  U_cnt (kid_ne ht) (U_holdStep hiL hu hs hL hc)

/-- `n` is at most 2. -/
theorem nOf_le (Y : ThreadId → X) : nOf Y ≤ 2 := by
  unfold nOf; split <;> split <;> omega

/-- **A waiter counts itself** (`wl → cnt`): `n` grows by one. -/
theorem nOf_cnt {G : ThreadId → Gh} {t : ThreadId} {g₀ g₁ : Gh} (ht : t = 1 ∨ t = 2)
    (h₀ : g₀.2.ph = .wl) (h₁ : g₁.2.ph = .cnt) :
    nOf (fun u => (upd G t g₁ u).2) = nOf (fun u => (upd G t g₀ u).2) + 1 := by
  unfold nOf
  rcases ht with rfl | rfl <;>
    simp only [upd_self, upd_ne _ _ (by decide : (2 : ThreadId) ≠ 1),
      upd_ne _ _ (by decide : (1 : ThreadId) ≠ 2), h₀, h₁] <;> simp [Ph.counted] <;> omega

/-! ## A waiter's end and `main`'s free -/

/-- **A waiter's end** (`QKid`): it is `gone` at `fin` and spawned no thread. Its part holds no
read share (`hrp`), so `main`'s join gathers none (`FLock.Inv.join`). -/
theorem qkid {t : ThreadId} (ht : t = 1 ∨ t = 2) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    {rK : Res} (hrp : ∀ l, rK.shared l = none)
    (hi : (proto Lo kidOf).inv (upd G t (⟨.gone, rK, rnil⟩, { ph := .fin })) m) :
    (proto Lo kidOf).QKid t () G m d := by
  refine ⟨_, hi, ⟨rfl, rfl, hrp⟩, fun _ => ?_⟩
  obtain ⟨rX, -, hu⟩ := hi
  exact joinedAll_of_main (spawners hu.shape) (Nat.pos_of_ne_zero (kid_ne ht))

/-! ## `main`'s joins -/

/-- **`main`'s first join keeps `U`**: waiter 1 is joined at its end, its clock below `main`'s
new one (the join merges it); `main` counts the join (`jd = 1`). A join keeps the blocks, the
atomics, the footprint, the heap, the futex queue and the number of threads, and the clocks grow. -/
theorem U_join1 {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {r : Res} (hu : U Lo G rX m)
    (h0 : (G 0).2 = { ph := .jn }) (hf : (G 1).2 = { ph := .fin })
    (hcs : m.clocks.size = m.threads.size)
    (hj : ((Thread.join 1).run { m with current := 0 }).run = some (.ok ((), m'))) :
    U Lo (upd G 0 (gO r { ph := .jn, jd := 1 })) rX m' := by
  obtain ⟨rec, hrec, -, hm'⟩ := join_eq hj
  have hth : m'.threads = m.threads.set! 1 { rec with joined := true } := by rw [hm']
  have hsz : m'.threads.size = m.threads.size := by rw [hth, Array.size_set!]
  have hfp : m'.footprint = m.footprint := by rw [hm']
  have hbl : m'.blocks = m.blocks := by rw [hm']
  have hat : m'.atomics = m.atomics := by rw [hm']
  have hwt : m'.waiters = m.waiters := by rw [hm']
  have hclk : ∀ u : Nat, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true := fun u => by
    rw [hm']; show VClock.le _ ((m.clocks.set! 0 _)[u]!) = true
    rw [Proto.getElem!_set!_ite]
    split
    · rename_i hu0; obtain ⟨rfl, -⟩ := hu0
      exact VClock.le_trans (VClock.le_bump _ _) (VClock.le_merge_left _ _)
    · exact VClock.le_refl _
  have hoth : ∀ u, u ≠ 0 → m'.clocks[u]! = m.clocks[u]! := fun u hu0 => by
    rw [hm']; show (m.clocks.set! 0 _)[u]! = _
    rw [Proto.getElem!_set!_ite, if_neg fun h => hu0 h.1]
  obtain ⟨h00, ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩ | ⟨hs3, -, -, -, ⟨j, hr1, -, -⟩, hk2, hy⟩⟩ := hu.shape
  · change (G 0).2 = _ at hy0; rw [h0] at hy0; cases hy0
  · change (G 0).2.ph = _ at hy0; rw [h0] at hy0; cases hy0
  obtain rfl : rec = _ := Option.some.inj (hrec.symm.trans hr1)
  have h1lt : 1 < m.threads.size := by rw [hs3]; decide
  have h10 : VClock.le (m'.clocks[1]!) (m'.clocks[0]!) = true := by
    rw [hoth 1 (by decide), hm']
    show VClock.le _ ((m.clocks.set! 0 (VClock.merge (VClock.bump (m.clocks[0]!) 0)
      (m.clocks[1]!)))[0]!) = true
    rw [Proto.getElem!_set!_ite, if_pos ⟨rfl, by omega⟩]
    exact VClock.le_merge_right _ _
  have hjB : ∀ u, u ≠ 1 → joinedB m' u = joinedB m u := fun u h => by
    unfold joinedB
    rw [hth, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_neg (Ne.symm h)]
  have hj1 : joinedB m' 1 = true := by
    unfold joinedB
    rw [hth, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_pos rfl, if_pos h1lt]
      <;> rfl
  obtain ⟨hwS, hhS⟩ := hu.ws.fields_size hbl hat hfp hsz hclk
  obtain ⟨hwE, hhE⟩ := hu.we.fields_size hbl hat hfp hsz hclk
  have hS : (C Lo).S.hist m' = (C Lo).S.hist m := hhS
  have hkE : Lo.WE.key m' = Lo.WE.key m := by subst hm'; rfl
  have hkL : (L Lo).key m' = (L Lo).key m := by subst hm'; rfl
  have hg0 : ∀ u, u ≠ 0 → upd G 0 (gO r { ph := .jn, jd := 1 }) u = G u := fun u e => upd_ne _ _ e
  have hI := (hu.cinv.stay hS hhE hkE hkL (by rw [hwt]) (fun w hw _ => by rw [hwt] at hw; exact hw)
    (fun _ _ h => by rw [hm']; exact h) (Nat.le_of_eq hsz.symm) hclk).out_upd
    (t := 0) (g := gO r { ph := .jn, jd := 1 }) (by show (G 0).2.c = _; rw [h0]) rfl
  refine ⟨⟨by rw [hth, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
      if_neg (by decide)]; exact h00, .inr (.inr ⟨by rw [hsz, hs3], by simp [gO, Ph.isMain], by simp [gO],
      by simp [gO], ⟨true, by
        rw [hth, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_pos rfl,
          if_pos h1lt] <;> rfl, by simp only [hg0 1 (by decide), hf, Ph.isKid],
        fun _ => by simp only [hg0 1 (by decide), hf]⟩,
      ?_, fun u hu' => by
        have := hy u hu'; simp only [hg0 u (by unfold ThreadId at *; omega)] at this ⊢; exact this⟩)⟩,
    fun e he hr => ?_, hu.rest.congr fun _ _ => (by subst hm'; rfl),
    hu.blk.of_block (fun _ blk hb => ⟨blk, by rw [hbl]; exact hb, rfl, rfl, rfl⟩), hwS, hwE, hI,
    (by rw [upd_self]; rfl),
    fun h => (by rw [upd_self] at h; cases h),
    fun h => (by rw [upd_self] at h; cases h),
    (by have := hu.epB; rw [h0] at this; rw [upd_self, hhE, FCond.lastS_congr hS]; exact this),
    fun u hc => ?_, fun h => (by rw [upd_self] at h; cases h),
    fun n h => (by rw [upd_self] at h; cases h),
    fun _ => (FCond.Sated.congr hS).mpr (hu.sat (by rw [h0])),
    fun w hw => by rw [hwt] at hw; rw [hkL, hkE]; exact hu.q w hw, fun u hc => ?_, fun u => ?_,
    fun u hj' => ?_⟩
  · -- waiter 2 is not the joined one
    obtain ⟨j2, hr2, hk, hf2⟩ := hk2
    refine ⟨j2, ?_, by simpa only [hg0 2 (by decide)] using hk,
      fun h => by simpa only [hg0 2 (by decide)] using hf2 h⟩
    rw [hth, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_neg (by decide)]
    exact hr2
  · -- `io`: the same accesses, the clocks grow
    rw [hfp] at he
    rcases hu.io e he hr with ⟨hk, u, hu', hle⟩ | h'
    · exact .inl ⟨hk, u, by rw [hsz]; exact hu', VClock.le_trans hle (hclk u)⟩
    · exact .inr fun u hu' => VClock.le_trans (h' u (by rw [← hsz]; exact hu')) (hclk u)
  · -- no thread is in the condition's critical code after `main`'s lock
    have : (G 0).2.ph.preLock = true := by
      by_cases e : u = 0
      · subst e; rw [upd_self] at hc; cases hc
      · rw [hg0 u e] at hc; exact hu.ent u hc
    rw [h0] at this; cases this
  · by_cases e : u = 0
    · subst e; rw [upd_self] at hc; exact absurd rfl hc
    · rw [hg0 u e] at hc ⊢; exact hu.xc u hc
  · rw [upd_self]
    by_cases e : u = 1
    · subst e; rw [hj1]; exact iff_of_true rfl ⟨Nat.le_refl _, Nat.le_refl _⟩
    · rw [hjB u e]
      have := hu.jn u; rw [h0] at this
      rw [this]; show 1 ≤ u ∧ u ≤ 0 ↔ 1 ≤ u ∧ u ≤ 1
      unfold ThreadId at *
      constructor <;> intro h <;> omega
  · by_cases e : u = 1
    · subst e; exact h10
    · rw [hjB u e] at hj'
      have := ((hu.jn u).mp hj').2; rw [h0] at this
      have h1 := ((hu.jn u).mp hj').1
      exact absurd (show u ≤ 0 from this) (by unfold ThreadId at *; omega)

/-- **`main`'s join of waiter 1** at `jn`: it takes the waiter's part, and waiter 1 is joined
(`jd = 1`, `U_join1`). The join is valid: no waiter is joined before it (`jn`). -/
theorem wp_join1 {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {rM : Res}
    (hi : (proto Lo kidOf).inv (upd G 0 (gO rM { ph := .jn })) m)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' rM', n = k + 1 → m'.current = 0 →
      (proto Lo kidOf).inv (upd G₁ 0 (gO rM' { ph := .jn, jd := 1 })) m' → Q ((), s) G₁ m' k) :
    (proto Lo kidOf).WP 0 ((joinC 1 : CM Tgt σ Unit).run s) Q G m n := by
  refine WP.joinC fun k hk => ⟨_, hi, fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨rX, hL, hu⟩ := hi₁
  have hX0 : (G₁ 0).2 = { ph := .jn } := by rw [hg]; rfl
  obtain ⟨-, ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩ | ⟨hs3, -, -, -, ⟨j, hr1, -, -⟩, -, -⟩⟩ := hu.shape
  · change (G₁ 0).2 = _ at hy0; rw [hX0] at hy0; cases hy0
  · change (G₁ 0).2.ph = _ at hy0; rw [hX0] at hy0; cases hy0
  have hj1 : joinedB m₁ 1 = false := by
    cases e : joinedB m₁ 1
    · rfl
    · have := ((hu.jn 1).mp e).2; rw [hX0] at this; exact absurd this (by decide)
  have hr1' : m₁.threads[1]? = some { spawner := 0, joined := false } := by
    cases j
    · exact hr1
    · exfalso; unfold joinedB at hj1; rw [hr1] at hj1; simp at hj1
  refine ⟨fun _ => ⟨by show (0 : Nat) < 1; decide, by rw [hs3]; decide, ⟨rfl, rfl, rfl⟩,
    by simp [Thread.joinValid, Mem.isGated, hr1']⟩, fun hfin => ⟨fun _ =>
    join_run (m := { m₁ with current := 0 }) hr1' rfl rfl, fun m' hj => ?_⟩⟩
  let g := gO (rsum rM ((L Lo).own G₁ m₁ 1)) { ph := .jn, jd := 1 }
  have hl := hL.join (t := 0) (u := 1) (g := g) (by decide) (by decide) (by rw [hg]; rfl)
    hfin.1 hj (by rw [hg]; rfl) rfl rfl (fun r hR => by
      show R Lo (fun u => (upd G₁ 0 g u).2) r
      rw [R_upd0 (g₀ := G₁ 0) (by show g.2.ph.hasOpen = _; rw [hX0]; rfl), upd_same]
      exact hR)
    fun l => .inr (hL.own_unshared (by rw [show (L Lo).ph (G₁ 1) = .gone from hfin.1]; rfl)
      hfin.2.2 l)
  have hU := U_join1 (r := rsum rM ((L Lo).own G₁ m₁ 1)) hu hX0 hfin.2.1 hL.w.csize hj
  have hc : m'.current = 0 := by obtain ⟨_, _, _, hm'⟩ := join_eq hj; rw [hm']
  exact h k G₁ m' _ hk hc ⟨rX, hl, hU⟩

/-- **`main`'s join of waiter 2** at `jn` after the first: every thread is joined, and `main`
takes the mutex's free resource (`FLock.Inv.take`): `n`, which is 2 (both waiters counted
themselves), and `open`. Every clock is below `main`'s: waiter 2's by the join, waiter 1's by
`jc`. -/
theorem wp_join2 {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {rM : Res}
    (hi : (proto Lo kidOf).inv (upd G 0 (gO rM { ph := .jn, jd := 1 })) m)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' (own : ThreadId → Res) (rX r : Res), n = k + 1 → m'.current = 0 →
      FOwned (upd own 0 r) rX m' →
      ((fun r => r = own 0) ⋆ ((up (pts (sPtr.add Lo.no) 4 (BitVec.ofNat 32 2)) ⋆
        up (pts (sPtr.add Lo.oo) 1 true)) ⋆ fun r => r = (L Lo).wordR m')) r →
      Lo.st.BlkOk m' → m'.ClocksLe → joinedAll 0 m' → m'.threads.size = 3 → Q ((), s) G₁ m' k) :
    (proto Lo kidOf).WP 0 ((joinC 2 : CM Tgt σ Unit).run s) Q G m n := by
  refine WP.joinC fun k hk => ⟨_, hi, fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨rX, hL, hu⟩ := hi₁
  have hX0 : (G₁ 0).2 = { ph := .jn, jd := 1 } := by rw [hg]; rfl
  obtain ⟨h00, ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩ |
    ⟨hs3, -, -, -, ⟨j1, hr1, -, hf1⟩, ⟨j2, hr2, -, -⟩, -⟩⟩ := hu.shape
  · change (G₁ 0).2 = _ at hy0; rw [hX0] at hy0; cases hy0
  · change (G₁ 0).2.ph = _ at hy0; rw [hX0] at hy0; cases hy0
  have hj1 : joinedB m₁ 1 = true := (hu.jn 1).mpr ⟨Nat.le_refl _, by rw [hX0]; exact Nat.le_refl _⟩
  obtain rfl : j1 = true := by
    cases j1
    · unfold joinedB at hj1; rw [hr1] at hj1; simp at hj1
    · rfl
  have hp1 : (G₁ 1).2.ph = .fin := hf1 rfl
  have hj2 : joinedB m₁ 2 = false := by
    cases e : joinedB m₁ 2
    · rfl
    · have := ((hu.jn 2).mp e).2; rw [hX0] at this; exact absurd this (by decide)
  have hr2' : m₁.threads[2]? = some { spawner := 0, joined := false } := by
    cases j2
    · exact hr2
    · exfalso; unfold joinedB at hj2; rw [hr2] at hj2; simp at hj2
  refine ⟨fun _ => ⟨by show (0 : Nat) < 2; decide, by rw [hs3]; decide, ⟨rfl, rfl, rfl⟩,
    by simp [Thread.joinValid, Mem.isGated, hr2']⟩, fun hfin => ⟨fun _ =>
    join_run (m := { m₁ with current := 0 }) hr2' rfl rfl, fun m' hj => ?_⟩⟩
  have hcs : m₁.clocks.size = 3 := by rw [hL.w.csize, hs3]
  -- every clock is below `main`'s: waiter 2's by the join, waiter 1's by `jc`
  have hcl : m'.ClocksLe := Mem.ClocksLe.join hj (by show 0 < m₁.clocks.size; omega)
    fun u hu' h2 => by
      have : u = 0 ∨ u = 1 := by simp only at hu'; omega
      rcases this with rfl | rfl
      · exact VClock.le_refl _
      · exact hu.jc 1 hj1
  obtain ⟨rec, -, -, hm'⟩ := join_eq hj
  have hc' : m'.current = 0 := by rw [hm']
  have hth : m'.threads = m₁.threads.set! 2 { rec with joined := true } := by rw [hm']
  have hs3' : m'.threads.size = 3 := by rw [hth, Array.size_set!, hs3]
  -- `main` takes waiter 2's part
  let g := gO (rsum rM ((L Lo).own G₁ m₁ 2)) { ph := .jn, jd := 1 }
  have hX : (fun u => (upd G₁ 0 g u).2) = fun u => (G₁ u).2 := by
    funext u
    by_cases e : u = 0
    · subst e; rw [upd_self, hX0] <;> rfl
    · rw [upd_ne _ _ e]
  have hL' := hL.join (t := 0) (u := 2) (g := g) (by decide) (by decide) (by rw [hg]; rfl)
    hfin.1 hj (by rw [hg]; rfl) rfl rfl (fun r hR => by
      show R Lo (fun u => (upd G₁ 0 g u).2) r
      rw [hX]; exact hR)
    fun l => .inr (hL.own_unshared (by rw [show (L Lo).ph (G₁ 2) = .gone from hfin.1]; rfl)
      hfin.2.2 l)
  -- the mutex is free: `main` is out, waiter 2 gone, waiter 1 joined
  have hF : (L Lo).Free (upd G₁ 0 g) := by
    intro u hu'
    by_cases h0 : u = 0
    · subst h0; simp only [FLock.pl, upd_self] at hu'; cases hu'
    · by_cases h2 : u = 2
      · subst h2; simp only [FLock.pl, upd_ne _ _ (by decide : (2 : ThreadId) ≠ 0)] at hu'
        rw [show (L Lo).ph (G₁ 2) = .gone from hfin.1] at hu'; cases hu'
      · obtain ⟨hlt, hjf⟩ := hL'.w.live u (LPh.ne_gone_of_held hu')
        rw [hs3'] at hlt
        obtain rfl : u = 1 := by unfold ThreadId at *; omega
        have : joinedB m' 1 = joinedB m₁ 1 := by
          unfold joinedB
          rw [hth, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_neg (by decide)]
        rw [this, hj1] at hjf; cases hjf
  have hall : ∀ u < m'.threads.size, VClock.le (m'.clocks[u]!) (m'.clocks[0]!) = true :=
    fun u hu' => by
      have := hcl u (by rw [hL'.w.csize]; exact hu'); rwa [hc'] at this
  obtain ⟨rL, hR, hsep, ho⟩ := hL'.take (t := 0) hF
    (by rw [upd_self]; exact (by decide : LPh.out ≠ LPh.gone)) hall
    (FLock.NoGather.of_R _ fun _ => .sep (.up _) (.up _))
  have hR2 : (up (pts (sPtr.add Lo.no) 4 (BitVec.ofNat 32 2)) ⋆
      up (pts (sPtr.add Lo.oo) 1 true)) rL := by
    have hR' : R Lo (fun u => (upd G₁ 0 g u).2) rL := hR
    rw [hX] at hR'
    have e : R Lo (fun u => (G₁ u).2) = (up (pts (sPtr.add Lo.no) 4 (BitVec.ofNat 32 2)) ⋆
        up (pts (sPtr.add Lo.oo) 1 true)) := by
      simp only [R, nOf, hp1, hfin.2.1, hX0] <;> rfl
    rw [e] at hR'; exact hR'
  refine h k G₁ m' _ rX _ hk hc' ho (sep_mono_right (fun _ h => sep_mono_left
    (fun r (h : r = rL) => by subst h; exact hR2) h) hsep) (StructLo.blk_of hL' hu.rest) hcl
    (fun r hr hsp => ?_) hs3'
  simp only [hth] at hr
  obtain ⟨i, hi', rfl⟩ := Array.mem_iff_getElem.mp hr
  simp only [Array.size_set!] at hi'
  simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds hi'] at hsp ⊢
  split
  · rfl
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [Array.getElem?_eq_getElem (by omega)] at h00; rw [Option.some.inj h00]
    · rw [Array.getElem?_eq_getElem (by omega)] at hr1; rw [Option.some.inj hr1]

/-- **`main`'s free of the `Gate`**: its end races with no access once every clock is below
`main`'s. -/
theorem wp_free {G : ThreadId → Gh} {m : Mem} {n : Nat} (hb : Lo.st.BlkOk m) (hcl : m.ClocksLe)
    {Q : Unit → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ m', m'.threads = m.threads → Q () G m' n) :
    (proto Lo kidOf).WP 0 (ConcM.liftMem (free sPtr) : ConcM Tgt Unit) Q G m n := by
  obtain ⟨blk, hblk, hl, -, hk⟩ := hb
  refine WP.liftMem (fun e he => (free_noErr hblk hl (hcl.freeRaces _ _) (by rw [hk]; nofun) e
    he).elim) fun _ m' hfr => ?_
  obtain ⟨b', blk', -, -, rfl⟩ := free_ok hfr
  exact ⟨rfl, h _ rfl⟩

end Gate
end Zig
