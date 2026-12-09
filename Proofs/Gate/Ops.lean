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
- **A waiter's end** (`qkid`) and **`main`'s free** (`wp_free`).

`main`'s joins and its read of `n` after them are not here yet: the read takes the mutex's free
resource (`FLock.Inv.take`), which needs the first joined waiter's clock below `main`'s at the
second join, and `U` cannot keep that fact while a code step of the condition may be a joined
thread's (engine-ledger row `prim-step-live`).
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

/-- **A waiter's end** (`QKid`): it is `gone` at `fin` and spawned no thread. -/
theorem qkid {t : ThreadId} (ht : t = 1 ∨ t = 2) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    {rK : Res} (hi : (proto Lo kidOf).inv (upd G t (⟨.gone, rK, rnil⟩, { ph := .fin })) m) :
    (proto Lo kidOf).QKid t () G m d := by
  refine ⟨_, hi, ⟨rfl, rfl⟩, fun _ => ?_⟩
  obtain ⟨rX, -, hu⟩ := hi
  exact joinedAll_of_main (spawners hu.shape) (Nat.pos_of_ne_zero (kid_ne ht))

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
