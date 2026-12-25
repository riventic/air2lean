import Proofs.Shared.Handoff.Start
import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Sync.Event
import ZigLean.Sep.Fsym.Auto
import ZigLean.Sep.Sync.LockSteps
import ZigLean.Sep.Thread.WPSteps

/-!
# The operations of `handoff`, once for every version

Each version's walk of `main` and the producer (`Proofs/Shared/Handoff/IoCode.lean`, once for every `Io`
translation; `Proofs/Shared/Handoff/ThreadCode.lean`, once for every `std.Thread` translation) is its
generated code; every step of it is a lemma here, for
every layout (`Layout`) and every implementation of the sync objects (`MutexImpl`, `CondImpl`,
`EventImpl`):

- **`io`** (0.16.0 and 0.17.1 only): a read of the `Box`'s `io` prefix, which is read-shared in the
  protocol's rest (the library's `FLock.Fits.wp_readIo`; a read's record keeps `U`: `U_rec`).
  Its alignment comes from the rest's bytes of `io` (`StructLo.IoRest`), so the layout needs an
  `io` prefix whose load alignment divides the `Box`'s.
- **Field pointers** (`projI`): the `Box` is one block (`StructLo.proj`).
- **The sync objects** (each rule takes that the protocol gives the object's environment, `gives`):
  `main`'s and the producer's `lock` and `unlock`, `main`'s condition wait (`wp_cwait`, with the
  contract's client premises from `Proofs/Shared/Handoff/Steps.lean`; `wp_cwaitCancel`, the
  cancelable one; `wp_cwaitTimeout`, the one with a timeout), the producer's `signal` and
  `set`, `main`'s event wait.
- **`v` and `ready`**: the producer's stores and `main`'s loads, on the mutex's resource: the
  library's `FLock.Fits.wp_hold`, which the walks apply, with `U_holdStep` and `U_storeHeld`.
- **The producer's end** (`QKid`) and **`main`'s join and free**.
-/

namespace Zig
namespace Handoff

open Conc Conc.Proto Zig Zig.FAssn

variable {Lo : Layout} {Tgt : Type} {prodOf : Tgt → Option Ptr}

/-! ## A read of `io` -/

/-- **A read of `n` bytes of `io`** (`n ≤ io`) by the current thread `t` keeps `U`: `io` is
read-shared, the three words and the futex queue stay. -/
theorem U_rec {G : ThreadId → Gh} {rX : Res} {m : Mem} {t : ThreadId} {n : Nat}
    (hu : U Lo G rX m) (hcs : m.clocks.size = m.threads.size) (hc : m.current = t)
    (ht : t < m.threads.size) (hn : 0 < n) (hio : n ≤ Lo.io) :
    U Lo G rX (m.recordAt Lo.b 0 n .read) := by
  have hok := Lo.ok
  have hclk := Conc.recordAt_le m Lo.b 0 n .read
  have hnw (W : Word 32 4) (hW : Three Lo W) : 0 + n ≤ W.o := by
    have := three_o hW
    omega
  obtain ⟨hwS, hhS⟩ := hu.ws.record_apart_native (b := Lo.b) (o := 0) (len := n) (k := .read)
    (.inr (.inl (hnw _ (.inl rfl))))
  obtain ⟨hwE, hhE⟩ := hu.we.record_apart_native (b := Lo.b) (o := 0) (len := n) (k := .read)
    (.inr (.inl (hnw _ (.inr (.inl rfl)))))
  obtain ⟨hwV, hhV⟩ := hu.wv.record_apart_native (b := Lo.b) (o := 0) (len := n) (k := .read)
    (.inr (.inl (hnw _ (.inr (.inr rfl)))))
  refine hu.congrHist (fun _ => ⟨rfl, rfl, rfl⟩) hhS hhE hu.shape
    (hu.io.read (hc ▸ ht) hcs Lo.b 0 n) (hu.rest.congr fun _ _ => rfl) hu.blk hwS hwE hwV
    (hu.cinv.stay hhS hhE rfl rfl rfl (fun _ hw _ => hw) (fun _ _ h => h) (Nat.le_refl _) hclk)
    (hu.einv.frame (t := t) (fun _ _ => rfl) rfl rfl hhV rfl hclk (Nat.le_refl _) id id
      hu.einv.fresh rfl rfl)
    hu.hold (fun j hj => ?_) (fun h1 => ?_) hu.q
  · rcases hu.reg j hj with h' | ⟨hlk, h'⟩
    · exact .inl (VClock.le_trans h' (hclk 1))
    · refine .inr ⟨hlk, ?_⟩
      rcases h' with ⟨hh, hle⟩ | hb
      · exact .inl ⟨hh, VClock.le_trans hle (hclk 0)⟩
      · exact .inr (LockWord.before_atomics rfl hb)
  · show ((Lo.WV.hist _)[(Lo.WV.hist _).size - 1]!).Val _; rw [hhV]; exact hu.fin h1

/-! ## Field pointers -/

/-- A field pointer of the `Box` from the protocol's invariant (`StructLo.proj`). -/
theorem projI {G : ThreadId → Gh} {m : Mem} (hi : (proto Lo prodOf).inv G m) {k : Nat}
    (hk : k ≤ Lo.size) : (ptrProject Lo.st.ptr (·.add k)).run m = pure (Lo.st.ptr.add k, m) := by
  obtain ⟨rX, -, hu⟩ := hi
  exact StructLo.proj (S := Lo.st) hu.blk hk

/-! ## The threads -/

/-- `main` spawned every thread. -/
theorem spawners {Y : ThreadId → X} {m : Mem} (h : Shape Lo Y m) : ∀ r ∈ m.threads, r.spawner = 0 :=
  spawners_of_two h.1 rfl (h.2.imp (·.1) fun h => ⟨h.1, _, h.2.1, rfl⟩)

/-! ## `main`'s part -/

/-- `main`'s part while it keeps a resource `K` for its waits, next to the plain mode: a clock's
state for a wait with a timeout, or its `threadlocal` instances. -/
abbrev timed (K : FAssn) : FAssn := K ⋆ fun r => r.Plain

theorem timed_plain {K : FAssn} {r : Res} (h : timed K r) : r.Plain := by
  obtain ⟨_, _, -, rfl, -, h⟩ := h; exact h.rsum_right _

/-- `main`'s part after its spawn (`inv_of_box_part`), when it started with `K`. -/
theorem timed_start {K : FAssn} {r : Res} (h : ((fun _ => True) ⋆ (K ⋆ plain)) r) : timed K r := by
  rw [sep_left_comm_eq] at h
  exact sep_mono_right (fun _ h => Res.plain_of_sep h) h

/-! ## `main`'s start -/

/-- **The `Box`'s bytes after `main`'s stores**, in the pieces of `inv_start` (a layout whose
parts follow each other: `io`, the mutex, the three words, `v`, `ready`, the padding). -/
theorem box_split {r : Res} {A : Nat} {bs : Array Byte} (hs : bs.size = Lo.size)
    (hc : Lo.io = Lo.mo ∧ Lo.mo + 4 = Lo.so ∧ Lo.so + 12 = Lo.xo ∧ Lo.xo + 4 = Lo.ro)
    (h : up (bytesAt Lo.st.ptr A Lo.size .stack bs) r) :
    (up (bytesAt Lo.st.ptr A Lo.size .stack (bs.extract 0 Lo.io)) ⋆
      (up (bytesAt (Lo.st.ptr.add Lo.mo) A Lo.size .stack (bs.extract Lo.mo (Lo.mo + 4))) ⋆
      (up (bytesAt (Lo.st.ptr.add Lo.so) A Lo.size .stack (bs.extract Lo.so (Lo.so + 12))) ⋆
      (up (bytesAt (Lo.st.ptr.add Lo.xo) A Lo.size .stack (bs.extract Lo.xo (Lo.xo + 4))) ⋆
      (up (bytesAt (Lo.st.ptr.add Lo.ro) A Lo.size .stack (bs.extract Lo.ro (Lo.ro + 1))) ⋆
       up (bytesAt (Lo.st.ptr.add (Lo.ro + 1)) A Lo.size .stack
        (bs.extract (Lo.ro + 1) Lo.size))))))) r := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hok := Lo.ok
  have h0 := up_sep ⟨bytesAt_split h.1 (k := Lo.io) (by omega), h.2⟩
  rw [hs] at h0
  refine sep_mono_right (fun _ hr => ?_) h0
  rw [h1] at hr
  refine sep_mono_right (fun _ hr => ?_) (StructLo.split_at hr (b := Lo.mo + 4) (by omega) (by omega)
    (by omega))
  rw [h2] at hr
  refine sep_mono_right (fun _ hr => ?_) (StructLo.split_at hr (b := Lo.so + 12) (by omega) (by omega)
    (by omega))
  rw [h3] at hr
  refine sep_mono_right (fun _ hr => ?_) (StructLo.split_at hr (b := Lo.xo + 4) (by omega) (by omega)
    (by omega))
  rw [h4] at hr
  exact StructLo.split_at hr (b := Lo.ro + 1) (by omega) (by omega) (by omega)

theorem sep_box {I W B V Rd P b pl : FAssn} {r : Res}
    (h : (((I ⋆ (W ⋆ (B ⋆ (V ⋆ (Rd ⋆ P))))) ⋆ b) ⋆ pl) r) :
    (((P ⋆ pl) ⋆ ((V ⋆ Rd) ⋆ W)) ⋆ (B ⋆ (I ⋆ b))) r := by
  have e : (((I ⋆ (W ⋆ (B ⋆ (V ⋆ (Rd ⋆ P))))) ⋆ b) ⋆ pl) =
      (((P ⋆ pl) ⋆ ((V ⋆ Rd) ⋆ W)) ⋆ (B ⋆ (I ⋆ b))) := by
    ac_rfl
  rw [e] at h; exact h

section Start

variable {m : Mem} {r rG : Res} {A : Nat} {bs : Array Byte} (hG : Backdrop Lo.env rG)
  (ho : FOwned (upd (fun _ => rnil) 0 r) rG m)
  (hs : bs.size = Lo.size)
  (hc : Lo.io = Lo.mo ∧ Lo.mo + 4 = Lo.so ∧ Lo.so + 12 = Lo.xo ∧ Lo.xo + 4 = Lo.ro)
  (hW : bs.extract Lo.mo (Lo.mo + 4) = Enc.encode (0 : BitVec 32))
  (hC : bs.extract Lo.so (Lo.so + 8) = Enc.encode (0 : BitVec 64))
  (hV' : bs.extract (Lo.so + 8) (Lo.so + 12) = Enc.encode (0 : BitVec 32))
  (hV : bs.extract Lo.xo (Lo.xo + 4) = Enc.encode (0 : BitVec 32))
  (hR : bs.extract Lo.ro (Lo.ro + 1) = Lo.eb.enc.encode false)
  (hIo : Lo.io = Enc.size Io → bs.extract 0 Lo.io = Enc.encode (⟨⟩ : Io))
  (hA : A % Lo.align = 0) (hth : m.threads = #[{ spawner := 0, joined := true, tls := Lo.tls }])
  (hat : m.atomics = #[]) (hq : m.waiters = #[])

include hG ho hs hc hW hC hV' hV hR hIo hA hth hat hq

/-- **Before the spawn**: `main` owns the `Box` after its stores (the bytes `bs`, whose mutex,
three words, `v` and `ready` are 0 and `false`), with its extent, and `Q`. The
protocol's invariant holds with `main`'s part the padding and `Q`. -/
theorem inv_of_box_part {Q : FAssn}
    (hF : ((up (bytesAt Lo.st.ptr A Lo.size .stack bs) ⋆ bext Lo.b Lo.size .stack) ⋆ Q) r) :
    ∃ rM, ((fun _ => True) ⋆ Q) rM ∧ (proto Lo prodOf).inv (upd G0 0 (gO rM { ph := .pre })) m := by
  have hok := Lo.ok
  obtain ⟨_, _, hd, rfl, ⟨rM, _, hdM, rfl, hpM, ⟨_, rW, hdRW, rfl, ⟨rV, rRd, hdVR, rfl, hV₁, hR₁⟩,
    hW₁⟩⟩, ⟨rB, rIO, hdB, rfl, hB₁, hIO⟩⟩ :=
    sep_box (sep_mono_left (fun _ h => sep_mono_left (fun _ h => box_split hs hc h) h) hF)
  refine ⟨rM, sep_mono_left (fun _ _ => trivial) hpM, ?_⟩
  rw [hW] at hW₁; rw [hV] at hV₁; rw [hR] at hR₁
  have hsz : (bs.extract Lo.so (Lo.so + 12)).size = 12 := by simp; omega
  have hx : ∀ k, k ≤ 8 → (bs.extract Lo.so (Lo.so + 12)).extract k (k + 4) =
      bs.extract (Lo.so + k) (Lo.so + k + 4) := fun k hk => by
    rw [Array.extract_extract]; congr 1 <;> omega
  -- the condition's two words: the halves of its 8 bytes
  have hc : ∀ k, k ≤ 4 → (bs.extract Lo.so (Lo.so + 12)).extract k (k + 4) =
      (Enc.encode (0 : BitVec 64)).extract k (k + 4) := fun k hk => by
    rw [← hC, Array.extract_extract, Array.extract_extract]; congr 1 <;> omega
  have hio : (bs.extract 0 Lo.io).size = Lo.io := by simp; omega
  exact inv_start (own := fun _ => rnil) hG ho (fun _ _ => rfl) hd hdM hdRW hdVR hdB
    ⟨A, _, hA, hio, fun h => by rw [hIo (hio.symm.trans h)]; exact LawfulEnc.decode_encode _, hIO⟩
    hW₁ hB₁ hV₁ hR₁ hsz (by rw [hc 0 (by omega)]; decide +kernel)
    (by rw [hc 4 (by omega)]; decide +kernel) (by rw [hx 8 (by omega)]; exact hV') hA hth hat hq

/-- **Before the spawn**: `main` owns the `Box` after its stores (the bytes `bs`, whose mutex,
three words, `v` and `ready` are 0 and `false`), with its extent, and the plain mode. The
protocol's invariant holds with `main`'s part the padding and the plain mode (`Res.Plain`: its
sync waits may use stack blocks, `CondImpl.wait_wp`, `EventImpl.wait_wp`). -/
theorem inv_of_box
    (hF : ((up (bytesAt Lo.st.ptr A Lo.size .stack bs) ⋆ bext Lo.b Lo.size .stack) ⋆ plain) r) :
    ∃ rM, rM.Plain ∧ (proto Lo prodOf).inv (upd G0 0 (gO rM { ph := .pre })) m := by
  obtain ⟨rM, hQ, hi⟩ := inv_of_box_part hG ho hs hc hW hC hV' hV hR hIo hA hth hat hq hF
  exact ⟨rM, Res.plain_of_sep hQ, hi⟩

/-- `inv_of_box_part` for a `main` that starts with `K` and the plain mode. -/
theorem inv_of_box_timed {K : FAssn}
    (hF : ((up (bytesAt Lo.st.ptr A Lo.size .stack bs) ⋆ bext Lo.b Lo.size .stack) ⋆
      (K ⋆ plain)) r) :
    ∃ rM, timed K rM ∧ (proto Lo prodOf).inv (upd G0 0 (gO rM { ph := .pre })) m := by
  obtain ⟨rM, hQ, hi⟩ := inv_of_box_part hG ho hs hc hW hC hV' hV hR hIo hA hth hat hq hF
  exact ⟨rM, timed_start hQ, hi⟩

end Start

/-! ## The sync objects -/

section Sync

variable {ι : Type} (mi : MutexImpl Tgt ι) (ci : CondImpl Tgt ι) (ei : EventImpl Tgt ι)

-- the producer's `threadlocal` instances
variable {i : Array (BlockId × BlockId)}

/-- **The producer's `lock`**: it holds the mutex, at `hl`. -/
theorem wp_lockP (hLc : Lo.c = mi.c) {p : Ptr} (hp : p = (L Lo).ptr) (io : ι)
    (hgv : (proto Lo prodOf).Gives (mi.env io))
    {G : ThreadId → Gh} {m : Mem} {d : Nat} {rp : Res} (hpP : rp.Plain)
    (hi : (proto Lo prodOf).inv (upd G 1 (gO rp { ph := .lk, tls := i })) m) :
    (proto Lo prodOf).WP 1 (mi.lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = 1 ∧
      ∃ rL, (proto Lo prodOf).inv (upd G' 1 (gH rp rL { ph := .hl, tls := i })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc, rL, hi'⟩ => ⟨hd, hc, rL, inv_hl hi'⟩)
    (mi.lock_wp fitsL rfl hp hLc 1 (gO rp { ph := .lk, tls := i }) rfl ⟨rfl, rfl, nofun, nofun⟩ trivial
      hpP io hgv G m d hi)

/-- **The producer's `unlock`** at `rdy`: it is out of the mutex, to its `signal`. -/
theorem wp_unlockP (hLc : Lo.c = mi.c) {p : Ptr} (hp : p = (L Lo).ptr) (io : ι)
    (hgv : (proto Lo prodOf).Gives (mi.env io))
    {G : ThreadId → Gh} {m : Mem} {d : Nat} {rp rL : Res} (hpP : rp.Plain)
    (hi : (proto Lo prodOf).inv (upd G 1 (gH rp rL { ph := .rdy, tls := i })) m)
    (hc : m.current = 1) :
    (proto Lo prodOf).WP 1 (mi.unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = 1 ∧
      (proto Lo prodOf).inv (upd G' 1 (gO rp { ph := .sg, tls := i })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc', hi'⟩ => ⟨hd, hc', inv_sg hi'⟩)
    (mi.unlock_wp fitsL rfl hp hLc 1 (gH rp rL { ph := .rdy, tls := i }) rfl
      ⟨rfl, rfl, nofun, nofun⟩ (mi.unlock_unmetered_pre _ _ hpP.unmetered) io hgv G m d hi hc)

/-- **`main`'s `lock`** at `run`. -/
theorem wp_lockM (hLc : Lo.c = mi.c) {p : Ptr} (hp : p = (L Lo).ptr) (io : ι)
    (hgv : (proto Lo prodOf).Gives (mi.env io))
    {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM : Res} (hpM : rM.Plain)
    (hi : (proto Lo prodOf).inv (upd G 0 (gO rM { ph := .run })) m) :
    (proto Lo prodOf).WP 0 (mi.lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      ∃ rL, (proto Lo prodOf).inv (upd G' 0 (gH rM rL { ph := .run })) m') G m d :=
  mi.lock_wp fitsL rfl hp hLc 0 (gO rM { ph := .run }) rfl ⟨rfl, rfl, nofun, nofun⟩ trivial
    hpM io hgv G m d hi

/-- **`main`'s `unlock`** at `run`, which stays there: `main` locks again. -/
theorem wp_unlockRun (hLc : Lo.c = mi.c) {p : Ptr} (hp : p = (L Lo).ptr) (io : ι)
    (hgv : (proto Lo prodOf).Gives (mi.env io))
    {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM rL : Res} (hpM : rM.Plain)
    (hi : (proto Lo prodOf).inv (upd G 0 (gH rM rL { ph := .run })) m) (hc : m.current = 0) :
    (proto Lo prodOf).WP 0 (mi.unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = 0 ∧
      (proto Lo prodOf).inv (upd G' 0 (gO rM { ph := .run })) m') G m d :=
  mi.unlock_wp fitsL rfl hp hLc 0 (gH rM rL { ph := .run }) rfl
    ⟨rfl, rfl, nofun, nofun⟩ (mi.unlock_unmetered_pre _ _ hpM.unmetered) io hgv G m d hi hc

/-- **`main`'s `unlock`** at `run`: out of the mutex, to the event's wait. -/
theorem wp_unlockM (hLc : Lo.c = mi.c) {p : Ptr} (hp : p = (L Lo).ptr) (io : ι)
    (hgv : (proto Lo prodOf).Gives (mi.env io))
    {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM rL : Res} (hpM : rM.Plain)
    (hi : (proto Lo prodOf).inv (upd G 0 (gH rM rL { ph := .run })) m) (hc : m.current = 0) :
    (proto Lo prodOf).WP 0 (mi.unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = 0 ∧
      (proto Lo prodOf).inv (upd G' 0 (gO rM { ph := .ev })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc', hi'⟩ => ⟨hd, hc', inv_ev hi'⟩)
    (wp_unlockRun mi hLc hp io hgv hpM hi hc)

/-- **`main`'s condition wait**, holding the mutex at `run` after it read `ready = false`. -/
theorem wp_cwait (hLc : Lo.c = ci.c) {p q : Ptr} (hp : p = Lo.WS.ptr) (hq : q = (L Lo).ptr)
    (io : ι) (hgv : (proto Lo prodOf).Gives (ci.env io))
    {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM rL : Res} (hpl : rM.Plain)
    (hi : (proto Lo prodOf).inv (upd G 0 (gH rM rL { ph := .run })) m) (hc : m.current = 0)
    (hr : (G 1).2.ph.hasR = false) :
    (proto Lo prodOf).WP 0 (ci.wait p io q) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      ∃ rL', (proto Lo prodOf).inv (upd G' 0 (gH rM rL' { ph := .run })) m') G m d := by
  obtain ⟨hroom, hent⟩ := cwait_ok hi hr
  exact ci.wait_wp fitsC rfl hp hq hLc 0 (gH rM rL { ph := .run }) rfl rfl
    ⟨rfl, rfl, nofun, nofun⟩ io hgv G m d hroom hent cwait_live hpl hi hc

/-- **`main`'s cancelable condition wait** (`CondCancelImpl`), as `wp_cwait`: `main` holds the mutex
again, with a wake-up or with `error.Canceled`. It is the only waiter, so a canceled one owes no
wake. `hrdy`: the implementation can take a cancel request at `main`'s part (`Ready`). -/
theorem wp_cwaitCancel (cci : CondCancelImpl Tgt ι) (hLc : Lo.c = cci.c) {p q : Ptr}
    (hp : p = Lo.WS.ptr) (hq : q = (L Lo).ptr) (io : ι)
    (hgv : (proto Lo prodOf).Gives (cci.cancelEnv io))
    {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM rL : Res} (hpl : rM.Plain)
    (hrdy : ∀ G₁ m₁, (L Lo).part (G₁ 0) = rM → m₁.current = 0 → (proto Lo prodOf).inv G₁ m₁ →
      cci.Ready 0 rM m₁)
    (hi : (proto Lo prodOf).inv (upd G 0 (gH rM rL { ph := .run })) m) (hc : m.current = 0)
    (hr : (G 1).2.ph.hasR = false) :
    (proto Lo prodOf).WP 0 (cci.waitCancelable p io q) (fun r G' m' d' => d' < d ∧ m'.current = 0 ∧
      (r = .ok () ∨ r = .error "Canceled") ∧
      ∃ rL', (proto Lo prodOf).inv (upd G' 0 (gH rM rL' { ph := .run })) m') G m d := by
  obtain ⟨hroom, hent⟩ := cwait_ok hi hr
  refine WP.mono (fun _ _ _ _ ⟨hd, hc', hr', hi'⟩ => ⟨hd, hc', hr'.imp_right And.left, hi'⟩)
    (cci.wait_cancelable_wp fitsC rfl hp hq hLc 0 (gH rM rL { ph := .run }) rfl rfl
      ⟨rfl, rfl, nofun, nofun⟩ rfl (.inr fun G₁ rX m₁ hu _ => ?_) io hgv G m d hroom hent
      cwait_live (fun G₁ m₁ _ => hrdy G₁ m₁) hpl hi hc)
  rw [wlast hu.cinv fun u hr => hu.wait0 (CPh.isReg_waits hr)]
  split <;> decide

/-- `ready` is what `main`, the holder of the mutex, read: its held resource `rL` has the byte, also
in a later state of the protocol. -/
theorem hasR_held {G G' : ThreadId → Gh} {rL : Res} {m m' : Mem} {rM rM' : Res}
    (hi : (proto Lo prodOf).inv (upd G 0 (gH rM rL { ph := .run })) m)
    (hi' : (proto Lo prodOf).inv (upd G' 0 (gH rM' rL { ph := .run })) m') :
    (G' 1).2.ph.hasR = (G 1).2.ph.hasR := by
  have key : ∀ {G : ThreadId → Gh} {m : Mem} {rM : Res},
      (proto Lo prodOf).inv (upd G 0 (gH rM rL { ph := .run })) m →
      (up (@pts Bool Lo.eb.enc (Lo.st.ptr.add Lo.ro) 1 (G 1).2.ph.hasR) ⋆ fun _ => True) rL := by
    rintro G m rM ⟨rX, hL, -⟩
    have h := hL.res 0 (by rw [upd_self]; rfl)
    rw [upd_self] at h
    obtain ⟨r₁, r₂, hd, he, -, h₂⟩ := h
    simp only [upd0_1] at h₂
    exact sep_comm (⟨r₁, r₂, hd, he, trivial, h₂⟩ : ((fun _ => True) ⋆ _) rL)
  exact @pts_agree Bool Lo.eb.enc _ _ _ _ _ _ _ _ (key hi') (key hi)

/-- **`main`'s condition wait with a timeout** (`CondTimedImpl`), as `wp_cwaitCancel`: `main` holds
the mutex again and has the clock's state, with a wake-up, with `error.Canceled` when a request was
pending, or with `error.Timeout`. The contract asks for the room and the entry in every later state,
since the clock may stop: `main` holds the mutex, so `ready` is still what it read (`hasR_held`) and
the producer is still before its lock (`cwait_ok`). -/
theorem wp_cwaitTimeout {T : Type} {Ok Expired : T → Prop} (cti : CondTimedImpl Tgt ι Ok Expired)
    (hLc : Lo.c = cti.c) {p q : Ptr} (hp : p = Lo.WS.ptr) (hq : q = (L Lo).ptr) (io : ι)
    (hgv : (proto Lo prodOf).Gives (cti.timedEnv io)) {to : T} (hto : Ok to)
    {G : ThreadId → Gh} {m : Mem} {d : Nat} {rM rL : Res} (hK : timed (cti.clock io) rM)
    (hrdy : ∀ G₁ m₁ r, timed (cti.clock io) r → (L Lo).part (G₁ 0) = r → m₁.current = 0 →
      (proto Lo prodOf).inv G₁ m₁ → cti.Ready 0 r m₁)
    (hi : (proto Lo prodOf).inv (upd G 0 (gH rM rL { ph := .run })) m) (hc : m.current = 0)
    (hr : (G 1).2.ph.hasR = false) :
    (proto Lo prodOf).WP 0 (cti.waitTimeout p io q to) (fun r G' m' d' => d' < d ∧ m'.current = 0 ∧
      (r = .ok () ∨ (r = .error "Canceled" ∧ ∃ m₀, cti.Pending 0 m₀) ∨
        r = .error "Timeout" ∧ Expired to) ∧
      ∃ rM' rL', timed (cti.clock io) rM' ∧
        (proto Lo prodOf).inv (upd G' 0 (gH rM' rL' { ph := .run })) m') G m d := by
  obtain ⟨rR, rF, hdis, rfl, hK, hpl⟩ := hK
  have hr' : ∀ {G₁ : ThreadId → Gh} {m₁ : Mem} {rM' : Res},
      (proto Lo prodOf).inv (upd G₁ 0 (gH rM' rL { ph := .run })) m₁ →
      (G₁ 1).2.ph.hasR = false := fun h => (hasR_held hi h).trans hr
  refine WP.mono ?_
    (cti.wait_timeout_wp_resource fitsC rfl hp hq hLc 0 (gH (rsum rR rF) rL { ph := .run }) rfl rfl
      ⟨rfl, rfl, nofun, nofun⟩ rfl (.inr fun G₁ rX m₁ hu _ => ?_) io hgv to hto G m d rR rF hK hpl
      hdis rfl (fun G₁ m₁ rR' _ _ hi₁ => (cwait_ok hi₁ (hr' hi₁)).1)
      (fun G₁ m₁ rR' _ _ hi₁ => (cwait_ok hi₁ (hr' hi₁)).2) (fun _ => cwait_live)
      (fun G₁ m₁ rR' hK' hdis' _ hr₁ => hrdy G₁ m₁ _ ⟨rR', rF, hdis', rfl, hK', hpl⟩ hr₁) hi hc)
  · rintro r G' m' d' ⟨hd, hc', hr₁, rR', rL', hK', hdis', hi'⟩
    exact ⟨hd, hc', hr₁.imp_right (Or.imp_left fun ⟨h, _, m₀, _, _, hp⟩ => ⟨h, m₀, hp⟩), _, rL',
      ⟨rR', rF, hdis', rfl, hK', hpl⟩, hi'⟩
  · rw [wlast hu.cinv fun u hr => hu.wait0 (CPh.isReg_waits hr)]
    split <;> decide

/-- **The producer's `signal`** at `sg`, with its call snapshot (`inv_snap`): a registered `main`
is signalled (`signal_sig`); to the event's `set`. -/
theorem wp_signal {p : Ptr} (hp : p = Lo.WS.ptr) (io : ι)
    (hgv : (proto Lo prodOf).Gives (ci.env io))
    {G : ThreadId → Gh} {m : Mem} {d : Nat} {rp : Res} (hpl : rp.Plain)
    (hi : (proto Lo prodOf).inv (upd G 1 (gO rp { ph := .sg, tls := i })) m) :
    (proto Lo prodOf).WP 1 (ci.signal p io) (fun _ G' m' d' => d' < d ∧ m'.current = 1 ∧
      (proto Lo prodOf).inv (upd G' 1 (gO rp { ph := .st, tls := i })) m') G m d := by
  obtain ⟨_, -, hu⟩ := id hi
  exact WP.mono (fun _ _ _ _ ⟨hd, hc, hi', hs⟩ => ⟨hd, hc, inv_st hi' fun hr => by
      obtain ⟨_, -, hu'⟩ := id hi'
      exact signal_sig hu (by rw [upd_self]; rfl) hu' (by rw [upd_self]; rfl) hs
        (by rw [upd1_0]; exact hr)⟩)
    (ci.signal_wp fitsC rfl hp 1 (gO rp { ph := .sg, sz := some (Lo.WS.hist m).size, tls := i }) rfl
      (.inl rfl) rfl io hgv G m d hpl.unmetered (inv_snap hi))

/-- **The producer's `broadcast`** at `sg`, in place of its `signal`: the contract's broadcast
(`CondImpl.broadcast_wp`, for every implementation) returns the history post with `all = true`,
which gives the signal's (`FCond.SigPost.mono`), so a registered `main` is signalled
(`signal_sig`); to the event's `set`. -/
theorem wp_broadcast {p : Ptr} (hp : p = Lo.WS.ptr) (io : ι)
    (hgv : (proto Lo prodOf).Gives (ci.env io))
    {G : ThreadId → Gh} {m : Mem} {d : Nat} {rp : Res} (hpl : rp.Plain)
    (hi : (proto Lo prodOf).inv (upd G 1 (gO rp { ph := .sg, tls := i })) m) :
    (proto Lo prodOf).WP 1 (ci.broadcast p io) (fun _ G' m' d' => d' < d ∧ m'.current = 1 ∧
      (proto Lo prodOf).inv (upd G' 1 (gO rp { ph := .st, tls := i })) m') G m d := by
  obtain ⟨_, -, hu⟩ := id hi
  exact WP.mono (fun _ _ _ _ ⟨hd, hc, hi', hs⟩ => ⟨hd, hc, inv_st hi' fun hr => by
      obtain ⟨_, -, hu'⟩ := id hi'
      exact signal_sig hu (by rw [upd_self]; rfl) hu' (by rw [upd_self]; rfl) hs.mono
        (by rw [upd1_0]; exact hr)⟩)
    (ci.broadcast_wp fitsC rfl hp 1 (gO rp { ph := .sg, sz := some (Lo.WS.hist m).size, tls := i }) rfl
      (.inl rfl) rfl io hgv G m d hpl.unmetered (inv_snap hi))

/-- **The producer's `set`** at `st`: the event is set. The producer still has its part (`inv_fin`). -/
theorem wp_setPart {p : Ptr} (hp : p = Lo.WV.ptr) (io : ι)
    (hgv : (proto Lo prodOf).Gives (ei.env io)) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    {rp : Res} (hpl : rp.Plain)
    (hi : (proto Lo prodOf).inv (upd G 1 (gO rp { ph := .st, tls := i })) m) :
    (proto Lo prodOf).WP 1 (ei.set p io) (fun _ G' m' d' => d' < d ∧ m'.current = 1 ∧
      (proto Lo prodOf).inv (upd G' 1 (gO rp { ph := .fin, tls := i })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc, hs, hi'⟩ => ⟨hd, hc, inv_fin hi' (hs fun _ h => h)⟩)
    (ei.set_wp fitsE rfl hp 1 (gO rp { ph := .st, tls := i }) rfl (.inl rfl) (.inl rfl)
      (fun h => by cases h) io hgv G m d hpl.unmetered hi)

/-- **The producer's `set`** at `st`, as its last step: the event is set; the producer's end. -/
theorem wp_set {p : Ptr} (hp : p = Lo.WV.ptr) (io : ι)
    (hgv : (proto Lo prodOf).Gives (ei.env io)) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    {rp : Res} (hpl : rp.Plain)
    (hi : (proto Lo prodOf).inv (upd G 1 (gO rp { ph := .st, tls := i })) m) :
    (proto Lo prodOf).WP 1 (ei.set p io) (fun _ G' m' d' => d' < d ∧ m'.current = 1 ∧
      (proto Lo prodOf).inv (upd G' 1 (⟨.gone, rp, rnil⟩, { ph := .fin, tls := i })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc, hi'⟩ => ⟨hd, hc, inv_end hi'⟩) (wp_setPart ei hp io hgv hpl hi)

/-- **`main`'s event wait** at `ev`: to its join. -/
theorem wp_ewait {p : Ptr} (hp : p = Lo.WV.ptr) (io : ι)
    (hgv : (proto Lo prodOf).Gives (ei.env io)) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    {rM : Res} (hpl : rM.Plain) (hi : (proto Lo prodOf).inv (upd G 0 (gO rM { ph := .ev })) m) :
    (proto Lo prodOf).WP 0 (ei.wait p io) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      (proto Lo prodOf).inv (upd G' 0 (gO rM { ph := .joins })) m') G m d := by
  obtain ⟨hone, hhb⟩ := ewait_ok hi
  exact WP.mono (fun _ _ _ _ ⟨hd, hc, _, _, hi'⟩ => ⟨hd, hc, inv_joins hi'⟩)
    (ei.wait_wp fitsE rfl hp 0 (gO rM { ph := .ev }) rfl rfl (.inl rfl) io hgv G m d
      hone hhb (.of_places ewait_live) hpl hi)

/-- **`main`'s event wait** from `run`, out of the mutex (`wp_unlockRun`): to its join. -/
theorem wp_ewaitRun {p : Ptr} (hp : p = Lo.WV.ptr) (io : ι)
    (hgv : (proto Lo prodOf).Gives (ei.env io)) {G : ThreadId → Gh} {m : Mem} {d : Nat}
    {rM : Res} (hpl : rM.Plain) (hi : (proto Lo prodOf).inv (upd G 0 (gO rM { ph := .run })) m) :
    (proto Lo prodOf).WP 0 (ei.wait p io) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      (proto Lo prodOf).inv (upd G' 0 (gO rM { ph := .joins })) m') G m d :=
  wp_ewait ei hp io hgv hpl (inv_ev hi)

end Sync

/-! ## `v` and `ready` -/

/-! The mutex's holder steps on `v` and `ready` are the library's `FLock.Fits.wp_hold`, which the
walks apply with the holder's new place: `main`'s loads keep `U` by `U_holdStep`, the producer's
stores by `U_storeHeld`; `main` reads `v = 7` once the producer stored `ready` (`vOf_ready`). -/

/-- **`main`'s step at `run` on the mutex's resource** (`FLock.Fits.wp_hold`), whatever its part `rM`
is: `main` stays at `run` with it. -/
theorem wp_holdRun {α : Type} {x : MemM α} {G G' : ThreadId → Gh} {Pa : FAssn} {Qa : α → FAssn}
    {m : Mem} {d : Nat} {rM rL : Res} {Q : α → (ThreadId → Gh) → Mem → Nat → Prop}
    (hi : (proto Lo prodOf).inv (upd G' 0 (gH rM rL { ph := .run })) m) (hc : m.current = 0)
    (htt : FTTriple Pa x Qa)
    (hpa : ∀ r, (L Lo).R (upd G' 0 (gH rM rL { ph := .run })) r → Pa r)
    (hR : ∀ a r, Qa a r → (L Lo).R (upd G' 0 (gH rM r { ph := .run })) r)
    (h : ∀ a m' r, m'.current = 0 → Qa a r →
      (proto Lo prodOf).inv (upd G' 0 (gH rM r { ph := .run })) m' → Q a G m' d) :
    (proto Lo prodOf).WP 0 (ConcM.liftMem x) Q G m d :=
  fitsL.wp_hold (g' := fun r => gH rM r { ph := .run }) hi hc (by rw [upd_self]; rfl) htt hpa
    (fun a r hq => by rw [upd_upd]; exact hR a r hq) (fun r => by rw [upd_self]; exact ⟨rfl, rfl, rfl⟩)
    (fun rX m' r hiL hu _ hs _ hL => by rw [upd_upd] at hL ⊢; exact U_holdStep hiL hu hs hL)
    fun a m' r hc' _ hq hi' => h a m' r hc' hq (by rwa [upd_upd] at hi')

/-- **The producer's stores of `v` and `ready`**, holding the mutex, keep `U` (the obligation of
`FLock.Fits.wp_hold` from `x₀` to `x₁`). -/
theorem U_storeHeld {G : ThreadId → Gh} {rX : Res} {hO : Heap} {m m' : Mem} {rp rL r : Res}
    {x₀ x₁ : X}
    (hu : U Lo (upd G 1 (gH rp rL x₀)) rX m) (hiL : (L Lo).Inv (upd G 1 (gH rp rL x₀)) rX m)
    (hs : FStepIn (rsum ((L Lo).wordR m) rX).owned m m' ((rsum ((L Lo).wordR m) rX).shared.inter hO))
    (hL : (L Lo).Inv (upd G 1 (gH rp r x₁)) rX m')
    (hp₀ : x₀ = { ph := .hl, tls := x₁.tls } ∨ x₀ = { ph := .v7, tls := x₁.tls })
    (hp₁ : x₁ = { ph := .v7, tls := x₀.tls } ∨ x₁ = { ph := .rdy, tls := x₀.tls }) :
    U Lo (upd G 1 (gH rp r x₁)) rX m' := by
  obtain ⟨p₀, h₀, rfl⟩ : ∃ p, (p = .hl ∨ p = .v7) ∧ x₀ = { ph := p, tls := x₁.tls } := by
    rcases hp₀ with h | h <;> exact ⟨_, by simp, h⟩
  obtain ⟨p₁, h₁, h⟩ : ∃ p, (p = .v7 ∨ p = .rdy) ∧ x₁ = { ph := p, tls := x₁.tls } := by
    rcases hp₁ with h | h <;> exact ⟨_, by simp, h⟩
  clear hp₀ hp₁
  generalize x₁.tls = i at h hu hiL
  subst h
  exact U_store h₀ h₁ hL (U_holdStep hiL hu hs hL)

/-- `v` is 7 once the producer stored `ready`. -/
theorem vOf_ready {x : X} (hr : x.ph.hasR = true) : vOf x = 7 := by
  unfold vOf; revert hr; cases x.ph <;> decide

/-! ## The producer's end and `main`'s join -/

/-- **The producer's end** (`QKid`): it is `gone` at `fin` and spawned no thread. -/
theorem qkid {G : ThreadId → Gh} {m : Mem} {d : Nat} {rp : Res} {i : Array (BlockId × BlockId)}
    (hi : (proto Lo prodOf).inv (upd G 1 (⟨.gone, rp, rnil⟩, { ph := .fin, tls := i })) m) :
    (proto Lo prodOf).QKid 1 () G m d := by
  refine ⟨_, hi, ⟨rfl, rfl, rfl, rfl⟩, fun _ => ?_⟩
  obtain ⟨rX, -, hu⟩ := hi
  exact joinedAll_of_main (spawners hu.shape) (by decide)

/-- **`main`'s join of the producer** at `joins`: then every thread is joined, the `Box` is
block 0 and every clock is below `main`'s. -/
theorem wp_join {σ : Type} {s : σ} {G : ThreadId → Gh} {m : Mem} {n : Nat} {rM : Res}
    (hi : (proto Lo prodOf).inv (upd G 0 (gO rM { ph := .joins })) m)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k G₁ m', n = k + 1 → Lo.st.BlkOk m' → m'.ClocksLe → joinedAll 0 m' → Q ((), s) G₁ m' k) :
    (proto Lo prodOf).WP 0 ((joinC 1 : CM Tgt σ Unit).run s) Q G m n := by
  refine WP.joinC fun k hk => ⟨_, hi, fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨rX, hL, hu⟩ := hi₁
  obtain ⟨h00, ⟨-, h0, -⟩ | ⟨hs2, hr1, -⟩⟩ := hu.shape
  · exfalso; change (G₁ 0).2 = _ at h0; rw [hg] at h0; cases h0
  refine ⟨fun _ => ⟨by show (0 : Nat) < 1; decide, by rw [hs2]; decide, ⟨rfl, rfl⟩,
    by simp [Thread.joinValid, Mem.isGated, hr1]⟩, fun _ => ⟨fun _ =>
    join_run (m := { m₁ with current := 0 }) hr1 rfl rfl, fun m' hj => ?_⟩⟩
  obtain ⟨rec, -, -, hm'⟩ := join_eq hj
  refine h k G₁ m' hk (by rw [hm']; exact hu.blk)
    (Mem.ClocksLe.join2 hj (by rw [hL.w.csize, hs2])) fun r hr hsp => ?_
  have hth : m'.threads = m₁.threads.set! 1 { rec with joined := true } := by rw [hm']
  simp only [hth] at hr
  obtain ⟨i, hi', rfl⟩ := Array.mem_iff_getElem.mp hr
  simp only [Array.size_set!] at hi'
  simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds hi'] at hsp ⊢
  split
  · rfl
  · obtain rfl : i = 0 := by omega
    rw [Array.getElem?_eq_getElem (by omega)] at h00
    rw [Option.some.inj h00]

end Handoff
end Zig
