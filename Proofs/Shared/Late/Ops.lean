import Proofs.Shared.Late.Start

/-!
# The operations of the second phase of `late`, once for every version

Each step of the generated code of `main`, the bystander and the producer is a rule here, for every layout
and every implementation of the sync objects (`MutexImpl`, `CondImpl`, `EventImpl`), from the contracts
alone: field pointers (`projI`), the producer's and `main`'s `lock` and `unlock`, `main`'s condition wait,
the producer's `signal`, `main`'s event `set` and the bystander's event `wait`. The accesses to `v` and
`ready` are the library's `FLock.Fits.wp_hold` with `U_holdStep` and `U_storeHeld`; the joins are
`wp_join2` and `wp_join3`.
-/

namespace Zig
namespace Late

open Zig.Handoff (Layout)
open Conc Conc.Proto Zig Zig.FAssn

variable {Lo : Layout} {Tgt : Type} {kidOf : Tgt → Option (Bool × Ptr)}

/-- A field pointer of the `Box` from the protocol's invariant (`StructLo.proj`). -/
theorem projI {G : ThreadId → Gh} {m : Mem} (hi : (proto Lo kidOf).inv G m) {k : Nat}
    (hk : k ≤ Lo.size) : (ptrProject Lo.st.ptr (·.add k)).run m = pure (Lo.st.ptr.add k, m) := by
  obtain ⟨rX, -, hu⟩ := hi
  exact StructLo.proj (S := Lo.st) hu.blk hk

variable {ι : Type} (mi : MutexImpl Tgt ι) (ci : CondImpl Tgt ι) (ei : EventImpl Tgt ι)
  {p q : Ptr} {G : ThreadId → Gh} {m : Mem} {d : Nat} {rp rM rL : Res}

/-! ## The producer -/

/-- **The producer's `lock`**: it holds the mutex, at `hl`. -/
theorem wp_lockP (hLc : Lo.c = mi.c) (hp : p = (L Lo).ptr) (io : ι)
    (hgv : (proto Lo kidOf).Gives (mi.env io)) (hpP : rp.Plain)
    (hi : (proto Lo kidOf).inv (upd G 3 (gO rp { ph := .lk })) m) :
    (proto Lo kidOf).WP 3 (mi.lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = 3 ∧
      ∃ rL, (proto Lo kidOf).inv (upd G' 3 (gH rp rL { ph := .hl })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc, rL, hi'⟩ => ⟨hd, hc, rL, inv_hl hi'⟩)
    (mi.lock_wp fitsL rfl hp hLc 3 (gO rp { ph := .lk }) rfl ⟨rfl, rfl, nofun, nofun⟩ trivial
      hpP io hgv G m d hi)

/-- **The producer's `unlock`** at `rdy`: it is out of the mutex, to its `signal`. -/
theorem wp_unlockP (hLc : Lo.c = mi.c) (hp : p = (L Lo).ptr) (io : ι)
    (hgv : (proto Lo kidOf).Gives (mi.env io)) (hpP : rp.Plain)
    (hi : (proto Lo kidOf).inv (upd G 3 (gH rp rL { ph := .rdy })) m) (hc : m.current = 3) :
    (proto Lo kidOf).WP 3 (mi.unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = 3 ∧
      (proto Lo kidOf).inv (upd G' 3 (gO rp { ph := .sg })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc', hi'⟩ => ⟨hd, hc', inv_sgZ (.inl rfl) (.inl rfl) hi'⟩)
    (mi.unlock_wp fitsL rfl hp hLc 3 (gH rp rL { ph := .rdy }) rfl
      ⟨rfl, rfl, nofun, nofun⟩ (mi.unlock_unmetered_pre _ _ hpP.unmetered) io hgv G m d hi hc)

/-- **The producer's `signal`** at `sg`, with its call snapshot (`inv_sgZ`): a registered `main` is
signalled (`signal_sig`). It is the producer's last step. -/
theorem wp_signal (hp : p = Lo.WS.ptr) (io : ι) (hgv : (proto Lo kidOf).Gives (ci.env io))
    (hpl : rp.Plain) (hi : (proto Lo kidOf).inv (upd G 3 (gO rp { ph := .sg })) m) :
    (proto Lo kidOf).WP 3 (ci.signal p io) (fun _ G' m' d' => d' < d ∧ m'.current = 3 ∧
      (proto Lo kidOf).inv (upd G' 3 (⟨.gone, rp, rnil⟩, { ph := .fin })) m') G m d := by
  have hi₀ := inv_sgZ (.inr rfl) (.inr rfl) hi
  obtain ⟨_, -, hu⟩ := id hi₀
  exact WP.mono (fun _ _ _ _ ⟨hd, hc, hi', hs⟩ => ⟨hd, hc, inv_fin hi' fun hr => by
      obtain ⟨_, -, hu'⟩ := id hi'
      exact signal_sig hu (by rw [upd_self]; rfl) hu' (by rw [upd_self]; rfl) hs
        (by rw [upd3_0]; exact hr)⟩)
    (ci.signal_wp fitsC rfl hp 3 (gO rp { ph := .sg, sz := some (Lo.WS.hist m).size }) rfl
      (.inl rfl) rfl io hgv G m d hpl.unmetered hi₀)

/-! ## `main` -/

/-- **`main`'s `lock`** at `run`. -/
theorem wp_lockM (hLc : Lo.c = mi.c) (hp : p = (L Lo).ptr) (io : ι)
    (hgv : (proto Lo kidOf).Gives (mi.env io)) (hpM : rM.Plain)
    (hi : (proto Lo kidOf).inv (upd G 0 (gO rM { ph := .run })) m) :
    (proto Lo kidOf).WP 0 (mi.lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      ∃ rL, (proto Lo kidOf).inv (upd G' 0 (gH rM rL { ph := .run })) m') G m d :=
  mi.lock_wp fitsL rfl hp hLc 0 (gO rM { ph := .run }) rfl ⟨rfl, rfl, nofun, nofun⟩ trivial
    hpM io hgv G m d hi

/-- **`main`'s `unlock`** at `run`: out of the mutex, to the event's `set`. -/
theorem wp_unlockM (hLc : Lo.c = mi.c) (hp : p = (L Lo).ptr) (io : ι)
    (hgv : (proto Lo kidOf).Gives (mi.env io)) (hpM : rM.Plain)
    (hi : (proto Lo kidOf).inv (upd G 0 (gH rM rL { ph := .run })) m) (hc : m.current = 0) :
    (proto Lo kidOf).WP 0 (mi.unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = 0 ∧
      (proto Lo kidOf).inv (upd G' 0 (gO rM { ph := .st })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc', hi'⟩ => ⟨hd, hc', inv_st hi'⟩)
    (mi.unlock_wp fitsL rfl hp hLc 0 (gH rM rL { ph := .run }) rfl
      ⟨rfl, rfl, nofun, nofun⟩ (mi.unlock_unmetered_pre _ _ hpM.unmetered) io hgv G m d hi hc)

/-- **`main`'s condition wait**, holding the mutex at `run` after it read `ready = false`. The
bystander may sleep at the event meanwhile. -/
theorem wp_cwait (hLc : Lo.c = ci.c) (hp : p = Lo.WS.ptr) (hq : q = (L Lo).ptr)
    (io : ι) (hgv : (proto Lo kidOf).Gives (ci.env io)) (hpl : rM.Plain)
    (hi : (proto Lo kidOf).inv (upd G 0 (gH rM rL { ph := .run })) m) (hc : m.current = 0)
    (hr : (G 3).2.ph.hasR = false) :
    (proto Lo kidOf).WP 0 (ci.wait p io q) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      ∃ rL', (proto Lo kidOf).inv (upd G' 0 (gH rM rL' { ph := .run })) m') G m d := by
  obtain ⟨hroom, hent⟩ := cwait_ok hi hr
  exact ci.wait_wp fitsC rfl hp hq hLc 0 (gH rM rL { ph := .run }) rfl rfl
    ⟨rfl, rfl, nofun, nofun⟩ io hgv G m d hroom hent cwait_live hpl hi hc

/-- **`main`'s `set`** at `st`: the event is set, to its joins. -/
theorem wp_set (hp : p = Lo.WV.ptr) (io : ι) (hgv : (proto Lo kidOf).Gives (ei.env io))
    (hpl : rM.Plain) (hi : (proto Lo kidOf).inv (upd G 0 (gO rM { ph := .st })) m) :
    (proto Lo kidOf).WP 0 (ei.set p io) (fun _ G' m' d' => d' < d ∧ m'.current = 0 ∧
      (proto Lo kidOf).inv (upd G' 0 (gO rM { ph := .jn })) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc, hs, hi'⟩ => ⟨hd, hc, inv_jn hi' (hs fun _ h => h)⟩)
    (ei.set_wp fitsE rfl hp 0 (gO rM { ph := .st }) rfl (.inl rfl) rfl
      (fun h => by cases h) io hgv G m d hpl.unmetered hi)

/-! ## The bystander -/

/-- **The bystander's event wait** at `bw`, its last step. -/
theorem wp_ewait (hp : p = Lo.WV.ptr) (io : ι) (hgv : (proto Lo kidOf).Gives (ei.env io))
    (hpl : rp.Plain) (hi : (proto Lo kidOf).inv (upd G 2 (gO rp { ph := .bw })) m) :
    (proto Lo kidOf).WP 2 (ei.wait p io) (fun _ G' m' d' => d' < d ∧ m'.current = 2 ∧
      (proto Lo kidOf).inv (upd G' 2 (⟨.gone, rp, rnil⟩, { ph := .bf })) m') G m d := by
  obtain ⟨hone, hhb⟩ := ewait_ok hi
  exact WP.mono (fun _ _ _ _ ⟨hd, hc, _, _, hi'⟩ => ⟨hd, hc, inv_bf hi'⟩)
    (ei.wait_wp fitsE rfl hp 2 (gO rp { ph := .bw }) rfl rfl rfl io hgv G m d
      hone hhb (.of_places ewait_live) hpl hi)

end Late
end Zig
