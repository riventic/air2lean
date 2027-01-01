import Reads.Inv
import ZigLean.Sep.Inv.Protocol

/-!
# The loops that read the event's word, by their generated invariants

A waiter at `w0` reads the word until the event is set: it ends out of the event's code, with fewer stops left. The
invariants are `Reads/Inv.lean`'s; nothing here says where the waiter is between two reads, or bounds the stops there.
-/

namespace Reads

open Zig Zig.Conc Zig.Conc.Proto

variable {Tgt γ : Type} (K : Reads Tgt) {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- **`runSpin`**: the loop goes round where the read gave `unset` (the waiter is at `w0`) and where it gave `waiting`
(`w1`). -/
theorem runSpin_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) {t : ThreadId} {g : γ}
    (hg : E.ph g = .w0) (hgo : L.ph g = .out) (hu : 0 < (L.part g).gh.ac.frag .unmetered) {G : ThreadId → γ} {m : Mem}
    {d : Nat} (hi : P.inv (upd G t g) m) :
    P.WP t (K.runSpin E.W.ptr) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧ E.IsSet m' ∧
      P.inv (upd G' t (E.set g .out)) m') G m d := by
  rw [K.runSpin_eq, readOf]
  fsym [FEvent.wp_load hE (g := g) (t := t), FEvent.wp_load hE (g := E.set g _) (t := t),
    hE.wp_tick_unmetered (g := E.set g _) (t := t), WP.loop_within _ _ (Reads.spin.inv P t E g),
    E.ph_set, E.set_set, hE.lph, hE.lpart, EPh.Waiting, K.spin_eq, spinOf, K.st_setSt, K.again_rep, K.again_stop,
    Reads.spin.inv]

/-- **`runDoze`**: the waiter registers itself (`w1`), or reads that it is registered, and then reads the word as long as it
is `waiting`. -/
theorem runDoze_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) {t : ThreadId} {g : γ}
    (hg : E.ph g = .w0) (hgo : L.ph g = .out) (hu : 0 < (L.part g).gh.ac.frag .unmetered) {G : ThreadId → γ} {m : Mem}
    {d : Nat} (hi : P.inv (upd G t g) m) :
    P.WP t (K.runDoze E.W.ptr) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧ E.IsSet m' ∧
      P.inv (upd G' t (E.set g .out)) m') G m d := by
  rw [K.runDoze_eq, enterOf]
  fsym [FEvent.wp_cas hE (g := g) (t := t), FEvent.wp_load hE (g := E.set g .w1) (t := t),
    hE.wp_tick_unmetered (g := E.set g .w1) (t := t), WP.loop_within _ _ (Reads.doze.inv P t E g),
    E.ph_set, E.set_set, hE.lph, hE.lpart, EPh.Waiting, K.doze_eq, dozeOf, K.st_setSt, K.again_rep, K.again_stop,
    Reads.doze.inv]

end Reads
