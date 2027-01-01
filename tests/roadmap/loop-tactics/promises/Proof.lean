import Promises.Inv
import ZigLean.Sep.Inv.Protocol

/-!
# Loops that a protocol's specification counts, by their generated invariants

One turn leads from `I k` to `I (k + 1)`, and one preparation makes one more thing ready: these are hypotheses. The loops'
invariants are what `Promises/Inv.lean` says.
-/

namespace Promises

open Zig Zig.Conc Zig.Conc.Proto

variable {Tgt γ : Type} (K : Promises Tgt)

/-- **`runTurns`** does what its statement says, for every protocol and every fact `I`. -/
theorem runTurns_wp (P : Proto Tgt γ) (t : ThreadId) (I : Nat → (ThreadId → γ) → Mem → Prop)
    (hturn : ∀ {k : Nat} {G : ThreadId → γ} {m : Mem} {d : Nat}, I k G m → m.current = t → k < 3 →
      P.WP t K.turn (fun _ G' m' d' => d' < d ∧ m'.current = t ∧ I (k + 1) G' m') G m d) :
    TurnsStmt K P t I := by
  intro G m d hi hc
  rw [K.runTurns_eq, runOf]
  fsym [WP.loop_within _ _ (Promises.turns.inv K t I (K.h default)), hturn, K.turns_eq, countOf, K.i_setI, K.h_setI,
    K.again_rep, K.again_stop, Promises.turns.inv]

/-- **`main`** makes four things ready, and the protocol starts. -/
theorem main_wp (Ready : Nat → Mem → Prop)
    (hprep : ∀ {k : Nat} {G : ThreadId → Nat} {m : Mem} {d : Nat}, (∀ j < k, Ready j m) → m.current = 0 → k < 4 →
      (after Ready).WP 0 K.prepare (fun _ G' m' d' => d' ≤ d ∧ G' = G ∧ m'.current = 0 ∧ ∀ j < k + 1, Ready j m') G m d)
    {m : Mem} {d : Nat} (hc : m.current = 0) :
    (after Ready).WP 0 K.main (fun _ G' m' _ => (after Ready : Proto Tgt Nat).inv G' m') (fun _ => 0) m d := by
  rw [K.main_eq, runOf]
  fsym [WP.loop_meas _ _ (Promises.fill.inv K Ready (K.h default)) (Promises.fill.meas K), hprep, K.fill_eq, countOf,
    K.i_setI, K.h_setI, K.again_rep, K.again_stop, Promises.fill.inv, Promises.fill.meas, after]
  omega

end Promises
