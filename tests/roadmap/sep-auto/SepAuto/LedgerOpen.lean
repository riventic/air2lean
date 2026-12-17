import ZigLean.Sep.Full.AutoAll
import ZigLean.Sep.Full.LockRules
import ZigLean.Sep.Full.Event

/-!
# Open engine-ledger rows: the smallest goal `fsym` does not close

One example for each open row of `assurance/engine-ledger.json` that has a small repro. Each is
an **expected failure**: the goal is true, `fsym` leaves it, and `fail_if_success` keeps the
example green until the engine closes it. When a row is fixed its example here fails; then the
goal moves to the regressions (`Walk.lean`, `Update.lean`, `WP*.lean`, …) as a theorem and the row
closes.
-/

namespace SepAuto.LedgerOpen

open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto

set_option linter.unusedVariables false

/-! ## Row 66: regions -/

/-- An empty region beside the whole one. -/
example (p : Ptr) (A S : Nat) (K : BlockKind) (bs : Array Byte) (hb : 0 < bs.size) : True := by
  fail_if_success
    have : FTotalTriple (up (regionIn p A S K 1 bs)) (pure () : MemM Unit)
        (fun _ => (FAssn.ex fun pad : Array Byte =>
            ⟪pad.size = 0⟫ ⋆ up (regionIn p A S K 1 pad)) ⋆ up (regionIn p A S K 1 bs)) := by
      fsym
      done
  trivial

/-- A carve at the start of a region, to a larger alignment that the start has. -/
example (p : Ptr) (A S : Nat) (K : BlockKind) (bs : Array Byte) (k : Nat) (hk : k ≤ bs.size)
    (hp : 8 ∣ p.off.toNat) (hA : 8 ∣ A) : True := by
  fail_if_success
    have : FTotalTriple (up (regionIn p A S K 1 bs)) (pure () : MemM Unit)
        (fun _ => up (regionIn p A S K 8 (bs.extract 0 k)) ⋆
          FAssn.ex fun t : Array Byte =>
            ⟪t.size = bs.size - k⟫ ⋆ up (regionIn (p.add k) A S K 1 t)) := by
      fsym
      done
  trivial

/-! ## The protocol backend: row fsym-forward-bool-fact -/

section Os
open Zig.Conc Zig.Conc.Proto Zig.Full.FLock Zig.Os

attribute [local irreducible] Proto.WP

variable {Tgt γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- Row fsym-forward-bool-fact: the futex wait of a lock's slow path, with the word's fact
(`hP.wordAt hi`) and the wait's rule as terms: the error case and the wait's result are left. -/
example (hP : L.Fits K P U ok) (hcost : P.cost = none) (t : ThreadId) (g : γ)
    (hg : L.ph g = .spin) (hok : ok g) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hi : P.inv (upd G t g) m) : True := by
  fail_if_success
    have : P.WP t (Linux.futex_4arg L.ptr 0x80 (BitVec.ofNat 32 L.c) none)
        (fun r G' m' d' => (∃ w : WaitResult, w ≠ .timedOut ∧ r = Linux.waitCode w) ∧ d' < d ∧
          m'.current = t ∧ P.inv (upd G' t g) m') G m d := by
      fsym [hP.wordAt hi, wp_osWait hP rfl hg hok hi]
      done
  trivial

end Os

end SepAuto.LedgerOpen
