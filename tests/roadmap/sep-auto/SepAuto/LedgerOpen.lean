import ZigLean.Sep.Fsym.AutoAll

/-!
# Open engine-ledger rows: the smallest goal `fsym` does not close

One example for each open row of `assurance/engine-ledger.json` that has a small repro. Each is
an **expected failure**: the goal is true, `fsym` leaves it, and `fail_if_success` keeps the
example green until the engine closes it. When a row is fixed its example here fails; then the
goal moves to the regressions (`Walk.lean`, `Update.lean`, `WP*.lean`, …) as a theorem and the row
closes.
-/

namespace SepAuto.LedgerOpen

open Zig Zig.FAssn

/-! ## Row `stored-union-payload`: a stored error union whose payload names errors -/

/-- The outer and the inner error set. -/
abbrev outer : ErrorDomain := ⟨#["Canceled"], by decide, by decide⟩
abbrev inner : ErrorDomain := ⟨#["BrokenPipe"], by decide, by decide⟩

/-- A payload with an error of a declared set in it, as `Io.Operation.Result` has: its encoding is
lawful for the errors of the set only, so it has no `LawfulEnc`. -/
structure Outcome where
  n : Except ErrName (BitVec 64)

instance : Enc Outcome :=
  Enc.record 16 8 (fun v : Outcome => v.n) (fun t => ({ n := t } : Outcome))
    (Enc.Parts.last 0 (errorUnionEnc inner (inferInstance : Enc (BitVec 64))))

/-- The step of a lawful payload (`finiteTryPayloadPtr_stored`), the control. -/
example (p : Ptr) (b : BlockId) (hb : p.block = some b) (A : Nat) (h0 : p.off = 0)
    (ha : A % 8 = 0) (v : BitVec 64) :
    FTotalTriple
      (up (bytesAt p A 16 .stack (Array.replicate 16 .undef)) ⋆ bext b 16 .stack)
      (do @Zig.store _ (errorUnionEnc outer inferInstance) 8 p (.ok v : Except ErrName (BitVec 64))
          let _ ← Zig.finiteTryPayloadPtr outer (BitVec 64) 8 p)
      (fun _ => up (pts p 8 (.ok v : Except ErrName (BitVec 64))) ⋆ bext b 16 .stack) := by
  fsym

set_option linter.unusedVariables false in
/-- The same step at a payload without `LawfulEnc`. -/
example (p : Ptr) (b : BlockId) (hb : p.block = some b) (A : Nat) (h0 : p.off = 0)
    (ha : A % 8 = 0) (v : BitVec 64) : True := by
  fail_if_success
    have : FTotalTriple
        (up (bytesAt p A 24 .stack (Array.replicate 24 .undef)) ⋆ bext b 24 .stack)
        (do @Zig.store _ (errorUnionEnc outer inferInstance) 8 p
              (.ok ⟨.ok v⟩ : Except ErrName Outcome)
            let _ ← Zig.finiteTryPayloadPtr outer Outcome 8 p)
        (fun _ => up (pts p 8 (.ok ⟨.ok v⟩ : Except ErrName Outcome)) ⋆ bext b 24 .stack) := by
      fsym
      done
  trivial

end SepAuto.LedgerOpen
