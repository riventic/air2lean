import ZigLean.Mem.Enc
open Zig
deriving instance DecidableEq for Except
private def d : ErrorDomain := ⟨#["Alpha", "Beta"], by decide, by decide⟩
private abbrev enc : Enc ErrName := { errorEnc d with encode := fun e => #[.errFrag e 1, .errFrag e 0] }

private def semanticOracle : Bool :=
  ((enc.decode (enc.encode "Alpha")).run == some (.ok "Alpha")) &&
  ((enc.decode (enc.encode "Beta")).run == some (.ok "Beta")) &&
  ((enc.decode (errBytes none)).run == some (.error .unspecified)) &&
  ((enc.decode (errBytes (some "Foreign"))).run == some (.error .unspecified)) &&
  ((enc.decode #[.errFrag "Alpha" 0, .errFrag "Beta" 1]).run == some (.error .unspecified))
theorem semantic_oracle : semanticOracle = true := by native_decide
