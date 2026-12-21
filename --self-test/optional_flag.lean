import ZigLean.Mem.Enc
open Zig
deriving instance DecidableEq for Except
private def d : ErrorDomain := ⟨#["Alpha", "Beta"], by decide, by decide⟩

private abbrev enc : Enc (Option ErrName) := Enc.optionWith (errorEnc d)
private def semanticOracle : Bool :=
  enc.size == 2 && (enc.encode none == errBytes none) &&
  ((enc.decode (errBytes none)).run == some (.ok none))
theorem semantic_oracle : semanticOracle = true := by native_decide
