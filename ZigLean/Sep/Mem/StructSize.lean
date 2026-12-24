import ZigLean.Sep.Fsym.Auto

/-!
# The size of a struct value's encoding (library `Mem/StructSize`)

The translator registers a struct's `Enc` (`Enc.record`) without a `LawfulEnc` instance, so
`LawfulEnc.size_encode` does not give the size of a symbolic value's bytes. The engine reads it from
the struct's layout (`Auto.encSize?`) where it cuts a store into fields. The simproc gives it to the
arithmetic side goals too: the extent of a store of the whole value into raw bytes (`storeBlock`, an
escaping local such as `var f: File = param`).
-/

namespace Zig

open Lean Meta Simp in
/-- The size of a struct value's encoding, a literal, from its layout. -/
simproc [fsym_arith] reduceStructSize (Array.size (Enc.encode _)) := fun e => do
  unless e.isAppOfArity ``Array.size 2 do return .continue
  let x := e.appArg!
  unless x.isAppOfArity ``Enc.encode 3 do return .continue
  -- (`simp` runs at reducible transparency, which does not unfold the dictionary)
  withDefault do
    let some (n, h) ← Auto.encSize? (x.getArg! 0) 4 | return .continue
    let pf := (mkApp h (x.getArg! 2)).headBeta
    -- (the size is that of the registered dictionary: `x` may be encoded by another one)
    unless ← isDefEq (← inferType pf) (← mkEq e (mkNatLit n)) do return .continue
    return .done { expr := mkNatLit n, proof? := some pf }

end Zig
