import PackedCasts.V0_15_2.ErrorItems
import PackedCasts.Show

/-! `error_items.zig` (Zig 0.14.1, 0.15.2; LLVM backend): error storage as array items of a
representation cast, each error the error integer holding its code in the compilation's
numbering (`errorTable`, `ZigLean/Mem/ErrRepr.lean`). Codes differ between compilations, so
nothing here names one: `code` reads it from the translation's `errorTable`, as `native.zig`
reads its own with `@intFromError`, and results are mapped back to `A` to `D` (`ixs`). Kernel-
checked results, then `main` prints the lines of `native.zig`'s cases (`intToOptErrors` and
`intToVoidUnions` loop over the items, so only `main` runs them). It is written for Zig
0.15.2; the module of 0.14.1 is that one with the version renamed (`check.sh`,
`scripts/fixtures.py instance`). -/

open Zig PackedCasts.V0_15_2.ErrorItems PackedCastsShow

namespace PackedCasts.V0_15_2.ModelErr

/-- The code of `e` in the exported compilation's numbering (`@intFromError`,
`intFromErrorIn`); 0 for a name outside it. -/
def code (e : ErrName) : Nat :=
  match (intFromErrorIn 16 errorTable e).run with
  | some (.ok c) => c.toNat
  | _ => 0

/-- `native.zig`'s `ixs`: each 16-bit code of `x` as 1 to 4 (`A` to `D`) or 0, the code of item
`i` in nibble `i`. -/
def ixs {w : Nat} (x : BitVec w) : BitVec 32 :=
  let ix (c : Nat) : Nat :=
    (([("A" : ErrName), "B", "C", "D"].findIdx? (code · = c)).map (· + 1)).getD 0
  BitVec.ofNat 32 <| (List.range (w / 16)).foldl
    (fun n i => n + ix (x.toNat / 2 ^ (16 * i) % 2 ^ 16) * 16 ^ i) 0

/-- An integer of `w` bits from code-dependent parts. -/
abbrev bits (w : Nat) (n : Nat) : BitVec w := BitVec.ofNat w n

theorem errorsToInt_ok :
    (errorsToInt #v["A", "B"]).run = some (.ok (bits 32 (code "A" + code "B" * 2 ^ 16))) := by
  decide +kernel
theorem intToErrors_ok : (intToErrors (bits 32 (code "A" + code "B" * 2 ^ 16))).run =
    some (.ok 0x21) := by
  decide +kernel
/-- Code 0 is no error of an error set; natively the cast goes on with a corrupt value. -/
theorem intToErrors_zero : (intToErrors (bits 32 (code "A" * 2 ^ 16))).run =
    some (.error .unspecified) := by
  decide +kernel
/-- The code of `C`, an error of the compilation outside the item's set `E`. -/
theorem intToErrors_other : (intToErrors (bits 32 (code "C" + code "A" * 2 ^ 16))).run =
    some (.error .unspecified) := by
  decide +kernel
/-- A code without an error. -/
theorem intToErrors_unused : (intToErrors (bits 32 (0x7fff + code "A" * 2 ^ 16))).run =
    some (.error .unspecified) := by
  decide +kernel
/-- `anyerror` items: every error of the numbering. -/
theorem intToAnyErrors_ok : (intToAnyErrors (bits 32 (code "C" + code "D" * 2 ^ 16))).run =
    some (.ok 0x43) := by
  decide +kernel
/-- `?E`: null is code 0. -/
theorem optErrorsToInt_null :
    (optErrorsToInt #v[none, some "B"]).run = some (.ok (bits 32 (code "B" * 2 ^ 16))) := by
  decide +kernel
/-- `E!void` is its code alone. -/
theorem voidUnionsToInt_ok :
    (voidUnionsToInt #v[.ok (), .error "A"]).run = some (.ok (bits 32 (code "A" * 2 ^ 16))) := by
  decide +kernel
/-- `E!u16`: the payload at 0, code 0 at 2. -/
theorem errorUnionsToInt_ok : (errorUnionsToInt #v[.ok 0x1234, .ok 0x5678]).run =
    some (.ok 0x0000567800001234#64) := by
  decide +kernel
/-- An error's payload bytes are undefined. -/
theorem errorUnionsToInt_err : (errorUnionsToInt #v[.ok 0x1234, .error "B"]).run =
    some (.error .unspecified) := by
  decide +kernel
theorem intToErrorUnions_err : (intToErrorUnions (bits 64 (code "B" * 2 ^ 48 + 0xBEEF * 2 ^ 32))).run =
    some (.ok 0x10002) := by
  decide +kernel
theorem intToErrorUnions_bad : (intToErrorUnions (bits 64 (0x7fff * 2 ^ 48))).run =
    some (.error .unspecified) := by
  decide +kernel
/-- `?(E!u8)`: the flag at the error union's size (4); a flag byte other than 0 or 1 is
`.unspecified` (`Zig.Enc.optionRepr`). -/
theorem intToOptErrorUnions_err :
    (intToOptErrorUnions (bits 96 (2 ^ 80 + code "A" * 2 ^ 48))).run = some (.ok 0x101) := by
  decide +kernel
theorem intToOptErrorUnions_badFlag : (intToOptErrorUnions (bits 96 (2 * 2 ^ 80))).run =
    some (.error .unspecified) := by
  decide +kernel

/-- The cast decodes every item: code 0 in `a[0][0]`, which `intToGrid` never reads, makes the
result `.unspecified` (a conservative over-approximation: natively the corrupt item is not
observed and the result is 2). -/
theorem intToGrid_unreadCorrupt : (intToGrid (bits 64 (code "B" * 2 ^ 32))).run =
    some (.error .unspecified) := by
  decide +kernel

def main : IO Unit := do
  let cA := code "A"
  let cB := code "B"
  let cC := code "C"
  let cD := code "D"
  line "err_errorsToInt" (ixs <$> errorsToInt #v["A", "B"])
  line "err_intToErrors" (intToErrors (bits 32 (cA + cB * 2 ^ 16)))
  line "err_intToErrorsZero" (intToErrors (bits 32 (cA * 2 ^ 16)))
  line "err_intToErrorsOther" (intToErrors (bits 32 (cC + cA * 2 ^ 16)))
  line "err_intToErrorsUnused" (intToErrors (bits 32 (0x7fff + cA * 2 ^ 16)))
  line "err_anyErrorsToInt" (ixs <$> anyErrorsToInt #v["C", "D"])
  line "err_intToAnyErrors" (intToAnyErrors (bits 32 (cC + cD * 2 ^ 16)))
  line "err_intToAnyErrorsZero" (intToAnyErrors (bits 32 (cD * 2 ^ 16)))
  line "err_optErrorsToInt" (ixs <$> optErrorsToInt #v[none, some "B"])
  line "err_intToOptErrors" (intToOptErrors (bits 32 (cB * 2 ^ 16)))
  line "err_intToOptErrorsOther" (intToOptErrors (bits 32 (cC + cB * 2 ^ 16)))
  line "err_voidUnionsToInt" (ixs <$> voidUnionsToInt #v[.ok (), .error "A"])
  line "err_intToVoidUnions" (intToVoidUnions (bits 32 (cA * 2 ^ 16)))
  line "err_errorUnionsToInt" (errorUnionsToInt #v[.ok 0x1234, .ok 0x5678])
  line "err_errorUnionsToIntErr" (errorUnionsToInt #v[.ok 0x1234, .error "B"])
  line "err_intToErrorUnions" (intToErrorUnions 0x0000567800001234#64)
  line "err_intToErrorUnionsErr" (intToErrorUnions (bits 64 (cB * 2 ^ 48 + 0xBEEF * 2 ^ 32)))
  line "err_intToErrorUnionsBad" (intToErrorUnions (bits 64 (0x7fff * 2 ^ 48)))
  line "err_intToStructUnions" (intToStructUnions (bits 96 (0x05 * 2 ^ 64 + 0x1234 * 2 ^ 48)))
  line "err_intToStructUnionsErr" (intToStructUnions (bits 96 (cB * 2 ^ 80)))
  line "err_intToOptErrorUnions" (intToOptErrorUnions (bits 96 (2 ^ 80 + 0x5A * 2 ^ 64)))
  line "err_intToOptErrorUnionsErr" (intToOptErrorUnions (bits 96 (2 ^ 80 + cA * 2 ^ 48)))
  line "err_intToOptErrorUnionsNull" (intToOptErrorUnions (bits 96 (0x5A * 2 ^ 64)))
  line "err_intToOptErrorUnionsBadFlag" (intToOptErrorUnions (bits 96 (2 * 2 ^ 80)))
  line "err_gridToInt" (ixs <$> gridToInt #v[#v["A", "B"], #v["B", "A"]])
  line "err_intToGrid" (intToGrid (bits 64 (cA + cA * 2 ^ 16 + cB * 2 ^ 32 + cA * 2 ^ 48)))

end PackedCasts.V0_15_2.ModelErr
