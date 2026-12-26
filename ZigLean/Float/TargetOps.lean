import ZigLean.Float.Ops

/-!
# Float operations of one target (`docs/floats.md` §Targets, premise MTH-04)

What a translation calls where the target computes an operation differently from `Ops.lean`: `@mulAdd`
by the target's instruction or helpers, `f80` in software, and `@sqrt` through `f64`. A module of its own, so that a proof
about the IEEE operations does not import them.
-/

namespace Zig

/-- `@mulAdd` on aarch64 (`docs/floats.md` §Targets): `f16`, `f32` and `f64` use the fused
`fmadd` instruction (`f16` with `fullfp16`, in the `apple_m1` baseline), which rounds the exact
result once to the format itself. `Float.fma` rounds an `f16` result through `f32` (the x86_64
promotion); every other case, incl. `f80` and `f128` (compiler_rt `__fmax`/`fmaq` on both
targets), is `Float.fma`. -/
def Float.fmaFused {fmt : FloatFmt} (a b c : Float fmt) : Float fmt :=
  match fmt with
  | .f16 => Float.fmaExact a b c
  | _ => Float.fma a b c

/-- `@mulAdd` where the target computes it by one of `first`, `others` (`Float.agree`): by each of
them, by `first` with its factors exchanged (LLVM moves a constant factor to the right), and rounded
once. -/
def Float.fmaRoutes {fmt : FloatFmt} (first : Float fmt → Float fmt → Float fmt → Result (Float fmt))
    (others : List (Float fmt → Float fmt → Float fmt → Result (Float fmt))) (a b c : Float fmt) :
    Result (Float fmt) :=
  Float.agree (first a b c)
    (first b a c :: pure (Float.fmaExact a b c) :: others.map fun route => route a b c)

/-- An `f16` operation done in `f64`: on the extended operands, rounded to `f16`. -/
def Float.viaF64 (op : Float .f64 → Float .f64 → Float .f64 → Result (Float .f64))
    (a b c : Float .f16) : Result (Float .f16) :=
  Float.conv .f16 <$> op (Float.conv .f64 a) (Float.conv .f64 b) (Float.conv .f64 c)

/-- A multiplication and an addition in place of a multiply-add (wasm32's `f16` `@mulAdd`). -/
def Float.mulThenAdd {fmt : FloatFmt} (a b c : Float fmt) : Result (Float fmt) :=
  pure (Float.add (Float.mul a b) c)

/-- `@sqrt` on `f128` before Zig 0.16.0: compiler_rt's `sqrtq` rounds to `f64`, takes the `f64`
root and extends back (`docs/floats.md` §Per-version differences). The emitter uses it for
0.14.1 and 0.15.2 only. -/
def Float.sqrtF128ViaF64 (x : Float .f128) : Float .f128 :=
  Float.conv .f128 (Float.sqrt (Float.conv .f64 x))

/-- `@sqrt` on `f80` on aarch64 before Zig 0.16.0: compiler_rt's soft-float `__sqrtx` is
`sqrtq` of the `f128` extension, so it rounds to `f64` too (`docs/floats.md` §Targets). x86_64
uses the x87 `fsqrt` (`Float.sqrt`), and 0.16.0's `__sqrtx` is correctly rounded. -/
def Float.sqrtF80ViaF64 (x : Float .f80) : Float .f80 :=
  Float.conv .f80 (Float.sqrt (Float.conv .f64 x))

/-! ## aarch64: soft-float `f80` (`docs/floats.md` §Targets)

Zig lowers `f80` to LLVM's `x86_fp80` only on x86 (`backendSupportsF80`). On aarch64 every `f80`
operation except the sign-bit ops (`-x`, `@abs`) is a call into compiler_rt's soft-float
routines (`__addxf3`, `__ltxf2`, `__truncxfdf2`, `__sqrtx`, `__fminx`, …). These read an
operand's raw bits, so an unnormal, pseudo-infinity, pseudo-NaN or pseudo-denormal gives a
routine-specific value or class (e.g. `__truncxfdf2` reads an unnormal as a number). Zig defines
no value for these encodings, so the model makes such an operation `.unspecified`. -/

/-- Not one of the encodings an IEEE format has: `Float.isInvalidF80` or
`Float.isPseudoDenormalF80`. -/
def Float.isNoncanonicalF80 {fmt : FloatFmt} (x : Float fmt) : Bool :=
  x.isInvalidF80 || x.isPseudoDenormalF80

/-- An aarch64 `f80` operation on the operands `xs`: `.unspecified` if one of them is
noncanonical, else `r`. The emitter wraps every such operation in it (a transcendental call, which
is a `MemM` action, follows it). -/
def Float.softF80Chk {α : Type} (xs : List (Float .f80)) (r : Result α) : Result α :=
  if xs.any Float.isNoncanonicalF80 then throw .unspecified else r

end Zig
