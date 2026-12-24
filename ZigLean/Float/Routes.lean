import ZigLean.Float.CompilerRt

/-!
# The routes of the float operations (`Float.agree`, `docs/floats.md` §Routes)

An operation that a build may compute in more than one way, with the list of its ways. The
translator emits these where the target's table does not record one route
(`Air2Lean.Dialect.severalRoutes`); where it does, it emits the helper alone.

LLVM's rewrites that change the helper, from the generated code of `tests/roadmap/float-routes`:
it folds known operands exactly, moves a constant operand to the right, turns a division by a power
of two into the multiplication by its reciprocal, a multiplication by two into an addition (which
is exact), a `@mulAdd` with the addend `-0.0` into a multiplication (`Float.fmaRt_negZero`) and one
with a factor of one into an addition (exact), and a chain of conversions into one conversion.
`@mulAdd` itself is in `TargetOps.lean` (`Float.fmaRoutes`): it has several routes in `ieee` mode too.
-/

namespace Zig

/-- `*` with the soft-float helper (`Float.mulRt`): in either operand order, or exactly rounded. -/
def Float.mulRoutes {fmt : FloatFmt} (a b : Float fmt) : Result (Float fmt) :=
  Float.agree (pure (Float.mulRt a b)) [pure (Float.mulRt b a), pure (Float.mul a b)]

/-- `1 / b` if it is exact: `b` is a power of two whose reciprocal the format has. -/
def Float.exactReciprocal? {fmt : FloatFmt} (b : Float fmt) : Option (Float fmt) :=
  let r := Float.div (Float.roundRat fmt false 1) b
  match b.toRat?, r.toRat? with
  | some x, some y => if x * y = 1 then some r else none
  | _, _ => none

/-- `/`, and with `round` the `@div…` built on it, where the soft-float helper is `helper`: by it,
exactly rounded, or for a power of two `b` by the multiplication helper with the reciprocal. Each
route rounds its own quotient to an integer, so quotients that differ can still agree. No operand is
known where the multiplication differs from the exact quotient. -/
def Float.divRoutes {fmt : FloatFmt} (helper : Float fmt → Float fmt → Float fmt)
    (round : Float fmt → Float fmt) (a b : Float fmt) : Result (Float fmt) :=
  Float.agree (pure (round (helper a b))) (pure (round (Float.div a b)) ::
    b.exactReciprocal?.toList.map fun r => pure (round (Float.mulRt a r)))

/-- `@divExact` with the check `exact` (`Float.divExactTrunc`, `Float.divExactChk`) on the quotient
of every route. -/
def Float.divExactRoutes {fmt : FloatFmt}
    (exact : Float fmt → Float fmt → Float fmt → Result (Float fmt))
    (helper : Float fmt → Float fmt → Float fmt) (a b : Float fmt) : Result (Float fmt) :=
  Float.divRoutes helper id a b >>= exact a b

/-- `@rem`: compiler_rt's (`Float.remRt`), or the exact remainder. -/
def Float.remRoutes {fmt : FloatFmt} (a b : Float fmt) : Result (Float fmt) :=
  Float.agree (Float.remRtChk a b) [Float.remChk a b]

/-- LLVM's `@mod` (`Float.mod`), each of whose remainders takes its own route. -/
def Float.modRoutes {fmt : FloatFmt} (a b : Float fmt) : Result (Float fmt) := do
  let r ← Float.remRoutes a b
  if Float.lt a (Float.zero false) then Float.remRoutes (Float.add r b) b else pure r

/-- The self-hosted x86_64 backend's `@mod` (`Float.modAddOnce`) on the remainder's routes. -/
def Float.modAddOnceRoutes {fmt : FloatFmt} (a b : Float fmt) : Result (Float fmt) :=
  (Float.addOnceIfSignDiffers · b) <$> Float.remRoutes a b

/-- `@floatCast`: compiler_rt's conversion, the exactly rounded one, or for an `f128` that is a
widened `f80` the conversion of that `f80`: LLVM merges the two conversions. -/
def Float.convRoutes (fmt2 : FloatFmt) {fmt : FloatFmt} (x : Float fmt) : Result (Float fmt2) :=
  let narrow : Float .f80 := Float.conv .f80 x
  Float.agree (Float.convRtChk fmt2 x) (Float.convChk fmt2 x ::
    if fmt = .f128 && Float.conv fmt narrow == x then [Float.convRtChk fmt2 narrow] else [])

end Zig
