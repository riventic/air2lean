import ZigLean.Float.CompilerRt

/-!
# The routes of the float operations (`Float.agree`, `docs/floats.md` §Routes)

An operation that a build may compute in more than one way, with the list of its ways. The
translator emits these where the target's table does not record one route
(`Air2Lean.Dialect.severalRoutes`); where it does, it emits the helper alone.

LLVM's rewrites that change the helper, from the generated code of `tests/roadmap/float-routes`:
it folds known operands exactly, moves a constant operand to the right, turns a division by a power
of two into the multiplication by its reciprocal, a multiplication by two into an addition (which
is exact), a `@mulAdd` with the addend `-0.0` into a multiplication and one with a factor of one
into an addition, and a chain of conversions into one conversion.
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
route rounds its own quotient to an integer, so quotients that differ can still agree. -/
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

/-- `@mulAdd` where the target computes it by one of `first`, `others`: by each of them, with the
first two operands in either order (`first`), rounded once, or for the addend `-0.0` by the
multiplication helper. -/
def Float.fmaRoutes {fmt : FloatFmt} (first : Float fmt → Float fmt → Float fmt → Result (Float fmt))
    (others : List (Float fmt → Float fmt → Float fmt → Result (Float fmt))) (a b c : Float fmt) :
    Result (Float fmt) :=
  Float.agree (first a b c) (first b a c :: others.map (· a b c) ++
    pure (Float.fmaExact a b c) :: if c = Float.zero true then [Float.mulRoutes a b] else [])

/-- An `f16` operation done in `f64`: on the extended operands, rounded to `f16`. -/
def Float.viaF64 (op : Float .f64 → Float .f64 → Float .f64 → Result (Float .f64))
    (a b c : Float .f16) : Result (Float .f16) :=
  Float.conv .f16 <$> op (Float.conv .f64 a) (Float.conv .f64 b) (Float.conv .f64 c)

/-- A multiplication and an addition in place of a multiply-add (wasm32's `f16` `@mulAdd`). -/
def Float.mulThenAdd {fmt : FloatFmt} (a b c : Float fmt) : Result (Float fmt) :=
  pure (Float.add (Float.mul a b) c)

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
