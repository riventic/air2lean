import ZigLean.Float.Ops

/-!
# The permitted results of fast-math arithmetic (F03)

`@setFloatMode(.optimized)` lets the compiler reassociate, commute and contract `+ - *` and negation, and
replace a quotient by a product with a reciprocal, over a whole connected region of flagged operations
(docs/research/F03.md §What the flags permit). So a flagged value is not one float: it is the expression
it computes, an `FExpr` over the region's **leaves**, and `Permitted e r` says which floats `r` a use of it
may see. A leaf is a float that no float operation of the program made: LLVM asks only the last operation
of a pattern for its flags, so a strict operation below a flagged one is rewritten too
(docs/architecture-audit/2026-12-08-f03-envelope.md, E4).

* `FExpr.real` is the exact value, `abs` the same expression over the leaves' magnitudes, `abs1` over
  `max |x| 1`, and `size` the number of roundings.
* `Permitted e r`: `r` is finite and `|r - real e| ≤ err e` with
  `err e = ((1 + u)^n - 1)·abs e + (1 + u)^n·((1 + η)^n - 1)·abs1 e`, `n = size e` (`err_eq`). The
  first part is the relative error of `n` roundings. The second is the underflow error: about `n·η`,
  scaled by the factors that an underflowed product meets later (`abs1`). A term without the leaves
  excludes the strict result (docs/architecture-audit/2026-12-08-f03-envelope.md, E1). The sign of a
  zero is free.
* `Fits e`: the leaves are finite, no divisor is zero, no association overflows, and no divisor can lose
  more than half of its value (`Conditioned`). `abs e` does not bound a partial product (`(a·b)·c` with
  `a = b = 2^1000`, `c = 2^-1000`), `abs1 e` bounds all of them, and the products of divisors with their
  inverse squares: `x / y / z` with `y = z = 2^600` has no overflow as written, but `y·z` does.

The executable part only: generated code imports it. The proofs are in `FastLemmas.lean`. That a compiler
produces a permitted result is the premise MTH-09 (`ZigLean/Float/FastOps.lean`, Premise).
-/

namespace Zig

/-- The roundings that the error of one flagged quotient counts as. A division instruction rounds once.
For `f32` and `f16` LLVM may use a reciprocal estimate instead: on x86_64 an `fdiv fast <4 x float>`
is `rcpps` and one Newton step, whose error is below five roundings (`FExpr.newton_quotient`). A vectorized
loop gets it too, so the source does not tell. x86_64 divides `f16` in `f32` and rounds again: less than two
roundings of `f16`, but the format has the same reserve. -/
def FloatFmt.quotRoundings : FloatFmt → Nat
  | .f16 | .f32 => 5
  | .f64 | .f80 | .f128 => 1

/-- What a region of flagged operations computes, over the floats that enter it. -/
inductive FExpr (fmt : FloatFmt) where
  /-- A float that no flagged operation made: a parameter, a load, a constant. A strict result is not
  a leaf that the compiler respects (docs/architecture-audit/2026-12-08-f03-envelope.md, E4). -/
  | leaf (x : Float fmt)
  | add (a b : FExpr fmt)
  | sub (a b : FExpr fmt)
  | mul (a b : FExpr fmt)
  | neg (a : FExpr fmt)
  | div (a b : FExpr fmt)
  deriving DecidableEq, Repr

namespace FExpr

variable {fmt : FloatFmt}

instance : Inhabited (FExpr fmt) := ⟨.leaf default⟩

/-- The value of a leaf; `0` for NaN and infinity, which `finite` excludes. -/
def leafVal (x : Float fmt) : Rat := x.toRat?.getD 0

/-- `max |v| 1`: the factor by which a leaf can scale an earlier underflow error. -/
def weight (v : Rat) : Rat := if v.abs ≤ 1 then 1 else v.abs

/-- `1 / |v|`. The value 1 for `v = 0` is arbitrary: a zero divisor is not `finite`. -/
def recip (v : Rat) : Rat := if v = 0 then 1 else v.abs⁻¹

/-- The exact value. -/
def real : FExpr fmt → Rat
  | leaf x => leafVal x
  | add a b => a.real + b.real
  | sub a b => a.real - b.real
  | mul a b => a.real * b.real
  | neg a => -a.real
  | div a b => a.real * b.real⁻¹

/-- The sum of the magnitudes of the monomials: the same expression over `|x|`. A divisor counts as
`abs b / b²`, that is `1 / |b|` times its condition number `abs b / |b|`: this is the factor by which a
relative error of its monomials changes the quotient. -/
def abs : FExpr fmt → Rat
  | leaf x => (leafVal x).abs
  | add a b | sub a b => a.abs + b.abs
  | mul a b => a.abs * b.abs
  | neg a => a.abs
  | div a b => a.abs * (b.abs * (recip b.real * recip b.real))

/-- The same expression over `max |x| 1`. It is at least the `abs1` of every partial result of every
association, and at least 1. A leaf divisor `y` counts as `4·max |y| (1 / y²)`: divisors may be multiplied
first (`x / y / z` as `x / (y·z)`), which must neither overflow nor lose the small product to an
underflow, whose error meets `1 / (y·z)²`. The factor 4 keeps `1 / y` a normal number, which a reciprocal
estimate needs. -/
def abs1 : FExpr fmt → Rat
  | leaf x => weight (leafVal x)
  | add a b | sub a b => a.abs1 + b.abs1
  | mul a b => a.abs1 * b.abs1
  | neg a => a.abs1
  | div a b => a.abs1 * (4 * (b.abs1 * b.abs1 * b.abs1) * (recip b.real * recip b.real))

/-- A bound for the product of the condition numbers `abs b / |b|` of the divisors that can meet in one
quotient. Each is 1 unless the divisor contains a sum. -/
def cond : FExpr fmt → Rat
  | leaf _ => 1
  | add a b | sub a b => if a.cond ≤ b.cond then b.cond else a.cond
  | mul a b => a.cond * b.cond
  | neg a => a.cond
  | div a b => a.cond * (b.cond * (b.abs * recip b.real))

/-- Does the expression contain a division? -/
def divides : FExpr fmt → Bool
  | leaf _ => false
  | add a b | sub a b | mul a b => a.divides || b.divides
  | neg a => a.divides
  | div _ _ => true

/-- A bound for the roundings on a path. A quotient counts `quotRoundings`, and one more for the
product with a reciprocal (`arcp`). An error of the divisor counts twice: `1 / (1 - u) ≤ (1 + u)²`. -/
def size : FExpr fmt → Nat
  | leaf _ => 0
  | add a b | sub a b | mul a b => a.size + b.size + 1
  | neg a => a.size
  | div a b => a.size + 2 * b.size + fmt.quotRoundings + 1

/-- Every leaf is finite and no divisor is zero. -/
def finite : FExpr fmt → Bool
  | leaf x => x.isFinite
  | add a b | sub a b | mul a b => a.finite && b.finite
  | neg a => a.finite
  | div a b => a.finite && b.finite && decide (b.real ≠ 0)

/-- The strict IEEE result, operation by operation as written. -/
def eval : FExpr fmt → Float fmt
  | leaf x => x
  | add a b => a.eval.add b.eval
  | sub a b => a.eval.sub b.eval
  | mul a b => a.eval.mul b.eval
  | neg a => a.eval.neg
  | div a b => a.eval.div b.eval

/-! ## The envelope -/

/-- A bound for the magnitude after `n` roundings of a value with magnitude sum `S` and weighted sum
`T`: `(1 + u)^n·(S + ((1 + η)^n - 1)·T)`. -/
def grow (u η : Rat) (n : Nat) (S T : Rat) : Rat := (1 + u) ^ n * (S + ((1 + η) ^ n - 1) * T)

/-- The error bound of the envelope. -/
def err (e : FExpr fmt) : Rat :=
  grow fmt.unitRoundoff fmt.underflowError e.size e.abs e.abs1 - e.abs

/-- `r` is a permitted result of the expression `e`. -/
def Permitted (e : FExpr fmt) (r : Float fmt) : Prop :=
  ∃ q, r.toRat? = some q ∧ q - e.real ≤ e.err ∧ e.real - q ≤ e.err

instance (e : FExpr fmt) (r : Float fmt) : Decidable (e.Permitted r) :=
  match h : r.toRat? with
  | none => isFalse fun ⟨_, hq, _⟩ => by rw [h] at hq; cases hq
  | some q =>
    if hb : q - e.real ≤ e.err ∧ e.real - q ≤ e.err then isTrue ⟨q, h, hb⟩
    else isFalse fun ⟨q', hq, hb'⟩ => by rw [h] at hq; cases hq; exact hb hb'

/-- The bound of every intermediate result of every association with at most `n` roundings on a
path stays below the overflow threshold; without a rounding there is nothing to bound. -/
def NoOverflow (fmt : FloatFmt) (n : Nat) (T : Rat) : Prop :=
  n = 0 ∨ ((1 + fmt.unitRoundoff) * (1 + fmt.underflowError)) ^ n * T < fmt.overflowBound

instance (n : Nat) (T : Rat) : Decidable (NoOverflow fmt n T) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- With at most `n` roundings on a path, every divisor of every association keeps an error of at most
half its magnitude, so none can be zero or change its sign. -/
def Conditioned (n : Nat) (e : FExpr fmt) : Prop :=
  e.divides = false ∨ grow fmt.unitRoundoff fmt.underflowError n e.cond e.abs1 - e.cond ≤ 1 / 2

instance (n : Nat) (e : FExpr fmt) : Decidable (Conditioned n e) := inferInstanceAs (Decidable (_ ∨ _))

/-- The leaves are finite, no association overflows, and no divisor is zero or can round to zero. -/
def Fits (e : FExpr fmt) : Prop :=
  e.finite = true ∧ NoOverflow fmt e.size e.abs1 ∧ Conditioned e.size e

instance (e : FExpr fmt) : Decidable e.Fits := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end FExpr

end Zig
