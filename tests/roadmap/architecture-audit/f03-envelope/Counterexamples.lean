import ZigLean.Float.Error

/-!
# F03 design audit: two kernel-checked counterexamples

`docs/architecture-audit/2026-12-08-f03-envelope.md`. Both concern the approved design of
`docs/research/F03.md` (§Recommendation), which is not implemented on main; nothing here is a
model fact of the translator. Untrusted by design, like every file under
`tests/roadmap/architecture-audit/`. The full build elaborates this file (scripts/lean-deps.py);
it must keep checking while the questions are open.

* **E1 (the envelope's underflow term).** The design requires the strict IEEE result to be a
  `Permitted` result, with `|r - real e| ≤ gamma(size e) * abs e` "plus the underflow term".
  Read as F06's per-operation absolute term (`size e · η`), the strict result of
  `(x * x) * z` for `x = 2^-540`, `z = 2^1000` (f64) lies outside it: the inner product underflows
  to `+0`, so the strict result is `0`, while `real e = abs e = 2^-80`. Any underflow term of the
  form `c · η` with `c < 2^995` fails the same way: an underflowed product is scaled by the
  magnitude of the factors it later meets.
* **E2 (`@[irreducible]` is no fence).** The design keeps proofs inside the envelope by marking
  each `fast.*` wrapper `@[irreducible]` over the strict operation. `unfold` (the equation lemma)
  still reaches the strict result, so a kernel-checked theorem about the model of a fast-mode
  function can state the strict value. For the probe's `fma_shape` (`a * b + c`,
  `tests/roadmap/fast-math/probe.zig`) that value is `+0`; every ReleaseSafe/ReleaseFast record
  of `tests/roadmap/fast-math/records` has `0xbc90000000000000` (`-2^-54`) natively.
-/

namespace Zig.F03Audit

/-- An f64 from its bits. -/
def f64 (bits : Nat) : Float .f64 := Float.ofBits (BitVec.ofNat 64 bits)

/-! ## E1 -/

def x : Float .f64 := f64 (483 * 2 ^ 52)   -- 2^-540
def z : Float .f64 := f64 (2023 * 2 ^ 52)  -- 2^1000

theorem x_val : x.toRat? = some ((2 : Rat) ^ (-540 : Int)) := by decide +kernel
theorem z_val : z.toRat? = some ((2 : Rat) ^ (1000 : Int)) := by decide +kernel

/-- Strict `(x * x) * z`: the inner product underflows to `+0`, the result is `0`. -/
theorem strict_left : (Float.mul (Float.mul x x) z).toRat? = some 0 := by decide +kernel

/-- The reassociation `x * (x * z)` is exact: `2^-80`. -/
theorem strict_right :
    (Float.mul x (Float.mul x z)).toRat? = some ((2 : Rat) ^ (-80 : Int)) := by
  decide +kernel

/-- The per-operation reading of the envelope, `|r - real e| ≤ gamma 2 · abs e + 2 · η` for
`e = (x * x) * z` (`real e = abs e = 2^-80`, `size e = 2`), excludes the strict result `0`. -/
theorem strict_outside_envelope :
    let u := FloatFmt.unitRoundoff .f64
    ¬ ((2 : Rat) ^ (-80 : Int) - 0 ≤
        2 * u / (1 - 2 * u) * (2 : Rat) ^ (-80 : Int) + 2 * FloatFmt.underflowError .f64) := by
  decide +kernel

/-! ## E2 -/

/-- A wrapper as the design states it: the strict operation, `@[irreducible]`. -/
@[irreducible] def fastMul (a b : Float .f64) : Float .f64 := Float.mul a b
@[irreducible] def fastAdd (a b : Float .f64) : Float .f64 := Float.add a b

def a : Float .f64 := f64 0x3ff0000002000000  -- 1 + 2^-27
def b : Float .f64 := f64 0x3feffffffc000000  -- 1 - 2^-27
def c : Float .f64 := f64 0xbff0000000000000  -- -1

/-- The model of `fma_shape` through the irreducible wrappers is `+0`; natively it is `-2^-54`. -/
theorem fma_shape_through_wrappers : fastAdd (fastMul a b) c = f64 0 := by
  unfold fastAdd fastMul; decide +kernel

end Zig.F03Audit
