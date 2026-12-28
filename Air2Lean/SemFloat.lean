import Air2Lean.Sem

/-!
# Floats in certificates

The AIR semantics (`Air2Lean/Sem.lean`, §Floats) and the generated code compute a float operation with
the same `Zig.Float` functions, selected by the same tests on the function's dialect. The generator
evaluated those tests when it wrote the code; here a certificate (`Air2Lean/Certificate.lean`) evaluates
them on the semantics' side. It states the value of each test for its function (`floatFacts`), and the
rules of this file reduce what a test does not decide: the format of an operand and
the width of a format.

The rules are in the certificates' simp set (`air_sem`).
-/

namespace Air2Lean.Sem

open Zig (FloatFmt)

/-- The float of the format `fmt` that a value holds (zero for any other value). -/
def Value.toFloat (fmt : FloatFmt) : Value → Zig.Float fmt
  | .float fmt' x => if h : fmt' = fmt then h ▸ x else default
  | _ => default

theorem valOk_float {n : Nat} {fmt : FloatFmt} {v : Value} (h : valOk (.float n) v = true)
    (hf : floatFmt? n = some fmt) : v = .float fmt (v.toFloat fmt) := by
  cases v with
  | float fmt' x =>
    simp only [valOk, hf, beq_iff_eq, Option.some.injEq] at h
    subst h
    simp [Value.toFloat]
  | _ => simp [valOk] at h

/-- `floatMulAdd` over the routes `r` of the build. -/
def floatMulAddBy (f : Func) (r : Option (MulAddRoute × List MulAddRoute)) {fmt : FloatFmt} (a b c : Zig.Float fmt) :
    Zig.Result (Zig.Float fmt) :=
  match r with
  | some (first, others) => Zig.Float.fmaRoutes (floatMulAdd.route f first) (others.map (floatMulAdd.route f)) a b c
  | none =>
    if (if fmt == .f16 then f.dialect.f16MulAdd == .fused else f.dialect.floatRules == .aarch64) then
      pure (floatMulAdd.fused f a b c)
    else floatMulAdd.chk f (floatRt f) a b c

/-- A certificate states its build's routes `r` with this: in the `match` of `floatMulAdd` `simp` evaluates the
dialect first, and no fact about the routes applies after that. -/
theorem floatMulAdd_by {f : Func} {fmt : FloatFmt} {r : Option (MulAddRoute × List MulAddRoute)}
    (h : f.dialect.mulAddRoutes? fmt.width = r) (a b c : Zig.Float fmt) :
    floatMulAdd f a b c = floatMulAddBy f r a b c := by
  subst h; rfl

/-! The routes as functions, which the generated code passes to `Zig.Float.fmaRoutes`. -/

theorem floatMulAdd_direct (f : Func) (fmt : FloatFmt) (rt : Bool) :
    floatMulAdd.route f (fmt := fmt) (.direct rt) = floatMulAdd.chk f rt := by
  funext a b c; cases fmt <;> rfl

theorem floatMulAdd_viaF64 (f : Func) (rt : Bool) :
    floatMulAdd.route f (fmt := .f16) (.viaF64 rt) = Zig.Float.viaF64 (floatMulAdd.chk f rt) := rfl

theorem floatMulAdd_viaF64MulAdd (f : Func) :
    floatMulAdd.route f (fmt := .f16) .viaF64MulAdd = Zig.Float.viaF64 Zig.Float.mulThenAdd := rfl

theorem floatMulAdd_chk (f : Func) (rt : Bool) (fmt : FloatFmt) :
    floatMulAdd.chk f rt (fmt := fmt) = if !rt then Zig.Float.fmaChk
      else if f.dialect.version.compilerRt == .v017 then Zig.Float.fmaRt017Chk else Zig.Float.fmaRtChk := by
  funext a b c; unfold floatMulAdd.chk
  split
  · rfl
  · split <;> rfl

namespace Cert

/-! ## Values -/

@[air_sem] theorem toFloat_float (fmt : FloatFmt) (x : Zig.Float fmt) :
    (Value.float fmt x).toFloat fmt = x := by simp [Value.toFloat]

@[air_sem] theorem asFloat_float (fmt : FloatFmt) (x : Zig.Float fmt) :
    (Value.float fmt x).asFloat fmt = pure x := by simp [Value.asFloat]

/-- The five types of the fragment, checked as arguments (`argsOk`). -/
@[air_sem] theorem floatFmt?_beq (fmt : FloatFmt) : (some fmt == some fmt) = true := by simp

/-! A `@bitCast`'s operand and its result have the width `fmt.width` in the semantics and its numeral in the
generated code. -/

theorem bitsOf_float (fmt : FloatFmt) (x : Zig.Float fmt) :
    (Value.float fmt x).bitsOf fmt.width = Zig.Float.toBits? x := by
  simp [Value.bitsOf]

@[air_sem] theorem bitsOf_f16 (x : Zig.Float .f16) : (Value.float .f16 x).bitsOf 16 = Zig.Float.toBits? x :=
  bitsOf_float .f16 x
@[air_sem] theorem bitsOf_f32 (x : Zig.Float .f32) : (Value.float .f32 x).bitsOf 32 = Zig.Float.toBits? x :=
  bitsOf_float .f32 x
@[air_sem] theorem bitsOf_f64 (x : Zig.Float .f64) : (Value.float .f64 x).bitsOf 64 = Zig.Float.toBits? x :=
  bitsOf_float .f64 x
@[air_sem] theorem bitsOf_f80 (x : Zig.Float .f80) : (Value.float .f80 x).bitsOf 80 = Zig.Float.toBits? x :=
  bitsOf_float .f80 x
@[air_sem] theorem bitsOf_f128 (x : Zig.Float .f128) :
    (Value.float .f128 x).bitsOf 128 = Zig.Float.toBits? x := bitsOf_float .f128 x

/-- The operand of a `@bitCast` to a float. -/
theorem asInt_width (s : Bool) (fmt : FloatFmt) (x : BitVec fmt.width) :
    (Value.int s fmt.width x).asInt fmt.width = pure x := by simp [Value.asInt]

@[air_sem] theorem asInt_f16 (s : Bool) (x : BitVec 16) :
    (Value.int s 16 x).asInt FloatFmt.f16.width = pure x := asInt_width s .f16 x
@[air_sem] theorem asInt_f32 (s : Bool) (x : BitVec 32) :
    (Value.int s 32 x).asInt FloatFmt.f32.width = pure x := asInt_width s .f32 x
@[air_sem] theorem asInt_f64 (s : Bool) (x : BitVec 64) :
    (Value.int s 64 x).asInt FloatFmt.f64.width = pure x := asInt_width s .f64 x
@[air_sem] theorem asInt_f80 (s : Bool) (x : BitVec 80) :
    (Value.int s 80 x).asInt FloatFmt.f80.width = pure x := asInt_width s .f80 x
@[air_sem] theorem asInt_f128 (s : Bool) (x : BitVec 128) :
    (Value.int s 128 x).asInt FloatFmt.f128.width = pure x := asInt_width s .f128 x

/-! ## Tests on a format -/

@[air_sem] theorem fmt_beq_self (fmt : FloatFmt) : (fmt == fmt) = true := by simp
@[air_sem] theorem f32_beq_f16 : (FloatFmt.f32 == .f16) = false := rfl
@[air_sem] theorem f64_beq_f16 : (FloatFmt.f64 == .f16) = false := rfl
@[air_sem] theorem f80_beq_f16 : (FloatFmt.f80 == .f16) = false := rfl
@[air_sem] theorem f128_beq_f16 : (FloatFmt.f128 == .f16) = false := rfl
@[air_sem] theorem f16_beq_f80 : (FloatFmt.f16 == .f80) = false := rfl
@[air_sem] theorem f32_beq_f80 : (FloatFmt.f32 == .f80) = false := rfl
@[air_sem] theorem f64_beq_f80 : (FloatFmt.f64 == .f80) = false := rfl
@[air_sem] theorem f128_beq_f80 : (FloatFmt.f128 == .f80) = false := rfl

/-! ## Operations whose routine depends on the format -/

variable {f : Func}

/-! The quotient as a function: the operations with several routes take it so (`Zig.Float.divRoutes`). -/

@[air_sem] theorem floatQuot_f16 : (floatQuot f : Zig.Float .f16 → _ → _) = fun a b => floatQuot.anyFmt f a b := rfl
@[air_sem] theorem floatQuot_f32 : (floatQuot f : Zig.Float .f32 → _ → _) = fun a b => floatQuot.anyFmt f a b := rfl
@[air_sem] theorem floatQuot_f64 : (floatQuot f : Zig.Float .f64 → _ → _) = fun a b => floatQuot.anyFmt f a b := rfl
@[air_sem] theorem floatQuot_f128 : (floatQuot f : Zig.Float .f128 → _ → _) = fun a b => floatQuot.anyFmt f a b := rfl
@[air_sem] theorem floatQuot_f80 : (floatQuot f : Zig.Float .f80 → _ → _) = fun a b =>
    if floatRt f && f.dialect.floatRules == .aarch64 then Zig.Float.divXf3 a b
    else floatQuot.anyFmt f a b := rfl

@[air_sem] theorem floatSqrt_f16 (x : Zig.Float .f16) : floatSqrt f x = pure (Zig.Float.sqrt x) := rfl
@[air_sem] theorem floatSqrt_f32 (x : Zig.Float .f32) : floatSqrt f x = pure (Zig.Float.sqrt x) := rfl
@[air_sem] theorem floatSqrt_f64 (x : Zig.Float .f64) : floatSqrt f x = pure (Zig.Float.sqrt x) := rfl
@[air_sem] theorem floatSqrt_f80 (x : Zig.Float .f80) : floatSqrt f x =
    if f.dialect.version.compilerRt == .legacy && f.dialect.floatRules == .aarch64 then
      floatSqrt.legacy f .f80 (Zig.Float.sqrtF80ViaF64 x) x
    else pure (Zig.Float.sqrt x) := rfl
@[air_sem] theorem floatSqrt_f128 (x : Zig.Float .f128) : floatSqrt f x =
    if f.dialect.version.compilerRt == .legacy then floatSqrt.legacy f .f128 (Zig.Float.sqrtF128ViaF64 x) x
    else pure (Zig.Float.sqrt x) := rfl

/-- Without an `f80` operand aarch64's operand check checks nothing. -/
@[air_sem] theorem softF80Chk_nil {α : Type} (r : Zig.Result α) : Zig.Float.softF80Chk [] r = r := rfl

attribute [air_sem] Value.f80? floatUn floatBin floatMinMax floatArith floatCmp floatDivFn floatDivFn.rounded floatDivide
  floatSqrt.legacy floatConv

/-! These read the dialect of `f`. `simp` unfolds a definition before it simplifies the arguments, so the
certificate's facts would not find the function's name in the body; it rewrites by an equation after them. -/

attribute [air_sem] softF80.eq_def floatRoundFn.eq_def floatQuot.anyFmt.eq_def floatMulAddBy.eq_def
  Zig.Float.divTrunc Zig.Float.divFloor Zig.Float.divCeil Zig.Float.divTruncRt
  Zig.Float.divFloorRt Zig.Float.divTruncRt016 Zig.Float.divFloorRt016
  Zig.Float.divCeilRt016 Zig.Float.divTruncXf3 Zig.Float.divFloorXf3 Zig.Float.divCeilXf3
  floatMulAdd.fused.eq_def floatMulAdd_direct floatMulAdd_viaF64 floatMulAdd_viaF64MulAdd floatMulAdd_chk
  List.map_cons List.map_nil libmScalar.eq_def libmOp

end Cert

end Air2Lean.Sem
