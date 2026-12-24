import Proofs.Floatops.Cases
import Proofs.Floatops.Ops

/-!
# The floatops bench of each golden case

Each golden case names its target (`floatopsTarget`) and the compiler-rt helpers of its Zig
version (`op128Profile`, `fmaProfile`), and proves that its translation has the code of the
bench (`floatopsCode`, `Floatops.Code` of `Proofs/Floatops/Ops.lean`): the theorems of
`Proofs/Floatops/Proofs.lean` then hold for it with the same statements. The delimited blocks
are generated (`scripts/gen-integrity.py write-instances`): `common` and `op80x86` from the
public module, `op80a64` (aarch64 soft float `f80`) from the 0.17.1 aarch64-macos case.
-/

namespace Floatops.CaseContracts.V0_14_1.H_64617277696e

open Floatops.Gen.V0_14_1.H_64617277696e

/-- aarch64-macos, Zig 0.14.1. -/
def floatopsTarget : FloatTarget := .aarch64
def op128Profile : F128Rt := .legacy
def fmaProfile : FmaRt := .legacy

-- BEGIN case instances from op80a64
/-- `op80` on aarch64 (soft float, `docs/floats.md` §Targets): every selector is
`opSpec80A64` of the version profile. -/
theorem op80_sels : Sels80 floatopsTarget libmImpl op128Profile fmaProfile op80 := by
  refine ⟨fun ht => absurd ht (by decide), fun _ n hn a b c => ?_⟩
  match n, hn with
  | 14, _ | 15, _ => rfl
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ |
      13, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ |
      24, _ | 25, _ =>
    simp only [op80, opSpec80A64, f80Reads, opSpec, op128Profile, fmaProfile, F128Rt.sqrt80,
      FloatTarget.fmaRt, FloatTarget.mul, FloatTarget.rem, FloatTarget.mod, BitVec.reduceBEq,
      BitVec.reduceToNat, Nat.reduceLT, Bool.false_eq_true,
      ↓reduceIte, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
      StateT.run_lift, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
      map_bind, map_pure, bind_pure, softF80Chk_bind, softF80Chk_bind_pure, Zig.callM]
  | 10, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.floorChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_floorRtLegacy a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.floorChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | 11, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.ceilChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_ceilRtLegacy a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.ceilChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | 12, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.truncChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_truncRt017 a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.truncChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | n + 26, h => omega
-- END case instances

-- BEGIN case instances from common
/-- The translation's seven functions have the code of the bench (`Floatops.Code`) on its
target, with its Zig version's helpers. -/
theorem floatopsCode :
    Code floatopsTarget libmImpl op128Profile fmaProfile op16 op32 op64 op80 op128 cmp64 divExact64 where
  others16 sel h a b c := by
    unfold op16
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels16 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op16, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, monadLift_bind, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others32 sel h a b c := by
    unfold op32
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels32 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op32, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others64 sel h a b c := by
    unfold op64
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels64 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op64, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others80 sel h a b c := by
    unfold op80
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels80 := op80_sels
  others128 sel h a b c := by
    unfold op128
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels128 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op128, opSpec128, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod, FloatTarget.mul, FloatTarget.div128,
        FloatTarget.routes128, op128Profile, F128Rt.div, id_eq,
        Zig.Float.divTruncRt, Zig.Float.divFloorRt, Zig.Float.divTruncRt016, Zig.Float.divFloorRt016,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  cmp64_eq a b := by
    unfold cmp64 cmpMask
    generalize Zig.Float.lt a b = x1
    generalize Zig.Float.le a b = x2
    generalize Zig.Float.eq a b = x3
    generalize Zig.Float.ne a b = x4
    generalize Zig.Float.ge a b = x5
    generalize Zig.Float.gt a b = x6
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> rfl
  divExact64_eq a b := by
    have hd : Zig.Float.divRt016 a b = Zig.Float.div a b ∧ Zig.Float.divRt a b = Zig.Float.div a b :=
      ⟨rfl, rfl⟩
    unfold divExact64 divExactSpec
    simp only [hd.1, hd.2]
    generalize Zig.Float.div a b = q
    show _ = if q.isNaN || Zig.Float.exactQuotient a b q then
        (if Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) then
          pure (Zig.Float.trunc q) else throw Zig.Error.panic)
      else throw Zig.Error.illegal
    generalize hx : (q.isNaN || Zig.Float.exactQuotient a b q) = x
    cases x
    · simp only [Zig.Float.divExactTrunc, hx, Bool.false_eq_true, ↓reduceIte, zig_unfold] <;> rfl
    · generalize hb : Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) = t
      cases t <;> simp only [Zig.Float.divExactTrunc, hx, Zig.Float.floorChk,
        Zig.Float.isInvalidF80, Bool.false_eq_true, ↓reduceIte, zig_unfold, hb] <;> rfl

theorem cmp64_spec (a b : Zig.F64) : cmp64 a b = pure (cmpMask a b) :=
  floatopsCode.cmp64_eq a b

theorem op16_spec (sel : BitVec 8) (a b c : Zig.Float .f16) :
    op16 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op16_spec sel a b c

theorem op32_spec (sel : BitVec 8) (a b c : Zig.Float .f32) :
    op32 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op32_spec sel a b c

theorem op64_spec (sel : BitVec 8) (a b c : Zig.Float .f64) :
    op64 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op64_spec sel a b c

/-- x86_64 `f80` (the x87): every selector is `opSpec`. Legacy f80 floor/ceil extend to f128,
which misreads a pseudo-denormal's value; with that noncanonical encoding excluded, every
selector has the same spec across versions. -/
theorem op80_spec (ht : floatopsTarget = .x86_64) (sel : BitVec 8) (a b c : Zig.Float .f80)
    (ha : a.isPseudoDenormalF80 = false) :
    op80 sel a b c = opSpec .x86_64 libmImpl fmaProfile sel a b c :=
  floatopsCode.op80_spec ht sel a b c ha

/-- aarch64 `f80` (macOS and Linux: `f80` takes no `fullfp16` instruction): every selector is
`opSpec80A64` of the translation's version profile. -/
theorem op80_spec_aarch64 (ht : floatopsTarget ≠ .x86_64) (sel : BitVec 8)
    (a b c : Zig.Float .f80) : op80 sel a b c = opSpec80A64 libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op80_spec_aarch64 ht sel a b c

/-- `f128`: `/`, `@divTrunc`, `@divFloor` and `@sqrt` (`sel` 3, 5, 6, 9) call another model
function per Zig version (`docs/floats.md` §Per-version differences); every other `sel` is
`opSpec` of the translation's target. -/
theorem op128_spec (sel : BitVec 8) (hs : sel ≠ 3 ∧ sel ≠ 5 ∧ sel ≠ 6 ∧ sel ≠ 9)
    (a b c : Zig.Float .f128) : op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_spec sel hs a b c

/-- `f128`, every selector: `op128` is `opSpec128` of the translation's target and profile.
With `op128Profile = .v016` (0.16.0 and later) division is `Zig.Float.divRt016` and `@sqrt` is
IEEE; with `.legacy` (0.14.1, 0.15.2) division is `Zig.Float.divRt` and `@sqrt` is
`Zig.Float.sqrtF128ViaF64`. -/
theorem op128_spec_full (sel : BitVec 8) (a b c : Zig.Float .f128) :
    op128 sel a b c = opSpec128 floatopsTarget libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op128_spec_full sel a b c

/-- `f128` on every Zig version and target: with a NaN, infinite or zero `a` (no finite class
with a nonzero mantissa) every selector is `opSpec`, i.e. IEEE division and `@sqrt`; with such
a `b` every selector except `@sqrt` is. -/
theorem op128_eq_opSpec_of_special (sel : BitVec 8) (a b c : Zig.Float .f128)
    (h : (∀ s m e, a.classify = .finite s m e → m = 0) ∨
      ((∀ s m e, b.classify = .finite s m e → m = 0) ∧ sel ≠ 9)) :
    op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_eq_opSpec_of_special sel a b c h

/-- `@divExact` on `f64`: the quotient rounded and truncated (`docs/floats.md` §Semantics).
An inexact quotient is illegal behaviour (`.illegal`, `docs/illegal-behavior.md`) unless it is
NaN: ReleaseSafe's safety check catches only that one, and panics. -/
theorem divExact64_spec (a b : Zig.F64) :
    divExact64 a b =
      let q := Zig.Float.div a b
      if q.isNaN || Zig.Float.exactQuotient a b q then
        let t := Zig.Float.trunc q
        if Zig.Float.eq t (Zig.Float.floor t) then pure t else throw .panic
      else throw .illegal :=
  floatopsCode.divExact64_eq a b
-- END case instances

end Floatops.CaseContracts.V0_14_1.H_64617277696e

namespace Floatops.CaseContracts.V0_14_1.H_6c696e7578

open Floatops.Gen.V0_14_1.H_6c696e7578

/-- x86_64-linux, Zig 0.14.1. -/
def floatopsTarget : FloatTarget := .x86_64
def op128Profile : F128Rt := .legacy
def fmaProfile : FmaRt := .legacy

-- BEGIN case instances from op80x86
/-- `op80` on x86_64 (the x87): every selector is `opSpec` for a canonical numerator. -/
theorem op80_sels : Sels80 floatopsTarget libmImpl op128Profile fmaProfile op80 := by
  refine ⟨fun _ n hn a b c ha => ?_, fun ht => absurd rfl ht⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
  | 4, _ | 7, _ | 8, _ | 13, _ | 16, _ | 17, _ =>
    simp only [op80, opSpec, fmaProfile, FloatTarget.fmaRt, FloatTarget.rem, FloatTarget.mod,
      BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
      StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
      monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
  | 10, _ =>
    show _ = (Zig.Float.floorChk a : Zig.MemM Zig.F80)
    unfold op80
    -- Pre-0.16 output has the legacy wrapper as a route; current output already uses floorChk.
    try rw [Zig.Float.floorRtLegacyChk_eq a ha, Zig.Float.agree_self]
    generalize Zig.Float.floorChk a = x; rcases x with _ | _ | _ <;> rfl
  | 11, _ =>
    show _ = (Zig.Float.ceilChk a : Zig.MemM Zig.F80)
    unfold op80
    try rw [Zig.Float.ceilRtLegacyChk_eq a ha, Zig.Float.agree_self]
    generalize Zig.Float.ceilChk a = x; rcases x with _ | _ | _ <;> rfl
  | 12, _ =>
    show _ = (Zig.Float.truncChk a : Zig.MemM Zig.F80)
    unfold op80
    -- 0.17.1 output keeps a zero-extension pseudo-denormal (`truncRt017Chk`, group I).
    try rw [Zig.Float.truncRt017Chk_eq a ha]
    generalize Zig.Float.truncChk a = x; rcases x with _ | _ | _ <;> rfl
  | n + 26, h => omega
-- END case instances

-- BEGIN case instances from common
/-- The translation's seven functions have the code of the bench (`Floatops.Code`) on its
target, with its Zig version's helpers. -/
theorem floatopsCode :
    Code floatopsTarget libmImpl op128Profile fmaProfile op16 op32 op64 op80 op128 cmp64 divExact64 where
  others16 sel h a b c := by
    unfold op16
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels16 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op16, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, monadLift_bind, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others32 sel h a b c := by
    unfold op32
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels32 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op32, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others64 sel h a b c := by
    unfold op64
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels64 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op64, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others80 sel h a b c := by
    unfold op80
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels80 := op80_sels
  others128 sel h a b c := by
    unfold op128
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels128 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op128, opSpec128, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod, FloatTarget.mul, FloatTarget.div128,
        FloatTarget.routes128, op128Profile, F128Rt.div, id_eq,
        Zig.Float.divTruncRt, Zig.Float.divFloorRt, Zig.Float.divTruncRt016, Zig.Float.divFloorRt016,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  cmp64_eq a b := by
    unfold cmp64 cmpMask
    generalize Zig.Float.lt a b = x1
    generalize Zig.Float.le a b = x2
    generalize Zig.Float.eq a b = x3
    generalize Zig.Float.ne a b = x4
    generalize Zig.Float.ge a b = x5
    generalize Zig.Float.gt a b = x6
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> rfl
  divExact64_eq a b := by
    have hd : Zig.Float.divRt016 a b = Zig.Float.div a b ∧ Zig.Float.divRt a b = Zig.Float.div a b :=
      ⟨rfl, rfl⟩
    unfold divExact64 divExactSpec
    simp only [hd.1, hd.2]
    generalize Zig.Float.div a b = q
    show _ = if q.isNaN || Zig.Float.exactQuotient a b q then
        (if Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) then
          pure (Zig.Float.trunc q) else throw Zig.Error.panic)
      else throw Zig.Error.illegal
    generalize hx : (q.isNaN || Zig.Float.exactQuotient a b q) = x
    cases x
    · simp only [Zig.Float.divExactTrunc, hx, Bool.false_eq_true, ↓reduceIte, zig_unfold] <;> rfl
    · generalize hb : Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) = t
      cases t <;> simp only [Zig.Float.divExactTrunc, hx, Zig.Float.floorChk,
        Zig.Float.isInvalidF80, Bool.false_eq_true, ↓reduceIte, zig_unfold, hb] <;> rfl

theorem cmp64_spec (a b : Zig.F64) : cmp64 a b = pure (cmpMask a b) :=
  floatopsCode.cmp64_eq a b

theorem op16_spec (sel : BitVec 8) (a b c : Zig.Float .f16) :
    op16 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op16_spec sel a b c

theorem op32_spec (sel : BitVec 8) (a b c : Zig.Float .f32) :
    op32 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op32_spec sel a b c

theorem op64_spec (sel : BitVec 8) (a b c : Zig.Float .f64) :
    op64 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op64_spec sel a b c

/-- x86_64 `f80` (the x87): every selector is `opSpec`. Legacy f80 floor/ceil extend to f128,
which misreads a pseudo-denormal's value; with that noncanonical encoding excluded, every
selector has the same spec across versions. -/
theorem op80_spec (ht : floatopsTarget = .x86_64) (sel : BitVec 8) (a b c : Zig.Float .f80)
    (ha : a.isPseudoDenormalF80 = false) :
    op80 sel a b c = opSpec .x86_64 libmImpl fmaProfile sel a b c :=
  floatopsCode.op80_spec ht sel a b c ha

/-- aarch64 `f80` (macOS and Linux: `f80` takes no `fullfp16` instruction): every selector is
`opSpec80A64` of the translation's version profile. -/
theorem op80_spec_aarch64 (ht : floatopsTarget ≠ .x86_64) (sel : BitVec 8)
    (a b c : Zig.Float .f80) : op80 sel a b c = opSpec80A64 libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op80_spec_aarch64 ht sel a b c

/-- `f128`: `/`, `@divTrunc`, `@divFloor` and `@sqrt` (`sel` 3, 5, 6, 9) call another model
function per Zig version (`docs/floats.md` §Per-version differences); every other `sel` is
`opSpec` of the translation's target. -/
theorem op128_spec (sel : BitVec 8) (hs : sel ≠ 3 ∧ sel ≠ 5 ∧ sel ≠ 6 ∧ sel ≠ 9)
    (a b c : Zig.Float .f128) : op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_spec sel hs a b c

/-- `f128`, every selector: `op128` is `opSpec128` of the translation's target and profile.
With `op128Profile = .v016` (0.16.0 and later) division is `Zig.Float.divRt016` and `@sqrt` is
IEEE; with `.legacy` (0.14.1, 0.15.2) division is `Zig.Float.divRt` and `@sqrt` is
`Zig.Float.sqrtF128ViaF64`. -/
theorem op128_spec_full (sel : BitVec 8) (a b c : Zig.Float .f128) :
    op128 sel a b c = opSpec128 floatopsTarget libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op128_spec_full sel a b c

/-- `f128` on every Zig version and target: with a NaN, infinite or zero `a` (no finite class
with a nonzero mantissa) every selector is `opSpec`, i.e. IEEE division and `@sqrt`; with such
a `b` every selector except `@sqrt` is. -/
theorem op128_eq_opSpec_of_special (sel : BitVec 8) (a b c : Zig.Float .f128)
    (h : (∀ s m e, a.classify = .finite s m e → m = 0) ∨
      ((∀ s m e, b.classify = .finite s m e → m = 0) ∧ sel ≠ 9)) :
    op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_eq_opSpec_of_special sel a b c h

/-- `@divExact` on `f64`: the quotient rounded and truncated (`docs/floats.md` §Semantics).
An inexact quotient is illegal behaviour (`.illegal`, `docs/illegal-behavior.md`) unless it is
NaN: ReleaseSafe's safety check catches only that one, and panics. -/
theorem divExact64_spec (a b : Zig.F64) :
    divExact64 a b =
      let q := Zig.Float.div a b
      if q.isNaN || Zig.Float.exactQuotient a b q then
        let t := Zig.Float.trunc q
        if Zig.Float.eq t (Zig.Float.floor t) then pure t else throw .panic
      else throw .illegal :=
  floatopsCode.divExact64_eq a b
-- END case instances

end Floatops.CaseContracts.V0_14_1.H_6c696e7578

namespace Floatops.CaseContracts.V0_14_1.H_6c696e75782d61617263683634

open Floatops.Gen.V0_14_1.H_6c696e75782d61617263683634

/-- aarch64-linux, Zig 0.14.1. -/
def floatopsTarget : FloatTarget := .aarch64Generic
def op128Profile : F128Rt := .legacy
def fmaProfile : FmaRt := .legacy

-- BEGIN case instances from op80a64
/-- `op80` on aarch64 (soft float, `docs/floats.md` §Targets): every selector is
`opSpec80A64` of the version profile. -/
theorem op80_sels : Sels80 floatopsTarget libmImpl op128Profile fmaProfile op80 := by
  refine ⟨fun ht => absurd ht (by decide), fun _ n hn a b c => ?_⟩
  match n, hn with
  | 14, _ | 15, _ => rfl
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ |
      13, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ |
      24, _ | 25, _ =>
    simp only [op80, opSpec80A64, f80Reads, opSpec, op128Profile, fmaProfile, F128Rt.sqrt80,
      FloatTarget.fmaRt, FloatTarget.mul, FloatTarget.rem, FloatTarget.mod, BitVec.reduceBEq,
      BitVec.reduceToNat, Nat.reduceLT, Bool.false_eq_true,
      ↓reduceIte, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
      StateT.run_lift, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
      map_bind, map_pure, bind_pure, softF80Chk_bind, softF80Chk_bind_pure, Zig.callM]
  | 10, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.floorChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_floorRtLegacy a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.floorChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | 11, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.ceilChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_ceilRtLegacy a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.ceilChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | 12, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.truncChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_truncRt017 a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.truncChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | n + 26, h => omega
-- END case instances

-- BEGIN case instances from common
/-- The translation's seven functions have the code of the bench (`Floatops.Code`) on its
target, with its Zig version's helpers. -/
theorem floatopsCode :
    Code floatopsTarget libmImpl op128Profile fmaProfile op16 op32 op64 op80 op128 cmp64 divExact64 where
  others16 sel h a b c := by
    unfold op16
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels16 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op16, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, monadLift_bind, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others32 sel h a b c := by
    unfold op32
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels32 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op32, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others64 sel h a b c := by
    unfold op64
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels64 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op64, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others80 sel h a b c := by
    unfold op80
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels80 := op80_sels
  others128 sel h a b c := by
    unfold op128
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels128 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op128, opSpec128, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod, FloatTarget.mul, FloatTarget.div128,
        FloatTarget.routes128, op128Profile, F128Rt.div, id_eq,
        Zig.Float.divTruncRt, Zig.Float.divFloorRt, Zig.Float.divTruncRt016, Zig.Float.divFloorRt016,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  cmp64_eq a b := by
    unfold cmp64 cmpMask
    generalize Zig.Float.lt a b = x1
    generalize Zig.Float.le a b = x2
    generalize Zig.Float.eq a b = x3
    generalize Zig.Float.ne a b = x4
    generalize Zig.Float.ge a b = x5
    generalize Zig.Float.gt a b = x6
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> rfl
  divExact64_eq a b := by
    have hd : Zig.Float.divRt016 a b = Zig.Float.div a b ∧ Zig.Float.divRt a b = Zig.Float.div a b :=
      ⟨rfl, rfl⟩
    unfold divExact64 divExactSpec
    simp only [hd.1, hd.2]
    generalize Zig.Float.div a b = q
    show _ = if q.isNaN || Zig.Float.exactQuotient a b q then
        (if Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) then
          pure (Zig.Float.trunc q) else throw Zig.Error.panic)
      else throw Zig.Error.illegal
    generalize hx : (q.isNaN || Zig.Float.exactQuotient a b q) = x
    cases x
    · simp only [Zig.Float.divExactTrunc, hx, Bool.false_eq_true, ↓reduceIte, zig_unfold] <;> rfl
    · generalize hb : Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) = t
      cases t <;> simp only [Zig.Float.divExactTrunc, hx, Zig.Float.floorChk,
        Zig.Float.isInvalidF80, Bool.false_eq_true, ↓reduceIte, zig_unfold, hb] <;> rfl

theorem cmp64_spec (a b : Zig.F64) : cmp64 a b = pure (cmpMask a b) :=
  floatopsCode.cmp64_eq a b

theorem op16_spec (sel : BitVec 8) (a b c : Zig.Float .f16) :
    op16 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op16_spec sel a b c

theorem op32_spec (sel : BitVec 8) (a b c : Zig.Float .f32) :
    op32 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op32_spec sel a b c

theorem op64_spec (sel : BitVec 8) (a b c : Zig.Float .f64) :
    op64 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op64_spec sel a b c

/-- x86_64 `f80` (the x87): every selector is `opSpec`. Legacy f80 floor/ceil extend to f128,
which misreads a pseudo-denormal's value; with that noncanonical encoding excluded, every
selector has the same spec across versions. -/
theorem op80_spec (ht : floatopsTarget = .x86_64) (sel : BitVec 8) (a b c : Zig.Float .f80)
    (ha : a.isPseudoDenormalF80 = false) :
    op80 sel a b c = opSpec .x86_64 libmImpl fmaProfile sel a b c :=
  floatopsCode.op80_spec ht sel a b c ha

/-- aarch64 `f80` (macOS and Linux: `f80` takes no `fullfp16` instruction): every selector is
`opSpec80A64` of the translation's version profile. -/
theorem op80_spec_aarch64 (ht : floatopsTarget ≠ .x86_64) (sel : BitVec 8)
    (a b c : Zig.Float .f80) : op80 sel a b c = opSpec80A64 libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op80_spec_aarch64 ht sel a b c

/-- `f128`: `/`, `@divTrunc`, `@divFloor` and `@sqrt` (`sel` 3, 5, 6, 9) call another model
function per Zig version (`docs/floats.md` §Per-version differences); every other `sel` is
`opSpec` of the translation's target. -/
theorem op128_spec (sel : BitVec 8) (hs : sel ≠ 3 ∧ sel ≠ 5 ∧ sel ≠ 6 ∧ sel ≠ 9)
    (a b c : Zig.Float .f128) : op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_spec sel hs a b c

/-- `f128`, every selector: `op128` is `opSpec128` of the translation's target and profile.
With `op128Profile = .v016` (0.16.0 and later) division is `Zig.Float.divRt016` and `@sqrt` is
IEEE; with `.legacy` (0.14.1, 0.15.2) division is `Zig.Float.divRt` and `@sqrt` is
`Zig.Float.sqrtF128ViaF64`. -/
theorem op128_spec_full (sel : BitVec 8) (a b c : Zig.Float .f128) :
    op128 sel a b c = opSpec128 floatopsTarget libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op128_spec_full sel a b c

/-- `f128` on every Zig version and target: with a NaN, infinite or zero `a` (no finite class
with a nonzero mantissa) every selector is `opSpec`, i.e. IEEE division and `@sqrt`; with such
a `b` every selector except `@sqrt` is. -/
theorem op128_eq_opSpec_of_special (sel : BitVec 8) (a b c : Zig.Float .f128)
    (h : (∀ s m e, a.classify = .finite s m e → m = 0) ∨
      ((∀ s m e, b.classify = .finite s m e → m = 0) ∧ sel ≠ 9)) :
    op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_eq_opSpec_of_special sel a b c h

/-- `@divExact` on `f64`: the quotient rounded and truncated (`docs/floats.md` §Semantics).
An inexact quotient is illegal behaviour (`.illegal`, `docs/illegal-behavior.md`) unless it is
NaN: ReleaseSafe's safety check catches only that one, and panics. -/
theorem divExact64_spec (a b : Zig.F64) :
    divExact64 a b =
      let q := Zig.Float.div a b
      if q.isNaN || Zig.Float.exactQuotient a b q then
        let t := Zig.Float.trunc q
        if Zig.Float.eq t (Zig.Float.floor t) then pure t else throw .panic
      else throw .illegal :=
  floatopsCode.divExact64_eq a b
-- END case instances

end Floatops.CaseContracts.V0_14_1.H_6c696e75782d61617263683634

namespace Floatops.CaseContracts.V0_15_2.H_64617277696e

open Floatops.Gen.V0_15_2.H_64617277696e

/-- aarch64-macos, Zig 0.15.2. -/
def floatopsTarget : FloatTarget := .aarch64
def op128Profile : F128Rt := .legacy
def fmaProfile : FmaRt := .legacy

-- BEGIN case instances from op80a64
/-- `op80` on aarch64 (soft float, `docs/floats.md` §Targets): every selector is
`opSpec80A64` of the version profile. -/
theorem op80_sels : Sels80 floatopsTarget libmImpl op128Profile fmaProfile op80 := by
  refine ⟨fun ht => absurd ht (by decide), fun _ n hn a b c => ?_⟩
  match n, hn with
  | 14, _ | 15, _ => rfl
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ |
      13, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ |
      24, _ | 25, _ =>
    simp only [op80, opSpec80A64, f80Reads, opSpec, op128Profile, fmaProfile, F128Rt.sqrt80,
      FloatTarget.fmaRt, FloatTarget.mul, FloatTarget.rem, FloatTarget.mod, BitVec.reduceBEq,
      BitVec.reduceToNat, Nat.reduceLT, Bool.false_eq_true,
      ↓reduceIte, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
      StateT.run_lift, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
      map_bind, map_pure, bind_pure, softF80Chk_bind, softF80Chk_bind_pure, Zig.callM]
  | 10, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.floorChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_floorRtLegacy a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.floorChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | 11, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.ceilChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_ceilRtLegacy a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.ceilChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | 12, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.truncChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_truncRt017 a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.truncChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | n + 26, h => omega
-- END case instances

-- BEGIN case instances from common
/-- The translation's seven functions have the code of the bench (`Floatops.Code`) on its
target, with its Zig version's helpers. -/
theorem floatopsCode :
    Code floatopsTarget libmImpl op128Profile fmaProfile op16 op32 op64 op80 op128 cmp64 divExact64 where
  others16 sel h a b c := by
    unfold op16
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels16 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op16, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, monadLift_bind, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others32 sel h a b c := by
    unfold op32
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels32 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op32, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others64 sel h a b c := by
    unfold op64
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels64 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op64, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others80 sel h a b c := by
    unfold op80
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels80 := op80_sels
  others128 sel h a b c := by
    unfold op128
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels128 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op128, opSpec128, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod, FloatTarget.mul, FloatTarget.div128,
        FloatTarget.routes128, op128Profile, F128Rt.div, id_eq,
        Zig.Float.divTruncRt, Zig.Float.divFloorRt, Zig.Float.divTruncRt016, Zig.Float.divFloorRt016,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  cmp64_eq a b := by
    unfold cmp64 cmpMask
    generalize Zig.Float.lt a b = x1
    generalize Zig.Float.le a b = x2
    generalize Zig.Float.eq a b = x3
    generalize Zig.Float.ne a b = x4
    generalize Zig.Float.ge a b = x5
    generalize Zig.Float.gt a b = x6
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> rfl
  divExact64_eq a b := by
    have hd : Zig.Float.divRt016 a b = Zig.Float.div a b ∧ Zig.Float.divRt a b = Zig.Float.div a b :=
      ⟨rfl, rfl⟩
    unfold divExact64 divExactSpec
    simp only [hd.1, hd.2]
    generalize Zig.Float.div a b = q
    show _ = if q.isNaN || Zig.Float.exactQuotient a b q then
        (if Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) then
          pure (Zig.Float.trunc q) else throw Zig.Error.panic)
      else throw Zig.Error.illegal
    generalize hx : (q.isNaN || Zig.Float.exactQuotient a b q) = x
    cases x
    · simp only [Zig.Float.divExactTrunc, hx, Bool.false_eq_true, ↓reduceIte, zig_unfold] <;> rfl
    · generalize hb : Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) = t
      cases t <;> simp only [Zig.Float.divExactTrunc, hx, Zig.Float.floorChk,
        Zig.Float.isInvalidF80, Bool.false_eq_true, ↓reduceIte, zig_unfold, hb] <;> rfl

theorem cmp64_spec (a b : Zig.F64) : cmp64 a b = pure (cmpMask a b) :=
  floatopsCode.cmp64_eq a b

theorem op16_spec (sel : BitVec 8) (a b c : Zig.Float .f16) :
    op16 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op16_spec sel a b c

theorem op32_spec (sel : BitVec 8) (a b c : Zig.Float .f32) :
    op32 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op32_spec sel a b c

theorem op64_spec (sel : BitVec 8) (a b c : Zig.Float .f64) :
    op64 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op64_spec sel a b c

/-- x86_64 `f80` (the x87): every selector is `opSpec`. Legacy f80 floor/ceil extend to f128,
which misreads a pseudo-denormal's value; with that noncanonical encoding excluded, every
selector has the same spec across versions. -/
theorem op80_spec (ht : floatopsTarget = .x86_64) (sel : BitVec 8) (a b c : Zig.Float .f80)
    (ha : a.isPseudoDenormalF80 = false) :
    op80 sel a b c = opSpec .x86_64 libmImpl fmaProfile sel a b c :=
  floatopsCode.op80_spec ht sel a b c ha

/-- aarch64 `f80` (macOS and Linux: `f80` takes no `fullfp16` instruction): every selector is
`opSpec80A64` of the translation's version profile. -/
theorem op80_spec_aarch64 (ht : floatopsTarget ≠ .x86_64) (sel : BitVec 8)
    (a b c : Zig.Float .f80) : op80 sel a b c = opSpec80A64 libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op80_spec_aarch64 ht sel a b c

/-- `f128`: `/`, `@divTrunc`, `@divFloor` and `@sqrt` (`sel` 3, 5, 6, 9) call another model
function per Zig version (`docs/floats.md` §Per-version differences); every other `sel` is
`opSpec` of the translation's target. -/
theorem op128_spec (sel : BitVec 8) (hs : sel ≠ 3 ∧ sel ≠ 5 ∧ sel ≠ 6 ∧ sel ≠ 9)
    (a b c : Zig.Float .f128) : op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_spec sel hs a b c

/-- `f128`, every selector: `op128` is `opSpec128` of the translation's target and profile.
With `op128Profile = .v016` (0.16.0 and later) division is `Zig.Float.divRt016` and `@sqrt` is
IEEE; with `.legacy` (0.14.1, 0.15.2) division is `Zig.Float.divRt` and `@sqrt` is
`Zig.Float.sqrtF128ViaF64`. -/
theorem op128_spec_full (sel : BitVec 8) (a b c : Zig.Float .f128) :
    op128 sel a b c = opSpec128 floatopsTarget libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op128_spec_full sel a b c

/-- `f128` on every Zig version and target: with a NaN, infinite or zero `a` (no finite class
with a nonzero mantissa) every selector is `opSpec`, i.e. IEEE division and `@sqrt`; with such
a `b` every selector except `@sqrt` is. -/
theorem op128_eq_opSpec_of_special (sel : BitVec 8) (a b c : Zig.Float .f128)
    (h : (∀ s m e, a.classify = .finite s m e → m = 0) ∨
      ((∀ s m e, b.classify = .finite s m e → m = 0) ∧ sel ≠ 9)) :
    op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_eq_opSpec_of_special sel a b c h

/-- `@divExact` on `f64`: the quotient rounded and truncated (`docs/floats.md` §Semantics).
An inexact quotient is illegal behaviour (`.illegal`, `docs/illegal-behavior.md`) unless it is
NaN: ReleaseSafe's safety check catches only that one, and panics. -/
theorem divExact64_spec (a b : Zig.F64) :
    divExact64 a b =
      let q := Zig.Float.div a b
      if q.isNaN || Zig.Float.exactQuotient a b q then
        let t := Zig.Float.trunc q
        if Zig.Float.eq t (Zig.Float.floor t) then pure t else throw .panic
      else throw .illegal :=
  floatopsCode.divExact64_eq a b
-- END case instances

end Floatops.CaseContracts.V0_15_2.H_64617277696e

namespace Floatops.CaseContracts.V0_15_2.H_6c696e7578

open Floatops.Gen.V0_15_2.H_6c696e7578

/-- x86_64-linux, Zig 0.15.2. -/
def floatopsTarget : FloatTarget := .x86_64
def op128Profile : F128Rt := .legacy
def fmaProfile : FmaRt := .legacy

-- BEGIN case instances from op80x86
/-- `op80` on x86_64 (the x87): every selector is `opSpec` for a canonical numerator. -/
theorem op80_sels : Sels80 floatopsTarget libmImpl op128Profile fmaProfile op80 := by
  refine ⟨fun _ n hn a b c ha => ?_, fun ht => absurd rfl ht⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
  | 4, _ | 7, _ | 8, _ | 13, _ | 16, _ | 17, _ =>
    simp only [op80, opSpec, fmaProfile, FloatTarget.fmaRt, FloatTarget.rem, FloatTarget.mod,
      BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
      StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
      monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
  | 10, _ =>
    show _ = (Zig.Float.floorChk a : Zig.MemM Zig.F80)
    unfold op80
    -- Pre-0.16 output has the legacy wrapper as a route; current output already uses floorChk.
    try rw [Zig.Float.floorRtLegacyChk_eq a ha, Zig.Float.agree_self]
    generalize Zig.Float.floorChk a = x; rcases x with _ | _ | _ <;> rfl
  | 11, _ =>
    show _ = (Zig.Float.ceilChk a : Zig.MemM Zig.F80)
    unfold op80
    try rw [Zig.Float.ceilRtLegacyChk_eq a ha, Zig.Float.agree_self]
    generalize Zig.Float.ceilChk a = x; rcases x with _ | _ | _ <;> rfl
  | 12, _ =>
    show _ = (Zig.Float.truncChk a : Zig.MemM Zig.F80)
    unfold op80
    -- 0.17.1 output keeps a zero-extension pseudo-denormal (`truncRt017Chk`, group I).
    try rw [Zig.Float.truncRt017Chk_eq a ha]
    generalize Zig.Float.truncChk a = x; rcases x with _ | _ | _ <;> rfl
  | n + 26, h => omega
-- END case instances

-- BEGIN case instances from common
/-- The translation's seven functions have the code of the bench (`Floatops.Code`) on its
target, with its Zig version's helpers. -/
theorem floatopsCode :
    Code floatopsTarget libmImpl op128Profile fmaProfile op16 op32 op64 op80 op128 cmp64 divExact64 where
  others16 sel h a b c := by
    unfold op16
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels16 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op16, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, monadLift_bind, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others32 sel h a b c := by
    unfold op32
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels32 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op32, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others64 sel h a b c := by
    unfold op64
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels64 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op64, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others80 sel h a b c := by
    unfold op80
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels80 := op80_sels
  others128 sel h a b c := by
    unfold op128
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels128 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op128, opSpec128, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod, FloatTarget.mul, FloatTarget.div128,
        FloatTarget.routes128, op128Profile, F128Rt.div, id_eq,
        Zig.Float.divTruncRt, Zig.Float.divFloorRt, Zig.Float.divTruncRt016, Zig.Float.divFloorRt016,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  cmp64_eq a b := by
    unfold cmp64 cmpMask
    generalize Zig.Float.lt a b = x1
    generalize Zig.Float.le a b = x2
    generalize Zig.Float.eq a b = x3
    generalize Zig.Float.ne a b = x4
    generalize Zig.Float.ge a b = x5
    generalize Zig.Float.gt a b = x6
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> rfl
  divExact64_eq a b := by
    have hd : Zig.Float.divRt016 a b = Zig.Float.div a b ∧ Zig.Float.divRt a b = Zig.Float.div a b :=
      ⟨rfl, rfl⟩
    unfold divExact64 divExactSpec
    simp only [hd.1, hd.2]
    generalize Zig.Float.div a b = q
    show _ = if q.isNaN || Zig.Float.exactQuotient a b q then
        (if Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) then
          pure (Zig.Float.trunc q) else throw Zig.Error.panic)
      else throw Zig.Error.illegal
    generalize hx : (q.isNaN || Zig.Float.exactQuotient a b q) = x
    cases x
    · simp only [Zig.Float.divExactTrunc, hx, Bool.false_eq_true, ↓reduceIte, zig_unfold] <;> rfl
    · generalize hb : Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) = t
      cases t <;> simp only [Zig.Float.divExactTrunc, hx, Zig.Float.floorChk,
        Zig.Float.isInvalidF80, Bool.false_eq_true, ↓reduceIte, zig_unfold, hb] <;> rfl

theorem cmp64_spec (a b : Zig.F64) : cmp64 a b = pure (cmpMask a b) :=
  floatopsCode.cmp64_eq a b

theorem op16_spec (sel : BitVec 8) (a b c : Zig.Float .f16) :
    op16 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op16_spec sel a b c

theorem op32_spec (sel : BitVec 8) (a b c : Zig.Float .f32) :
    op32 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op32_spec sel a b c

theorem op64_spec (sel : BitVec 8) (a b c : Zig.Float .f64) :
    op64 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op64_spec sel a b c

/-- x86_64 `f80` (the x87): every selector is `opSpec`. Legacy f80 floor/ceil extend to f128,
which misreads a pseudo-denormal's value; with that noncanonical encoding excluded, every
selector has the same spec across versions. -/
theorem op80_spec (ht : floatopsTarget = .x86_64) (sel : BitVec 8) (a b c : Zig.Float .f80)
    (ha : a.isPseudoDenormalF80 = false) :
    op80 sel a b c = opSpec .x86_64 libmImpl fmaProfile sel a b c :=
  floatopsCode.op80_spec ht sel a b c ha

/-- aarch64 `f80` (macOS and Linux: `f80` takes no `fullfp16` instruction): every selector is
`opSpec80A64` of the translation's version profile. -/
theorem op80_spec_aarch64 (ht : floatopsTarget ≠ .x86_64) (sel : BitVec 8)
    (a b c : Zig.Float .f80) : op80 sel a b c = opSpec80A64 libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op80_spec_aarch64 ht sel a b c

/-- `f128`: `/`, `@divTrunc`, `@divFloor` and `@sqrt` (`sel` 3, 5, 6, 9) call another model
function per Zig version (`docs/floats.md` §Per-version differences); every other `sel` is
`opSpec` of the translation's target. -/
theorem op128_spec (sel : BitVec 8) (hs : sel ≠ 3 ∧ sel ≠ 5 ∧ sel ≠ 6 ∧ sel ≠ 9)
    (a b c : Zig.Float .f128) : op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_spec sel hs a b c

/-- `f128`, every selector: `op128` is `opSpec128` of the translation's target and profile.
With `op128Profile = .v016` (0.16.0 and later) division is `Zig.Float.divRt016` and `@sqrt` is
IEEE; with `.legacy` (0.14.1, 0.15.2) division is `Zig.Float.divRt` and `@sqrt` is
`Zig.Float.sqrtF128ViaF64`. -/
theorem op128_spec_full (sel : BitVec 8) (a b c : Zig.Float .f128) :
    op128 sel a b c = opSpec128 floatopsTarget libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op128_spec_full sel a b c

/-- `f128` on every Zig version and target: with a NaN, infinite or zero `a` (no finite class
with a nonzero mantissa) every selector is `opSpec`, i.e. IEEE division and `@sqrt`; with such
a `b` every selector except `@sqrt` is. -/
theorem op128_eq_opSpec_of_special (sel : BitVec 8) (a b c : Zig.Float .f128)
    (h : (∀ s m e, a.classify = .finite s m e → m = 0) ∨
      ((∀ s m e, b.classify = .finite s m e → m = 0) ∧ sel ≠ 9)) :
    op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_eq_opSpec_of_special sel a b c h

/-- `@divExact` on `f64`: the quotient rounded and truncated (`docs/floats.md` §Semantics).
An inexact quotient is illegal behaviour (`.illegal`, `docs/illegal-behavior.md`) unless it is
NaN: ReleaseSafe's safety check catches only that one, and panics. -/
theorem divExact64_spec (a b : Zig.F64) :
    divExact64 a b =
      let q := Zig.Float.div a b
      if q.isNaN || Zig.Float.exactQuotient a b q then
        let t := Zig.Float.trunc q
        if Zig.Float.eq t (Zig.Float.floor t) then pure t else throw .panic
      else throw .illegal :=
  floatopsCode.divExact64_eq a b
-- END case instances

end Floatops.CaseContracts.V0_15_2.H_6c696e7578

namespace Floatops.CaseContracts.V0_15_2.H_6c696e75782d61617263683634

open Floatops.Gen.V0_15_2.H_6c696e75782d61617263683634

/-- aarch64-linux, Zig 0.15.2. -/
def floatopsTarget : FloatTarget := .aarch64Generic
def op128Profile : F128Rt := .legacy
def fmaProfile : FmaRt := .legacy

-- BEGIN case instances from op80a64
/-- `op80` on aarch64 (soft float, `docs/floats.md` §Targets): every selector is
`opSpec80A64` of the version profile. -/
theorem op80_sels : Sels80 floatopsTarget libmImpl op128Profile fmaProfile op80 := by
  refine ⟨fun ht => absurd ht (by decide), fun _ n hn a b c => ?_⟩
  match n, hn with
  | 14, _ | 15, _ => rfl
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ |
      13, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ |
      24, _ | 25, _ =>
    simp only [op80, opSpec80A64, f80Reads, opSpec, op128Profile, fmaProfile, F128Rt.sqrt80,
      FloatTarget.fmaRt, FloatTarget.mul, FloatTarget.rem, FloatTarget.mod, BitVec.reduceBEq,
      BitVec.reduceToNat, Nat.reduceLT, Bool.false_eq_true,
      ↓reduceIte, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
      StateT.run_lift, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
      map_bind, map_pure, bind_pure, softF80Chk_bind, softF80Chk_bind_pure, Zig.callM]
  | 10, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.floorChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_floorRtLegacy a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.floorChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | 11, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.ceilChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_ceilRtLegacy a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.ceilChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | 12, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.truncChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_truncRt017 a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.truncChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | n + 26, h => omega
-- END case instances

-- BEGIN case instances from common
/-- The translation's seven functions have the code of the bench (`Floatops.Code`) on its
target, with its Zig version's helpers. -/
theorem floatopsCode :
    Code floatopsTarget libmImpl op128Profile fmaProfile op16 op32 op64 op80 op128 cmp64 divExact64 where
  others16 sel h a b c := by
    unfold op16
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels16 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op16, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, monadLift_bind, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others32 sel h a b c := by
    unfold op32
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels32 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op32, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others64 sel h a b c := by
    unfold op64
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels64 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op64, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others80 sel h a b c := by
    unfold op80
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels80 := op80_sels
  others128 sel h a b c := by
    unfold op128
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels128 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op128, opSpec128, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod, FloatTarget.mul, FloatTarget.div128,
        FloatTarget.routes128, op128Profile, F128Rt.div, id_eq,
        Zig.Float.divTruncRt, Zig.Float.divFloorRt, Zig.Float.divTruncRt016, Zig.Float.divFloorRt016,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  cmp64_eq a b := by
    unfold cmp64 cmpMask
    generalize Zig.Float.lt a b = x1
    generalize Zig.Float.le a b = x2
    generalize Zig.Float.eq a b = x3
    generalize Zig.Float.ne a b = x4
    generalize Zig.Float.ge a b = x5
    generalize Zig.Float.gt a b = x6
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> rfl
  divExact64_eq a b := by
    have hd : Zig.Float.divRt016 a b = Zig.Float.div a b ∧ Zig.Float.divRt a b = Zig.Float.div a b :=
      ⟨rfl, rfl⟩
    unfold divExact64 divExactSpec
    simp only [hd.1, hd.2]
    generalize Zig.Float.div a b = q
    show _ = if q.isNaN || Zig.Float.exactQuotient a b q then
        (if Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) then
          pure (Zig.Float.trunc q) else throw Zig.Error.panic)
      else throw Zig.Error.illegal
    generalize hx : (q.isNaN || Zig.Float.exactQuotient a b q) = x
    cases x
    · simp only [Zig.Float.divExactTrunc, hx, Bool.false_eq_true, ↓reduceIte, zig_unfold] <;> rfl
    · generalize hb : Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) = t
      cases t <;> simp only [Zig.Float.divExactTrunc, hx, Zig.Float.floorChk,
        Zig.Float.isInvalidF80, Bool.false_eq_true, ↓reduceIte, zig_unfold, hb] <;> rfl

theorem cmp64_spec (a b : Zig.F64) : cmp64 a b = pure (cmpMask a b) :=
  floatopsCode.cmp64_eq a b

theorem op16_spec (sel : BitVec 8) (a b c : Zig.Float .f16) :
    op16 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op16_spec sel a b c

theorem op32_spec (sel : BitVec 8) (a b c : Zig.Float .f32) :
    op32 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op32_spec sel a b c

theorem op64_spec (sel : BitVec 8) (a b c : Zig.Float .f64) :
    op64 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op64_spec sel a b c

/-- x86_64 `f80` (the x87): every selector is `opSpec`. Legacy f80 floor/ceil extend to f128,
which misreads a pseudo-denormal's value; with that noncanonical encoding excluded, every
selector has the same spec across versions. -/
theorem op80_spec (ht : floatopsTarget = .x86_64) (sel : BitVec 8) (a b c : Zig.Float .f80)
    (ha : a.isPseudoDenormalF80 = false) :
    op80 sel a b c = opSpec .x86_64 libmImpl fmaProfile sel a b c :=
  floatopsCode.op80_spec ht sel a b c ha

/-- aarch64 `f80` (macOS and Linux: `f80` takes no `fullfp16` instruction): every selector is
`opSpec80A64` of the translation's version profile. -/
theorem op80_spec_aarch64 (ht : floatopsTarget ≠ .x86_64) (sel : BitVec 8)
    (a b c : Zig.Float .f80) : op80 sel a b c = opSpec80A64 libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op80_spec_aarch64 ht sel a b c

/-- `f128`: `/`, `@divTrunc`, `@divFloor` and `@sqrt` (`sel` 3, 5, 6, 9) call another model
function per Zig version (`docs/floats.md` §Per-version differences); every other `sel` is
`opSpec` of the translation's target. -/
theorem op128_spec (sel : BitVec 8) (hs : sel ≠ 3 ∧ sel ≠ 5 ∧ sel ≠ 6 ∧ sel ≠ 9)
    (a b c : Zig.Float .f128) : op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_spec sel hs a b c

/-- `f128`, every selector: `op128` is `opSpec128` of the translation's target and profile.
With `op128Profile = .v016` (0.16.0 and later) division is `Zig.Float.divRt016` and `@sqrt` is
IEEE; with `.legacy` (0.14.1, 0.15.2) division is `Zig.Float.divRt` and `@sqrt` is
`Zig.Float.sqrtF128ViaF64`. -/
theorem op128_spec_full (sel : BitVec 8) (a b c : Zig.Float .f128) :
    op128 sel a b c = opSpec128 floatopsTarget libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op128_spec_full sel a b c

/-- `f128` on every Zig version and target: with a NaN, infinite or zero `a` (no finite class
with a nonzero mantissa) every selector is `opSpec`, i.e. IEEE division and `@sqrt`; with such
a `b` every selector except `@sqrt` is. -/
theorem op128_eq_opSpec_of_special (sel : BitVec 8) (a b c : Zig.Float .f128)
    (h : (∀ s m e, a.classify = .finite s m e → m = 0) ∨
      ((∀ s m e, b.classify = .finite s m e → m = 0) ∧ sel ≠ 9)) :
    op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_eq_opSpec_of_special sel a b c h

/-- `@divExact` on `f64`: the quotient rounded and truncated (`docs/floats.md` §Semantics).
An inexact quotient is illegal behaviour (`.illegal`, `docs/illegal-behavior.md`) unless it is
NaN: ReleaseSafe's safety check catches only that one, and panics. -/
theorem divExact64_spec (a b : Zig.F64) :
    divExact64 a b =
      let q := Zig.Float.div a b
      if q.isNaN || Zig.Float.exactQuotient a b q then
        let t := Zig.Float.trunc q
        if Zig.Float.eq t (Zig.Float.floor t) then pure t else throw .panic
      else throw .illegal :=
  floatopsCode.divExact64_eq a b
-- END case instances

end Floatops.CaseContracts.V0_15_2.H_6c696e75782d61617263683634

namespace Floatops.CaseContracts.V0_16_0.H_64617277696e

open Floatops.Gen.V0_16_0.H_64617277696e

/-- aarch64-macos, Zig 0.16.0. -/
def floatopsTarget : FloatTarget := .aarch64
def op128Profile : F128Rt := .v016
def fmaProfile : FmaRt := .legacy

-- BEGIN case instances from op80a64
/-- `op80` on aarch64 (soft float, `docs/floats.md` §Targets): every selector is
`opSpec80A64` of the version profile. -/
theorem op80_sels : Sels80 floatopsTarget libmImpl op128Profile fmaProfile op80 := by
  refine ⟨fun ht => absurd ht (by decide), fun _ n hn a b c => ?_⟩
  match n, hn with
  | 14, _ | 15, _ => rfl
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ |
      13, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ |
      24, _ | 25, _ =>
    simp only [op80, opSpec80A64, f80Reads, opSpec, op128Profile, fmaProfile, F128Rt.sqrt80,
      FloatTarget.fmaRt, FloatTarget.mul, FloatTarget.rem, FloatTarget.mod, BitVec.reduceBEq,
      BitVec.reduceToNat, Nat.reduceLT, Bool.false_eq_true,
      ↓reduceIte, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
      StateT.run_lift, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
      map_bind, map_pure, bind_pure, softF80Chk_bind, softF80Chk_bind_pure, Zig.callM]
  | 10, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.floorChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_floorRtLegacy a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.floorChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | 11, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.ceilChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_ceilRtLegacy a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.ceilChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | 12, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.truncChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_truncRt017 a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.truncChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | n + 26, h => omega
-- END case instances

-- BEGIN case instances from common
/-- The translation's seven functions have the code of the bench (`Floatops.Code`) on its
target, with its Zig version's helpers. -/
theorem floatopsCode :
    Code floatopsTarget libmImpl op128Profile fmaProfile op16 op32 op64 op80 op128 cmp64 divExact64 where
  others16 sel h a b c := by
    unfold op16
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels16 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op16, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, monadLift_bind, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others32 sel h a b c := by
    unfold op32
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels32 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op32, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others64 sel h a b c := by
    unfold op64
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels64 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op64, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others80 sel h a b c := by
    unfold op80
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels80 := op80_sels
  others128 sel h a b c := by
    unfold op128
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels128 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op128, opSpec128, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod, FloatTarget.mul, FloatTarget.div128,
        FloatTarget.routes128, op128Profile, F128Rt.div, id_eq,
        Zig.Float.divTruncRt, Zig.Float.divFloorRt, Zig.Float.divTruncRt016, Zig.Float.divFloorRt016,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  cmp64_eq a b := by
    unfold cmp64 cmpMask
    generalize Zig.Float.lt a b = x1
    generalize Zig.Float.le a b = x2
    generalize Zig.Float.eq a b = x3
    generalize Zig.Float.ne a b = x4
    generalize Zig.Float.ge a b = x5
    generalize Zig.Float.gt a b = x6
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> rfl
  divExact64_eq a b := by
    have hd : Zig.Float.divRt016 a b = Zig.Float.div a b ∧ Zig.Float.divRt a b = Zig.Float.div a b :=
      ⟨rfl, rfl⟩
    unfold divExact64 divExactSpec
    simp only [hd.1, hd.2]
    generalize Zig.Float.div a b = q
    show _ = if q.isNaN || Zig.Float.exactQuotient a b q then
        (if Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) then
          pure (Zig.Float.trunc q) else throw Zig.Error.panic)
      else throw Zig.Error.illegal
    generalize hx : (q.isNaN || Zig.Float.exactQuotient a b q) = x
    cases x
    · simp only [Zig.Float.divExactTrunc, hx, Bool.false_eq_true, ↓reduceIte, zig_unfold] <;> rfl
    · generalize hb : Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) = t
      cases t <;> simp only [Zig.Float.divExactTrunc, hx, Zig.Float.floorChk,
        Zig.Float.isInvalidF80, Bool.false_eq_true, ↓reduceIte, zig_unfold, hb] <;> rfl

theorem cmp64_spec (a b : Zig.F64) : cmp64 a b = pure (cmpMask a b) :=
  floatopsCode.cmp64_eq a b

theorem op16_spec (sel : BitVec 8) (a b c : Zig.Float .f16) :
    op16 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op16_spec sel a b c

theorem op32_spec (sel : BitVec 8) (a b c : Zig.Float .f32) :
    op32 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op32_spec sel a b c

theorem op64_spec (sel : BitVec 8) (a b c : Zig.Float .f64) :
    op64 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op64_spec sel a b c

/-- x86_64 `f80` (the x87): every selector is `opSpec`. Legacy f80 floor/ceil extend to f128,
which misreads a pseudo-denormal's value; with that noncanonical encoding excluded, every
selector has the same spec across versions. -/
theorem op80_spec (ht : floatopsTarget = .x86_64) (sel : BitVec 8) (a b c : Zig.Float .f80)
    (ha : a.isPseudoDenormalF80 = false) :
    op80 sel a b c = opSpec .x86_64 libmImpl fmaProfile sel a b c :=
  floatopsCode.op80_spec ht sel a b c ha

/-- aarch64 `f80` (macOS and Linux: `f80` takes no `fullfp16` instruction): every selector is
`opSpec80A64` of the translation's version profile. -/
theorem op80_spec_aarch64 (ht : floatopsTarget ≠ .x86_64) (sel : BitVec 8)
    (a b c : Zig.Float .f80) : op80 sel a b c = opSpec80A64 libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op80_spec_aarch64 ht sel a b c

/-- `f128`: `/`, `@divTrunc`, `@divFloor` and `@sqrt` (`sel` 3, 5, 6, 9) call another model
function per Zig version (`docs/floats.md` §Per-version differences); every other `sel` is
`opSpec` of the translation's target. -/
theorem op128_spec (sel : BitVec 8) (hs : sel ≠ 3 ∧ sel ≠ 5 ∧ sel ≠ 6 ∧ sel ≠ 9)
    (a b c : Zig.Float .f128) : op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_spec sel hs a b c

/-- `f128`, every selector: `op128` is `opSpec128` of the translation's target and profile.
With `op128Profile = .v016` (0.16.0 and later) division is `Zig.Float.divRt016` and `@sqrt` is
IEEE; with `.legacy` (0.14.1, 0.15.2) division is `Zig.Float.divRt` and `@sqrt` is
`Zig.Float.sqrtF128ViaF64`. -/
theorem op128_spec_full (sel : BitVec 8) (a b c : Zig.Float .f128) :
    op128 sel a b c = opSpec128 floatopsTarget libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op128_spec_full sel a b c

/-- `f128` on every Zig version and target: with a NaN, infinite or zero `a` (no finite class
with a nonzero mantissa) every selector is `opSpec`, i.e. IEEE division and `@sqrt`; with such
a `b` every selector except `@sqrt` is. -/
theorem op128_eq_opSpec_of_special (sel : BitVec 8) (a b c : Zig.Float .f128)
    (h : (∀ s m e, a.classify = .finite s m e → m = 0) ∨
      ((∀ s m e, b.classify = .finite s m e → m = 0) ∧ sel ≠ 9)) :
    op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_eq_opSpec_of_special sel a b c h

/-- `@divExact` on `f64`: the quotient rounded and truncated (`docs/floats.md` §Semantics).
An inexact quotient is illegal behaviour (`.illegal`, `docs/illegal-behavior.md`) unless it is
NaN: ReleaseSafe's safety check catches only that one, and panics. -/
theorem divExact64_spec (a b : Zig.F64) :
    divExact64 a b =
      let q := Zig.Float.div a b
      if q.isNaN || Zig.Float.exactQuotient a b q then
        let t := Zig.Float.trunc q
        if Zig.Float.eq t (Zig.Float.floor t) then pure t else throw .panic
      else throw .illegal :=
  floatopsCode.divExact64_eq a b
-- END case instances

end Floatops.CaseContracts.V0_16_0.H_64617277696e

namespace Floatops.CaseContracts.V0_16_0.H_6c696e7578

open Floatops.Gen.V0_16_0.H_6c696e7578

/-- x86_64-linux, Zig 0.16.0. -/
def floatopsTarget : FloatTarget := .x86_64
def op128Profile : F128Rt := .v016
def fmaProfile : FmaRt := .legacy

-- BEGIN case instances from op80x86
/-- `op80` on x86_64 (the x87): every selector is `opSpec` for a canonical numerator. -/
theorem op80_sels : Sels80 floatopsTarget libmImpl op128Profile fmaProfile op80 := by
  refine ⟨fun _ n hn a b c ha => ?_, fun ht => absurd rfl ht⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
  | 4, _ | 7, _ | 8, _ | 13, _ | 16, _ | 17, _ =>
    simp only [op80, opSpec, fmaProfile, FloatTarget.fmaRt, FloatTarget.rem, FloatTarget.mod,
      BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
      StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
      monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
  | 10, _ =>
    show _ = (Zig.Float.floorChk a : Zig.MemM Zig.F80)
    unfold op80
    -- Pre-0.16 output has the legacy wrapper as a route; current output already uses floorChk.
    try rw [Zig.Float.floorRtLegacyChk_eq a ha, Zig.Float.agree_self]
    generalize Zig.Float.floorChk a = x; rcases x with _ | _ | _ <;> rfl
  | 11, _ =>
    show _ = (Zig.Float.ceilChk a : Zig.MemM Zig.F80)
    unfold op80
    try rw [Zig.Float.ceilRtLegacyChk_eq a ha, Zig.Float.agree_self]
    generalize Zig.Float.ceilChk a = x; rcases x with _ | _ | _ <;> rfl
  | 12, _ =>
    show _ = (Zig.Float.truncChk a : Zig.MemM Zig.F80)
    unfold op80
    -- 0.17.1 output keeps a zero-extension pseudo-denormal (`truncRt017Chk`, group I).
    try rw [Zig.Float.truncRt017Chk_eq a ha]
    generalize Zig.Float.truncChk a = x; rcases x with _ | _ | _ <;> rfl
  | n + 26, h => omega
-- END case instances

-- BEGIN case instances from common
/-- The translation's seven functions have the code of the bench (`Floatops.Code`) on its
target, with its Zig version's helpers. -/
theorem floatopsCode :
    Code floatopsTarget libmImpl op128Profile fmaProfile op16 op32 op64 op80 op128 cmp64 divExact64 where
  others16 sel h a b c := by
    unfold op16
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels16 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op16, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, monadLift_bind, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others32 sel h a b c := by
    unfold op32
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels32 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op32, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others64 sel h a b c := by
    unfold op64
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels64 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op64, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others80 sel h a b c := by
    unfold op80
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels80 := op80_sels
  others128 sel h a b c := by
    unfold op128
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels128 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op128, opSpec128, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod, FloatTarget.mul, FloatTarget.div128,
        FloatTarget.routes128, op128Profile, F128Rt.div, id_eq,
        Zig.Float.divTruncRt, Zig.Float.divFloorRt, Zig.Float.divTruncRt016, Zig.Float.divFloorRt016,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  cmp64_eq a b := by
    unfold cmp64 cmpMask
    generalize Zig.Float.lt a b = x1
    generalize Zig.Float.le a b = x2
    generalize Zig.Float.eq a b = x3
    generalize Zig.Float.ne a b = x4
    generalize Zig.Float.ge a b = x5
    generalize Zig.Float.gt a b = x6
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> rfl
  divExact64_eq a b := by
    have hd : Zig.Float.divRt016 a b = Zig.Float.div a b ∧ Zig.Float.divRt a b = Zig.Float.div a b :=
      ⟨rfl, rfl⟩
    unfold divExact64 divExactSpec
    simp only [hd.1, hd.2]
    generalize Zig.Float.div a b = q
    show _ = if q.isNaN || Zig.Float.exactQuotient a b q then
        (if Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) then
          pure (Zig.Float.trunc q) else throw Zig.Error.panic)
      else throw Zig.Error.illegal
    generalize hx : (q.isNaN || Zig.Float.exactQuotient a b q) = x
    cases x
    · simp only [Zig.Float.divExactTrunc, hx, Bool.false_eq_true, ↓reduceIte, zig_unfold] <;> rfl
    · generalize hb : Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) = t
      cases t <;> simp only [Zig.Float.divExactTrunc, hx, Zig.Float.floorChk,
        Zig.Float.isInvalidF80, Bool.false_eq_true, ↓reduceIte, zig_unfold, hb] <;> rfl

theorem cmp64_spec (a b : Zig.F64) : cmp64 a b = pure (cmpMask a b) :=
  floatopsCode.cmp64_eq a b

theorem op16_spec (sel : BitVec 8) (a b c : Zig.Float .f16) :
    op16 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op16_spec sel a b c

theorem op32_spec (sel : BitVec 8) (a b c : Zig.Float .f32) :
    op32 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op32_spec sel a b c

theorem op64_spec (sel : BitVec 8) (a b c : Zig.Float .f64) :
    op64 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op64_spec sel a b c

/-- x86_64 `f80` (the x87): every selector is `opSpec`. Legacy f80 floor/ceil extend to f128,
which misreads a pseudo-denormal's value; with that noncanonical encoding excluded, every
selector has the same spec across versions. -/
theorem op80_spec (ht : floatopsTarget = .x86_64) (sel : BitVec 8) (a b c : Zig.Float .f80)
    (ha : a.isPseudoDenormalF80 = false) :
    op80 sel a b c = opSpec .x86_64 libmImpl fmaProfile sel a b c :=
  floatopsCode.op80_spec ht sel a b c ha

/-- aarch64 `f80` (macOS and Linux: `f80` takes no `fullfp16` instruction): every selector is
`opSpec80A64` of the translation's version profile. -/
theorem op80_spec_aarch64 (ht : floatopsTarget ≠ .x86_64) (sel : BitVec 8)
    (a b c : Zig.Float .f80) : op80 sel a b c = opSpec80A64 libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op80_spec_aarch64 ht sel a b c

/-- `f128`: `/`, `@divTrunc`, `@divFloor` and `@sqrt` (`sel` 3, 5, 6, 9) call another model
function per Zig version (`docs/floats.md` §Per-version differences); every other `sel` is
`opSpec` of the translation's target. -/
theorem op128_spec (sel : BitVec 8) (hs : sel ≠ 3 ∧ sel ≠ 5 ∧ sel ≠ 6 ∧ sel ≠ 9)
    (a b c : Zig.Float .f128) : op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_spec sel hs a b c

/-- `f128`, every selector: `op128` is `opSpec128` of the translation's target and profile.
With `op128Profile = .v016` (0.16.0 and later) division is `Zig.Float.divRt016` and `@sqrt` is
IEEE; with `.legacy` (0.14.1, 0.15.2) division is `Zig.Float.divRt` and `@sqrt` is
`Zig.Float.sqrtF128ViaF64`. -/
theorem op128_spec_full (sel : BitVec 8) (a b c : Zig.Float .f128) :
    op128 sel a b c = opSpec128 floatopsTarget libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op128_spec_full sel a b c

/-- `f128` on every Zig version and target: with a NaN, infinite or zero `a` (no finite class
with a nonzero mantissa) every selector is `opSpec`, i.e. IEEE division and `@sqrt`; with such
a `b` every selector except `@sqrt` is. -/
theorem op128_eq_opSpec_of_special (sel : BitVec 8) (a b c : Zig.Float .f128)
    (h : (∀ s m e, a.classify = .finite s m e → m = 0) ∨
      ((∀ s m e, b.classify = .finite s m e → m = 0) ∧ sel ≠ 9)) :
    op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_eq_opSpec_of_special sel a b c h

/-- `@divExact` on `f64`: the quotient rounded and truncated (`docs/floats.md` §Semantics).
An inexact quotient is illegal behaviour (`.illegal`, `docs/illegal-behavior.md`) unless it is
NaN: ReleaseSafe's safety check catches only that one, and panics. -/
theorem divExact64_spec (a b : Zig.F64) :
    divExact64 a b =
      let q := Zig.Float.div a b
      if q.isNaN || Zig.Float.exactQuotient a b q then
        let t := Zig.Float.trunc q
        if Zig.Float.eq t (Zig.Float.floor t) then pure t else throw .panic
      else throw .illegal :=
  floatopsCode.divExact64_eq a b
-- END case instances

end Floatops.CaseContracts.V0_16_0.H_6c696e7578

namespace Floatops.CaseContracts.V0_16_0.H_6c696e75782d61617263683634

open Floatops.Gen.V0_16_0.H_6c696e75782d61617263683634

/-- aarch64-linux, Zig 0.16.0. -/
def floatopsTarget : FloatTarget := .aarch64Generic
def op128Profile : F128Rt := .v016
def fmaProfile : FmaRt := .legacy

-- BEGIN case instances from op80a64
/-- `op80` on aarch64 (soft float, `docs/floats.md` §Targets): every selector is
`opSpec80A64` of the version profile. -/
theorem op80_sels : Sels80 floatopsTarget libmImpl op128Profile fmaProfile op80 := by
  refine ⟨fun ht => absurd ht (by decide), fun _ n hn a b c => ?_⟩
  match n, hn with
  | 14, _ | 15, _ => rfl
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ |
      13, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ |
      24, _ | 25, _ =>
    simp only [op80, opSpec80A64, f80Reads, opSpec, op128Profile, fmaProfile, F128Rt.sqrt80,
      FloatTarget.fmaRt, FloatTarget.mul, FloatTarget.rem, FloatTarget.mod, BitVec.reduceBEq,
      BitVec.reduceToNat, Nat.reduceLT, Bool.false_eq_true,
      ↓reduceIte, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
      StateT.run_lift, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
      map_bind, map_pure, bind_pure, softF80Chk_bind, softF80Chk_bind_pure, Zig.callM]
  | 10, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.floorChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_floorRtLegacy a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.floorChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | 11, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.ceilChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_ceilRtLegacy a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.ceilChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | 12, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.truncChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_truncRt017 a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.truncChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | n + 26, h => omega
-- END case instances

-- BEGIN case instances from common
/-- The translation's seven functions have the code of the bench (`Floatops.Code`) on its
target, with its Zig version's helpers. -/
theorem floatopsCode :
    Code floatopsTarget libmImpl op128Profile fmaProfile op16 op32 op64 op80 op128 cmp64 divExact64 where
  others16 sel h a b c := by
    unfold op16
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels16 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op16, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, monadLift_bind, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others32 sel h a b c := by
    unfold op32
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels32 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op32, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others64 sel h a b c := by
    unfold op64
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels64 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op64, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others80 sel h a b c := by
    unfold op80
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels80 := op80_sels
  others128 sel h a b c := by
    unfold op128
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels128 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op128, opSpec128, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod, FloatTarget.mul, FloatTarget.div128,
        FloatTarget.routes128, op128Profile, F128Rt.div, id_eq,
        Zig.Float.divTruncRt, Zig.Float.divFloorRt, Zig.Float.divTruncRt016, Zig.Float.divFloorRt016,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  cmp64_eq a b := by
    unfold cmp64 cmpMask
    generalize Zig.Float.lt a b = x1
    generalize Zig.Float.le a b = x2
    generalize Zig.Float.eq a b = x3
    generalize Zig.Float.ne a b = x4
    generalize Zig.Float.ge a b = x5
    generalize Zig.Float.gt a b = x6
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> rfl
  divExact64_eq a b := by
    have hd : Zig.Float.divRt016 a b = Zig.Float.div a b ∧ Zig.Float.divRt a b = Zig.Float.div a b :=
      ⟨rfl, rfl⟩
    unfold divExact64 divExactSpec
    simp only [hd.1, hd.2]
    generalize Zig.Float.div a b = q
    show _ = if q.isNaN || Zig.Float.exactQuotient a b q then
        (if Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) then
          pure (Zig.Float.trunc q) else throw Zig.Error.panic)
      else throw Zig.Error.illegal
    generalize hx : (q.isNaN || Zig.Float.exactQuotient a b q) = x
    cases x
    · simp only [Zig.Float.divExactTrunc, hx, Bool.false_eq_true, ↓reduceIte, zig_unfold] <;> rfl
    · generalize hb : Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) = t
      cases t <;> simp only [Zig.Float.divExactTrunc, hx, Zig.Float.floorChk,
        Zig.Float.isInvalidF80, Bool.false_eq_true, ↓reduceIte, zig_unfold, hb] <;> rfl

theorem cmp64_spec (a b : Zig.F64) : cmp64 a b = pure (cmpMask a b) :=
  floatopsCode.cmp64_eq a b

theorem op16_spec (sel : BitVec 8) (a b c : Zig.Float .f16) :
    op16 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op16_spec sel a b c

theorem op32_spec (sel : BitVec 8) (a b c : Zig.Float .f32) :
    op32 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op32_spec sel a b c

theorem op64_spec (sel : BitVec 8) (a b c : Zig.Float .f64) :
    op64 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op64_spec sel a b c

/-- x86_64 `f80` (the x87): every selector is `opSpec`. Legacy f80 floor/ceil extend to f128,
which misreads a pseudo-denormal's value; with that noncanonical encoding excluded, every
selector has the same spec across versions. -/
theorem op80_spec (ht : floatopsTarget = .x86_64) (sel : BitVec 8) (a b c : Zig.Float .f80)
    (ha : a.isPseudoDenormalF80 = false) :
    op80 sel a b c = opSpec .x86_64 libmImpl fmaProfile sel a b c :=
  floatopsCode.op80_spec ht sel a b c ha

/-- aarch64 `f80` (macOS and Linux: `f80` takes no `fullfp16` instruction): every selector is
`opSpec80A64` of the translation's version profile. -/
theorem op80_spec_aarch64 (ht : floatopsTarget ≠ .x86_64) (sel : BitVec 8)
    (a b c : Zig.Float .f80) : op80 sel a b c = opSpec80A64 libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op80_spec_aarch64 ht sel a b c

/-- `f128`: `/`, `@divTrunc`, `@divFloor` and `@sqrt` (`sel` 3, 5, 6, 9) call another model
function per Zig version (`docs/floats.md` §Per-version differences); every other `sel` is
`opSpec` of the translation's target. -/
theorem op128_spec (sel : BitVec 8) (hs : sel ≠ 3 ∧ sel ≠ 5 ∧ sel ≠ 6 ∧ sel ≠ 9)
    (a b c : Zig.Float .f128) : op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_spec sel hs a b c

/-- `f128`, every selector: `op128` is `opSpec128` of the translation's target and profile.
With `op128Profile = .v016` (0.16.0 and later) division is `Zig.Float.divRt016` and `@sqrt` is
IEEE; with `.legacy` (0.14.1, 0.15.2) division is `Zig.Float.divRt` and `@sqrt` is
`Zig.Float.sqrtF128ViaF64`. -/
theorem op128_spec_full (sel : BitVec 8) (a b c : Zig.Float .f128) :
    op128 sel a b c = opSpec128 floatopsTarget libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op128_spec_full sel a b c

/-- `f128` on every Zig version and target: with a NaN, infinite or zero `a` (no finite class
with a nonzero mantissa) every selector is `opSpec`, i.e. IEEE division and `@sqrt`; with such
a `b` every selector except `@sqrt` is. -/
theorem op128_eq_opSpec_of_special (sel : BitVec 8) (a b c : Zig.Float .f128)
    (h : (∀ s m e, a.classify = .finite s m e → m = 0) ∨
      ((∀ s m e, b.classify = .finite s m e → m = 0) ∧ sel ≠ 9)) :
    op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_eq_opSpec_of_special sel a b c h

/-- `@divExact` on `f64`: the quotient rounded and truncated (`docs/floats.md` §Semantics).
An inexact quotient is illegal behaviour (`.illegal`, `docs/illegal-behavior.md`) unless it is
NaN: ReleaseSafe's safety check catches only that one, and panics. -/
theorem divExact64_spec (a b : Zig.F64) :
    divExact64 a b =
      let q := Zig.Float.div a b
      if q.isNaN || Zig.Float.exactQuotient a b q then
        let t := Zig.Float.trunc q
        if Zig.Float.eq t (Zig.Float.floor t) then pure t else throw .panic
      else throw .illegal :=
  floatopsCode.divExact64_eq a b
-- END case instances

end Floatops.CaseContracts.V0_16_0.H_6c696e75782d61617263683634

namespace Floatops.CaseContracts.V0_17_1.H_64617277696e

open Floatops.Gen.V0_17_1.H_64617277696e

/-- aarch64-macos, Zig 0.17.1. -/
def floatopsTarget : FloatTarget := .aarch64
def op128Profile : F128Rt := .v016
def fmaProfile : FmaRt := .v017

-- BEGIN case instances source op80a64
/-- `op80` on aarch64 (soft float, `docs/floats.md` §Targets): every selector is
`opSpec80A64` of the version profile. -/
theorem op80_sels : Sels80 floatopsTarget libmImpl op128Profile fmaProfile op80 := by
  refine ⟨fun ht => absurd ht (by decide), fun _ n hn a b c => ?_⟩
  match n, hn with
  | 14, _ | 15, _ => rfl
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ |
      13, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ |
      24, _ | 25, _ =>
    simp only [op80, opSpec80A64, f80Reads, opSpec, op128Profile, fmaProfile, F128Rt.sqrt80,
      FloatTarget.fmaRt, FloatTarget.mul, FloatTarget.rem, FloatTarget.mod, BitVec.reduceBEq,
      BitVec.reduceToNat, Nat.reduceLT, Bool.false_eq_true,
      ↓reduceIte, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
      StateT.run_lift, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
      map_bind, map_pure, bind_pure, softF80Chk_bind, softF80Chk_bind_pure, Zig.callM]
  | 10, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.floorChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_floorRtLegacy a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.floorChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | 11, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.ceilChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_ceilRtLegacy a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.ceilChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | 12, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.truncChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_truncRt017 a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.truncChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | n + 26, h => omega
-- END case instances

-- BEGIN case instances from common
/-- The translation's seven functions have the code of the bench (`Floatops.Code`) on its
target, with its Zig version's helpers. -/
theorem floatopsCode :
    Code floatopsTarget libmImpl op128Profile fmaProfile op16 op32 op64 op80 op128 cmp64 divExact64 where
  others16 sel h a b c := by
    unfold op16
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels16 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op16, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, monadLift_bind, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others32 sel h a b c := by
    unfold op32
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels32 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op32, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others64 sel h a b c := by
    unfold op64
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels64 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op64, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others80 sel h a b c := by
    unfold op80
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels80 := op80_sels
  others128 sel h a b c := by
    unfold op128
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels128 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op128, opSpec128, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod, FloatTarget.mul, FloatTarget.div128,
        FloatTarget.routes128, op128Profile, F128Rt.div, id_eq,
        Zig.Float.divTruncRt, Zig.Float.divFloorRt, Zig.Float.divTruncRt016, Zig.Float.divFloorRt016,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  cmp64_eq a b := by
    unfold cmp64 cmpMask
    generalize Zig.Float.lt a b = x1
    generalize Zig.Float.le a b = x2
    generalize Zig.Float.eq a b = x3
    generalize Zig.Float.ne a b = x4
    generalize Zig.Float.ge a b = x5
    generalize Zig.Float.gt a b = x6
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> rfl
  divExact64_eq a b := by
    have hd : Zig.Float.divRt016 a b = Zig.Float.div a b ∧ Zig.Float.divRt a b = Zig.Float.div a b :=
      ⟨rfl, rfl⟩
    unfold divExact64 divExactSpec
    simp only [hd.1, hd.2]
    generalize Zig.Float.div a b = q
    show _ = if q.isNaN || Zig.Float.exactQuotient a b q then
        (if Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) then
          pure (Zig.Float.trunc q) else throw Zig.Error.panic)
      else throw Zig.Error.illegal
    generalize hx : (q.isNaN || Zig.Float.exactQuotient a b q) = x
    cases x
    · simp only [Zig.Float.divExactTrunc, hx, Bool.false_eq_true, ↓reduceIte, zig_unfold] <;> rfl
    · generalize hb : Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) = t
      cases t <;> simp only [Zig.Float.divExactTrunc, hx, Zig.Float.floorChk,
        Zig.Float.isInvalidF80, Bool.false_eq_true, ↓reduceIte, zig_unfold, hb] <;> rfl

theorem cmp64_spec (a b : Zig.F64) : cmp64 a b = pure (cmpMask a b) :=
  floatopsCode.cmp64_eq a b

theorem op16_spec (sel : BitVec 8) (a b c : Zig.Float .f16) :
    op16 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op16_spec sel a b c

theorem op32_spec (sel : BitVec 8) (a b c : Zig.Float .f32) :
    op32 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op32_spec sel a b c

theorem op64_spec (sel : BitVec 8) (a b c : Zig.Float .f64) :
    op64 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op64_spec sel a b c

/-- x86_64 `f80` (the x87): every selector is `opSpec`. Legacy f80 floor/ceil extend to f128,
which misreads a pseudo-denormal's value; with that noncanonical encoding excluded, every
selector has the same spec across versions. -/
theorem op80_spec (ht : floatopsTarget = .x86_64) (sel : BitVec 8) (a b c : Zig.Float .f80)
    (ha : a.isPseudoDenormalF80 = false) :
    op80 sel a b c = opSpec .x86_64 libmImpl fmaProfile sel a b c :=
  floatopsCode.op80_spec ht sel a b c ha

/-- aarch64 `f80` (macOS and Linux: `f80` takes no `fullfp16` instruction): every selector is
`opSpec80A64` of the translation's version profile. -/
theorem op80_spec_aarch64 (ht : floatopsTarget ≠ .x86_64) (sel : BitVec 8)
    (a b c : Zig.Float .f80) : op80 sel a b c = opSpec80A64 libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op80_spec_aarch64 ht sel a b c

/-- `f128`: `/`, `@divTrunc`, `@divFloor` and `@sqrt` (`sel` 3, 5, 6, 9) call another model
function per Zig version (`docs/floats.md` §Per-version differences); every other `sel` is
`opSpec` of the translation's target. -/
theorem op128_spec (sel : BitVec 8) (hs : sel ≠ 3 ∧ sel ≠ 5 ∧ sel ≠ 6 ∧ sel ≠ 9)
    (a b c : Zig.Float .f128) : op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_spec sel hs a b c

/-- `f128`, every selector: `op128` is `opSpec128` of the translation's target and profile.
With `op128Profile = .v016` (0.16.0 and later) division is `Zig.Float.divRt016` and `@sqrt` is
IEEE; with `.legacy` (0.14.1, 0.15.2) division is `Zig.Float.divRt` and `@sqrt` is
`Zig.Float.sqrtF128ViaF64`. -/
theorem op128_spec_full (sel : BitVec 8) (a b c : Zig.Float .f128) :
    op128 sel a b c = opSpec128 floatopsTarget libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op128_spec_full sel a b c

/-- `f128` on every Zig version and target: with a NaN, infinite or zero `a` (no finite class
with a nonzero mantissa) every selector is `opSpec`, i.e. IEEE division and `@sqrt`; with such
a `b` every selector except `@sqrt` is. -/
theorem op128_eq_opSpec_of_special (sel : BitVec 8) (a b c : Zig.Float .f128)
    (h : (∀ s m e, a.classify = .finite s m e → m = 0) ∨
      ((∀ s m e, b.classify = .finite s m e → m = 0) ∧ sel ≠ 9)) :
    op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_eq_opSpec_of_special sel a b c h

/-- `@divExact` on `f64`: the quotient rounded and truncated (`docs/floats.md` §Semantics).
An inexact quotient is illegal behaviour (`.illegal`, `docs/illegal-behavior.md`) unless it is
NaN: ReleaseSafe's safety check catches only that one, and panics. -/
theorem divExact64_spec (a b : Zig.F64) :
    divExact64 a b =
      let q := Zig.Float.div a b
      if q.isNaN || Zig.Float.exactQuotient a b q then
        let t := Zig.Float.trunc q
        if Zig.Float.eq t (Zig.Float.floor t) then pure t else throw .panic
      else throw .illegal :=
  floatopsCode.divExact64_eq a b
-- END case instances

end Floatops.CaseContracts.V0_17_1.H_64617277696e

namespace Floatops.CaseContracts.V0_17_1.H_6c696e7578

open Floatops.Gen.V0_17_1.H_6c696e7578

/-- x86_64-linux, Zig 0.17.1. -/
def floatopsTarget : FloatTarget := .x86_64
def op128Profile : F128Rt := .v016
def fmaProfile : FmaRt := .v017

-- BEGIN case instances from op80x86
/-- `op80` on x86_64 (the x87): every selector is `opSpec` for a canonical numerator. -/
theorem op80_sels : Sels80 floatopsTarget libmImpl op128Profile fmaProfile op80 := by
  refine ⟨fun _ n hn a b c ha => ?_, fun ht => absurd rfl ht⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
  | 4, _ | 7, _ | 8, _ | 13, _ | 16, _ | 17, _ =>
    simp only [op80, opSpec, fmaProfile, FloatTarget.fmaRt, FloatTarget.rem, FloatTarget.mod,
      BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
      StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
      monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
  | 10, _ =>
    show _ = (Zig.Float.floorChk a : Zig.MemM Zig.F80)
    unfold op80
    -- Pre-0.16 output has the legacy wrapper as a route; current output already uses floorChk.
    try rw [Zig.Float.floorRtLegacyChk_eq a ha, Zig.Float.agree_self]
    generalize Zig.Float.floorChk a = x; rcases x with _ | _ | _ <;> rfl
  | 11, _ =>
    show _ = (Zig.Float.ceilChk a : Zig.MemM Zig.F80)
    unfold op80
    try rw [Zig.Float.ceilRtLegacyChk_eq a ha, Zig.Float.agree_self]
    generalize Zig.Float.ceilChk a = x; rcases x with _ | _ | _ <;> rfl
  | 12, _ =>
    show _ = (Zig.Float.truncChk a : Zig.MemM Zig.F80)
    unfold op80
    -- 0.17.1 output keeps a zero-extension pseudo-denormal (`truncRt017Chk`, group I).
    try rw [Zig.Float.truncRt017Chk_eq a ha]
    generalize Zig.Float.truncChk a = x; rcases x with _ | _ | _ <;> rfl
  | n + 26, h => omega
-- END case instances

-- BEGIN case instances from common
/-- The translation's seven functions have the code of the bench (`Floatops.Code`) on its
target, with its Zig version's helpers. -/
theorem floatopsCode :
    Code floatopsTarget libmImpl op128Profile fmaProfile op16 op32 op64 op80 op128 cmp64 divExact64 where
  others16 sel h a b c := by
    unfold op16
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels16 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op16, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, monadLift_bind, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others32 sel h a b c := by
    unfold op32
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels32 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op32, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others64 sel h a b c := by
    unfold op64
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels64 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op64, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others80 sel h a b c := by
    unfold op80
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels80 := op80_sels
  others128 sel h a b c := by
    unfold op128
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels128 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op128, opSpec128, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod, FloatTarget.mul, FloatTarget.div128,
        FloatTarget.routes128, op128Profile, F128Rt.div, id_eq,
        Zig.Float.divTruncRt, Zig.Float.divFloorRt, Zig.Float.divTruncRt016, Zig.Float.divFloorRt016,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  cmp64_eq a b := by
    unfold cmp64 cmpMask
    generalize Zig.Float.lt a b = x1
    generalize Zig.Float.le a b = x2
    generalize Zig.Float.eq a b = x3
    generalize Zig.Float.ne a b = x4
    generalize Zig.Float.ge a b = x5
    generalize Zig.Float.gt a b = x6
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> rfl
  divExact64_eq a b := by
    have hd : Zig.Float.divRt016 a b = Zig.Float.div a b ∧ Zig.Float.divRt a b = Zig.Float.div a b :=
      ⟨rfl, rfl⟩
    unfold divExact64 divExactSpec
    simp only [hd.1, hd.2]
    generalize Zig.Float.div a b = q
    show _ = if q.isNaN || Zig.Float.exactQuotient a b q then
        (if Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) then
          pure (Zig.Float.trunc q) else throw Zig.Error.panic)
      else throw Zig.Error.illegal
    generalize hx : (q.isNaN || Zig.Float.exactQuotient a b q) = x
    cases x
    · simp only [Zig.Float.divExactTrunc, hx, Bool.false_eq_true, ↓reduceIte, zig_unfold] <;> rfl
    · generalize hb : Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) = t
      cases t <;> simp only [Zig.Float.divExactTrunc, hx, Zig.Float.floorChk,
        Zig.Float.isInvalidF80, Bool.false_eq_true, ↓reduceIte, zig_unfold, hb] <;> rfl

theorem cmp64_spec (a b : Zig.F64) : cmp64 a b = pure (cmpMask a b) :=
  floatopsCode.cmp64_eq a b

theorem op16_spec (sel : BitVec 8) (a b c : Zig.Float .f16) :
    op16 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op16_spec sel a b c

theorem op32_spec (sel : BitVec 8) (a b c : Zig.Float .f32) :
    op32 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op32_spec sel a b c

theorem op64_spec (sel : BitVec 8) (a b c : Zig.Float .f64) :
    op64 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op64_spec sel a b c

/-- x86_64 `f80` (the x87): every selector is `opSpec`. Legacy f80 floor/ceil extend to f128,
which misreads a pseudo-denormal's value; with that noncanonical encoding excluded, every
selector has the same spec across versions. -/
theorem op80_spec (ht : floatopsTarget = .x86_64) (sel : BitVec 8) (a b c : Zig.Float .f80)
    (ha : a.isPseudoDenormalF80 = false) :
    op80 sel a b c = opSpec .x86_64 libmImpl fmaProfile sel a b c :=
  floatopsCode.op80_spec ht sel a b c ha

/-- aarch64 `f80` (macOS and Linux: `f80` takes no `fullfp16` instruction): every selector is
`opSpec80A64` of the translation's version profile. -/
theorem op80_spec_aarch64 (ht : floatopsTarget ≠ .x86_64) (sel : BitVec 8)
    (a b c : Zig.Float .f80) : op80 sel a b c = opSpec80A64 libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op80_spec_aarch64 ht sel a b c

/-- `f128`: `/`, `@divTrunc`, `@divFloor` and `@sqrt` (`sel` 3, 5, 6, 9) call another model
function per Zig version (`docs/floats.md` §Per-version differences); every other `sel` is
`opSpec` of the translation's target. -/
theorem op128_spec (sel : BitVec 8) (hs : sel ≠ 3 ∧ sel ≠ 5 ∧ sel ≠ 6 ∧ sel ≠ 9)
    (a b c : Zig.Float .f128) : op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_spec sel hs a b c

/-- `f128`, every selector: `op128` is `opSpec128` of the translation's target and profile.
With `op128Profile = .v016` (0.16.0 and later) division is `Zig.Float.divRt016` and `@sqrt` is
IEEE; with `.legacy` (0.14.1, 0.15.2) division is `Zig.Float.divRt` and `@sqrt` is
`Zig.Float.sqrtF128ViaF64`. -/
theorem op128_spec_full (sel : BitVec 8) (a b c : Zig.Float .f128) :
    op128 sel a b c = opSpec128 floatopsTarget libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op128_spec_full sel a b c

/-- `f128` on every Zig version and target: with a NaN, infinite or zero `a` (no finite class
with a nonzero mantissa) every selector is `opSpec`, i.e. IEEE division and `@sqrt`; with such
a `b` every selector except `@sqrt` is. -/
theorem op128_eq_opSpec_of_special (sel : BitVec 8) (a b c : Zig.Float .f128)
    (h : (∀ s m e, a.classify = .finite s m e → m = 0) ∨
      ((∀ s m e, b.classify = .finite s m e → m = 0) ∧ sel ≠ 9)) :
    op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_eq_opSpec_of_special sel a b c h

/-- `@divExact` on `f64`: the quotient rounded and truncated (`docs/floats.md` §Semantics).
An inexact quotient is illegal behaviour (`.illegal`, `docs/illegal-behavior.md`) unless it is
NaN: ReleaseSafe's safety check catches only that one, and panics. -/
theorem divExact64_spec (a b : Zig.F64) :
    divExact64 a b =
      let q := Zig.Float.div a b
      if q.isNaN || Zig.Float.exactQuotient a b q then
        let t := Zig.Float.trunc q
        if Zig.Float.eq t (Zig.Float.floor t) then pure t else throw .panic
      else throw .illegal :=
  floatopsCode.divExact64_eq a b
-- END case instances

end Floatops.CaseContracts.V0_17_1.H_6c696e7578

namespace Floatops.CaseContracts.V0_17_1.H_6c696e75782d61617263683634

open Floatops.Gen.V0_17_1.H_6c696e75782d61617263683634

/-- aarch64-linux, Zig 0.17.1. -/
def floatopsTarget : FloatTarget := .aarch64Generic
def op128Profile : F128Rt := .v016
def fmaProfile : FmaRt := .v017

-- BEGIN case instances from op80a64
/-- `op80` on aarch64 (soft float, `docs/floats.md` §Targets): every selector is
`opSpec80A64` of the version profile. -/
theorem op80_sels : Sels80 floatopsTarget libmImpl op128Profile fmaProfile op80 := by
  refine ⟨fun ht => absurd ht (by decide), fun _ n hn a b c => ?_⟩
  match n, hn with
  | 14, _ | 15, _ => rfl
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ |
      13, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ |
      24, _ | 25, _ =>
    simp only [op80, opSpec80A64, f80Reads, opSpec, op128Profile, fmaProfile, F128Rt.sqrt80,
      FloatTarget.fmaRt, FloatTarget.mul, FloatTarget.rem, FloatTarget.mod, BitVec.reduceBEq,
      BitVec.reduceToNat, Nat.reduceLT, Bool.false_eq_true,
      ↓reduceIte, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
      StateT.run_lift, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
      map_bind, map_pure, bind_pure, softF80Chk_bind, softF80Chk_bind_pure, Zig.callM]
  | 10, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.floorChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_floorRtLegacy a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.floorChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | 11, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.ceilChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_ceilRtLegacy a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.ceilChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | 12, _ =>
    show _ = (do Zig.Float.softF80Chk [a] (pure ()); Zig.Float.truncChk a : Zig.MemM Zig.F80)
    rw [softF80Chk_bind]
    unfold op80
    try rw [softF80Chk_truncRt017 a]
    generalize Zig.Float.softF80Chk [a] (Zig.Float.truncChk a) = x
    rcases x with _ | _ | _ <;> rfl
  | n + 26, h => omega
-- END case instances

-- BEGIN case instances from common
/-- The translation's seven functions have the code of the bench (`Floatops.Code`) on its
target, with its Zig version's helpers. -/
theorem floatopsCode :
    Code floatopsTarget libmImpl op128Profile fmaProfile op16 op32 op64 op80 op128 cmp64 divExact64 where
  others16 sel h a b c := by
    unfold op16
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels16 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op16, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, monadLift_bind, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others32 sel h a b c := by
    unfold op32
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels32 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op32, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others64 sel h a b c := by
    unfold op64
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels64 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 4, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op64, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  others80 sel h a b c := by
    unfold op80
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels80 := op80_sels
  others128 sel h a b c := by
    unfold op128
    simp only [sel_ne h 0 (by decide), sel_ne h 1 (by decide), sel_ne h 2 (by decide),
      sel_ne h 3 (by decide), sel_ne h 4 (by decide), sel_ne h 5 (by decide),
      sel_ne h 6 (by decide), sel_ne h 7 (by decide), sel_ne h 8 (by decide),
      sel_ne h 9 (by decide), sel_ne h 10 (by decide), sel_ne h 11 (by decide),
      sel_ne h 12 (by decide), sel_ne h 13 (by decide), sel_ne h 14 (by decide),
      sel_ne h 15 (by decide), sel_ne h 16 (by decide), sel_ne h 17 (by decide),
      sel_ne h 18 (by decide), sel_ne h 19 (by decide), sel_ne h 20 (by decide),
      sel_ne h 21 (by decide), sel_ne h 22 (by decide), sel_ne h 23 (by decide),
      sel_ne h 24 (by decide), sel_ne h 25 (by decide)]
    rfl
  sels128 n hn a b c := by
    match n, hn with
    | 0, _ | 1, _ | 9, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => rfl
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ | 16, _ | 17, _ =>
      simp only [op128, opSpec128, opSpec, floatopsTarget, fmaProfile, FloatTarget.fmaRt,
        FloatTarget.rem, FloatTarget.mod, FloatTarget.mul, FloatTarget.div128,
        FloatTarget.routes128, op128Profile, F128Rt.div, id_eq,
        Zig.Float.divTruncRt, Zig.Float.divFloorRt, Zig.Float.divTruncRt016, Zig.Float.divFloorRt016,
        BitVec.reduceBEq, BitVec.reduceToNat, Bool.false_eq_true, ↓reduceIte,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
        monadLift_self, monadLift_pure, bind_assoc, pure_bind, map_bind, map_pure, bind_pure]
    | n + 26, h => omega
  cmp64_eq a b := by
    unfold cmp64 cmpMask
    generalize Zig.Float.lt a b = x1
    generalize Zig.Float.le a b = x2
    generalize Zig.Float.eq a b = x3
    generalize Zig.Float.ne a b = x4
    generalize Zig.Float.ge a b = x5
    generalize Zig.Float.gt a b = x6
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> rfl
  divExact64_eq a b := by
    have hd : Zig.Float.divRt016 a b = Zig.Float.div a b ∧ Zig.Float.divRt a b = Zig.Float.div a b :=
      ⟨rfl, rfl⟩
    unfold divExact64 divExactSpec
    simp only [hd.1, hd.2]
    generalize Zig.Float.div a b = q
    show _ = if q.isNaN || Zig.Float.exactQuotient a b q then
        (if Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) then
          pure (Zig.Float.trunc q) else throw Zig.Error.panic)
      else throw Zig.Error.illegal
    generalize hx : (q.isNaN || Zig.Float.exactQuotient a b q) = x
    cases x
    · simp only [Zig.Float.divExactTrunc, hx, Bool.false_eq_true, ↓reduceIte, zig_unfold] <;> rfl
    · generalize hb : Zig.Float.eq (Zig.Float.trunc q) (Zig.Float.floor (Zig.Float.trunc q)) = t
      cases t <;> simp only [Zig.Float.divExactTrunc, hx, Zig.Float.floorChk,
        Zig.Float.isInvalidF80, Bool.false_eq_true, ↓reduceIte, zig_unfold, hb] <;> rfl

theorem cmp64_spec (a b : Zig.F64) : cmp64 a b = pure (cmpMask a b) :=
  floatopsCode.cmp64_eq a b

theorem op16_spec (sel : BitVec 8) (a b c : Zig.Float .f16) :
    op16 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op16_spec sel a b c

theorem op32_spec (sel : BitVec 8) (a b c : Zig.Float .f32) :
    op32 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op32_spec sel a b c

theorem op64_spec (sel : BitVec 8) (a b c : Zig.Float .f64) :
    op64 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op64_spec sel a b c

/-- x86_64 `f80` (the x87): every selector is `opSpec`. Legacy f80 floor/ceil extend to f128,
which misreads a pseudo-denormal's value; with that noncanonical encoding excluded, every
selector has the same spec across versions. -/
theorem op80_spec (ht : floatopsTarget = .x86_64) (sel : BitVec 8) (a b c : Zig.Float .f80)
    (ha : a.isPseudoDenormalF80 = false) :
    op80 sel a b c = opSpec .x86_64 libmImpl fmaProfile sel a b c :=
  floatopsCode.op80_spec ht sel a b c ha

/-- aarch64 `f80` (macOS and Linux: `f80` takes no `fullfp16` instruction): every selector is
`opSpec80A64` of the translation's version profile. -/
theorem op80_spec_aarch64 (ht : floatopsTarget ≠ .x86_64) (sel : BitVec 8)
    (a b c : Zig.Float .f80) : op80 sel a b c = opSpec80A64 libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op80_spec_aarch64 ht sel a b c

/-- `f128`: `/`, `@divTrunc`, `@divFloor` and `@sqrt` (`sel` 3, 5, 6, 9) call another model
function per Zig version (`docs/floats.md` §Per-version differences); every other `sel` is
`opSpec` of the translation's target. -/
theorem op128_spec (sel : BitVec 8) (hs : sel ≠ 3 ∧ sel ≠ 5 ∧ sel ≠ 6 ∧ sel ≠ 9)
    (a b c : Zig.Float .f128) : op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_spec sel hs a b c

/-- `f128`, every selector: `op128` is `opSpec128` of the translation's target and profile.
With `op128Profile = .v016` (0.16.0 and later) division is `Zig.Float.divRt016` and `@sqrt` is
IEEE; with `.legacy` (0.14.1, 0.15.2) division is `Zig.Float.divRt` and `@sqrt` is
`Zig.Float.sqrtF128ViaF64`. -/
theorem op128_spec_full (sel : BitVec 8) (a b c : Zig.Float .f128) :
    op128 sel a b c = opSpec128 floatopsTarget libmImpl op128Profile fmaProfile sel a b c :=
  floatopsCode.op128_spec_full sel a b c

/-- `f128` on every Zig version and target: with a NaN, infinite or zero `a` (no finite class
with a nonzero mantissa) every selector is `opSpec`, i.e. IEEE division and `@sqrt`; with such
a `b` every selector except `@sqrt` is. -/
theorem op128_eq_opSpec_of_special (sel : BitVec 8) (a b c : Zig.Float .f128)
    (h : (∀ s m e, a.classify = .finite s m e → m = 0) ∨
      ((∀ s m e, b.classify = .finite s m e → m = 0) ∧ sel ≠ 9)) :
    op128 sel a b c = opSpec floatopsTarget libmImpl fmaProfile sel a b c :=
  floatopsCode.op128_eq_opSpec_of_special sel a b c h

/-- `@divExact` on `f64`: the quotient rounded and truncated (`docs/floats.md` §Semantics).
An inexact quotient is illegal behaviour (`.illegal`, `docs/illegal-behavior.md`) unless it is
NaN: ReleaseSafe's safety check catches only that one, and panics. -/
theorem divExact64_spec (a b : Zig.F64) :
    divExact64 a b =
      let q := Zig.Float.div a b
      if q.isNaN || Zig.Float.exactQuotient a b q then
        let t := Zig.Float.trunc q
        if Zig.Float.eq t (Zig.Float.floor t) then pure t else throw .panic
      else throw .illegal :=
  floatopsCode.divExact64_eq a b
-- END case instances

end Floatops.CaseContracts.V0_17_1.H_6c696e75782d61617263683634
