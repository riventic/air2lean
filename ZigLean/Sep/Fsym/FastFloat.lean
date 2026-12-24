import ZigLean.Float.FastOps
import ZigLean.Sep.Alloc.Wrappers
import ZigLean.Sep.Fsym.AutoThread

/-!
# Rules of fast-math operations (`ZigLean/Float/FastOps.lean`, F03)

A flagged operation gives its expression and the fact that it `Fits`; that is its only premise. A use
(`Float.fastObserve`) gives **some** permitted result: the walk cannot learn which one, so what it
proves holds for every association, commutation and contraction. A second use of the same value
gives another one. A flagged comparison compares two such results, so a walk that needs its outcome
has to decide it by the envelopes (`gt_of_error`, `lt_of_error`), else it takes both branches.

The rules are about the model. For native code they need the proposed premise MTH-09, not accepted yet
(`ZigLean/Float/FastOps.lean`, Open premise); the translator emits none of these operations.
-/

namespace Zig

open FAssn

variable {fmt : FloatFmt} {P : FAssn}

namespace FTotalTriple

private theorem fastFit_step {e : FExpr fmt} (h : e.Fits) :
    FTotalTriple P (StateT.lift (Float.fastFit e) : MemM (FExpr fmt)) (fun r => ⟪r = e ∧ e.Fits⟫ ⋆ P) := by
  rw [Float.fastFit_ok h]
  exact (FTotalTriple.ret _).pre fun _ hp => sep_lift.mpr ⟨⟨rfl, h⟩, hp⟩

@[fsym] theorem fastAdd {a b : FExpr fmt} (h : (FExpr.add a b).Fits) :
    FTotalTriple P (StateT.lift (Float.fastAdd a b) : MemM (FExpr fmt))
      (fun r => ⟪r = .add a b ∧ (FExpr.add a b).Fits⟫ ⋆ P) := fastFit_step h

@[fsym] theorem fastSub {a b : FExpr fmt} (h : (FExpr.sub a b).Fits) :
    FTotalTriple P (StateT.lift (Float.fastSub a b) : MemM (FExpr fmt))
      (fun r => ⟪r = .sub a b ∧ (FExpr.sub a b).Fits⟫ ⋆ P) := fastFit_step h

@[fsym] theorem fastMul {a b : FExpr fmt} (h : (FExpr.mul a b).Fits) :
    FTotalTriple P (StateT.lift (Float.fastMul a b) : MemM (FExpr fmt))
      (fun r => ⟪r = .mul a b ∧ (FExpr.mul a b).Fits⟫ ⋆ P) := fastFit_step h

@[fsym] theorem fastNeg {a : FExpr fmt} (h : a.Fits) :
    FTotalTriple P (StateT.lift (Float.fastNeg a) : MemM (FExpr fmt))
      (fun r => ⟪r = .neg a ∧ (FExpr.neg a).Fits⟫ ⋆ P) := fastFit_step (e := .neg a) h

/-- **A use of a flagged value** sees some permitted result. -/
@[fsym] theorem fastObserve {e : FExpr fmt} (h : e.Fits) :
    FTotalTriple P (Float.fastObserve e) (fun r => ⟪e.Permitted r⟫ ⋆ P) :=
  (returnAddress (P := P)).bind fun _ => (returnAddress (P := P)).bind fun _ =>
    (FTotalTriple.ret _).pre fun _ hp => sep_lift.mpr ⟨FExpr.pick_permitted h _, hp⟩

/-- **A flagged comparison** compares some permitted results of its operands. -/
@[fsym] theorem fastCmp {op : Float fmt → Float fmt → Bool} {a b : FExpr fmt} (ha : a.Fits) (hb : b.Fits) :
    FTotalTriple P (Float.fastCmp op a b)
      (fun r => ⟪∃ x y, a.Permitted x ∧ b.Permitted y ∧ r = op x y⟫ ⋆ P) := by
  unfold Float.fastCmp
  rw [Float.fastFit_ok ha, Float.fastFit_ok hb]
  exact (fastObserve (P := P) ha).bind fun x => (fastObserve hb).bind fun y =>
    (FTotalTriple.ret _).pre fun _ hp => by
      obtain ⟨hy, hp⟩ := sep_lift.mp hp
      obtain ⟨hx, hp⟩ := sep_lift.mp hp
      exact sep_lift.mpr ⟨⟨x, y, hx, hy, rfl⟩, hp⟩

end FTotalTriple

namespace ThreadLocal

/-- **A use of a flagged value** is local: it reads the oracle's words, not the record or a byte. -/
theorem fastObserve {e : FExpr fmt} : ThreadLocal P (Float.fastObserve e) :=
  bind_of returnAddress FTotalTriple.returnAddress.toPartial fun _ => arbitraryWord_map _

/-- **A flagged comparison** is local. -/
theorem fastCmp {op : Float fmt → Float fmt → Bool} {a b : FExpr fmt} (ha : a.Fits) (hb : b.Fits) :
    ThreadLocal P (Float.fastCmp op a b) := by
  unfold Float.fastCmp
  rw [Float.fastFit_ok ha, Float.fastFit_ok hb]
  change ThreadLocal P (Float.fastObserve a >>= fun x => Float.fastObserve b >>= fun y => Pure.pure (op x y))
  exact bind_of fastObserve (FTotalTriple.fastObserve ha).toPartial fun _ =>
    bind_of fastObserve (FTotalTriple.fastObserve hb).toPartial fun _ => pure _

end ThreadLocal

attribute [fsym_provider] ThreadLocal.fastObserve ThreadLocal.fastCmp

end Zig
