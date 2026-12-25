import ZigLean.Conc.Retarget
import ZigLean.Sep.Core.Conc

/-!
# The triple of a concurrent call in a program with other spawn targets

`CTriple.retarget`: a proved call keeps its triple under `ConcM.retarget`, since a `CTriple` has
no spawn. So the proof of a module's function holds in every program that runs it.
-/

namespace Zig.CTriple

open FAssn

variable {T T' α : Type}

theorem Run.retarget (f : T → T') {Q : α → FAssn} : ∀ {n : Nat} (t : CoN T (α × Mem) n)
    {m₀ : Mem} {r₀ rF : Res}, Run Q m₀ r₀ rF t → Run Q m₀ r₀ rF (t.retarget f)
  | _, .leaf none, _, _, _, _ => Run.out
  | _, .leaf (some (.error _)), _, _, _, h => Run.error_iff.mpr (Run.error_iff.mp h)
  | _, .leaf (some (.ok (_, _))), _, _, _, h => Run.ok_iff.mpr (Run.ok_iff.mp h)
  | _, .sync op _ k, _, _, _, h => by
    obtain ⟨hop, r', h₁, h₂, h₃, h₄, h⟩ := Run.sync_iff.mp h
    cases op with
    | yield | choose _ | pick _ =>
      exact Run.sync_iff.mpr ⟨rfl, r', h₁, h₂, h₃, h₄, fun m₂ rF₂ e₁ e₂ e₃ e₄ ρ ha hs =>
        Run.retarget f (k ρ m₂) (h m₂ rF₂ e₁ e₂ e₃ e₄ ρ ha hs)⟩
    | _ => cases hop

/-- **A proved call keeps its triple in a program with other spawn targets.** -/
theorem retarget (f : T → T') {P : FAssn} {x : ConcM T α} {Q : α → FAssn} (h : CTriple P x Q) :
    CTriple P (x.retarget f) Q :=
  fun n m r rF hh hp hc ho => Run.retarget f (x n m) (h n m r rF hh hp hc ho)

end Zig.CTriple
