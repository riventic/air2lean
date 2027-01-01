import Air2Lean.Sem

/-!
# Parameters that no function reads, in certificates

An `undefined` argument is passed only for a parameter that no function reads (`readParams`); the generated code passes
`Zig.undefArg`. `Sem.carryProgram` carries such a parameter as bytes, so a run takes any bytes for it. A certificate
states its theorems for all bytes, at `Zig.undefArg` in the generated definition, and with `<fn>_unread` that the
definition is the same function at every value of the parameter's type (`Certificate.unreadCert`).

The definition does not mention the parameter except as the same kind of argument of another call, whose own theorem
rewrites it to `Zig.undefArg`. So the two sides are one term, for every body. A recursive function that passes the
parameter on changed needs an induction over the approximations of its clique; this file has the one fact that the
induction principle of the compiler asks for: that a chain's least upper bound has two equal applications if each
member has (`admissible_eq`).
-/

namespace Air2Lean.Sem.Cert

open Lean.Order

universe u v w

/-- `φ` maps the least upper bound of a chain to the least upper bound of its values. -/
def Continuous {α : Sort u} {β : Sort v} [CCPO α] [CCPO β] (φ : α → β) : Prop :=
  ∀ (c : α → Prop) (hc : chain c), is_sup (fun y => ∃ g, c g ∧ φ g = y) (φ (CCPO.csup hc))

theorem Continuous.id {α : Sort u} [CCPO α] : Continuous fun g : α => g := fun _ hc x =>
  (CCPO.csup_spec hc x).trans ⟨fun h _ ⟨g, hg, e⟩ => e ▸ h g hg, fun h y hy => h y ⟨y, hy, rfl⟩⟩

theorem Continuous.app {α : Sort u} {β : Sort v} {γ : Sort w} [CCPO α] [CCPO γ] {φ : α → β → γ} (h : Continuous φ) (b : β) :
    Continuous fun g => φ g b := by
  classical
  intro c hc z
  have above := (h c hc (φ (CCPO.csup hc))).mp PartialOrder.rel_refl
  refine ⟨fun hz y ⟨g, hg, e⟩ => e ▸ PartialOrder.rel_trans (above _ ⟨g, hg, rfl⟩ b) hz, fun hz => ?_⟩
  -- The bound `z` at `b`, and the value of the least upper bound elsewhere.
  have least := (h c hc fun x => if x = b then z else φ (CCPO.csup hc) x).mpr (by
    rintro y ⟨g, hg, rfl⟩ x
    show φ g x ⊑ if x = b then z else φ (CCPO.csup hc) x
    split
    · next hx => exact hx ▸ hz _ ⟨g, hg, rfl⟩
    · exact above _ ⟨g, hg, rfl⟩ x) b
  have here : φ (CCPO.csup hc) b ⊑ if b = b then z else φ (CCPO.csup hc) b := least
  rwa [if_pos rfl] at here

/-- That two applications of a function are equal holds of the least upper bound of a chain if it does of each member. -/
theorem admissible_eq {α : Sort u} {β : Sort v} [CCPO α] [CCPO β] {φ ψ : α → β} (hφ : Continuous φ) (hψ : Continuous ψ) :
    admissible fun g => φ g = ψ g := fun c hc h =>
  is_sup_unique (hφ c hc) <| by
    have same : (fun y => ∃ g, c g ∧ φ g = y) = fun y => ∃ g, c g ∧ ψ g = y :=
      funext fun y => propext ⟨fun ⟨g, hg, e⟩ => ⟨g, hg, h g hg ▸ e⟩, fun ⟨g, hg, e⟩ => ⟨g, hg, (h g hg).trans e⟩⟩
    rw [same]
    exact hψ c hc

end Air2Lean.Sem.Cert
