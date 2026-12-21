import Proofs.Variants.Gen
import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.Witness
import ZigLean.Witness

/-!
# Proofs about `examples/variants/variants.zig`, for every translation

The theorems of this module name no definition over the module's generated types: each one is
about a generated function applied to library values (the payload of a tagged-union field as
`BitVec`s, an enum value) and the generated types' own constructors and accessors. The same
statement text therefore names the declarations of every golden case's own translation, and
`Proofs/Variants/ProofsCases.lean` states each one again over the case whose translation is not
the public one (0.14.1: `scale` writes the payload fields before the retag), with the same proof.
`fsym` walks `scale` in `FTotalTriple`, one theorem per field of `Shape`; the other theorems
evaluate the function on each value. The theorems over specifications defined on this module's
types (`nextSpec`, `areaNat`, the loops `advance` and `totalArea`) are in
`Proofs/Variants/Specs.lean`.

`lightOf` converts a byte to the exhaustive enum `Light`; `prioValue`/`isUrgent` read the enum
`Prio`; `area`/`scale`/`radius`/`isRound` work on the tagged union `Shape`.
-/

-- Only these names: `Zig.Full` has a `Shape` of its own.
open scoped Zig.Full
open Zig (MemM)
open Zig.Full (FAssn FTotalTriple)

namespace Variants

/-- A named value converts back to its light. -/
theorem lightOf_toBits (l : Light) : lightOf l.toBits = pure l := by
  cases l <;> rfl

theorem prioValue_spec (p : Prio) : prioValue p = pure p.toBits := by
  cases p <;> rfl

theorem isUrgent_spec (p : Prio) : isUrgent p = pure (p == .high) := by
  cases p <;> rfl

/-- A shape whose payload a retag left undefined has no area: its read is `.unspecified`. -/
theorem area_undef (r : BitVec 32) (w : List String) :
    area (.undef_circle r w) = throw .unspecified := rfl

/-- `radius` is the payload of a circle, and panics (`inactiveUnionField`) otherwise; an
undefined circle payload is `.unspecified` (MM-13). -/
theorem radius_spec (s : Shape) :
    radius s = match s with
      | .circle r => pure r
      | .undef_circle _ _ => throw .unspecified
      | _ => throw .panic := by
  cases s <;> rfl

theorem isRound_spec (s : Shape) : isRound s = pure (s.tag == .circle) := by
  cases s <;> rfl

/-! ## `scale`: multiplies every size by `k` and keeps the tag

One theorem per field of `Shape`, for a defined payload whose scaled sizes fit in `u32`. A
retagged payload is undefined until every field is written (MM-13); the walk follows each
translation's own order of the writes. -/

theorem scale_circle (P : FAssn) (r k : BitVec 32) (h : r.toNat * k.toNat < 2 ^ 32) :
    FTotalTriple P (StateT.lift (scale (.circle r) k) : MemM Shape)
      (fun s => ⟪s = .circle (r * k)⟫ ⋆ P) := by
  fsym

theorem scale_rect (P : FAssn) (w h k : BitVec 32) (hw : w.toNat * k.toNat < 2 ^ 32)
    (hh : h.toNat * k.toNat < 2 ^ 32) :
    FTotalTriple P (StateT.lift (scale (.rect ⟨w, h⟩) k) : MemM Shape)
      (fun s => ⟪s = .rect ⟨w * k, h * k⟩⟫ ⋆ P) := by
  fsym

theorem scale_square (P : FAssn) (a k : BitVec 32) (h : a.toNat * k.toNat < 2 ^ 32) :
    FTotalTriple P (StateT.lift (scale (.square a) k) : MemM Shape)
      (fun s => ⟪s = .square (a * k)⟫ ⋆ P) := by
  fsym

theorem scale_empty (P : FAssn) (k : BitVec 32) :
    FTotalTriple P (StateT.lift (scale .empty k) : MemM Shape) (fun s => ⟪s = .empty⟫ ⋆ P) := by
  fsym

/-! ## Non-vacuity witnesses: the premises and an admissible start (`emp`) -/

nonvacuity_witness scale_circle := ⟨Zig.Full.FAssn.emp, 3, 2, by decide, Zig.Witness.FAdmit.of_emp⟩
nonvacuity_witness scale_rect :=
  ⟨Zig.Full.FAssn.emp, 3, 4, 2, by decide, by decide, Zig.Witness.FAdmit.of_emp⟩
nonvacuity_witness scale_square := ⟨Zig.Full.FAssn.emp, 3, 2, by decide, Zig.Witness.FAdmit.of_emp⟩

end Variants
