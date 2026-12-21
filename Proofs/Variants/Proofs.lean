import Proofs.Variants.Gen
import ZigLean.Sep.Full.AutoAll
import ZigLean.Sep.Full.Witness
import ZigLean.Witness

/-!
# Proofs about `examples/variants/variants.zig`, for every translation

The theorems of this module name no definition over the module's generated types: each one is
about a generated function applied to library values (the payload of a tagged-union field as
`BitVec`s, an enum value) and the generated types' own constructors and accessors. The same
statement text therefore names the declarations of every golden case's own translation, and
`Proofs/Variants/ProofsCases.lean` states each one again over the case whose translation is not
the public one (0.14.1: `scale` writes the payload fields before the retag), with the same proof:
its case instance block is this module's, copied by `scripts/gen-integrity.py write-instances`.
`fsym` walks `next`, `codeOf`, `severity`, `area`, `scale` and the loops `advance` and
`totalArea` in `FTotalTriple` (`area` and `scale` one theorem per field of `Shape`); the other
theorems evaluate the function on each value (`lightOf_invalid`: a panic, which no triple
states).

`next`/`advance` step the exhaustive enum `Light`; `lightOf`/`codeOf` convert a byte to the
exhaustive `Light` and the non-exhaustive `Code`; `prioValue`/`isUrgent` read the enum `Prio`;
`area`/`scale`/`radius`/`isRound` work on the tagged union `Shape`.
-/

-- Only these names: `Zig.Full` has a `Shape` of its own.
open scoped Zig.Full
open Zig (MemM)
open Zig.Full (FAssn FTotalTriple)

namespace Variants

/-! ## The loops' invariants

Each loop of a pure function runs under `StateT.lift` with its `@[fsym_inv]` invariant, written
by hand until the generator has the family (ledger #pure-loop-invgen). They name the loop bodies
of this translation, so they stand outside the case instance block; each case states its own.

`advance`: `Light`'s tags are its declaration order (`red` 0, `yellow` 1, `green` 2), so `next`
lowers the tag by one modulo 3, and `i` steps add `2 * i` modulo 3. `totalArea`: the sum so far
plus the areas of the items not yet read is the sum from the entry on. -/

@[fsym_inv] def advance.loop7.inv (p1 : BitVec 32) (s0 : advanceLocals) (s : advanceLocals) :
    FAssn :=
  ⟪s.i.toNat ≤ p1.toNat ∧ s.cur.toBits.toNat = (s0.cur.toBits.toNat + 2 * s.i.toNat) % 3⟫

@[fsym_inv] def advance.loop7.meas (p1 : BitVec 32) (s : advanceLocals) : Nat :=
  p1.toNat - s.i.toNat

@[fsym_inv] def advance.loop7.post (p1 : BitVec 32) (s0 : advanceLocals)
    (r : advanceExit × advanceLocals) : FAssn :=
  ⟪r.1 = .br6 ∧ r.2.cur.toBits.toNat = (s0.cur.toBits.toNat + 2 * p1.toNat) % 3⟫

@[fsym_inv] def totalArea.loop7.inv (p0 : Array Shape) (_i5 : BitVec 64) (s0 : totalAreaLocals)
    (s : totalAreaLocals) : FAssn :=
  ⟪s0.local3.toNat ≤ s.local3.toNat ∧ s.local3.toNat ≤ p0.size ∧
    s.total.toNat + ((p0.toList.drop s.local3.toNat).map fun
        | .circle r => 3 * r.toNat * r.toNat | .rect r => r.w.toNat * r.h.toNat
        | .square a => a.toNat * a.toNat | _ => 0).sum =
      s0.total.toNat + ((p0.toList.drop s0.local3.toNat).map fun
        | .circle r => 3 * r.toNat * r.toNat | .rect r => r.w.toNat * r.h.toNat
        | .square a => a.toNat * a.toNat | _ => 0).sum⟫

@[fsym_inv] def totalArea.loop7.meas (p0 : Array Shape) (_i5 : BitVec 64) (s : totalAreaLocals) :
    Nat :=
  p0.size - s.local3.toNat

@[fsym_inv] def totalArea.loop7.post (p0 : Array Shape) (_i5 : BitVec 64) (s0 : totalAreaLocals)
    (r : totalAreaExit × totalAreaLocals) : FAssn :=
  ⟪r.1 = .br6 ∧ r.2.total.toNat = s0.total.toNat + ((p0.toList.drop s0.local3.toNat).map fun
        | .circle r => 3 * r.toNat * r.toNat | .rect r => r.w.toNat * r.h.toNat
        | .square a => a.toNat * a.toNat | _ => 0).sum⟫

-- BEGIN case instances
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

/-! ## Enums: `next`, `lightOf`, `codeOf`, `severity` -/

/-- `next` steps the traffic light: red, green, yellow, red. -/
theorem next_spec (P : FAssn) (l : Light) :
    FTotalTriple P (StateT.lift (next l) : MemM Light)
      (fun r => ⟪r = match l with | .red => .green | .green => .yellow | .yellow => .red⟫ ⋆ P) := by
  fsym

theorem Light.ofInt?_ge (v : Int) (h : 3 ≤ v) : Light.ofInt? v = none :=
  Zig.TagTree.find?_eq_none (tag := fun l => Zig.val false l.toBits) (by decide)
    fun l => by cases l <;> simp [Zig.val, Light.toBits] <;> omega

/-- Any other byte is the safety panic `invalidEnumValue` (a panic: no triple states it). -/
theorem lightOf_invalid (x : BitVec 8) (h : 3 ≤ x.toNat) : lightOf x = throw .panic := by
  unfold lightOf
  simp only [zig_unfold, Zig.val, Bool.false_eq_true, ↓reduceIte,
    Light.ofInt?_ge _ (by omega : (3 : Int) ≤ x.toNat)]
  rfl

/-- A non-exhaustive enum keeps every value: `codeOf` never panics. -/
theorem codeOf_spec (P : FAssn) (x : BitVec 8) :
    FTotalTriple P (StateT.lift (codeOf x) : MemM Code) (fun c => ⟪c = ⟨x⟩⟫ ⋆ P) := by
  fsym

/-- `severity` of the named codes is their value; of every other code, `2`. -/
theorem severity_spec (P : FAssn) (x : BitVec 8) :
    FTotalTriple P (StateT.lift (severity ⟨x⟩) : MemM (BitVec 8))
      (fun r => ⟪r = if x = 0 then 0 else if x = 1 then 1 else 2⟫ ⋆ P) := by
  fsym

/-! ## `area`: one theorem per defined field of `Shape`, its area when it fits in `u64`

An undefined payload has no area (`area_undef`). -/

theorem area_circle (P : FAssn) (r : BitVec 32) (h : 3 * r.toNat * r.toNat < 2 ^ 64) :
    FTotalTriple P (StateT.lift (area (.circle r)) : MemM (BitVec 64))
      (fun a => ⟪a.toNat = 3 * r.toNat * r.toNat⟫ ⋆ P) := by
  fsym

theorem area_rect (P : FAssn) (w h : BitVec 32) (hf : w.toNat * h.toNat < 2 ^ 64) :
    FTotalTriple P (StateT.lift (area (.rect ⟨w, h⟩)) : MemM (BitVec 64))
      (fun a => ⟪a.toNat = w.toNat * h.toNat⟫ ⋆ P) := by
  fsym

theorem area_square (P : FAssn) (a : BitVec 32) (h : a.toNat * a.toNat < 2 ^ 64) :
    FTotalTriple P (StateT.lift (area (.square a)) : MemM (BitVec 64))
      (fun r => ⟪r.toNat = a.toNat * a.toNat⟫ ⋆ P) := by
  fsym

theorem area_empty (P : FAssn) :
    FTotalTriple P (StateT.lift (area .empty) : MemM (BitVec 64)) (fun r => ⟪r = 0⟫ ⋆ P) := by
  fsym

/-! ## `advance`: a loop over the enum

`n` steps add `2 * n` to the tag modulo 3, and the tag determines the light. -/

/-- `advance l n` steps `l` exactly `n` times, and never panics. -/
theorem advance_spec (P : FAssn) (l : Light) (n : BitVec 32) :
    FTotalTriple P (StateT.lift (advance l n) : MemM Light)
      (fun r => ⟪r.toBits.toNat = (l.toBits.toNat + 2 * n.toNat) % 3⟫ ⋆ P) := by
  cases l <;> fsym

/-! ## `totalArea`: a loop over a slice of unions

The summed area of the shapes, each `area` (`circle`: `3 * r * r`). The precondition holds for
every item: no payload is undefined (`undef_*`, MM-13); `fsym` takes it at the item each step
reads, which refutes `area`'s `.unspecified` there. The statement spells the item's area and
definedness as a `match` on `Shape`'s constructors, so it names no definition over the generated
types and reads the same over every translation. -/

/-- `totalArea` returns the summed area of all shapes, and never panics, when no payload is
undefined and the sum fits in `u64`. -/
theorem totalArea_spec (P : FAssn) (xs : Array Shape) (hs : xs.size < 2 ^ 64)
    (hdef : ∀ x ∈ xs.toList, match x with
      | .undef_circle .. | .undef_rect .. | .undef_square .. => False | _ => True)
    (hsum : (xs.toList.map fun
        | .circle r => 3 * r.toNat * r.toNat | .rect r => r.w.toNat * r.h.toNat
        | .square a => a.toNat * a.toNat | _ => 0).sum < 2 ^ 64) :
    FTotalTriple P (StateT.lift (totalArea xs) : MemM (BitVec 64))
      (fun t => ⟪t.toNat = (xs.toList.map fun
        | .circle r => 3 * r.toNat * r.toNat | .rect r => r.w.toNat * r.h.toNat
        | .square a => a.toNat * a.toNat | _ => 0).sum⟫ ⋆ P) := by
  fsym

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
nonvacuity_witness area_circle := ⟨Zig.Full.FAssn.emp, 3, by decide, Zig.Witness.FAdmit.of_emp⟩
nonvacuity_witness area_rect := ⟨Zig.Full.FAssn.emp, 3, 4, by decide, Zig.Witness.FAdmit.of_emp⟩
nonvacuity_witness area_square := ⟨Zig.Full.FAssn.emp, 3, by decide, Zig.Witness.FAdmit.of_emp⟩
nonvacuity_witness lightOf_invalid := ⟨3, by decide, trivial⟩
nonvacuity_witness totalArea_spec :=
  ⟨Zig.Full.FAssn.emp, #[.square 3, .empty], by decide, by simp, by decide,
    Zig.Witness.FAdmit.of_emp⟩
-- END case instances

end Variants
