import BigEnumDense3.Gen
import BigEnumDense120.Gen
import BigEnumDense128.Gen
import BigEnumDense256.Gen
import BigEnumSparse.Gen
import BigEnumSigned.Gen
import BigEnumOpen200.Gen
import BigEnumOpenwide.Gen
import ZigLean.Sep.Full.Auto

/-!
# Large enums against their fresh translations (`check.sh`, `big_enum.py`)

Each enum's helpers name its values by one balanced tag tree (`Zig.TagTree`,
`docs/generated-code.md` §Enums and unions), at every size: through the translated `tag` and
`of`, every value's tag decodes back to it (a full `u8`, sparse unordered `u16` tags, all 256 `i8`
tags declared shuffled), and a tag without a name is the safety panic; `fsym` derives each
exhaustive enum's `LawfulEnc` (a store) and `LawfulPacked` (its packed field) from the tree; a
non-exhaustive enum's `isNamed` and `tagName` (`@tagName`) find the named tags and reject the
others, at 200 and 300 names.
-/

open Zig Zig.Full Zig.Full.FAssn

namespace BigEnum

/-! ## Every value's tag decodes back to it, through the translated functions -/

theorem dense3_of_tag (e : BigEnumDense3.E) :
    (BigEnumDense3.tag e >>= BigEnumDense3.of) = pure e := by
  cases e <;> rfl

theorem dense256_of_tag (e : BigEnumDense256.E) :
    (BigEnumDense256.tag e >>= BigEnumDense256.of) = pure e := by
  cases e <;> rfl

theorem sparse_of_tag (e : BigEnumSparse.E) :
    (BigEnumSparse.tag e >>= BigEnumSparse.of) = pure e := by
  cases e <;> rfl

theorem signed_of_tag (e : BigEnumSigned.E) :
    (BigEnumSigned.tag e >>= BigEnumSigned.of) = pure e := by
  cases e <;> rfl

/-! ## A tag without a name panics (`invalidEnumValue`), a named one is its value -/

example : BigEnumDense128.of 128 = throw .panic := rfl
example : BigEnumDense128.of 127 = pure .v127 := rfl
example : BigEnumSparse.of 1 = throw .panic := rfl
example : BigEnumSparse.of 65535 = pure .v30 := rfl
example : BigEnumSigned.of (-128) = pure .v154 := rfl
example : BigEnumSigned.of 127 = pure .v239 := rfl

/-! ## `fsym`: each exhaustive enum's encoding is lawful (a store), derived from its tree -/

theorem dense3_store (q : Ptr) (v w : BigEnumDense3.E) :
    FTotalTriple (up (pts q 1 v)) (Zig.store 1 q w) (fun _ => up (pts q 1 w)) := by
  fsym

theorem dense120_store (q : Ptr) (v w : BigEnumDense120.E) :
    FTotalTriple (up (pts q 1 v)) (Zig.store 1 q w) (fun _ => up (pts q 1 w)) := by
  fsym

theorem dense256_store (q : Ptr) (v w : BigEnumDense256.E) :
    FTotalTriple (up (pts q 1 v)) (Zig.store 1 q w) (fun _ => up (pts q 1 w)) := by
  fsym

theorem sparse_store (q : Ptr) (v w : BigEnumSparse.E) :
    FTotalTriple (up (pts q 2 v)) (Zig.store 2 q w) (fun _ => up (pts q 2 w)) := by
  fsym

theorem signed_store (q : Ptr) (v w : BigEnumSigned.E) :
    FTotalTriple (up (pts q 1 v)) (Zig.store 1 q w) (fun _ => up (pts q 1 w)) := by
  fsym

open Lean Meta Elab Tactic Zig.Full.Auto in
/-- Each exhaustive enum's packed law (`LawfulPacked`, through `EnumTags`): derived, a proof of the
law at the enum's own `Packed` instance. -/
example : True := by
  run_tac do
    for (T, n) in [(``BigEnumDense3.E, 8), (``BigEnumDense120.E, 8), (``BigEnumDense256.E, 8),
        (``BigEnumSparse.E, 16), (``BigEnumSigned.E, 8)] do
      let U := mkConst T
      let inst ← synthInstance (mkApp2 (mkConst ``Zig.Packed) U (mkNatLit n))
      let ty := mkApp3 (mkConst ``Zig.LawfulPacked) U (mkNatLit n) inst
      let some pf ← lawfulPackedOf? ty | throwError "no LawfulPacked of {T}"
      unless ← isDefEq (← inferType pf) ty do throwError "LawfulPacked of {T}: wrong type"
      if (← instantiateMVars pf).hasSorry then throwError "LawfulPacked of {T}: sorry"
  trivial

/-! ## Non-exhaustive enums: `isNamed` and `tagName` -/

example : BigEnumOpen200.E.isNamed ⟨0⟩ = true ∧ BigEnumOpen200.E.isNamed ⟨199⟩ = true ∧
    BigEnumOpen200.E.isNamed ⟨200⟩ = false := by
  decide +kernel

example : BigEnumOpenwide.E.isNamed ⟨65535⟩ = true ∧ BigEnumOpenwide.E.isNamed ⟨14083⟩ = true ∧
    BigEnumOpenwide.E.isNamed ⟨1⟩ = false := by
  decide +kernel

/-- `@tagName`: the name's slice (block `k` holds the name of item `k`; items 0 and 1 are named
`none` and `some`), and the safety panic for a tag without a name. -/
example :
    ((BigEnumOpen200.name ⟨0⟩).run' (BigEnumOpen200.mem0 .fresh)).run =
      some (.ok ⟨⟨some 0, 0⟩, 4⟩) ∧
    ((BigEnumOpen200.name ⟨1⟩).run' (BigEnumOpen200.mem0 .fresh)).run =
      some (.ok ⟨⟨some 1, 0⟩, 4⟩) ∧
    ((BigEnumOpen200.name ⟨199⟩).run' (BigEnumOpen200.mem0 .fresh)).run =
      some (.ok ⟨⟨some 199, 0⟩, 4⟩) ∧
    ((BigEnumOpen200.name ⟨250⟩).run' (BigEnumOpen200.mem0 .fresh)).run = some (.error .panic) ∧
    ((BigEnumOpenwide.name ⟨50099⟩).run' (BigEnumOpenwide.mem0 .fresh)).run =
      some (.ok ⟨⟨some 299, 0⟩, 4⟩) ∧
    ((BigEnumOpenwide.name ⟨2⟩).run' (BigEnumOpenwide.mem0 .fresh)).run = some (.error .panic) := by
  decide +kernel

end BigEnum
