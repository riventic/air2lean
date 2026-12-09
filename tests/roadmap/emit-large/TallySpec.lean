import Tally.Gen
import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.Init

/-!
# One contract over a whole and a split recursive body

`Tally.Gen` is tally.zig translated twice by check.sh: whole (default bounds) and with the head
of `tally`'s body split off into `tally.prefix0` (`--split-group-weight 3`, docs/generated-code.md
§Split bodies), whose `Exit` constructor `res0` carries the head's values to the call. This file
is elaborated against each. The contract and its proof are the same: `fsym` inlines the prefix
part like any generated definition and takes its `res0` arm like a block's, with the existing
rules. TallyAgree.lean checks the values that `zig test tally.zig` checks natively.

Stack premise: `tally` is pure, so the model charges no frames; the contract holds natively for a
stack of `d.toNat + 1` frames (STK-01, `docs/premises.md`).
-/

open Zig Zig.Full Zig.Full.FAssn Tally

namespace TallyChecks

/-- One step's value: `((x *% 3 +% 7) ^ x) >> 1`. -/
def tallyStep (x : BitVec 32) : BitVec 32 := ((x * 3 + 7) ^^^ x) >>> 1

/-- `tally d x` adds `d + 1` steps, wrapping. -/
def tallyValue (a : BitVec 32 × BitVec 32) : BitVec 32 :=
  BitVec.ofNat 32 (a.1.toNat + 1) * tallyStep a.2

private def tallyCode (a : BitVec 32 × BitVec 32) : MemM (BitVec 32) :=
  StateT.lift (tally a.1 a.2)

private theorem tally_step_eq (x : BitVec 32) :
    shr false (addWrap (mulWrap x 3#32) 7#32 ^^^ x) 1#5 = tallyStep x := by
  simp [shr, addWrap, mulWrap, tallyStep]

private theorem tally_zero (a : BitVec 32 × BitVec 32) (hc : a.1 = 0#32) :
    shr false (addWrap (mulWrap a.2 3#32) 7#32 ^^^ a.2) 1#5 = tallyValue a := by
  rw [tally_step_eq]
  simp [tallyValue, hc]

private theorem tally_succ (a : BitVec 32 × BitVec 32) (x : BitVec 32)
    (h : x.toNat + (1#32).toNat = a.1.toNat) :
    addWrap (tallyValue (x, a.2)) (shr false (addWrap (mulWrap a.2 3#32) 7#32 ^^^ a.2) 1#5) =
      tallyValue a := by
  have h1 : (1#32).toNat = 1 := rfl
  rw [h1] at h
  rw [tally_step_eq]
  simp only [tallyValue, addWrap]
  rw [← h, BitVec.ofNat_add (x.toNat + 1) 1, BitVec.add_mul]
  simp

/-- The value contract of the generated `tally`, whole or split. -/
theorem tally_total (a : BitVec 32 × BitVec 32) :
    FTotalTriple emp (tallyCode a) (fun v => ⟪v = tallyValue a⟫) := by
  refine FTotalTriple.rec_group tallyCode (fun _ => emp)
    (fun a v => ⟪v = tallyValue a⟫) (fun a => a.1.toNat) ?_ a
  intro a smaller
  fsym
  all_goals first
    | apply tally_zero; assumption
    | apply tally_succ; assumption

end TallyChecks
