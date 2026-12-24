import IoOpen.IoSlotSpec

/-!
# A client outside its slot's contract has no proof (`check.sh`)

`IoSlotSpec.roll_spec` with one change each, and its proof: every theorem here must fail, and
where the change is (`check.sh` runs this file and checks each failure's message).

* `roll_other_slot`: the precondition knows the vtable's `randomSecure` slot (`+736`) and its
  function's contract, not the `random` slot (`+728`) that `roll` calls through: the walk stops
  at the load of the `random` slot (no fact holds its bytes).
* `roll_beyond_contract`: the postcondition claims more than the fill contract gives (the roll
  is 1, as if the slot's function filled a byte that is 0 mod 6): the walk ends with that claim
  as an open goal.
* `clock_value`: the postcondition claims the value of a clock read, of which the clock contract
  says nothing.
-/

namespace IoOpen.IoSlotNeg

open Zig Zig.FAssn IoOpen.IoSlot IoOpen.IoSlotSpec

variable [Ext]

set_option maxHeartbeats 2000000 in
theorem roll_other_slot (io : IoSlot.Io) (f : Ptr) (R : FAssn) (hv : 0 ≤ io.vtable.off)
    (h : ∀ A S K bs, FnSpec (randomFillPre io.userdata R A S K bs) (randomFillPost R A S K)
      (tbl.callOr env f)) :
    CTriple (vtR (io.vtable.add 736) [f] ⋆ R ⋆ plain) (roll io)
      (fun v => ⟪1 ≤ v.toNat ∧ v.toNat ≤ 6⟫ ⋆ vtR (io.vtable.add 736) [f] ⋆ R ⋆ plain) := by
  fsym [FnSpec.randomFill h]

set_option maxHeartbeats 2000000 in
theorem roll_beyond_contract (io : IoSlot.Io) (f : Ptr) (R : FAssn) (hv : 0 ≤ io.vtable.off)
    (h : ∀ A S K bs, FnSpec (randomFillPre io.userdata R A S K bs) (randomFillPost R A S K)
      (tbl.callOr env f)) :
    CTriple (vtR (io.vtable.add 728) [f] ⋆ R ⋆ plain) (roll io)
      (fun v => ⟪v.toNat = 1⟫ ⋆ vtR (io.vtable.add 728) [f] ⋆ R ⋆ plain) := by
  fsym [FnSpec.randomFill h]

set_option maxHeartbeats 2000000 in
theorem clock_value (io : IoSlot.Io) (f : Ptr) (R : FAssn) (hv : 0 ≤ io.vtable.off)
    (h : FnSpec (clockReadPre io.userdata R) (clockReadPost R) (clockTbl.callOr clockEnv f)) :
    CTriple (vtR (io.vtable.add 704) [f] ⋆ R) (clock io)
      (fun v => ⟪v.toNat = 7⟫ ⋆ vtR (io.vtable.add 704) [f] ⋆ R) := by
  fsym [FnSpec.clockRead h]

end IoOpen.IoSlotNeg
