import Proofs.Lists.Alloc

/-!
Allocation failure: `push` allocates a list node with `try a.create(Node)`. When the allocator
fails, `push` returns `error.OutOfMemory` and the caller owns exactly what it owned before: no
leak, no partial node, no panic. The allocator `a` is any allocator that meets the
`std.mem.Allocator` contract (`CAllocSpec`, `Proofs/Lists/Alloc.lean`); the contract allows
every allocation to fail.

From the repository root:
  lake build Proofs.Lists.Alloc
  lake env lean tutorials/allocation-failure/Main.lean

See tutorials/allocation-failure/README.md for the source, the exercise and the negative control.
-/

namespace AllocationFailure

open Zig Zig.FAssn Lists.Open Lists.Alloc

variable [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)
  (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
  (h : CAllocSpec (CVTable.env (env e) fns) ctx I)

include hfit h

/-- A failed `push` returns `error.OutOfMemory`, and after it the caller holds exactly the
allocator's state, the fee it paid and the vtable, with the frame `rF` (whatever else the
program owns) untouched. `push` may push stack locals, so it runs in the plain mode (`plain`). -/
theorem push_failure_keeps_state (q : Option Ptr) (v : BitVec 32) (n : Nat) (m m' : Mem)
    (r rF : Res) (hh : Holds m r rF) (hr : (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) r)
    (hs : m.FSeq) (err : ErrName)
    (run : ((Sched.soloRun n (push ⟨ctx, vtp⟩ q v)).run m).run = some (.ok (.error err, m'))) :
    err = "OutOfMemory" ∧
      ∃ r', Holds m' r' rF ∧ (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) r' := by
  have t := (push_spec ctx vtp fns I e φ q v hfit h).toSolo n m r rF hh hr hs
  rw [run] at t
  obtain ⟨r', hh', hq, -⟩ := t
  simp only [pushedOr] at hq
  obtain ⟨oom, hq⟩ := Zig.sep_lift.mp (ac_cast hq (by ac_rfl) :
    (⟪err = "OutOfMemory"⟫ ⋆ (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain)) r')
  exact ⟨oom, r', hh', hq⟩

end AllocationFailure
