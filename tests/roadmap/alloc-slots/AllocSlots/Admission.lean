import AllocSlots.Start

/-!
# The creation precondition is met by the program's own buffer

`setup` is the start of `slots_client`: it makes the `Pool` over the whole buffer on the stack. Run from the
program's start memory it reaches the precondition of `cAllocSpec.creation`, so the creation triple, and with it the
invariant, is not vacuous.
-/

namespace AllocSlots.Start

open Zig Zig.Witness Zig.FAssn Gen Gen.Pool AllocSlots

/-- The struct on the stack, initialized as `slots_client` does it. -/
def setup : MemM Ptr := do
  let s ← allocStack 32 8
  store (α := Pool) 8 s (← Pool_init ⟨bufp, 4⟩)
  pure s

/-- The program's four slots. -/
theorem slots {A : Nat} (hA : A + 64 ≤ 2 ^ 63) (h8 : A % 8 = 0) : (buf A 4).Slots 16 3 :=
  ⟨by decide, rfl, Int.le_refl 0, by simp; omega, by simpa using h8, by decide⟩

theorem setup_spec (A : Nat) (q : Frac) (bs : Array Byte) :
    FTriple ((up (regionIn bufp A 64 .global 8 bs) ⋆ (bshare 5 q 64 ⋆ bclaim 5 0 64 none)) ⋆
        (known 5 A ⋆ (vtR vtp fns.toList ⋆ plain))) setup
      (fun p => FAssn.ex fun b => (fresh p (buf A 4) 4 5 q 8 bs ⋆ plain) ⋆ bauth b 32 .stack Frac.one) := by
  unfold setup fresh mem
  fsym

/-- The set-up returns from the start memory, by the kernel. -/
theorem setup_returns : (setup.run (mem0 .fresh #[])).run.any (·.isOk) = true := by decide +kernel

nonvacuity_witness cAllocSpec.creation := by
  obtain ⟨A, hA, h8, r, rF, hh, hp⟩ := start .fresh #[]
  have hr := setup_returns
  generalize hrun : (setup.run (mem0 .fresh #[])).run = o at hr
  match o, hr with
  | some (.ok (p, m)), _ =>
    obtain ⟨r', hh', ⟨b, h⟩, hs⟩ := (setup_spec A _ _).holds_of_ok hh hp (mem0_fseq .fresh #[]) hrun
    exact ⟨p, buf A 4, 4, 5, _, 8, _, slots hA h8, rfl, by simp,
      FAdmit.iff_at.mpr ⟨m, hs, FAdmit.At.frame (FAdmit.At.frame ⟨r', rF, hh', h⟩)⟩⟩

end AllocSlots.Start
