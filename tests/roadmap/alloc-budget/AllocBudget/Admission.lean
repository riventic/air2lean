import AllocBudget.Start

/-!
# The creation precondition is met by the real child

`setup` is the start of `budget_client`: it makes the `FixedBufferAllocator` and the `Budget` over it on the
stack. Run from the program's start memory it reaches the precondition of `cAllocSpec.creation`, with the
`FixedBufferAllocator` as the child, so the creation triple, and with it the invariant, is not vacuous.
-/

namespace AllocBudget.Start

open Zig Zig.Witness Zig.FAssn Gen Gen.Budget AllocBudget

/-- The two structs on the stack, initialized as `budget_client` does it. -/
def setup (L : BitVec 64) : MemM (Ptr × Ptr) := do
  let s ← allocStack 24 8
  let b ← allocStack 32 8
  store (α := heap_FixedBufferAllocator) 8 s (← heap_FixedBufferAllocator_init ⟨bufp, 32⟩)
  let child ← heap_FixedBufferAllocator_allocator s
  store (α := Budget) 8 b (← Budget_init child L)
  pure (s, b)

theorem setup_spec (L : BitVec 64) (A : Nat) (q : Frac) (bs : Array Byte) (hs : bs.size = 32)
    (hA : A + 32 ≤ 2 ^ 63) :
    FTriple ((up (regionIn bufp A 32 .global 1 bs) ⋆ (bshare 4 q 32 ⋆ bclaim 4 0 32 none)) ⋆
        ((vtR vtp fns.toList ⋆ vtR ⟨some 10, 0⟩ fbaFns.toList) ⋆ plain)) (setup L)
      (fun p => FAssn.ex fun γ => FAssn.ex fun b₁ => FAssn.ex fun b₂ =>
        ((mem (fba p.1 (buf A) γ 0) p.2 L 0 ⋆ (((finv p.1 (buf A) γ 0).own ⋆ (finv p.1 (buf A) γ 0).fee Frac.one) ⋆
          vtR ⟨some 10, 0⟩ fbaFns.toList)) ⋆ plain) ⋆
            (bauth b₁ 24 .stack Frac.one ⋆ bauth b₂ 32 .stack Frac.one)) := by
  unfold setup
  fsym [fun ctx => (fba_init ctx (buf A)).toFTotalTriple]

/-- The set-up returns from the start memory, by the kernel. -/
theorem setup_returns : ((setup 8).run (mem0 .fresh #[])).run.any (·.isOk) = true := by decide +kernel

/-- A memory that the program reaches holds the precondition of the creation, with the limit 8. -/
theorem setup_admits : ∃ (c ctx : Ptr) (A γ : Nat) (m : Mem), m.FSeq ∧ FAdmit.At m
    ((mem (fba c (buf A) γ 0) ctx 8 0 ⋆ (((finv c (buf A) γ 0).own ⋆ (finv c (buf A) γ 0).fee Frac.one) ⋆
      vtR ⟨some 10, 0⟩ fbaFns.toList)) ⋆ plain) := by
  obtain ⟨A, hA, r, rF, hh, hp⟩ := start .fresh #[]
  have hr := setup_returns
  generalize hrun : ((setup 8).run (mem0 .fresh #[])).run = o at hr
  match o, hr with
  | some (.ok (p, m)), _ =>
    obtain ⟨r', hh', ⟨γ, b₁, b₂, h⟩, hs⟩ := (setup_spec 8 A _ _ (by simp) hA).holds_of_ok hh hp
      (mem0_fseq .fresh #[]) hrun
    exact ⟨p.1, p.2, A, γ, m, hs, FAdmit.At.frame ⟨r', rF, hh', h⟩⟩

nonvacuity_witness cAllocSpec.creation := by
  obtain ⟨c, ctx, A, γ, m, hs, h⟩ := setup_admits
  exact ⟨fba c (buf A) γ 0, ctx, 8, Frac.one, by decide, by decide,
    ⟨1, 0, by decide, by decide, show 32 + 2 ^ 0 + 1 ≤ 2 ^ 64 by decide⟩, FAdmit.iff_at.mpr ⟨m, hs, h⟩⟩

end AllocBudget.Start
