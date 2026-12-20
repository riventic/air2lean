import Proofs.Lists.LinkedCases

/-!
# Step bounds for each Open interface case with its own translation

The theorems of `Proofs/Lists/Bounded.lean`, with the same statements, over each Open interface
case's own translation: results of that case's instance of the list's code
(`Lists.OpenContracts.V…/H_….Linked.code`, Proofs/Lists/LinkedCases.lean). Each block is the
public module's, copied by `scripts/gen-integrity.py write-instances` and checked by
`scripts/gen-integrity.py instances`, which requires one block per Open case.
-/

open Zig Zig.Full Zig.Full.FAssn

namespace Lists.OpenContracts.V0_14_1.H_6c696e7578.Linked

open Lists.Open.V0_14_1.H_6c696e7578
open Lists.Linked (list)

variable {X : Ptr → FAssn}

-- BEGIN case instances
/-- **The loop bound is tight**: from any credit-free start that holds the list, `xs.length`
credits do not pay `sum`'s loop, whatever the postcondition. -/
theorem sum_loop_not_within {mb : Lean.Order.MonoBind (MM sumLocals)} (hd : Option Ptr)
    (xs : List (BitVec 32)) (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) (s : sumLocals)
    (hs : s.s = 0) (hp : s.p = hd) {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hl : list X hd xs r) (hseq : m.FSeq) (hc : CreditFree r rF) (Q : sumExit × sumLocals → FAssn) :
    ¬ FTotalTriple (list X hd xs ⋆ credits xs.length)
      ((@Zig.loop (MM sumLocals) _ _ mb _ sum.loop6 sum.again6).run s) Q :=
  FTotalTriple.not_fewer_credits (sum_loop_exact hd xs htot s hs hp) (Nat.lt_succ_self _) hh hl
    hseq hc

/-- **The bound of `sum` is tight**: from any credit-free start that holds the list, `xs.length`
credits do not pay `sum`, whatever the postcondition. -/
theorem sum_not_within (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hl : list X hd xs r) (hseq : m.FSeq) (hc : CreditFree r rF) (Q : BitVec 64 → FAssn) :
    ¬ FTotalTriple (list X hd xs ⋆ credits xs.length) (sum hd) Q :=
  FTotalTriple.not_fewer_credits (sum_exact hd xs htot) (Nat.lt_succ_self _) hh hl hseq hc

/-- **`sum` runs exactly `xs.length + 1` steps**: from any credit-free start `m` that holds the
list (`r`) and a frame `rF`, `sum` returns the sum of the items after exactly that many steps, and
the live bytes of its final memory are the frame's and a part `r'` that holds the same list
(`FMatch`: the frame's bytes are untouched). -/
theorem sum_steps (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hl : list X hd xs r) (hseq : m.FSeq) (hc : CreditFree r rF) :
    ∃ m', (sum hd).run m = pure (BitVec.ofNat 64 (xs.map BitVec.toNat).sum, m') ∧
      m'.ticks = m.ticks + (xs.length + 1) ∧ ∃ r', FHeap.Disjoint r'.heap rF.heap ∧
        SMatch m' (r'.heap ∪ rF.heap) (r'.gh.add rF.gh).share ∧ list X hd xs r' ∧ m'.FSeq := by
  obtain ⟨v, m', hr, ht, r', hd', hm, hq, hs'⟩ := (sum_exact hd xs htot).ticks_eq_post hh hl hseq hc
  obtain ⟨rfl, hl'⟩ := sep_lift.mp hq
  exact ⟨m', hr, ht, r', hd', hm, hl', hs'⟩
-- END case instances

end Lists.OpenContracts.V0_14_1.H_6c696e7578.Linked

namespace Lists.OpenContracts.V0_15_2.H_6c696e7578.Linked

open Lists.Open.V0_15_2.H_6c696e7578
open Lists.Linked (list)

variable {X : Ptr → FAssn}

-- BEGIN case instances
/-- **The loop bound is tight**: from any credit-free start that holds the list, `xs.length`
credits do not pay `sum`'s loop, whatever the postcondition. -/
theorem sum_loop_not_within {mb : Lean.Order.MonoBind (MM sumLocals)} (hd : Option Ptr)
    (xs : List (BitVec 32)) (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) (s : sumLocals)
    (hs : s.s = 0) (hp : s.p = hd) {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hl : list X hd xs r) (hseq : m.FSeq) (hc : CreditFree r rF) (Q : sumExit × sumLocals → FAssn) :
    ¬ FTotalTriple (list X hd xs ⋆ credits xs.length)
      ((@Zig.loop (MM sumLocals) _ _ mb _ sum.loop6 sum.again6).run s) Q :=
  FTotalTriple.not_fewer_credits (sum_loop_exact hd xs htot s hs hp) (Nat.lt_succ_self _) hh hl
    hseq hc

/-- **The bound of `sum` is tight**: from any credit-free start that holds the list, `xs.length`
credits do not pay `sum`, whatever the postcondition. -/
theorem sum_not_within (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hl : list X hd xs r) (hseq : m.FSeq) (hc : CreditFree r rF) (Q : BitVec 64 → FAssn) :
    ¬ FTotalTriple (list X hd xs ⋆ credits xs.length) (sum hd) Q :=
  FTotalTriple.not_fewer_credits (sum_exact hd xs htot) (Nat.lt_succ_self _) hh hl hseq hc

/-- **`sum` runs exactly `xs.length + 1` steps**: from any credit-free start `m` that holds the
list (`r`) and a frame `rF`, `sum` returns the sum of the items after exactly that many steps, and
the live bytes of its final memory are the frame's and a part `r'` that holds the same list
(`FMatch`: the frame's bytes are untouched). -/
theorem sum_steps (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hl : list X hd xs r) (hseq : m.FSeq) (hc : CreditFree r rF) :
    ∃ m', (sum hd).run m = pure (BitVec.ofNat 64 (xs.map BitVec.toNat).sum, m') ∧
      m'.ticks = m.ticks + (xs.length + 1) ∧ ∃ r', FHeap.Disjoint r'.heap rF.heap ∧
        SMatch m' (r'.heap ∪ rF.heap) (r'.gh.add rF.gh).share ∧ list X hd xs r' ∧ m'.FSeq := by
  obtain ⟨v, m', hr, ht, r', hd', hm, hq, hs'⟩ := (sum_exact hd xs htot).ticks_eq_post hh hl hseq hc
  obtain ⟨rfl, hl'⟩ := sep_lift.mp hq
  exact ⟨m', hr, ht, r', hd', hm, hl', hs'⟩
-- END case instances

end Lists.OpenContracts.V0_15_2.H_6c696e7578.Linked

namespace Lists.OpenContracts.V0_16_0.H_6c696e7578.Linked

open Lists.Open.V0_16_0.H_6c696e7578
open Lists.Linked (list)

variable {X : Ptr → FAssn}

-- BEGIN case instances
/-- **The loop bound is tight**: from any credit-free start that holds the list, `xs.length`
credits do not pay `sum`'s loop, whatever the postcondition. -/
theorem sum_loop_not_within {mb : Lean.Order.MonoBind (MM sumLocals)} (hd : Option Ptr)
    (xs : List (BitVec 32)) (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) (s : sumLocals)
    (hs : s.s = 0) (hp : s.p = hd) {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hl : list X hd xs r) (hseq : m.FSeq) (hc : CreditFree r rF) (Q : sumExit × sumLocals → FAssn) :
    ¬ FTotalTriple (list X hd xs ⋆ credits xs.length)
      ((@Zig.loop (MM sumLocals) _ _ mb _ sum.loop6 sum.again6).run s) Q :=
  FTotalTriple.not_fewer_credits (sum_loop_exact hd xs htot s hs hp) (Nat.lt_succ_self _) hh hl
    hseq hc

/-- **The bound of `sum` is tight**: from any credit-free start that holds the list, `xs.length`
credits do not pay `sum`, whatever the postcondition. -/
theorem sum_not_within (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hl : list X hd xs r) (hseq : m.FSeq) (hc : CreditFree r rF) (Q : BitVec 64 → FAssn) :
    ¬ FTotalTriple (list X hd xs ⋆ credits xs.length) (sum hd) Q :=
  FTotalTriple.not_fewer_credits (sum_exact hd xs htot) (Nat.lt_succ_self _) hh hl hseq hc

/-- **`sum` runs exactly `xs.length + 1` steps**: from any credit-free start `m` that holds the
list (`r`) and a frame `rF`, `sum` returns the sum of the items after exactly that many steps, and
the live bytes of its final memory are the frame's and a part `r'` that holds the same list
(`FMatch`: the frame's bytes are untouched). -/
theorem sum_steps (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hl : list X hd xs r) (hseq : m.FSeq) (hc : CreditFree r rF) :
    ∃ m', (sum hd).run m = pure (BitVec.ofNat 64 (xs.map BitVec.toNat).sum, m') ∧
      m'.ticks = m.ticks + (xs.length + 1) ∧ ∃ r', FHeap.Disjoint r'.heap rF.heap ∧
        SMatch m' (r'.heap ∪ rF.heap) (r'.gh.add rF.gh).share ∧ list X hd xs r' ∧ m'.FSeq := by
  obtain ⟨v, m', hr, ht, r', hd', hm, hq, hs'⟩ := (sum_exact hd xs htot).ticks_eq_post hh hl hseq hc
  obtain ⟨rfl, hl'⟩ := sep_lift.mp hq
  exact ⟨m', hr, ht, r', hd', hm, hl', hs'⟩
-- END case instances

end Lists.OpenContracts.V0_16_0.H_6c696e7578.Linked

namespace Lists.OpenContracts.V0_17_1.H_6c696e7578.Linked

open Lists.Open.V0_17_1.H_6c696e7578
open Lists.Linked (list)

variable {X : Ptr → FAssn}

-- BEGIN case instances
/-- **The loop bound is tight**: from any credit-free start that holds the list, `xs.length`
credits do not pay `sum`'s loop, whatever the postcondition. -/
theorem sum_loop_not_within {mb : Lean.Order.MonoBind (MM sumLocals)} (hd : Option Ptr)
    (xs : List (BitVec 32)) (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) (s : sumLocals)
    (hs : s.s = 0) (hp : s.p = hd) {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hl : list X hd xs r) (hseq : m.FSeq) (hc : CreditFree r rF) (Q : sumExit × sumLocals → FAssn) :
    ¬ FTotalTriple (list X hd xs ⋆ credits xs.length)
      ((@Zig.loop (MM sumLocals) _ _ mb _ sum.loop6 sum.again6).run s) Q :=
  FTotalTriple.not_fewer_credits (sum_loop_exact hd xs htot s hs hp) (Nat.lt_succ_self _) hh hl
    hseq hc

/-- **The bound of `sum` is tight**: from any credit-free start that holds the list, `xs.length`
credits do not pay `sum`, whatever the postcondition. -/
theorem sum_not_within (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hl : list X hd xs r) (hseq : m.FSeq) (hc : CreditFree r rF) (Q : BitVec 64 → FAssn) :
    ¬ FTotalTriple (list X hd xs ⋆ credits xs.length) (sum hd) Q :=
  FTotalTriple.not_fewer_credits (sum_exact hd xs htot) (Nat.lt_succ_self _) hh hl hseq hc

/-- **`sum` runs exactly `xs.length + 1` steps**: from any credit-free start `m` that holds the
list (`r`) and a frame `rF`, `sum` returns the sum of the items after exactly that many steps, and
the live bytes of its final memory are the frame's and a part `r'` that holds the same list
(`FMatch`: the frame's bytes are untouched). -/
theorem sum_steps (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hl : list X hd xs r) (hseq : m.FSeq) (hc : CreditFree r rF) :
    ∃ m', (sum hd).run m = pure (BitVec.ofNat 64 (xs.map BitVec.toNat).sum, m') ∧
      m'.ticks = m.ticks + (xs.length + 1) ∧ ∃ r', FHeap.Disjoint r'.heap rF.heap ∧
        SMatch m' (r'.heap ∪ rF.heap) (r'.gh.add rF.gh).share ∧ list X hd xs r' ∧ m'.FSeq := by
  obtain ⟨v, m', hr, ht, r', hd', hm, hq, hs'⟩ := (sum_exact hd xs htot).ticks_eq_post hh hl hseq hc
  obtain ⟨rfl, hl'⟩ := sep_lift.mp hq
  exact ⟨m', hr, ht, r', hd', hm, hl', hs'⟩
-- END case instances

end Lists.OpenContracts.V0_17_1.H_6c696e7578.Linked
