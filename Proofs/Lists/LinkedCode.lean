import ZigLean
import ZigLean.Sep.Full.Ghost
import ZigLean.Sep.Full.ListSeg
import ZigLean.Sep.Full.Loop
import ZigLean.Sep.Full.ThreadLoop
import ZigLean.Sep.Full.AutoThread
import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.Cost

/-!
# The linked list of `examples/lists/lists.zig`, once for every translation

The list's nodes and lists (`node`, `lseg`, `list`), and `reverse` and `sum` as a code structure
(`LinkedCode`): a translation's two functions and `sum`'s loop (its locals with the total and the
cursor, its exits, the body and its repeat test), with the walks that `fsym` does of that
translation's own code from its generated invariants as fields (`reverse_thread`,
`sum_loop_exact`, `sum_total`, `sum_exact`: the statements of `Proofs/Lists/Linked.lean`, so an
instance cannot weaken them). Everything that follows from the walks is stated once, for every
instance: `reverse_total` and `reverse_spec` (`reverse_thread` read in one thread and
partially) and the tight step bound of `Proofs/Lists/Bounded.lean` (`sum_loop_not_within`,
`sum_not_within`, `sum_steps`). This module names no translation: the instances are the public one
(`Lists.Linked.code`, Proofs/Lists/Linked.lean, over Proofs/Lists/Open.lean) and one per Open
interface case (Proofs/Lists/LinkedCases.lean, over Proofs/Lists/Open/V…/H_…/Gen.lean).
-/

namespace Lists.Linked
open Zig Zig.Full Zig.Full.FAssn

variable (X : Ptr → FAssn)

/-- A node at `p` with the item `v` and the next pointer `q`, and `X p`: the library's node
layout (`ZigLean/Sep/Full/ListSeg.lean`: `next`, the item, the rest), reducible, so that its
lists are those of the generated invariants (`Proofs/Lists/OpenInv.lean`). -/
abbrev node (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn :=
  up (pts p 8 q) ⋆ (up (pts (p.add 8) 4 v) ⋆ X p)

/-- The segment from `hd` to `tl` holds `ys`; its last node points to `tl` (the library's list
family, `listSeg`). -/
abbrev lseg (hd tl : Option Ptr) (ys : List (BitVec 32)) : FAssn := listSeg (node X) hd tl ys

/-- The list from `hd` holds `xs`: the segment that ends at `null`. -/
abbrev list (hd : Option Ptr) (xs : List (BitVec 32)) : FAssn := lseg X hd none xs

variable {X}

/-! ## Admissible inputs -/

/-- The empty list owns nothing: an admissible input of every list claim. -/
theorem list_nil_admit : Witness.FAdmit (list X none []) :=
  Witness.FAdmit.of_mem ⟨rfl, by funext ⟨b, o⟩; simp [Mem.fheap, Mem.heap, FHeap.empty], rfl, rfl⟩
    Witness.fseq_default

/-- The empty list in the plain mode. -/
theorem list_nil_admit_plain : Witness.FAdmit (list X none [] ⋆ plain) :=
  Witness.FAdmit.of_mem_plain ⟨rfl, by funext ⟨b, o⟩; simp [Mem.fheap, Mem.heap, FHeap.empty], rfl, rfl⟩
    Witness.fseq_default

/-- **`reverse` and `sum` in a program's generated code** (module doc): the functions, `sum`'s
loop, and the walks of the translation's own code. -/
structure LinkedCode where
  /-- `reverse`. -/
  reverse : Option Ptr → MemM (Option Ptr)
  /-- `sum`. -/
  sum : Option Ptr → MemM (BitVec 64)
  /-- `sum`'s loop: its locals with the total (`sOf`) and the cursor (`pOf`), its exits, the
  body, its repeat test and the exit at the list's end. -/
  σ : Type
  sOf : σ → BitVec 64
  pOf : σ → Option Ptr
  E : Type
  body : MM σ E
  again : E → Bool
  done : E
  /-- **`reverse`** turns the list at `hd` into the list of the items in the other order, in the
  thread that owns the list, in the plain mode. It returns. -/
  reverse_thread : ∀ {X : Ptr → FAssn} (hd : Option Ptr) (xs : List (BitVec 32)),
    FTTotalTriple (list X hd xs ⋆ plain) (reverse hd) (fun r => list X r xs.reverse ⋆ plain)
  /-- **The loop of `sum` with its exact step count**: from the list's head and a zero total it
  exits with the sum after `xs.length + 1` body runs. -/
  sum_loop_exact : ∀ {X : Ptr → FAssn} {mb : Lean.Order.MonoBind (MM σ)} (hd : Option Ptr)
    (xs : List (BitVec 32)), (xs.map BitVec.toNat).sum < 2 ^ 64 → ∀ (s : σ), sOf s = 0 →
    pOf s = hd →
    FTotalTriple (list X hd xs ⋆ credits (xs.length + 1))
      ((@Zig.loop (MM σ) _ _ mb _ body again).run s)
      (fun r => (FAssn.ex fun t : σ =>
        ⟪r = (done, t) ∧ (sOf t).toNat = (xs.map BitVec.toNat).sum⟫ ⋆ list X hd xs) ⋆
          spent (xs.length + 1))
  /-- **`sum`** returns the sum of the list's items and leaves the list unchanged, if the sum
  fits in a `u64` (in the plain mode, the loop by its plain-mode invariant). -/
  sum_total : ∀ {X : Ptr → FAssn} (hd : Option Ptr) (xs : List (BitVec 32)),
    (xs.map BitVec.toNat).sum < 2 ^ 64 →
    FTotalTriple (list X hd xs ⋆ plain) (sum hd)
      (fun r => ⟪r = BitVec.ofNat 64 (xs.map BitVec.toNat).sum⟫ ⋆ (list X hd xs ⋆ plain))
  /-- **`sum` with its exact step count**: `xs.length + 1` steps. -/
  sum_exact : ∀ {X : Ptr → FAssn} (hd : Option Ptr) (xs : List (BitVec 32)),
    (xs.map BitVec.toNat).sum < 2 ^ 64 →
    FTotalTriple (list X hd xs ⋆ credits (xs.length + 1)) (sum hd)
      (fun r => (⟪r = BitVec.ofNat 64 (xs.map BitVec.toNat).sum⟫ ⋆ list X hd xs) ⋆
        spent (xs.length + 1))

namespace LinkedCode

variable (K : LinkedCode)

/-! ## `reverse` -/

/-- `reverse_thread` read in one thread. -/
theorem reverse_total (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTotalTriple (list X hd xs ⋆ plain) (K.reverse hd) (fun r => list X r xs.reverse ⋆ plain) :=
  (K.reverse_thread hd xs).toFTotalTriple

theorem reverse_spec (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTriple (list X hd xs ⋆ plain) (K.reverse hd) (fun r => list X r xs.reverse ⋆ plain) :=
  (K.reverse_total hd xs).toPartial

/-! ## The step bound is tight (`Proofs/Lists/Bounded.lean`) -/

/-- **The loop bound is tight**: from any credit-free start that holds the list, `xs.length`
credits do not pay `sum`'s loop, whatever the postcondition. -/
theorem sum_loop_not_within {mb : Lean.Order.MonoBind (MM K.σ)} (hd : Option Ptr)
    (xs : List (BitVec 32)) (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) (s : K.σ)
    (hs : K.sOf s = 0) (hp : K.pOf s = hd) {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hl : list X hd xs r) (hseq : m.FSeq) (hc : CreditFree r rF) (Q : K.E × K.σ → FAssn) :
    ¬ FTotalTriple (list X hd xs ⋆ credits xs.length)
      ((@Zig.loop (MM K.σ) _ _ mb _ K.body K.again).run s) Q :=
  FTotalTriple.not_fewer_credits (K.sum_loop_exact hd xs htot s hs hp) (Nat.lt_succ_self _) hh hl
    hseq hc

/-- **The bound of `sum` is tight**: from any credit-free start that holds the list, `xs.length`
credits do not pay `sum`, whatever the postcondition. -/
theorem sum_not_within (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hl : list X hd xs r) (hseq : m.FSeq) (hc : CreditFree r rF) (Q : BitVec 64 → FAssn) :
    ¬ FTotalTriple (list X hd xs ⋆ credits xs.length) (K.sum hd) Q :=
  FTotalTriple.not_fewer_credits (K.sum_exact hd xs htot) (Nat.lt_succ_self _) hh hl hseq hc

/-- **`sum` runs exactly `xs.length + 1` steps**: from any credit-free start `m` that holds the
list (`r`) and a frame `rF`, `sum` returns the sum of the items after exactly that many steps, and
the live bytes of its final memory are the frame's and a part `r'` that holds the same list
(`FMatch`: the frame's bytes are untouched). -/
theorem sum_steps (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hl : list X hd xs r) (hseq : m.FSeq) (hc : CreditFree r rF) :
    ∃ m', (K.sum hd).run m = pure (BitVec.ofNat 64 (xs.map BitVec.toNat).sum, m') ∧
      m'.ticks = m.ticks + (xs.length + 1) ∧ ∃ r', FHeap.Disjoint r'.heap rF.heap ∧
        SMatch m' (r'.heap ∪ rF.heap) (r'.gh.add rF.gh).share ∧ list X hd xs r' ∧ m'.FSeq := by
  obtain ⟨v, m', hr, ht, r', hd', hm, hq, hs'⟩ := (K.sum_exact hd xs htot).ticks_eq_post hh hl hseq hc
  obtain ⟨rfl, hl'⟩ := sep_lift.mp hq
  exact ⟨m', hr, ht, r', hd', hm, hl', hs'⟩

end LinkedCode

end Lists.Linked
