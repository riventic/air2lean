import ZigLean.Sep.Fsym.Auto

/-!
# `fsym` at a label with a registered state (`docs/proof-automation.md` §Joins of paths)

`@[fsym_inv] def E.br.at` says the state where the paths that leave a block by `br` meet. Each path shows it, and the
rest of the program is walked once, from it. So the walk fails where a path does not have the state, and where the rest
needs more than the state says: the last examples.
-/

namespace SepAuto.Labels

open Zig Zig.FAssn

structure L where
  i : BitVec 64
  j : BitVec 64

inductive Ex where
  | ret (v : BitVec 64)
  | br5
  | br7 (v : BitVec 64)

/-- The smaller of a word and a bound, written back; an empty word leaves `a` in the
other local. Three paths meet at the label `br5`,
and two at `br7`. -/
def clip (p : Ptr) (n a : BitVec 64) : MM L Ex := do
  match ← ((do
    let i1 ← Zig.load (BitVec 64) 8 p
    let i2 ← pure (Zig.gt false i1 n)
    if i2 then (do
      let _ ← modify (fun s => { s with i := n })
      pure .br5)
    else (do
      let i3 ← pure (i1 == 0)
      if i3 then (do
        Zig.store (α := BitVec 64) 8 p 1
        let _ ← modify (fun s => { s with i := 0, j := a })
        pure .br5)
      else (do
        let _ ← modify (fun s => { s with i := i1 })
        pure .br5))) : MM L Ex) with
  | .br5 => (do
    let i4 ← pure ((← get).i)
    Zig.store (α := BitVec 64) 8 p i4
    match ← ((do
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        Zig.store (α := BitVec 64) 8 p n
        pure (.br7 n))
      else (do
        pure (.br7 i4))) : MM L Ex) with
    | .br7 v => (do
      let i6 ← pure (v == n)
      if i6 then (do pure (.ret 0))
      else (do pure (.ret v)))
    | e => pure e)
  | e => pure e

/-- Any word at `p`; one local is at most `n`, and the other is `0`. -/
@[fsym_inv] def Ex.br5.at (p : Ptr) (n : BitVec 64) (s : L) : FAssn :=
  FAssn.ex fun v : BitVec 64 => ⟪s.i.toNat ≤ n.toNat ∧ s.j = 0⟫ ⋆ up (pts p 8 v)

/-- The label's value is the word at `p`; that it is at most `n` is not said. -/
@[fsym_inv] def Ex.br7.at (p : Ptr) (v : BitVec 64) (_ : L) : FAssn := up (pts p 8 v)

theorem clip_word (p : Ptr) (n v i : BitVec 64) :
    FTotalTriple (up (pts p 8 v)) ((clip p n 0).run ⟨i, 0⟩) (fun r => FAssn.ex fun w : BitVec 64 =>
      ⟪r.1 = .ret w ∨ r.1 = .ret 0 ∧ w = n⟫ ⋆ up (pts p 8 w)) := by
  unfold clip
  fsym

set_option linter.unusedVariables false in
/-- What the state at a label does not say is not known after it: here the bound of the word, which holds. -/
example (p : Ptr) (n v i : BitVec 64) : True := by
  fail_if_success
    have : FTotalTriple (up (pts p 8 v)) ((clip p n 0).run ⟨i, 0⟩) (fun r => FAssn.ex fun w : BitVec 64 =>
        ⟪w.toNat ≤ n.toNat⟫ ⋆ up (pts p 8 w)) := by
      unfold clip
      fsym; done
  trivial

set_option linter.unusedVariables false in
/-- Every path has to show the state: here the one of an empty word has another local. -/
example (p : Ptr) (n a v i : BitVec 64) : True := by
  fail_if_success
    have : FTotalTriple (up (pts p 8 v)) ((clip p n a).run ⟨i, 0⟩) (fun r => FAssn.ex fun w : BitVec 64 =>
        ⟪r.1 = .ret w ∨ r.1 = .ret 0 ∧ w = n⟫ ⋆ up (pts p 8 w)) := by
      unfold clip
      fsym; done
  trivial

/-! ## What is registered is a state at a label -/

/-- `br9` is no exit. -/
def Ex.br9.at (_ : L) : FAssn := FAssn.emp

/-- The label's value is left out. -/
def Ex.ret.at (_ : L) : FAssn := FAssn.emp

example : True := by
  fail_if_success run_tac Lean.Attribute.add ``Ex.br9.at `fsym_inv (← `(Lean.Parser.Attr.simple| fsym_inv))
  fail_if_success run_tac Lean.Attribute.add ``Ex.ret.at `fsym_inv (← `(Lean.Parser.Attr.simple| fsym_inv))
  trivial

end SepAuto.Labels
