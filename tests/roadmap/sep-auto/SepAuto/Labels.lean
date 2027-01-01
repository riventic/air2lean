import ZigLean.Sep.Fsym.Auto

/-!
# `fsym` at a label with a registered state (`docs/proof-automation.md` §Joins of paths)

`@[fsym_inv] def E.br.at` says the state where the paths that leave a block by `br` meet. Each path shows it, and the
rest of the program is walked once, from it.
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

/-- The smaller of a word and a bound, written back; the label `br5` is reached in three ways. -/
def clip (p : Ptr) (n : BitVec 64) : MM L Ex := do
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
        let _ ← modify (fun s => { s with i := 0 })
        pure .br5)
      else (do
        let _ ← modify (fun s => { s with i := i1 })
        pure .br5))) : MM L Ex) with
  | .br5 => (do
    let i4 ← pure ((← get).i)
    Zig.store (α := BitVec 64) 8 p i4
    match ← ((do
      let i5 ← pure (Zig.gt false i4 (1 : BitVec 64))
      if i5 then (do
        pure (.br7 i4))
      else (do
        pure (.br7 1))) : MM L Ex) with
    | .br7 v => (do
      pure (.ret v))
    | e => pure e)
  | e => pure e

@[fsym_inv] def Ex.br5.at (p : Ptr) (n : BitVec 64) (s : L) : FAssn :=
  FAssn.ex fun v : BitVec 64 => ⟪s.i.toNat ≤ n.toNat⟫ ⋆ up (pts p 8 v)

set_option trace.fsym.join true in
set_option trace.fsym.total true in
theorem clip_ct (p : Ptr) (n v : BitVec 64) (s : L) :
    FTotalTriple (up (pts p 8 v)) ((clip p n).run s)
      (fun r => FAssn.ex fun w : BitVec 64 => ⟪w.toNat ≤ n.toNat⟫ ⋆ up (pts p 8 w)) := by
  unfold clip
  fsym

end SepAuto.Labels
