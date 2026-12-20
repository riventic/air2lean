import ZigLean.Sep.Full.Arr

namespace Zig.Full

open FAssn

/-- Turn an array postcondition into observable loads. One final memory works for all indices
and index widths. Each load starts there and may update access metadata. The caller retains
the original postcondition and frame, including any resources beside the array. -/
theorem FTotalTriple.runs_arr {α T : Type} [Enc T] {P : FAssn} {c : MemM α} {Q : α → FAssn}
    (ht : FTotalTriple P c Q) {p : Ptr} {xs : List T} {R : FAssn}
    (post : ∀ v r, Q v r → (up (arr p xs) ⋆ R) r)
    (hn : 0 < Enc.size T) (ha : Enc.align T ∣ Enc.size T)
    {m : Mem} {r f : Res} (hh : Holds m r f) (hp : P r) (hs : m.FSeq) :
    ∃ v m' r', c.run m = pure (v, m') ∧ Holds m' r' f ∧ Q v r' ∧ m'.FSeq ∧
      ∀ {w : Nat} (i : BitVec w) (hi : i.toNat < xs.length), ∃ after,
        (Zig.load T (Enc.align T) (p.elemOf (Enc.size T) i)).run m' =
          pure (xs[i.toNat], after) := by
  obtain ⟨v, m', r', run, holds, hq, seq⟩ := ht.runs hh hp hs
  refine ⟨v, m', r', run, holds, hq, seq, ?_⟩
  intro w i hi
  obtain ⟨x, after, _, read, _, hx, _⟩ :=
    (FTotalTriple.arr_loadOf (p := p) (vs := xs) (i := i) hn ha hi).frame.runs
      holds (post v r' hq) seq
  exact ⟨after, (sep_lift.mp (sep_assoc hx)).1 ▸ read⟩

/-- Compare two implementations by reading back their common abstract result. Neither
the representations of the rest of memory nor the return values have to agree. -/
theorem FTotalTriple.agree_arr {α β T : Type} [Enc T]
    {P S : FAssn} {c : MemM α} {d : MemM β} {Q : α → FAssn} {U : β → FAssn}
    (left : FTotalTriple P c Q) (right : FTotalTriple S d U)
    {p q : Ptr} {xs : List T} {R V : FAssn}
    (postL : ∀ v r, Q v r → (up (arr p xs) ⋆ R) r)
    (postR : ∀ v r, U v r → (up (arr q xs) ⋆ V) r)
    (hn : 0 < Enc.size T) (ha : Enc.align T ∣ Enc.size T)
    {ma mb : Mem} {ra rb fa fb : Res}
    (la : Holds ma ra fa) (pa : P ra) (sa : ma.FSeq)
    (lb : Holds mb rb fb) (pb : S rb) (sb : mb.FSeq) :
    ∃ a b ma' mb', c.run ma = pure (a, ma') ∧ d.run mb = pure (b, mb') ∧
      ∀ {w : Nat} (i : BitVec w) (hi : i.toNat < xs.length), ∃ u v,
        (Zig.load T (Enc.align T) (p.elemOf (Enc.size T) i)).run ma' = pure (xs[i.toNat], u) ∧
        (Zig.load T (Enc.align T) (q.elemOf (Enc.size T) i)).run mb' = pure (xs[i.toNat], v) := by
  obtain ⟨a, ma', _, runA, _, _, _, readA⟩ := left.runs_arr postL hn ha la pa sa
  obtain ⟨b, mb', _, runB, _, _, _, readB⟩ := right.runs_arr postR hn ha lb pb sb
  refine ⟨a, b, ma', mb', runA, runB, ?_⟩
  intro w i hi
  obtain ⟨u, hu⟩ := readA i hi
  obtain ⟨v, hv⟩ := readB i hi
  exact ⟨u, v, hu, hv⟩

end Zig.Full
