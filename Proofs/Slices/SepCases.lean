import Proofs.Slices.Cases
import Proofs.Slices.Reverse

/-!
# The Slices separation-logic theorems for each golden case with its own translation

The theorems of `Proofs/Slices/Sep.lean`, with the same statements, over the committed module of
each golden case whose translation is not the public one (0.15.2 on Linux: its `sentinelArr`
copies the tag to the stack). `fsym` walks that case's own code, and the `reverse` loop is that
case's instance of `Slices.Reverse.loop` (`Proofs/Slices/Reverse.lean`).
-/

open Zig Zig.Full FAssn

namespace Slices.CaseContracts.V0_15_2.H_6c696e7578

open Slices Slices.Gen.V0_15_2.H_6c696e7578

theorem counter_init (σ : Placement) :
    ∃ h hF, Heap.Disjoint h hF ∧ (mem0 σ).heap = h ∪ hF ∧ pts counter 4 (0 : BitVec 32) h :=
  counter_first σ _

theorem bump_spec (x : BitVec 32) (hx : x.toNat + 1 < 2 ^ 32) :
    FTotalTriple (up (pts counter 4 x)) bump
      (fun r => ⟪r = x + 1⟫ ⋆ up (pts counter 4 (x + 1))) := by
  fsym

theorem copyWithin_spec (sl : Slice) (vs : List (BitVec 32)) (d s n : BitVec 64)
    (hlen : sl.len.toNat = vs.length) (hd : d.toNat + n.toNat ≤ vs.length)
    (hs : s.toNat + n.toNat ≤ vs.length) :
    FTotalTriple (up (arr sl.ptr vs)) (copyWithin sl d s n)
      (fun _ => up (arr sl.ptr (copyItems vs d.toNat s.toNat n.toNat))) := by
  fsym

theorem fill_sep (sl : Slice) (vs : List (BitVec 8)) (v : BitVec 8) (hlen : sl.len.toNat = vs.length) :
    FTotalTriple (up (arr sl.ptr vs)) (fill sl v) (fun _ => up (arr sl.ptr (List.replicate vs.length v))) := by
  fsym

theorem reverse_swap (sl : Slice) :
    Reverse.Swaps (·.i) (·.j) (reverse.loop15 sl) .rep15 sl.ptr sl.len.toNat := by
  intro ws s hlt hj hlen
  unfold reverse.loop15
  fsym

theorem reverse_exit (sl : Slice) : Reverse.Exits (·.i) (·.j) (reverse.loop15 sl) .br14 := by
  intro R s hge
  unfold reverse.loop15
  fsym

theorem reverse_loop {mb : Lean.Order.MonoBind (MM reverseLocals)} (sl : Slice)
    (vs : List (BitVec 32)) (hlen : sl.len.toNat = vs.length) (s : reverseLocals)
    (hi : s.i.toNat = 0) (hj : s.j.toNat + 1 = vs.length) :
    FTotalTriple (up (arr sl.ptr vs) ⋆ plain)
      ((@Zig.loop (MM reverseLocals) _ _ mb _ (reverse.loop15 sl) reverse.again15).run s)
      (fun r => FAssn.ex fun t : reverseLocals =>
        ⟪r = (.br14, t)⟫ ⋆ (up (arr sl.ptr vs.reverse) ⋆ plain)) :=
  Reverse.loop (·.i) (·.j) (reverse.loop15 sl) reverse.again15 .rep15 .br14 rfl rfl sl.ptr vs
    (hlen ▸ reverse_swap sl) (reverse_exit sl) s hi hj

theorem reverse_spec (sl : Slice) (vs : List (BitVec 32)) (hlen : sl.len.toNat = vs.length) :
    FTotalTriple (up (arr sl.ptr vs) ⋆ plain) (reverse sl)
      (fun _ => up (arr sl.ptr vs.reverse) ⋆ plain) := by
  unfold reverse
  fsym [reverse_loop sl vs hlen]
  -- The empty slice returns before the loop: its items are their own reverse.
  obtain rfl : vs = [] := List.eq_nil_of_length_eq_zero (by simp_all)
  exact EUpd.of_imp fun _ h => h

end Slices.CaseContracts.V0_15_2.H_6c696e7578
