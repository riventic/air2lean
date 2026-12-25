import Swap.Inv
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Core.Witness
import ZigLean.Sep.Core.Cost
import ZigLean.Sep.Inv.ArrFlip

/-!
# Translated item swaps with generated invariants, in the full-state logic

`Swap/Gen.lean` is the committed translation of `swap.zig` (retained AIR in `air/`, checked byte for byte by
`check.sh`). Each loop reverses a range of a slice in place. `air2lean-invgen` states the items as the library's
closed form `arrFlip` over the items at the loop's entry (`Swap/Inv.lean`); each function is an `fsym` walk with
its two updates. Only the specifications are written by hand.
-/

namespace Swap.Proof

open Zig Zig.FAssn Zig.Auto

/-- `reverse` reverses the whole slice. -/
theorem reverse_total (sl : Slice) (vs : List (BitVec 16)) (hlen : sl.len.toNat = vs.length) :
    FTotalTriple (up (arr sl.ptr vs) ⋆ plain) (reverse sl) (fun _ => up (arr sl.ptr vs.reverse) ⋆ plain) := by
  unfold reverse
  fsym [arrFlip_upd, arrFlip_reverse_upd]
  -- (the empty slice returns before the loop)
  obtain rfl : vs = [] := List.eq_nil_of_length_eq_zero (by simp_all)
  exact EUpd.of_imp fun _ h => h

/-- `flip` swaps the items of the range `lo … hi` with their mirror items, and returns where the counters have
met. -/
theorem flip_total (sl : Slice) (vs : List Pair) (lo hi : BitVec 64) (hlen : sl.len.toNat = vs.length)
    (hlo : lo.toNat ≤ hi.toNat) (hhi : hi.toNat < vs.length) :
    FTotalTriple (up (arr sl.ptr vs) ⋆ plain) (flip sl lo hi)
      (fun r => ⟪lo.toNat ≤ r.toNat ∧ lo.toNat + hi.toNat ≤ 2 * r.toNat⟫ ⋆
        up (arr sl.ptr (arrFlip vs lo.toNat hi.toNat r.toNat)) ⋆ plain) := by
  fsym [arrFlip_back_upd]

/-- One item in one block. -/
theorem one_item {T : Type} [Enc T] (v : T) (ha : 4096 % Enc.align T = 0)
    (hs : (Enc.encode v).size = Enc.size T) (hd : Enc.decode (Enc.encode v) = pure v)
    (hf : (Witness.mem1 (Enc.encode v)).FSeq) : Witness.FAdmit (up (arr Witness.p0 [v]) ⋆ plain) := by
  refine Witness.FAdmit.up_plain (m := Witness.mem1 (Enc.encode v))
    ⟨4096, _, .heap, Enc.encode v, by simpa [Witness.p0] using ha, by simp [hs], fun i hi => ?_,
      Witness.mem1_bytesAt _ _, by decide⟩ hf
  have : i = 0 := by simp at hi; omega
  subst this
  simpa [← hs] using hd

nonvacuity_witness reverse_total := ⟨⟨Witness.p0, 1⟩, [0], rfl,
  one_item _ (by decide +kernel) (by decide +kernel) (by with_unfolding_all rfl)
    (Witness.mem1_fseq _ _ (by decide +kernel))⟩
nonvacuity_witness flip_total := ⟨⟨Witness.p0, 1⟩, [⟨0, false⟩], 0, 0, rfl, by decide, by decide,
  one_item _ (by decide +kernel) (by decide +kernel) (by with_unfolding_all rfl)
    (Witness.mem1_fseq _ _ (by decide +kernel))⟩

end Swap.Proof
