import Proofs.Slices.Gen
import Proofs.Slices.Reverse
import ZigLean.Sep.Full.Cost

/-!
# Separation-logic proofs about `examples/slices/slices.zig`

`bump` on the global counter, `copyWithin` with overlapping ranges, `fill`, and `reverse` (a loop
with a separation invariant). Each spec is a total triple of the full-state logic (`FTotalTriple`):
the run returns and the frame (the rest of the memory) stays unchanged. `fsym` walks the
generated code with the library's array rules (`ZigLean/Sep/Full/Arr.lean`: items, item pointers,
`@memset`, `@memmove`); the `reverse` loop is `Slices.Reverse.loop`
(`Proofs/Slices/Reverse.lean`: the invariant, the measure and the loop proof, stated once for
every translation), whose two facts about the loop body `fsym` walks here. These are the proofs
for the public translation; `Proofs/Slices/SepCases.lean` has the same theorems for each golden
case with its own translation. The strength log
(`tests/roadmap/strength-log/ProofsSlices.lean`) gives back the legacy statements.
-/

open Slices Zig Zig.Full FAssn

/-- At program start, the memory owns the counter with the value 0, for every placement `σ`:
the counter's address is only known to be 4-aligned. -/
theorem counter_init (σ : Placement) :
    ∃ h hF, Heap.Disjoint h hF ∧ (mem0 σ).heap = h ∪ hF ∧ pts counter 4 (0 : BitVec 32) h :=
  counter_first σ _

/-- `bump` adds 1 to the counter and returns the new value. -/
theorem bump_spec (x : BitVec 32) (hx : x.toNat + 1 < 2 ^ 32) :
    FTotalTriple (up (pts counter 4 x)) bump
      (fun r => ⟪r = x + 1⟫ ⋆ up (pts counter 4 (x + 1))) := by
  fsym

/-- `@memmove` inside one slice: the `n` items from `d` on become the `n` items from `s` on, read
before the copy, also if the two ranges overlap. -/
theorem copyWithin_spec (sl : Slice) (vs : List (BitVec 32)) (d s n : BitVec 64)
    (hlen : sl.len.toNat = vs.length) (hd : d.toNat + n.toNat ≤ vs.length)
    (hs : s.toNat + n.toNat ≤ vs.length) :
    FTotalTriple (up (arr sl.ptr vs)) (copyWithin sl d s n)
      (fun _ => up (arr sl.ptr (copyItems vs d.toNat s.toNat n.toNat))) := by
  fsym

/-- `@memset` of a whole slice: every item becomes `v`. -/
theorem fill_sep (sl : Slice) (vs : List (BitVec 8)) (v : BitVec 8) (hlen : sl.len.toNat = vs.length) :
    FTotalTriple (up (arr sl.ptr vs)) (fill sl v) (fun _ => up (arr sl.ptr (List.replicate vs.length v))) := by
  fsym

/-! ## `reverse` -/

/-- One iteration with `i < j`: items `i` and `j` are swapped, `i` goes up and `j` down. -/
theorem reverse_swap (sl : Slice) :
    Reverse.Swaps (·.i) (·.j) (reverse.loop15 sl) .rep15 sl.ptr sl.len.toNat := by
  intro ws s hlt hj hlen
  unfold reverse.loop15
  fsym

/-- The iteration with `j ≤ i`: the loop exits. -/
theorem reverse_exit (sl : Slice) : Reverse.Exits (·.i) (·.j) (reverse.loop15 sl) .br14 := by
  intro R s hge
  unfold reverse.loop15
  fsym

/-- The generated loop of `reverse`, as a rule for `fsym`: from `i = 0` and `j = n - 1` it exits
with the items in the other order. -/
theorem reverse_loop {mb : Lean.Order.MonoBind (MM reverseLocals)} (sl : Slice)
    (vs : List (BitVec 32)) (hlen : sl.len.toNat = vs.length) (s : reverseLocals)
    (hi : s.i.toNat = 0) (hj : s.j.toNat + 1 = vs.length) :
    FTotalTriple (up (arr sl.ptr vs) ⋆ plain)
      ((@Zig.loop (MM reverseLocals) _ _ mb _ (reverse.loop15 sl) reverse.again15).run s)
      (fun r => FAssn.ex fun t : reverseLocals =>
        ⟪r = (.br14, t)⟫ ⋆ (up (arr sl.ptr vs.reverse) ⋆ plain)) :=
  Reverse.loop (·.i) (·.j) (reverse.loop15 sl) reverse.again15 .rep15 .br14 rfl rfl sl.ptr vs
    (hlen ▸ reverse_swap sl) (reverse_exit sl) s hi hj

/-- `reverse` reverses the items in place. Its loop's steps run in the plain mode. -/
theorem reverse_spec (sl : Slice) (vs : List (BitVec 32)) (hlen : sl.len.toNat = vs.length) :
    FTotalTriple (up (arr sl.ptr vs) ⋆ plain) (reverse sl)
      (fun _ => up (arr sl.ptr vs.reverse) ⋆ plain) := by
  unfold reverse
  fsym [reverse_loop sl vs hlen]
  -- The empty slice returns before the loop: its items are their own reverse.
  obtain rfl : vs = [] := List.eq_nil_of_length_eq_zero (by simp_all)
  exact EUpd.of_imp fun _ h => h

/-! ## Non-vacuity witnesses: one item in one block

The triples are total: the return is part of the claim, so they need no liveness witness. -/

theorem pts32_pre : Witness.FAdmit (up (pts counter 4 (0 : BitVec 32))) :=
  Witness.FAdmit.up Witness.pts32 (Witness.mem1_fseq _ _ (by decide +kernel))

theorem arr32_pre : Witness.FAdmit (up (arr Witness.p0 [(0 : BitVec 32)])) :=
  Witness.FAdmit.up Witness.arr32 (Witness.mem1_fseq _ _ (by decide +kernel))

theorem arr32_pre_plain : Witness.FAdmit (up (arr Witness.p0 [(0 : BitVec 32)]) ⋆ plain) :=
  Witness.FAdmit.up_plain Witness.arr32 (Witness.mem1_fseq _ _ (by decide +kernel))

theorem arr8_pre : Witness.FAdmit (up (arr Witness.p0 [(0 : BitVec 8)])) :=
  Witness.FAdmit.up (Witness.mem1_arr1 0 (by decide +kernel)) (Witness.mem1_fseq _ _ (by decide +kernel))

nonvacuity_witness bump_spec := ⟨0, by decide, pts32_pre⟩
nonvacuity_witness copyWithin_spec := ⟨⟨Witness.p0, 1⟩, [0], 0, 0, 0, rfl, by decide, by decide, arr32_pre⟩
nonvacuity_witness fill_sep := ⟨⟨Witness.p0, 1⟩, [0], 1, rfl, arr8_pre⟩
nonvacuity_witness reverse_spec := ⟨⟨Witness.p0, 1⟩, [0], rfl, arr32_pre_plain⟩
