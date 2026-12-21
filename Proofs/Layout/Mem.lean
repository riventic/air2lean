import Proofs.Layout.Gen
import ZigLean.Sep.Full.AutoAll
import ZigLean.Sep.Full.WitnessStart
import ZigLean.Simp

/-!
# Unions and error unions in memory (`examples/layout/layout.zig`)

`Num` is a bare union: in `ReleaseSafe` it has a hidden tag, so the translator makes it a tagged
union (`Enc.tagged`). Its encoding laws are the library's, for every tagged union
(`ZigLean/Sep/Full/Tagged.lean`): `numInt` reads the payload of a `Num` that holds `int`
(`FTotalTriple.unionPayload_load0`), and `setNum` writes the tag and the payload, in the order the
compiler emits them, which `fsym` folds into the value (`pts_fold_decodes_region`). A payload that a
retag left undefined (`undef_*`) encodes as undefined bytes, so `Num` is not `LawfulEnc` (MM-13).
`bump` adds 1 to the payload of an error union in memory (`LawfulEnc (Except ErrName α)`,
`ZigLean/Mem/Lemmas.lean`). A write to the `const` global `table` throws `.illegal`. The `extern`
union facts are general: `Zig.Raw.get_init`, `Zig.Raw.get_set` (`ZigLean/Mem/Lemmas.lean`).

The triples are total, in the full-state logic, walked by `fsym` with the library's typed-value
rules (`ZigLean/Sep/Full/Typed.lean`, `Tagged.lean`); the write to `table` is an error outcome
(`FErrTriple`, `ZigLean/Sep/Full/ErrTriple.lean`). The strength log
(`tests/roadmap/strength-log/ProofsLayout.lean`) gives back the legacy statements.
-/

open Layout Zig Zig.Full FAssn

/-- `numInt` reads the payload of a `Num` that holds `int`. -/
theorem numInt_spec (p : Ptr) (x : BitVec 32) :
    FTotalTriple (up (pts p 4 (Num.int x))) (numInt p)
      (fun r => ⟪r = x⟫ ⋆ up (pts p 4 (Num.int x))) := by
  fsym

/-- `setNum p true x` writes the tag `int` and the payload `x`: the old value does not matter.
The value is undecodable between the two stores, so they run on its bytes. -/
theorem setNum_spec (p : Ptr) (n : Num) (x : BitVec 32) :
    FTotalTriple (up (pts p 4 n)) (setNum p true x) (fun _ => up (pts p 4 (Num.int x))) := by
  fsym

/-- `bump` adds 1 to the payload of an error union in memory (`ParseError!u8`: the error code
at 0, the payload at 2). -/
theorem bump_ok_spec (p : Ptr) (x : BitVec 8) :
    FTotalTriple (up (pts p 2 (Except.ok x : Except ErrName (BitVec 8)))) (bump p)
      (fun _ => up (pts p 2 (Except.ok (x + 1) : Except ErrName (BitVec 8)))) := by
  fsym

/-- A write to the `const` table through `@constCast` throws `.illegal`: its block (3) is a
`const` global, read-only, whatever its address (`fsym`, with the library's rule for a store into
a `const` block, `FErrTriple.store_cpts`). The claim is an error outcome (`FErrTriple`): from
every memory that knows the table, `writeTable` throws `.illegal` and nothing else. -/
theorem writeTable_illegal_spec (i : BitVec 64) (v : BitVec 32) (h : i.toNat < 3) :
    FErrTriple (· = .illegal) (cpts ⟨some 3, 0⟩ 4 (#v[(10 : BitVec 32), (20 : BitVec 32),
      (30 : BitVec 32)] : Vector (BitVec 32) 3)) (writeTable i v) (fun _ => ⟪False⟫) := by
  fsym

/-- The memory at program start knows the table, under every placement
(`Witness.FAdmit.At.init_cbytesAt`). -/
theorem Layout.table_at (σ : Placement) : Witness.FAdmit.At (mem0 σ) (cpts ⟨some 3, 0⟩ 4
    (#v[(10 : BitVec 32), (20 : BitVec 32), (30 : BitVec 32)] : Vector (BitVec 32) 3)) := by
  obtain ⟨A, -, hA, r, rF, hh, hp⟩ :=
    Witness.FAdmit.At.init_cbytesAt σ globals0 (by decide) (j := 3) (by decide) rfl
  exact ⟨r, rF, hh, cpts_of_cbytesAt (by simpa using hA (by decide)) (by decide +kernel)
    (by with_unfolding_all rfl) hp⟩

theorem Layout.mem0_fseq (σ : Placement) : (mem0 σ).FSeq := Mem.init_fseq σ globals0 (by decide +kernel)

/-- The run from the memory at program start, under every placement: it knows the table
(`table_at`), so `writeTable_illegal_spec` applies there. -/
theorem writeTable_illegal (σ : Placement) (i : BitVec 64) (v : BitVec 32) (h : i.toNat < 3) :
    (writeTable i v).run (mem0 σ) = throw .illegal := by
  obtain ⟨r, rF, hh, hp⟩ := table_at σ
  obtain ⟨e, rfl, he⟩ := (writeTable_illegal_spec i v h).run_err hh hp (mem0_fseq σ)
  exact he

/-! ## Non-vacuity witnesses: one value in one block

The triples are total: the return is part of the claim, so they need no liveness witness. -/

theorem numInt_pre : Witness.FAdmit (up (pts Witness.p0 4 (Num.int 0))) :=
  Witness.FAdmit.up
    (Witness.mem1_pts (kind := .heap) (bs := Enc.encode (Num.int 0)) (by decide +kernel) (by with_unfolding_all rfl) (by decide)
      (by decide))
    (Witness.mem1_fseq _ _ (by decide +kernel))

nonvacuity_witness numInt_spec := ⟨Witness.p0, 0, numInt_pre⟩
nonvacuity_witness setNum_spec := ⟨Witness.p0, Num.int 0, 1, numInt_pre⟩

theorem bump_pre : Witness.FAdmit (up (pts Witness.p0 2 (Except.ok 0 : Except ErrName (BitVec 8)))) :=
  Witness.FAdmit.up (Witness.mem1_pts' _ (by decide)) (Witness.mem1_fseq _ _ (by decide +kernel))

nonvacuity_witness bump_ok_spec := ⟨Witness.p0, 0, bump_pre⟩

-- The error claim's precondition holds at program start (`table_at`).
nonvacuity_witness writeTable_illegal_spec :=
  ⟨0, 0, by decide, Witness.FAdmit.iff_at.mpr ⟨_, mem0_fseq default, table_at default⟩⟩
