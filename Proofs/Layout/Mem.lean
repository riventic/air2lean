import Proofs.Layout.Gen
import ZigLean.Sep.Full.AutoAll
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
rules (`ZigLean/Sep/Full/Typed.lean`, `Tagged.lean`). The strength log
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

/-- A write to the `const` table through `@constCast` throws `.illegal`: its block (3) is
read-only. This holds for every placement: the item's address is aligned because the block is. -/
theorem writeTable_illegal (σ : Placement) (i : BitVec 64) (v : BitVec 32) (h : i.toNat < 3) :
    (writeTable i v).run (mem0 σ) = throw .illegal := by
  obtain ⟨A, hb⟩ : ∃ A, (mem0 σ).blocks[3]? = some ⟨Enc.encode (#v[(10 : BitVec 32),
      (20 : BitVec 32), (30 : BitVec 32)] : Vector (BitVec 32) 3), 4, .constGlobal, true, A⟩ :=
    ⟨_, by simp [mem0, Mem.ofGlobals_getElem?]; rfl⟩
  have hA : A % 4 = 0 := by simpa using Mem.ofGlobals_addr_mod hb (by simp)
  have hacc : (mem0 σ).access ((⟨some 3, 0⟩ : Ptr).elem 4 i) (Enc.size (BitVec 32)) 4 =
      pure (3, _, ((⟨some 3, 0⟩ : Ptr).elem 4 i).off.toNat) :=
    access_of rfl hb rfl (by simp [Ptr.elem, Ptr.add]; omega)
      (by simp [Ptr.elem, Ptr.add, Enc.encode, Enc.size, padTo, intBytes, intSize, intAlign,
        alignUp]; omega)
      (by simp [Ptr.elem, Ptr.add]; omega)
  have hst := store_constGlobal v hacc rfl
  have hpr := ptrProject_run (m := mem0 σ) (·.elem 4 i) (p := ⟨some 3, 0⟩) rfl
    (inBounds_of rfl hb (by decide) (by simp [Enc.encode, padTo, intBytes, intSize,
      intAlign, alignUp]))
    (inBounds_of rfl hb (by simp [Ptr.elem, Ptr.add]; omega) (by
      simp [Ptr.elem, Ptr.add, Enc.encode, padTo, intBytes, intSize, intAlign, alignUp]
      omega))
  simp only [StateT.run] at hst hpr
  simp [writeTable, zig_unfold, Zig.lt, BitVec.ult, h, hst, hpr, checkIndex]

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
