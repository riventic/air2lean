import Proofs.Layout.Cases
import ZigLean.Sep.Full.AutoAll
import ZigLean.Simp

/-!
# The Layout packed, call and header theorems for each golden case with its own translation

The theorems of `Proofs/Layout/Proofs.lean` that follow from general rules, with the same
statements, over the committed module of each golden case whose translation is not the public
one (0.14.1 and 0.15.2 read `headerLen`'s slice parameter directly; 0.17.1 has the extended
integer encodings): the packed round trips (`fsym_arith`, from the case's generated `Packed`
instances), `Ctl`'s valid bytes (`decide`), `setMode`, the indirect calls (by evaluation) and
`headerLen` (`fsym`), and the error outcomes `ctlSum_illegal_spec` and `applyOp_oob_spec`
(`FErrTriple`, `fsym`). The equations proved by unfolding a function by name (`applyOp_oob`,
`headerLen_short`, `headerLen_run`, `headerLen_spec`) and the equation corollaries of the triples
(`ctlSum_illegal`) are checked against the public translation only (ledger #layout-types-case,
#error-outcome-case).
-/

open Zig Zig.Full FAssn

namespace Layout.CaseContracts.V0_14_1.H_6c696e7578

open Layout.Gen.V0_14_1.H_6c696e7578

theorem Flags.ofBits_toBits (f : Flags) : (Packed.ofBits (Packed.toBits f) : Flags) = f := by
  fsym_arith

theorem Flags.toBits_ofBits (b : BitVec 8) : Packed.toBits (Packed.ofBits b : Flags) = b := by
  fsym_arith

theorem Ctl.ofBits_toBits (c : Ctl) : (Packed.ofBits (Packed.toBits c) : Ctl) = c := by
  fsym_arith

theorem Ctl.valid_iff (b : BitVec 8) :
    Packed.valid (α := Ctl) b = true ↔ b.extractLsb' 1 2 ≠ 3 := by
  revert b; decide

theorem setMode_spec (b : BitVec 8) (m : BitVec 2) :
    setMode b m = pure ((b &&& 0xF3#8) ||| (m.setWidth 8 <<< 2)) :=
  (by decide : ∀ (b : BitVec 8) (m : BitVec 2), Packed.toBits ({ (Packed.ofBits b : Flags) with
    mode := m } : Flags) = (b &&& 0xF3#8) ||| (m.setWidth 8 <<< 2)) b m ▸ rfl

theorem applyOp_spec (m : Mem) (x : BitVec 32) :
    (applyOp 0 x).run m = pure (x * 2, m) ∧ (applyOp 1 x).run m = pure (x * x, m) ∧
      (applyOp 2 x).run m = pure (x + 1, m) := ⟨rfl, rfl, rfl⟩

theorem applyTwice_illegal (m : Mem) (x : BitVec 32) :
    (applyTwice ⟨some 3, 0⟩ x).run m = throw .illegal := rfl

theorem twice_spec (m : Mem) (x : BitVec 32) :
    (twice true x).run m = pure (x * x * (x * x), m) ∧
      (twice false x).run m = pure (x * 2 * 2, m) := ⟨rfl, rfl⟩

theorem headerLen_short_spec (s : Slice) (h : s.len.toNat < 8) :
    FTotalTriple emp (headerLen s) (fun r => ⟪r = none⟫) := by
  fsym

theorem headerLen_hdr_spec (s : Slice) (h : Header) (hl : 8 ≤ s.len.toNat)
    (hm : h.magic = 0x4C524941#32) :
    FTotalTriple (up (pts s.ptr 1 h)) (headerLen s)
      (fun r => ⟪r = some h.len⟫ ⋆ up (pts s.ptr 1 h)) := by
  fsym

theorem headerLen_magic_spec (s : Slice) (h : Header) (hl : 8 ≤ s.len.toNat)
    (hm : h.magic ≠ 0x4C524941#32) :
    FTotalTriple (up (pts s.ptr 1 h)) (headerLen s)
      (fun r => ⟪r = none⟫ ⋆ up (pts s.ptr 1 h)) := by
  fsym

theorem ctlSum_illegal_spec (b : BitVec 8) (h : b.extractLsb' 1 2 = 3) :
    FErrTriple (· = .illegal) emp (StateT.lift (ctlSum b) : MemM (BitVec 8)) (fun _ => ⟪False⟫) := by
  have hv : Packed.valid (α := Ctl) b = false := by
    rw [Bool.eq_false_iff]; intro hv; exact (Ctl.valid_iff b).mp hv h
  fsym

theorem applyOp_oob_spec (i : BitVec 64) (x : BitVec 32) (h : 3 ≤ i.toNat) :
    FErrTriple (· = .outOfBounds) emp (applyOp i x) (fun _ => ⟪False⟫) := by
  fsym

end Layout.CaseContracts.V0_14_1.H_6c696e7578

namespace Layout.CaseContracts.V0_15_2.H_6c696e7578

open Layout.Gen.V0_15_2.H_6c696e7578

theorem Flags.ofBits_toBits (f : Flags) : (Packed.ofBits (Packed.toBits f) : Flags) = f := by
  fsym_arith

theorem Flags.toBits_ofBits (b : BitVec 8) : Packed.toBits (Packed.ofBits b : Flags) = b := by
  fsym_arith

theorem Ctl.ofBits_toBits (c : Ctl) : (Packed.ofBits (Packed.toBits c) : Ctl) = c := by
  fsym_arith

theorem Ctl.valid_iff (b : BitVec 8) :
    Packed.valid (α := Ctl) b = true ↔ b.extractLsb' 1 2 ≠ 3 := by
  revert b; decide

theorem setMode_spec (b : BitVec 8) (m : BitVec 2) :
    setMode b m = pure ((b &&& 0xF3#8) ||| (m.setWidth 8 <<< 2)) :=
  (by decide : ∀ (b : BitVec 8) (m : BitVec 2), Packed.toBits ({ (Packed.ofBits b : Flags) with
    mode := m } : Flags) = (b &&& 0xF3#8) ||| (m.setWidth 8 <<< 2)) b m ▸ rfl

theorem applyOp_spec (m : Mem) (x : BitVec 32) :
    (applyOp 0 x).run m = pure (x * 2, m) ∧ (applyOp 1 x).run m = pure (x * x, m) ∧
      (applyOp 2 x).run m = pure (x + 1, m) := ⟨rfl, rfl, rfl⟩

theorem applyTwice_illegal (m : Mem) (x : BitVec 32) :
    (applyTwice ⟨some 3, 0⟩ x).run m = throw .illegal := rfl

theorem twice_spec (m : Mem) (x : BitVec 32) :
    (twice true x).run m = pure (x * x * (x * x), m) ∧
      (twice false x).run m = pure (x * 2 * 2, m) := ⟨rfl, rfl⟩

theorem headerLen_short_spec (s : Slice) (h : s.len.toNat < 8) :
    FTotalTriple emp (headerLen s) (fun r => ⟪r = none⟫) := by
  fsym

theorem headerLen_hdr_spec (s : Slice) (h : Header) (hl : 8 ≤ s.len.toNat)
    (hm : h.magic = 0x4C524941#32) :
    FTotalTriple (up (pts s.ptr 1 h)) (headerLen s)
      (fun r => ⟪r = some h.len⟫ ⋆ up (pts s.ptr 1 h)) := by
  fsym

theorem headerLen_magic_spec (s : Slice) (h : Header) (hl : 8 ≤ s.len.toNat)
    (hm : h.magic ≠ 0x4C524941#32) :
    FTotalTriple (up (pts s.ptr 1 h)) (headerLen s)
      (fun r => ⟪r = none⟫ ⋆ up (pts s.ptr 1 h)) := by
  fsym

theorem ctlSum_illegal_spec (b : BitVec 8) (h : b.extractLsb' 1 2 = 3) :
    FErrTriple (· = .illegal) emp (StateT.lift (ctlSum b) : MemM (BitVec 8)) (fun _ => ⟪False⟫) := by
  have hv : Packed.valid (α := Ctl) b = false := by
    rw [Bool.eq_false_iff]; intro hv; exact (Ctl.valid_iff b).mp hv h
  fsym

theorem applyOp_oob_spec (i : BitVec 64) (x : BitVec 32) (h : 3 ≤ i.toNat) :
    FErrTriple (· = .outOfBounds) emp (applyOp i x) (fun _ => ⟪False⟫) := by
  fsym

end Layout.CaseContracts.V0_15_2.H_6c696e7578

namespace Layout.CaseContracts.V0_17_1.H_6c696e7578

open Layout.Gen.V0_17_1.H_6c696e7578

theorem Flags.ofBits_toBits (f : Flags) : (Packed.ofBits (Packed.toBits f) : Flags) = f := by
  fsym_arith

theorem Flags.toBits_ofBits (b : BitVec 8) : Packed.toBits (Packed.ofBits b : Flags) = b := by
  fsym_arith

theorem Ctl.ofBits_toBits (c : Ctl) : (Packed.ofBits (Packed.toBits c) : Ctl) = c := by
  fsym_arith

theorem Ctl.valid_iff (b : BitVec 8) :
    Packed.valid (α := Ctl) b = true ↔ b.extractLsb' 1 2 ≠ 3 := by
  revert b; decide

theorem setMode_spec (b : BitVec 8) (m : BitVec 2) :
    setMode b m = pure ((b &&& 0xF3#8) ||| (m.setWidth 8 <<< 2)) :=
  (by decide : ∀ (b : BitVec 8) (m : BitVec 2), Packed.toBits ({ (Packed.ofBits b : Flags) with
    mode := m } : Flags) = (b &&& 0xF3#8) ||| (m.setWidth 8 <<< 2)) b m ▸ rfl

theorem applyOp_spec (m : Mem) (x : BitVec 32) :
    (applyOp 0 x).run m = pure (x * 2, m) ∧ (applyOp 1 x).run m = pure (x * x, m) ∧
      (applyOp 2 x).run m = pure (x + 1, m) := ⟨rfl, rfl, rfl⟩

theorem applyTwice_illegal (m : Mem) (x : BitVec 32) :
    (applyTwice ⟨some 3, 0⟩ x).run m = throw .illegal := rfl

theorem twice_spec (m : Mem) (x : BitVec 32) :
    (twice true x).run m = pure (x * x * (x * x), m) ∧
      (twice false x).run m = pure (x * 2 * 2, m) := ⟨rfl, rfl⟩

theorem headerLen_short_spec (s : Slice) (h : s.len.toNat < 8) :
    FTotalTriple emp (headerLen s) (fun r => ⟪r = none⟫) := by
  fsym

theorem headerLen_hdr_spec (s : Slice) (h : Header) (hl : 8 ≤ s.len.toNat)
    (hm : h.magic = 0x4C524941#32) :
    FTotalTriple (up (pts s.ptr 1 h)) (headerLen s)
      (fun r => ⟪r = some h.len⟫ ⋆ up (pts s.ptr 1 h)) := by
  fsym

theorem headerLen_magic_spec (s : Slice) (h : Header) (hl : 8 ≤ s.len.toNat)
    (hm : h.magic ≠ 0x4C524941#32) :
    FTotalTriple (up (pts s.ptr 1 h)) (headerLen s)
      (fun r => ⟪r = none⟫ ⋆ up (pts s.ptr 1 h)) := by
  fsym

theorem ctlSum_illegal_spec (b : BitVec 8) (h : b.extractLsb' 1 2 = 3) :
    FErrTriple (· = .illegal) emp (StateT.lift (ctlSum b) : MemM (BitVec 8)) (fun _ => ⟪False⟫) := by
  have hv : Packed.valid (α := Ctl) b = false := by
    rw [Bool.eq_false_iff]; intro hv; exact (Ctl.valid_iff b).mp hv h
  fsym

theorem applyOp_oob_spec (i : BitVec 64) (x : BitVec 32) (h : 3 ≤ i.toNat) :
    FErrTriple (· = .outOfBounds) emp (applyOp i x) (fun _ => ⟪False⟫) := by
  fsym

end Layout.CaseContracts.V0_17_1.H_6c696e7578
