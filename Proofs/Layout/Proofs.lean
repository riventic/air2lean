import Proofs.Layout.Gen
import ZigLean.Mem.Lemmas
import ZigLean.Sep.Full.AutoAll
import ZigLean.Sep.Full.WitnessStart
import ZigLean.Simp
import ZigLean.Witness

/-!
# Proofs about `examples/layout/layout.zig`

`Flags` (a packed struct) and its byte are a bijection (`Zig.Packed`), and `setMode` changes
only the `mode` bits. `headerLen` reads the length after the magic number of an `extern struct`
header. An indirect call through the table `ops` calls the function at that index; a pointer that
is not a function throws `.illegal`. An index past `ops` and a `Ctl` byte with mode 3 are error
outcomes (`FErrTriple`, walked by `fsym`). The packed round trips are the law of every packed type
(`LawfulPacked`, `PackedLayout.lawful`), which `fsym_arith` derives from the generated instances
(`lawfulPackedOf?`). The other small bit-level facts are `decide` over all values: no
`bv_decide`, whose proofs use the axiom `Lean.ofReduceBool`.
-/

open Layout Zig

/-- The packed round trip: a `Flags` value through its byte and back. -/
theorem Flags.ofBits_toBits (f : Flags) : (Packed.ofBits (Packed.toBits f) : Flags) = f := by
  fsym_arith

/-- The other direction: every byte is the byte of one `Flags` value. -/
theorem Flags.toBits_ofBits (b : BitVec 8) : Packed.toBits (Packed.ofBits b : Flags) = b := by
  fsym_arith

/-- The packed round trip of `Ctl`, which has an enum field. -/
theorem Ctl.ofBits_toBits (c : Ctl) : (Packed.ofBits (Packed.toBits c) : Ctl) = c := by
  fsym_arith

/-- A byte is a `Ctl` value if its mode bits (1 and 2) are not 3: `Mode` has no name for 3. -/
theorem Ctl.valid_iff (b : BitVec 8) :
    Packed.valid (α := Ctl) b = true ↔ b.extractLsb' 1 2 ≠ 3 := by
  revert b
  decide

/-- A `@Vector(4, bool)` in memory is one byte: lane `i` is bit `i`, the high 4 bits are
padding (`Byte.part 4`). -/
theorem boolVec4_bytes (a b c d : Bool) :
    Enc.encode (⟨#v[a, b, c, d]⟩ : Vec Bool 4) =
      #[.part 4 (BitVec.ofNat 8 (a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat))] := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

/-- `setMode` replaces bits 2 and 3 of `b` with `m` and keeps the other bits. -/
theorem setMode_spec (b : BitVec 8) (m : BitVec 2) :
    setMode b m = pure ((b &&& 0xF3#8) ||| (m.setWidth 8 <<< 2)) :=
  (by decide : ∀ (b : BitVec 8) (m : BitVec 2), Packed.toBits ({ (Packed.ofBits b : Flags) with
    mode := m } : Flags) = (b &&& 0xF3#8) ||| (m.setWidth 8 <<< 2)) b m ▸ rfl

/-- An indirect call through `ops`: `double`, `square`, `succ`. -/
theorem applyOp_spec (m : Mem) (x : BitVec 32) :
    (applyOp 0 x).run m = pure (x * 2, m) ∧ (applyOp 1 x).run m = pure (x * x, m) ∧
      (applyOp 2 x).run m = pure (x + 1, m) := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- An index past `ops` panics (`outOfBounds`), from every memory (also one that is no
`Mem.FSeq` memory of the logic; the triple is `applyOp_oob_spec`). -/
theorem applyOp_oob (m : Mem) (i : BitVec 64) (x : BitVec 32) (h : 3 ≤ i.toNat) :
    (applyOp i x).run m = throw .outOfBounds := by
  have hlt : ¬ i.toNat < 3 := by omega
  simp [applyOp, zig_unfold, Zig.lt, BitVec.ult, hlt]

/-- A pointer that is not a function (block 3 is no function) throws `.illegal`. -/
theorem applyTwice_illegal (m : Mem) (x : BitVec 32) :
    (applyTwice ⟨some 3, 0⟩ x).run m = throw .illegal := rfl

/-- `twice` passes `&square` or `&double` as a runtime function pointer. -/
theorem twice_spec (m : Mem) (x : BitVec 32) :
    (twice true x).run m = pure (x * x * (x * x), m) ∧
      (twice false x).run m = pure (x * 2 * 2, m) := ⟨rfl, rfl⟩

section Triples

open Zig.Full FAssn

/-- `@bitCast` of a byte with mode 3 to `Ctl` is illegal behaviour: an error outcome
(`FErrTriple`), walked by `fsym` with the library's rule for bits that are no packed value
(`FErrTriple.packedOfBits_invalid`; `Ctl.valid_iff` decides the bits). -/
theorem ctlSum_illegal_spec (b : BitVec 8) (h : b.extractLsb' 1 2 = 3) :
    FErrTriple (· = .illegal) emp (StateT.lift (ctlSum b) : MemM (BitVec 8)) (fun _ => ⟪False⟫) := by
  have hv : Packed.valid (α := Ctl) b = false := by
    rw [Bool.eq_false_iff]; intro hv; exact (Ctl.valid_iff b).mp hv h
  fsym

/-- The equation of the pure function (`FErrTriple.result_throw`). -/
theorem ctlSum_illegal (b : BitVec 8) (h : b.extractLsb' 1 2 = 3) : ctlSum b = throw .illegal :=
  FErrTriple.result_throw (ctlSum_illegal_spec b h)

/-- An index past `ops` panics (`outOfBounds`): an error outcome (`FErrTriple`), walked by `fsym`
(the generated bounds check's `throw`). -/
theorem applyOp_oob_spec (i : BitVec 64) (x : BitVec 32) (h : 3 ≤ i.toNat) :
    FErrTriple (· = .outOfBounds) emp (applyOp i x) (fun _ => ⟪False⟫) := by
  fsym

/-- `headerLen` of fewer than 8 bytes owns nothing and returns no header (`fsym`). -/
theorem headerLen_short_spec (s : Slice) (h : s.len.toNat < 8) :
    FTotalTriple emp (headerLen s) (fun r => ⟪r = none⟫) := by
  fsym

/-- `headerLen` of at least 8 bytes that start with the `Header` `h` (read through a byte-aligned
pointer) with the magic number: its length (`fsym`). -/
theorem headerLen_hdr_spec (s : Slice) (h : Header) (hl : 8 ≤ s.len.toNat)
    (hm : h.magic = 0x4C524941#32) :
    FTotalTriple (up (pts s.ptr 1 h)) (headerLen s)
      (fun r => ⟪r = some h.len⟫ ⋆ up (pts s.ptr 1 h)) := by
  fsym

/-- `headerLen` of at least 8 bytes that start with a `Header` `h` of another magic number: no
header (`fsym`). -/
theorem headerLen_magic_spec (s : Slice) (h : Header) (hl : 8 ≤ s.len.toNat)
    (hm : h.magic ≠ 0x4C524941#32) :
    FTotalTriple (up (pts s.ptr 1 h)) (headerLen s)
      (fun r => ⟪r = none⟫ ⋆ up (pts s.ptr 1 h)) := by
  fsym

nonvacuity_witness headerLen_short_spec := ⟨⟨⟨none, 0⟩, 0⟩, by decide, Witness.FAdmit.of_emp⟩
nonvacuity_witness ctlSum_illegal_spec := ⟨6#8, by decide, Witness.FAdmit.of_emp⟩
nonvacuity_witness applyOp_oob_spec := ⟨3, 0, by decide, Witness.FAdmit.of_emp⟩

theorem headerLen_hdr_pre (h : Header) (hs : (Enc.encode h).size = Enc.size Header)
    (hd : Enc.decode (Enc.encode h) = pure h) : Witness.FAdmit (up (pts Witness.p0 1 h)) :=
  Witness.FAdmit.up (Witness.mem1_pts (kind := .heap) hs hd (by decide) (by decide))
    (Witness.mem1_fseq _ _ (by rw [hs]; decide))

/-- A header with the magic number. -/
def magicHeader : Header := { (default : Header) with magic := 0x4C524941#32 }

nonvacuity_witness headerLen_hdr_spec := ⟨⟨Witness.p0, 8⟩, magicHeader, by decide, rfl,
  headerLen_hdr_pre magicHeader (by decide +kernel) (by with_unfolding_all rfl)⟩
nonvacuity_witness headerLen_magic_spec := ⟨⟨Witness.p0, 8⟩, default, by decide, by decide,
  headerLen_hdr_pre default (by decide +kernel) (by with_unfolding_all rfl)⟩

end Triples

/-- Fewer than 8 bytes: no header, and no memory access. -/
theorem headerLen_short (m : Mem) (s : Slice) (h : s.len.toNat < 8) :
    (headerLen s).run m = pure (none, m) := by
  simp [headerLen, zig_unfold, Zig.lt, BitVec.ult, h]

nonvacuity_witness headerLen_short := ⟨{}, ⟨⟨none, 0⟩, 0⟩, by decide, trivial⟩

/-- `headerLen` from the results of its two loads: the magic number, then the length. -/
theorem headerLen_run {m m₁ m₂ : Mem} {s : Slice} {mg : BitVec 32} {len : BitVec 16}
    (h : 8 ≤ s.len.toNat)
    (hmg : (load (BitVec 32) 1 s.ptr).run m = pure (mg, m₁))
    (hp : (ptrProject s.ptr (·.add 4)).run m₁ = pure (s.ptr.add 4, m₁))
    (hlen : (load (BitVec 16) 1 (s.ptr.add 4)).run m₁ = pure (len, m₂)) :
    (headerLen s).run m =
      if mg = 0x4C524941#32 then pure (some len, m₂) else pure (none, m₁) := by
  have h8 : ¬ s.len.toNat < 8 := by omega
  simp only [StateT.run] at hmg hlen hp
  by_cases hm : mg = 0x4C524941#32
  · simp [headerLen, zig_unfold, Zig.lt, BitVec.ult, h8, hmg, hp, hlen, hm]
  · simp [headerLen, zig_unfold, Zig.lt, BitVec.ult, h8, hmg, hm]

/-- `headerLen` from the bytes: the length if the first 4 bytes are the magic number. -/
theorem headerLen_spec {m : Mem} {s : Slice} {b b' : BlockId} {blk blk' : Block} {o o' : Nat}
    {mg : BitVec 32} {len : BitVec 16} (h : 8 ≤ s.len.toNat)
    (ha : m.access s.ptr 4 1 = pure (b, blk, o))
    (hmg : Enc.decode (blk.bytes.extract o (o + 4)) = pure mg)
    (hnr : NoRace m b o 4 .read)
    (ha' : (m.readAt blk b o 4 .read).access (s.ptr.add 4) 2 1 = pure (b', blk', o'))
    (hlen : Enc.decode (blk'.bytes.extract o' (o' + 2)) = pure len)
    (hnr' : NoRace (m.readAt blk b o 4 .read) b' o' 2 .read) :
    (headerLen s).run m =
      if mg = 0x4C524941#32 then
        pure (some len, (m.readAt blk b o 4 .read).readAt blk' b' o' 2 .read)
      else pure (none, m.readAt blk b o 4 .read) :=
  headerLen_run h (load_read (α := BitVec 32) ha hmg hnr)
    (ptrProject_add_run (by simpa using inBounds_of_access (access_readAt.trans ha) 0 (by omega))
      (by simpa using inBounds_of_access ha' 0 (by omega)))
    (load_read (α := BitVec 16) ha' hlen hnr')
