import ZigLean.Sep.Mem.Try
import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Fsym.AutoThread

/-!
# A field pointer and an error union in a stack block's bytes

`ptrProject_bytesAt` is a field pointer into bytes held without the block's extent (a pointer parameter's
struct).

std returns `E!T` through a local of that type (`Instant.now`): `errSetOk` writes the "no error" code
into undefined bytes and gives the payload's pointer, a store there writes the payload, and a load reads
the whole union. `Mem/Try` has these steps on an owned typed value; here they are on a block's bytes,
held with the block's extent (`Mem/Local`). The payload's store is `FTotalTriple.storeBytesAt`.
-/

namespace Zig

open FAssn

variable {α : Type} [Enc α] {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte} {b : BlockId}
  {al : Nat}

/-- **The pointer `k` bytes into owned bytes.** -/
theorem FTotalTriple.ptrProject_bytesAt {k : Int} (hpb : p.block = some b) (h0 : 0 ≤ k)
    (hk : k ≤ bs.size) (hpos : 0 < bs.size) :
    FTotalTriple (up (bytesAt p A S K bs)) (ptrProject p (·.add k))
      (fun x => ⟪x = p.add k⟫ ⋆ up (bytesAt p A S K bs)) := by
  have hr : Reaches b (p.off.toNat + (bs.size - 1) + 1) (up (bytesAt p A S K bs)) :=
    Reaches.owned fun _ hp => (up_bytesAt_cell hp hpb (j := bs.size - 1) (by omega)).imp fun _ h => h.1
  refine (FTotalTriple.lift fun h => FTotalTriple.ptrProject_of hpb hr h
    (by omega) (by omega) (by omega)).pre fun r hp => sep_lift.mpr ⟨?_, hp⟩
  obtain ⟨⟨-, -, h0, -⟩, -⟩ := hp
  exact h0

theorem errCode_fitB (hk : Enc.size (Except ErrName α) ≤ bs.size) :
    (errUnionOffsets (Enc.size α) (Enc.align α)).1 + (errBytes none).size ≤ bs.size :=
  Nat.le_trans (errUnion_bounds (Enc.size α) (Enc.align α)).1 hk

/-- **`errSetOk` on a block's bytes**: the error code is 0, and the result is the payload's pointer. -/
theorem FTotalTriple.errSetOk_block (hpb : p.block = some b)
    (ha : (A + p.off.toNat + (errUnionOffsets (Enc.size α) (Enc.align α)).1) % Nat.min al 2 = 0)
    (hk : Enc.size (Except ErrName α) ≤ bs.size) (hK : K ≠ .constGlobal) :
    FTotalTriple (up (bytesAt p A S K bs) ⋆ bext b S K) (Zig.errSetOk α al p)
      (fun r => ⟪r = p.add ((errUnionOffsets (Enc.size α) (Enc.align α)).2 : Int)⟫ ⋆
        (up (bytesAt p A S K (writeBytes bs (errUnionOffsets (Enc.size α) (Enc.align α)).1
          (errBytes none))) ⋆ bext b S K)) := by
  have h2 : (errUnionOffsets (Enc.size α) (Enc.align α)).2 ≤ bs.size :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (errUnion_bounds (Enc.size α) (Enc.align α)).2.1) hk
  have he : (errBytes none).size = 2 := rfl
  have hf := errCode_fitB hk
  have hw := writeBytes_size bs _ (errBytes none) hf
  have hs := (FTotalTriple.storeBytes_bytesAt (q := p) (A := A) (S := S) (K := K) (bs := bs)
    (al := Nat.min al 2) (by omega) hf ha hK).frame (R := bext b S K)
  refine hs.bind fun _ => ?_
  exact ((FTotalTriple.ptrProject_bytesAt hpb (by omega) (by omega) (by omega)).frame
    (R := bext b S K)).post fun _ _ h => sep_assoc h

/-- The `n` bytes from byte `k` on, inside owned bytes. -/
theorem OwnsPtr.bytesAt_add {k n : Nat} (hk : k + n ≤ bs.size) :
    OwnsPtr (up (bytesAt p A S K bs)) (p.add k) n := by
  intro b hb r hr
  obtain ⟨⟨_, _, h0, _⟩, _⟩ := id hr
  exact OwnsPtr.bytesAt_in rfl (by simp only [Ptr.add]; omega) (by simp only [Ptr.add]; omega) b hb r hr

/-- A load from byte `k` on of a block's bytes is local to the thread that owns them. -/
theorem ThreadLocal.load_block {T : Type} [Enc T] {k : Nat} (hk : k + Enc.size T ≤ bs.size) :
    ThreadLocal (up (bytesAt p A S K bs) ⋆ bext b S K) (Zig.load T al (p.add k)) :=
  .of_within (.load (.bytesAt_add hk)) (.sepL (.refl _))

/-- `load_block` at the first byte. -/
theorem ThreadLocal.load_block0 {T : Type} [Enc T] (hk : Enc.size T ≤ bs.size) :
    ThreadLocal (up (bytesAt p A S K bs) ⋆ bext b S K) (Zig.load T al p) := by
  simpa only [Int.natCast_zero, Ptr.add_zero] using
    ThreadLocal.load_block (T := T) (p := p) (A := A) (S := S) (K := K) (b := b) (al := al) (k := 0)
      (by omega : 0 + Enc.size T ≤ bs.size)

/-- `errSetOk_block`'s step is local to the thread that owns the bytes. -/
theorem ThreadLocal.errSetOk_block
    (ha : (A + p.off.toNat + (errUnionOffsets (Enc.size α) (Enc.align α)).1) % Nat.min al 2 = 0)
    (hk : Enc.size (Except ErrName α) ≤ bs.size) (hK : K ≠ .constGlobal) :
    ThreadLocal (up (bytesAt p A S K bs) ⋆ bext b S K) (Zig.errSetOk α al p) := by
  have hf := errCode_fitB hk
  intro m r rF hh hp
  obtain ⟨r₁, r₂, hd, rfl, ⟨⟨_, _, h0, _⟩, _⟩, _⟩ := id hp
  exact ThreadLocal.errSetOk (.of_within (.bytesAt_add hf) (.sepL (.refl _)))
    ((FTotalTriple.storeBytes_bytesAt (by omega) hf ha hK).frame (R := bext b S K)).toPartial m _ rF hh hp

/-- **The load of the union** after `errSetOk` and the payload's store in the same bytes: the payload,
with a finite error domain. -/
theorem FTotalTriple.loadBlock_setOk [LawfulEnc α] {d : ErrorDomain} {y : α} (hpb : p.block = some b)
    (hs : bs.size = Enc.size (Except ErrName α)) (ha : (A + p.off.toNat) % al = 0) :
    FTotalTriple (up (bytesAt p A S K (writeBytes (writeBytes bs
        (errUnionOffsets (Enc.size α) (Enc.align α)).1 (errBytes none))
        (errUnionOffsets (Enc.size α) (Enc.align α)).2 (Enc.encode y))) ⋆ bext b S K)
      (@Zig.load (Except ErrName α) (errorUnionEnc d inferInstance) al p)
      (fun x => ⟪x = .ok y⟫ ⋆ (up (bytesAt p A S K (writeBytes (writeBytes bs
        (errUnionOffsets (Enc.size α) (Enc.align α)).1 (errBytes none))
        (errUnionOffsets (Enc.size α) (Enc.align α)).2 (Enc.encode y))) ⋆ bext b S K)) := by
  have hf := errCode_fitB (Nat.le_of_eq hs.symm)
  have hw := writeBytes_size bs _ (errBytes none) hf
  have hy := LawfulEnc.size_encode y
  have hw' := writeBytes_size (writeBytes bs (errUnionOffsets (Enc.size α) (Enc.align α)).1
    (errBytes none)) (errUnionOffsets (Enc.size α) (Enc.align α)).2 (Enc.encode y) (by
      rw [hw, hy, hs]; exact (errUnion_bounds (Enc.size α) (Enc.align α)).2.1)
  have hd := errUnion_decode_setPayload y (hw.trans hs) (by
    rw [show (errUnionOffsets (Enc.size α) (Enc.align α)).1 + 2 =
      (errUnionOffsets (Enc.size α) (Enc.align α)).1 + (errBytes none).size from rfl,
      extract_writeBytes _ _ _ hf]
    rfl)
  refine @FTotalTriple.loadBlock (Except ErrName α) (errorUnionEnc d inferInstance) p A S K _ b al
    (.ok y) hpb errUnion_size_pos (by rw [hw', hw, hs]; exact Nat.le_refl _) ?_ ha
  have e : ∀ cs : Array Byte, cs.size = Enc.size (Except ErrName α) →
      cs.extract 0 (@Enc.size (Except ErrName α) (errorUnionEnc d inferInstance)) = cs := fun cs h => by
    show cs.extract 0 (Enc.size (Except ErrName α)) = cs
    rw [← h, Array.extract_size]
  rw [e _ (by rw [hw', hw, hs])]
  exact errorUnionEnc_decode hd rfl

end Zig
