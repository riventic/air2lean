import ZigLean.Sep.Alloc.Region
import ZigLean.Sep.Mem.Try

/-!
# An error union in memory that an allocator granted (L04)

`Allocator.create(E!T)` hands out plain bytes and the program stores a union there: the grant
stays a region with the labels its token names (`FAllocInv.granted`, `Alloc/Region.lean`), whose
bytes are the store's (`regionStoreEnc0`). The rules here are the pointer-form `try` operations
on such a region, as the rules of `Mem/Try.lean` are on an owned `pts`: the bytes stay as they
are, so `destroy` gives the same grant back. They are stated for every payload type, every
declared error domain and every size of the region.

* `finiteTryPayloadPtr_stored`, `finiteErrCodeAt_stored`: the payload pointer or the error of the
  union that was stored;
* `errPayload_load_stored`, `errPayload_store_stored`: the payload read and written through that
  pointer; after a write the region holds the new union, so another pointer to it sees it;
* `loadDiscard_regionIn`: the unused load of the whole union that Zig 0.17.1 emits before it;
  `loadDiscard_bytesAt`: the same of owned bytes without a region.

Proof-only: not reachable from `ZigLean.lean`.
-/

namespace Zig

open FAssn

section

variable {α : Type} [Enc α] {p : Ptr} {A S : Nat} {K : BlockKind} {a al : Nat} {bs : Array Byte}
  {d d' : ErrorDomain} {w : Except ErrName α}

/-- Owned region bytes are readable. -/
theorem ReadAt.regionIn (hpos : 0 < bs.size) : ReadAt p a bs (up (Zig.regionIn p A S K a bs)) :=
  fun m r rF hh ⟨⟨hA, _, hb⟩, hk, hg⟩ => ReadAt.bytesAt hA hpos m r rF hh ⟨hb, hk, hg⟩

/-- Bytes with a union stored at their start decode to it. -/
theorem errUnion_decode_stored [LawfulEnc α] (hdom : (errTagOf w).all d.names.contains = true)
    (hfit : Enc.size (Except ErrName α) ≤ bs.size) :
    Enc.decode ((writeBytes bs 0 ((errorUnionEnc d inferInstance).encode w)).extract 0
      (Enc.size (Except ErrName α))) = pure w := by
  have hw := LawfulEnc.size_encode w
  rw [errorUnionEnc_encode hdom]
  have e := extract_writeBytes bs 0 (Enc.encode w) (by omega)
  rw [hw, Nat.zero_add] at e
  rw [e]; exact LawfulEnc.decode_encode w

/-- A payload written into the bytes of a stored `.ok x` gives those of a stored `.ok y`. -/
theorem errUnion_write_stored [LawfulEnc α] {x y : α}
    (hfit : Enc.size (Except ErrName α) ≤ bs.size) :
    writeBytes (writeBytes bs 0 ((errorUnionEnc d inferInstance).encode
        (Except.ok x : Except ErrName α))) (errUnionOffsets (Enc.size α) (Enc.align α)).2
        (Enc.encode y) =
      writeBytes bs 0 ((errorUnionEnc d inferInstance).encode (Except.ok y : Except ErrName α)) := by
  obtain ⟨h1, h2, -⟩ := errUnion_bounds (Enc.size α) (Enc.align α)
  have hN : Enc.size (Except ErrName α) = errUnionSize (Enc.size α) (Enc.align α) := rfl
  have hx := LawfulEnc.size_encode x
  have hy := LawfulEnc.size_encode y
  have hE : ∀ z : α, ((errorUnionEnc d inferInstance).encode (Except.ok z : Except ErrName α)) =
      writeBytes (writeBytes (Array.replicate (errUnionSize (Enc.size α) (Enc.align α)) .undef)
        (errUnionOffsets (Enc.size α) (Enc.align α)).1 (errBytes none))
        (errUnionOffsets (Enc.size α) (Enc.align α)).2 (Enc.encode z) := fun _ => rfl
  have hc : (errBytes none).size = 2 := rfl
  have hB : (writeBytes (Array.replicate (errUnionSize (Enc.size α) (Enc.align α)) Byte.undef)
      (errUnionOffsets (Enc.size α) (Enc.align α)).1 (errBytes none)).size =
        errUnionSize (Enc.size α) (Enc.align α) := by
    rw [writeBytes_size _ _ _ (by rw [Array.size_replicate]; omega), Array.size_replicate]
  rw [hE, hE]
  generalize writeBytes (Array.replicate _ _) _ (errBytes none) = B at hB ⊢
  have sx := writeBytes_size B (errUnionOffsets (Enc.size α) (Enc.align α)).2 (Enc.encode x)
    (by omega)
  have sy := writeBytes_size B (errUnionOffsets (Enc.size α) (Enc.align α)).2 (Enc.encode y)
    (by omega)
  have s0 := writeBytes_size bs 0 (writeBytes B (errUnionOffsets (Enc.size α) (Enc.align α)).2
    (Enc.encode x)) (by omega)
  apply Array.ext_getElem?
  intro i
  rw [writeBytes_getElem? _ _ (Enc.encode y) (by rw [s0]; omega),
    writeBytes_getElem? bs 0 _ (by rw [sx]; omega), writeBytes_getElem? bs 0 _ (by rw [sy]; omega),
    writeBytes_getElem? B _ (Enc.encode x) (by omega),
    writeBytes_getElem? B _ (Enc.encode y) (by omega), sx, sy, hx, hy]
  simp only [Nat.sub_zero, Nat.zero_le, true_and, Nat.zero_add]
  split
  · rw [if_pos (by omega)]
  · rfl

/-- The error code of a stored union, readable where its region is owned. -/
theorem errCode_stored [LawfulEnc α] (hdom : (errTagOf w).all d.names.contains = true)
    (hfit : Enc.size (Except ErrName α) ≤ bs.size) (hal : Nat.min al 2 ∣ a)
    (heo : Nat.min al 2 ∣ (errUnionOffsets (Enc.size α) (Enc.align α)).1) :
    ∃ tb : Array Byte, tb.size = 2 ∧ errOfBytes tb = pure (errTagOf w) ∧
      ReadAt (p.add (errUnionOffsets (Enc.size α) (Enc.align α)).1) (Nat.min al 2) tb
        (up (Zig.regionIn p A S K a
          (writeBytes bs 0 ((errorUnionEnc d inferInstance).encode w)))) := by
  have hb := (errUnion_bounds (Enc.size α) (Enc.align α)).1
  have hN : Enc.size (Except ErrName α) = errUnionSize (Enc.size α) (Enc.align α) := rfl
  have hs : (writeBytes bs 0 ((errorUnionEnc d inferInstance).encode w)).size = bs.size :=
    writeBytes_size _ _ _ (by rw [errorUnionEnc_size_encode]; omega)
  have hc := (errUnion_decode_tag (errUnion_decode_stored hdom hfit)).1
  rw [extract_extract_prefix (by omega)] at hc
  exact ⟨_, by simp only [Array.size_extract]; omega, hc,
    (ReadAt.regionIn (by omega)).shift hal heo (by omega)⟩

namespace FTotalTriple

/-- **Pointer-form `try`** on a union stored in a region: its payload pointer or its error. -/
@[fsym] theorem finiteTryPayloadPtr_stored [LawfulEnc α]
    (hdom : (errTagOf w).all d.names.contains = true)
    (hdom' : (errTagOf w).all d'.names.contains = true)
    (hfit : Enc.size (Except ErrName α) ≤ bs.size) (hal : Nat.min al 2 ∣ a)
    (heo : Nat.min al 2 ∣ (errUnionOffsets (Enc.size α) (Enc.align α)).1) :
    FTotalTriple
      (up (regionIn p A S K a (writeBytes bs 0 ((errorUnionEnc d inferInstance).encode w))))
      (Zig.finiteTryPayloadPtr d' α al p)
      (fun r => ⟪r = tryView α p w⟫ ⋆
        up (regionIn p A S K a (writeBytes bs 0 ((errorUnionEnc d inferInstance).encode w)))) := by
  obtain ⟨tb, hs, ht, hr⟩ := errCode_stored (p := p) (A := A) (S := S) (K := K) hdom hfit hal heo
  have t := finiteTryPayloadPtr_of hr hs ht hdom'
  cases w <;> exact t

/-- **The error** of a union stored in a region that holds one. -/
@[fsym] theorem finiteErrCodeAt_stored [LawfulEnc α] {e : ErrName}
    (hdom : d.names.contains e = true) (hdom' : d'.names.contains e = true)
    (hfit : Enc.size (Except ErrName α) ≤ bs.size) (hal : Nat.min al 2 ∣ a)
    (heo : Nat.min al 2 ∣ (errUnionOffsets (Enc.size α) (Enc.align α)).1) :
    FTotalTriple
      (up (regionIn p A S K a (writeBytes bs 0
        ((errorUnionEnc d inferInstance).encode (Except.error e : Except ErrName α)))))
      (Zig.finiteErrCodeAt d' α al p)
      (fun r => ⟪r = e⟫ ⋆ up (regionIn p A S K a (writeBytes bs 0
        ((errorUnionEnc d inferInstance).encode (Except.error e : Except ErrName α))))) := by
  obtain ⟨tb, hs, ht, hr⟩ := errCode_stored (p := p) (A := A) (S := S) (K := K)
    (w := (Except.error e : Except ErrName α)) (d := d)
    (by simpa only [errTagOf, Option.all_some] using hdom) hfit hal heo
  exact finiteErrCodeAt_of hr hs ht hdom'

/-- **The payload** of a union stored in a region, read through its payload pointer. -/
@[fsym] theorem errPayload_load_stored [LawfulEnc α] {x : α} {b : Nat} (hn : 0 < Enc.size α)
    (hfit : Enc.size (Except ErrName α) ≤ bs.size) (hb : b ∣ a)
    (hpo : b ∣ (errUnionOffsets (Enc.size α) (Enc.align α)).2) :
    FTotalTriple
      (up (regionIn p A S K a (writeBytes bs 0
        ((errorUnionEnc d inferInstance).encode (Except.ok x : Except ErrName α)))))
      (Zig.load α b (errPayloadPtr α p))
      (fun r => ⟪r = x⟫ ⋆ up (regionIn p A S K a (writeBytes bs 0
        ((errorUnionEnc d inferInstance).encode (Except.ok x : Except ErrName α))))) := by
  have hB := (errUnion_bounds (Enc.size α) (Enc.align α)).2.1
  have hN : Enc.size (Except ErrName α) = errUnionSize (Enc.size α) (Enc.align α) := rfl
  have hs : (writeBytes bs 0
      ((errorUnionEnc d inferInstance).encode (Except.ok x : Except ErrName α))).size = bs.size :=
    writeBytes_size _ _ _ (by rw [errorUnionEnc_size_encode]; omega)
  have hx := (errUnion_decode_ok
    (errUnion_decode_stored (d := d) (w := (Except.ok x : Except ErrName α)) rfl hfit)).2
  rw [extract_extract_prefix (by omega)] at hx
  exact region_of fun hA _ => load_bytesAt hn (by omega) (mod_add_dvd hA hb hpo) hx

/-- **A payload write** through the payload pointer of a union stored in a region: the region holds
the union of the written value. -/
@[fsym] theorem errPayload_store_stored [LawfulEnc α] {x : α} (y : α) {b : Nat}
    (hn : 0 < Enc.size α) (hfit : Enc.size (Except ErrName α) ≤ bs.size) (hb : b ∣ a)
    (hpo : b ∣ (errUnionOffsets (Enc.size α) (Enc.align α)).2) :
    FTotalTriple
      (up (regionIn p A S K a (writeBytes bs 0
        ((errorUnionEnc d inferInstance).encode (Except.ok x : Except ErrName α)))))
      (Zig.store b (errPayloadPtr α p) y)
      (fun _ => up (regionIn p A S K a (writeBytes bs 0
        ((errorUnionEnc d inferInstance).encode (Except.ok y : Except ErrName α))))) := by
  have hB := (errUnion_bounds (Enc.size α) (Enc.align α)).2.1
  have hN : Enc.size (Except ErrName α) = errUnionSize (Enc.size α) (Enc.align α) := rfl
  have hs : (writeBytes bs 0
      ((errorUnionEnc d inferInstance).encode (Except.ok x : Except ErrName α))).size = bs.size :=
    writeBytes_size _ _ _ (by rw [errorUnionEnc_size_encode]; omega)
  rw [← errUnion_write_stored (x := x) (y := y) hfit]
  exact region_of' fun hA hK => store_bytesAt y (by rw [LawfulEnc.size_encode]; exact hn)
    (by rw [LawfulEnc.size_encode]; omega) (mod_add_dvd hA hb hpo) hK

/-- **An unused load** of the first `n` bytes of a region. -/
@[fsym] theorem loadDiscard_regionIn {n : Nat} (hn : 0 < n) (hfit : n ≤ bs.size) (hb : al ∣ a) :
    FTotalTriple (up (regionIn p A S K a bs)) (Zig.loadDiscardBytes n al p)
      (fun _ => up (regionIn p A S K a bs)) := by
  have h := (ReadAt.regionIn (p := p) (A := A) (S := S) (K := K) (a := a) (bs := bs)
    (by omega)).shift (o := 0) (n := n) hb (Nat.dvd_zero _) (by omega)
  simp only [Int.natCast_zero, Ptr.add_zero, Nat.zero_add] at h
  exact loadDiscard_of h hn (by simp only [Array.size_extract]; omega)

/-- **An unused load** of `n` bytes at `p`, in owned bytes at `q` (Zig 0.14.1 and 0.15.2 load a whole
array for its `len`). -/
@[fsym] theorem loadDiscard_bytesAt {q : Ptr} {n : Nat} (hpb : p.block = q.block)
    (hpo : q.off ≤ p.off) (hn : 0 < n) (hfit : (p.off - q.off).toNat + n ≤ bs.size)
    (ha : (A + q.off.toNat + (p.off - q.off).toNat) % al = 0) :
    FTotalTriple (up (bytesAt q A S K bs)) (Zig.loadDiscardBytes n al p)
      (fun _ => up (bytesAt q A S K bs)) := by
  have h := ReadAt.bytesAt_part (S := S) (K := K) ha hn hfit
  rw [Int.toNat_of_nonneg (by omega), ← Auto.ptr_eq_add_off_sub hpb] at h
  exact loadDiscard_of h hn (by simp only [Array.size_extract]; omega)

end FTotalTriple

/-! ## In a thread

The locality of these reads, per view of the union as in `Mem/Try.lean`: the region owns the bytes
that each reads. The payload's load and store have the region's (`OwnsPtr.regionIn_in`). -/

/-- The error code's bytes of a union at the start of a region. -/
theorem OwnsPtr.errCode_regionIn (hfit : Enc.size (Except ErrName α) ≤ bs.size) :
    OwnsPtr (up (regionIn p A S K a bs))
      (p.add (errUnionOffsets (Enc.size α) (Enc.align α)).1) 2 := by
  have hb := (errUnion_bounds (Enc.size α) (Enc.align α)).1
  have hN : Enc.size (Except ErrName α) = errUnionSize (Enc.size α) (Enc.align α) := rfl
  intro b hpb r h
  have h0 : 0 ≤ p.off := by obtain ⟨⟨-, -, ⟨_, -, h0, -⟩⟩, -⟩ := h; exact h0
  have h1 : p.off ≤ (p.add (errUnionOffsets (Enc.size α) (Enc.align α)).1).off := by
    simp only [Ptr.add]; omega
  have h2 : (p.add (errUnionOffsets (Enc.size α) (Enc.align α)).1).off.toNat + 2 ≤
      p.off.toNat + bs.size := by simp only [Ptr.add]; omega
  exact OwnsPtr.regionIn_in (p := p) (q := p.add (errUnionOffsets (Enc.size α) (Enc.align α)).1)
    rfl h1 h2 b hpb r h

@[fsym_provider] theorem ThreadLocal.loadDiscardBytes_regionIn {n : Nat} (hn : n ≤ bs.size) :
    ThreadLocal (up (regionIn p A S K a bs)) (Zig.loadDiscardBytes n al p) :=
  ThreadLocal.loadDiscardBytes (.of_owns (OwnsPtr.regionIn_in rfl (Int.le_refl _) (by omega)))

@[fsym_provider] theorem ThreadLocal.loadDiscardBytes_bytesAt {q : Ptr} {n : Nat}
    (hpb : p.block = q.block) (hpo : q.off ≤ p.off)
    (hfit : (p.off - q.off).toNat + n ≤ bs.size) :
    ThreadLocal (up (bytesAt q A S K bs)) (Zig.loadDiscardBytes n al p) :=
  ThreadLocal.loadDiscardBytes (.of_owns (OwnsPtr.bytesAt_in hpb hpo (by omega)))

@[fsym_provider] theorem ThreadLocal.finiteTryPayloadPtr_regionIn
    (hfit : Enc.size (Except ErrName α) ≤ bs.size) :
    ThreadLocal (up (regionIn p A S K a bs)) (Zig.finiteTryPayloadPtr d α al p) :=
  ThreadLocal.finiteTryPayloadPtr (.of_owns (OwnsPtr.errCode_regionIn hfit))

@[fsym_provider] theorem ThreadLocal.finiteErrCodeAt_regionIn
    (hfit : Enc.size (Except ErrName α) ≤ bs.size) :
    ThreadLocal (up (regionIn p A S K a bs)) (Zig.finiteErrCodeAt d α al p) :=
  ThreadLocal.finiteErrCodeAt (.of_owns (OwnsPtr.errCode_regionIn hfit))

end

end Zig
