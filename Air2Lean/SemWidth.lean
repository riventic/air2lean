import Air2Lean.Sem

/-!
# Certificates at a pointer width below 64 bits

The interpreter has every `usize` index and count in 64 bits (`indexOperand`, `Value.slice`), the generated code in the
target's width (`Ptr.elemOf`, `memsetOf`, … of `ZigLean/Mem/Width.lean`). The two are equal for each width `w ≤ 64`:
an operation on an index of `w` bits is the 64-bit one on the widened index. Each law here is stated once, for every
such width; at `w = 64` it is the identity (`Ptr.elemOf_64`), and the simp set of a certificate has its instance at 32
bits. None of them reads or writes memory in a byte order, so they hold for both.

docs/air-semantics.md §Pointer width.
-/

namespace Air2Lean.Sem

section
variable {w : Nat} {α : Type}

theorem toNat_wide (h : w ≤ 64) (k : BitVec w) : (k.setWidth 64).toNat = k.toNat := BitVec.toNat_setWidth_of_le h

/-! ## Item pointers -/

theorem elemOf_wide (h : w ≤ 64) (p : Zig.Ptr) (size : Nat) (k : BitVec w) :
    p.elemOf size k = p.elem size (k.setWidth 64) := by
  simp only [Zig.Ptr.elemOf, Zig.Ptr.elem, toNat_wide h]

theorem elemSubOf_wide (h : w ≤ 64) (p : Zig.Ptr) (size : Nat) (k : BitVec w) :
    p.elemSubOf size k = p.elemSub size (k.setWidth 64) := by
  simp only [Zig.Ptr.elemSubOf, Zig.Ptr.elemSub, toNat_wide h]

/-- The signed index of a C pointer: the interpreter's is the sign extension of its low `w` bits (`signedIndex`). -/
theorem elemSigned_wide (h : w ≤ 64) (p : Zig.Ptr) (size : Nat) (k : BitVec w) :
    p.elemSigned size (k.signExtend 64) = p.elemSigned size k := by
  simp only [Zig.Ptr.elemSigned, BitVec.toInt_signExtend_of_le h]

theorem elemSubSigned_wide (h : w ≤ 64) (p : Zig.Ptr) (size : Nat) (k : BitVec w) :
    p.elemSubSigned size (k.signExtend 64) = p.elemSubSigned size k := by
  simp only [Zig.Ptr.elemSubSigned, BitVec.toInt_signExtend_of_le h]

/-- A widened index read in its own width again. -/
theorem narrow_wide (h : w ≤ 64) (k : BitVec w) : (k.setWidth 64).setWidth w = k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, toNat_wide h, Nat.mod_eq_of_lt k.isLt]

/-- A constant index of a C pointer below half the address space, which the generated code writes unsigned
(`elemSigned_const` at any width). -/
theorem elemSigned_const_wide (h : w ≤ 64) (p : Zig.Ptr) (size n : Nat) (hn : 2 * n < 2 ^ w) :
    p.elemSigned size (BitVec.ofNat w n) = p.elem size (BitVec.ofNat 64 n) := by
  have hw : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) h
  have hm : (BitVec.ofNat w n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Zig.Ptr.elemSigned, Zig.Ptr.elem, BitVec.toInt_eq_toNat_of_lt (by rw [hm]; exact hn), hm,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : n < 2 ^ w) hw)]

theorem elemSubSigned_const_wide (h : w ≤ 64) (p : Zig.Ptr) (size n : Nat) (hn : 2 * n < 2 ^ w) :
    p.elemSubSigned size (BitVec.ofNat w n) = p.elemSub size (BitVec.ofNat 64 n) := by
  have hw : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) h
  have hm : (BitVec.ofNat w n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Zig.Ptr.elemSubSigned, Zig.Ptr.elemSub, BitVec.toInt_eq_toNat_of_lt (by rw [hm]; exact hn), hm,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : n < 2 ^ w) hw)]

/-! ## Bounds checks and items of a value -/

theorem checkIndex_wide (h : w ≤ 64) (len k : BitVec w) :
    Zig.checkIndex len k = Zig.checkIndex (len.setWidth 64) (k.setWidth 64) := by
  simp only [Zig.checkIndex, toNat_wide h]

theorem checkSentinelIndex_wide (h : w ≤ 64) (len k : BitVec w) :
    Zig.checkSentinelIndex len k = Zig.checkSentinelIndex (len.setWidth 64) (k.setWidth 64) := by
  simp only [Zig.checkSentinelIndex, toNat_wide h]

theorem vindexOf_wide (h : w ≤ 64) {n : Nat} (v : Vector α n) (k : BitVec w) :
    Zig.vindexOf v k = Zig.vindex v (k.setWidth 64) := by
  simp only [Zig.vindexOf, Zig.vindex, toNat_wide h]

/-! ## Bulk memory -/

theorem memsetOf_wide (h : w ≤ 64) {e : Zig.Enc α} (al : Nat) (p : Zig.Ptr) (k : BitVec w) (v : Option α) :
    @Zig.memsetOf α e w al p k v = @Zig.memset α e al p (k.setWidth 64) v := by
  unfold Zig.memsetOf Zig.memset
  rw [toNat_wide h]
  rfl

theorem memmoveOf_wide (h : w ≤ 64) (size da sa : Nat) (d s : Zig.Ptr) (k : BitVec w) :
    Zig.memmoveOf size da sa d s k = Zig.memmove size da sa d s (k.setWidth 64) := by
  unfold Zig.memmoveOf Zig.memmove
  rw [toNat_wide h]

theorem memcpyOf_wide (h : w ≤ 64) (size da sa : Nat) (d s : Zig.Ptr) (k m : BitVec w) :
    Zig.memcpyOf size da sa d s k m = Zig.memcpy size da sa d s (k.setWidth 64) (m.setWidth 64) := by
  have hk : (k ≠ m) = (k.setWidth 64 ≠ m.setWidth 64) := by
    simp only [ne_eq, ← BitVec.toNat_inj, toNat_wide h]
  unfold Zig.memcpyOf Zig.memcpy
  simp only [hk, toNat_wide h, memmoveOf_wide h]

theorem checkCopyLen_wide (h : w ≤ 64) (a b : BitVec w) :
    Zig.checkCopyLen a b = Zig.checkCopyLen (a.setWidth 64) (b.setWidth 64) := by
  simp only [Zig.checkCopyLen, ← BitVec.toNat_inj, toNat_wide h]

/-! ## Slices whose items the caller read -/

theorem readSliceOf_wide (h : w ≤ 64) {_ : Zig.Enc α} (al : Nat) (s : Zig.SliceOf w) :
    Zig.readSliceOf α al s = Zig.readSlice α al ⟨s.ptr, s.len.setWidth 64⟩ := by
  simp only [Zig.readSliceOf, Zig.readSlice, toNat_wide h]

theorem indexOf_wide (h : w ≤ 64) (a : Array α) (k : BitVec w) : Zig.indexOf a k = Zig.index a (k.setWidth 64) := by
  simp only [Zig.indexOf, Zig.index, toNat_wide h]

/-- The length of the items is the length of the slice that they are read from. -/
theorem lenOf_wide {a : Array α} {len : BitVec w} (h : w ≤ 64) (ha : a.size = (len.setWidth 64).toNat) :
    Zig.lenOf w a = len := by
  rw [Zig.lenOf, ha, toNat_wide h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

/-- The width of a literal: `simp` computes the remainder. -/
theorem setWidth_ofNat (w v n : Nat) : (BitVec.ofNat w n).setWidth v = BitVec.ofNat v (n % 2 ^ w) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-! ## The instances of a 32-bit target -/

section
variable {α : Type}

@[air_sem] theorem elemOf_32 (p : Zig.Ptr) (size : Nat) (k : BitVec 32) :
    p.elemOf size k = p.elem size (k.setWidth 64) := elemOf_wide (by decide) p size k
@[air_sem] theorem elemSubOf_32 (p : Zig.Ptr) (size : Nat) (k : BitVec 32) :
    p.elemSubOf size k = p.elemSub size (k.setWidth 64) := elemSubOf_wide (by decide) p size k
@[air_sem] theorem elemSigned_32 (p : Zig.Ptr) (size : Nat) (k : BitVec 32) :
    p.elemSigned size (k.signExtend 64) = p.elemSigned size k := elemSigned_wide (by decide) p size k
@[air_sem] theorem elemSubSigned_32 (p : Zig.Ptr) (size : Nat) (k : BitVec 32) :
    p.elemSubSigned size (k.signExtend 64) = p.elemSubSigned size k := elemSubSigned_wide (by decide) p size k
@[air_sem] theorem narrow_32 (k : BitVec 32) : (k.setWidth 64).setWidth 32 = k := narrow_wide (by decide) k
@[air_sem] theorem elemSigned_const_32 (p : Zig.Ptr) (size n : Nat) (h : n < 2 ^ 31) :
    p.elemSigned size (BitVec.ofNat 32 n) = p.elem size (BitVec.ofNat 64 n) :=
  elemSigned_const_wide (by decide) p size n (by omega)
@[air_sem] theorem elemSubSigned_const_32 (p : Zig.Ptr) (size n : Nat) (h : n < 2 ^ 31) :
    p.elemSubSigned size (BitVec.ofNat 32 n) = p.elemSub size (BitVec.ofNat 64 n) :=
  elemSubSigned_const_wide (by decide) p size n (by omega)
@[air_sem] theorem checkIndex_32 (len k : BitVec 32) :
    Zig.checkIndex len k = Zig.checkIndex (len.setWidth 64) (k.setWidth 64) := checkIndex_wide (by decide) len k
@[air_sem] theorem checkSentinelIndex_32 (len k : BitVec 32) :
    Zig.checkSentinelIndex len k = Zig.checkSentinelIndex (len.setWidth 64) (k.setWidth 64) :=
  checkSentinelIndex_wide (by decide) len k
@[air_sem] theorem vindexOf_32 {n : Nat} (v : Vector α n) (k : BitVec 32) :
    Zig.vindexOf v k = Zig.vindex v (k.setWidth 64) := vindexOf_wide (by decide) v k
@[air_sem] theorem memsetOf_32 {e : Zig.Enc α} (al : Nat) (p : Zig.Ptr) (k : BitVec 32) (v : Option α) :
    @Zig.memsetOf α e 32 al p k v = @Zig.memset α e al p (k.setWidth 64) v := memsetOf_wide (by decide) al p k v
@[air_sem] theorem memmoveOf_32 (size da sa : Nat) (d s : Zig.Ptr) (k : BitVec 32) :
    Zig.memmoveOf size da sa d s k = Zig.memmove size da sa d s (k.setWidth 64) := memmoveOf_wide (by decide) ..
@[air_sem] theorem memcpyOf_32 (size da sa : Nat) (d s : Zig.Ptr) (k m : BitVec 32) :
    Zig.memcpyOf size da sa d s k m = Zig.memcpy size da sa d s (k.setWidth 64) (m.setWidth 64) :=
  memcpyOf_wide (by decide) ..
@[air_sem] theorem checkCopyLen_32 (a b : BitVec 32) :
    Zig.checkCopyLen a b = Zig.checkCopyLen (a.setWidth 64) (b.setWidth 64) := checkCopyLen_wide (by decide) a b

/-- A literal index or count. -/
@[air_sem] theorem wide_ofNat (n : Nat) : (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 (n % 2 ^ 32) :=
  setWidth_ofNat 32 64 n
/-- A literal index of a C pointer (`signedIndex`). -/
@[air_sem] theorem narrow_ofNat (n : Nat) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 (n % 2 ^ 64) :=
  setWidth_ofNat 64 32 n

end

/-- A `usize` of a 32-bit target is no 64-bit integer: the first test of the interpreter's `slice_len`. -/
@[air_sem] theorem usize32_ne : ((false, 32) == (false, 64)) = false := rfl
@[air_sem] theorem some_usize32_ne : (some (false, 32) == some (false, 64)) = false := rfl

/-! ## Slices of a 32-bit target

A `Zig.Slice32` of the generated code is `wideSlice` of it in the interpreter, whose length is always a `u32`
(`sliceFits`). -/

/-- The slice of a 32-bit target that a value holds, the inverse of `Value.slice (wideSlice s)`. -/
def Value.toSlice32 (v : Value) : Zig.Slice32 := ⟨v.toSlice.ptr, v.toSlice.len.setWidth 32⟩

@[air_sem] theorem wideSlice_ptr (s : Zig.Slice32) : (wideSlice s).ptr = s.ptr := rfl
@[air_sem] theorem wideSlice_len (s : Zig.Slice32) : (wideSlice s).len = s.len.setWidth 64 := rfl
@[air_sem] theorem wideSlice_mk (p : Zig.Ptr) (n : BitVec 32) : wideSlice ⟨p, n⟩ = ⟨p, n.setWidth 64⟩ := rfl
@[air_sem] theorem toSlice32_slice (s : Zig.Slice) : (Value.slice s).toSlice32 = ⟨s.ptr, s.len.setWidth 32⟩ := rfl
/-- Decoding undoes the encoding. Before `toSlice32_slice`, which would leave a pair of the two parts. -/
@[air_sem high] theorem toSlice32_wide (s : Zig.Slice32) : (Value.slice (wideSlice s)).toSlice32 = s := by
  rw [toSlice32_slice, wideSlice_len, narrow_32]; rfl

/-- The length of a slice of a 32-bit target is a `u32`: what `sliceFits` asks. -/
@[air_sem] theorem wide_fits (k : BitVec 32) : ((k.setWidth 64).toNat < 4294967296) = True :=
  eq_true (toNat_wide (by decide) k ▸ k.isLt)
/-- The same of the slice. `↓`: as a premise (`typed_<d>_ok`) the test needs a proof about `wideSlice s` itself, and
after `wideSlice_len`, a step without a proof, `simp` would have one about the widened length. -/
@[air_sem ↓] theorem wideSlice_fits (s : Zig.Slice32) : ((wideSlice s).len.toNat < 4294967296) = True :=
  wide_fits s.len
theorem toNat_wide32 (k : BitVec 32) : (k.setWidth 64).toNat = k.toNat := toNat_wide (by decide) k

@[air_sem] theorem optIsSome_ofOptSlice32 (o : Option Zig.Slice32) :
    (Value.ofOpt (fun s => .slice (wideSlice s)) o).optIsSome true = Zig.optPtrIsSome (o.map (·.ptr)) := by
  cases o <;> rfl

@[air_sem] theorem readSliceOf_32 {α : Type} {_ : Zig.Enc α} (al : Nat) (s : Zig.Slice32) :
    Zig.readSliceOf α al s = Zig.readSlice α al (wideSlice s) := readSliceOf_wide (by decide) al s
@[air_sem] theorem indexOf_32 {α : Type} (a : Array α) (k : BitVec 32) :
    Zig.indexOf a k = Zig.index a (k.setWidth 64) := indexOf_wide (by decide) a k
/-- The length of a pure function's array argument (`len_of_size`). -/
theorem lenOf_of_size {α : Type} {a : Array α} {s : Zig.Slice32} (h : a.size = (wideSlice s).len.toNat) :
    Zig.lenOf 32 a = s.len := lenOf_wide (by decide) h

/-- A slice argument of a 32-bit target: its length is a `u32`. -/
theorem valOk_slice32 {f : Func} {n : Nat} {t u : TyId} {c : Bool} {v : Value} (h : valOkIn f (n + 1) t v = true)
    (ht : f.types[t]? = some (.ptr "slice" c u)) (hw : f.dialect.ptrBytes = 4) :
    v = .slice (wideSlice v.toSlice32) := by
  simp only [valOkIn, ht, Bool.and_eq_true] at h
  have hv := valOk_slice h.2
  rw [hv] at h ⊢
  have hl : v.toSlice.len.toNat < 2 ^ 32 := by simpa [sliceFits, hw] using h.1
  rw [toSlice32_slice, wideSlice_mk]
  refine congrArg Value.slice ?_
  cases hs : v.toSlice with
  | mk p l =>
    rw [hs] at hl
    refine congrArg (Zig.Slice.mk p) (BitVec.eq_of_toNat_eq ?_)
    rw [toNat_wide32, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hl]

end Air2Lean.Sem
