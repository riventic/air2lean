import ZigLean.EndianLemmas

/-!
# Element-stride vectors in memory

The backends that do not bit-pack a vector's lanes (`ZigLean/Vec.lean`'s `Vec.packedEnc` is the
LLVM backend's layout) keep each integer or float lane at its ABI stride, as the array `[n]T`
does, and pad the vector to its alignment (Zig's `Type.abiSize`/`abiAlignment`):

* `stage2_x86_64`: the alignment is 16, or 32 above 16 bytes with AVX and 64 above 32 bytes with
  AVX-512 (`x86VecAlign` at the CPU's `X86VecCpu`), and the size is the lanes' `n * @sizeOf(T)`
  bytes rounded up to it (`x86VecSize`). A `bool` vector is bit-packed there too: `⌈n / 8⌉` bytes
  at a power-of-two alignment up to 64 lanes (`x86BoolVecAlign`, `x86BoolVecSize`; the LLVM
  layout `boolVecLayout` at every CPU, `x86BoolVec_eq`), 16-byte aligned above, 32 above 128
  lanes with AVX (AVX2 in Zig 0.14.1) and 64 above 256 lanes with AVX-512;
* `stage2_c`: the array's size and alignment (`arrayVecAlign`, `VecStride.array_size`), a `bool`
  lane a byte of its own (`Enc Bool`; `Vec.arrayBoolEnc_lawful`).

`Vec.stridedEnc n align` is that encoding for any lane encoding `Enc α` and any alignment: the
image of the array of the lanes, then undefined padding bytes up to the alignment (`x86VecSize`
is its size at `x86VecAlign` by definition). `VecStride` names the two rules (`VecStride.align`,
`VecStride.size`). The definitions are in `ZigLean/Vec.lean`, where
`Emit.lean` finds them (`Vec.stridedEnc`, and `Vec.x86BoolEnc`, a `bool` vector's bit-packed
image at `x86BoolVecSize`, `Vec.packedEncAt`); this file has the proofs.

* `Vec.packedEncAt_lawful`, `Vec.x86BoolEnc_lawful`: a bit-packed vector reads back as stored at
  every size that holds its bits, so a `bool` vector of the self-hosted backend at every lane
  count;

* `Vec.stridedEnc_size_encode`, `Vec.stridedEnc_decode_encode`, `Vec.stridedEnc_lawful`: a vector
  has an image of exactly its size, and reads back as stored whenever its lanes do
  (`ZigLean/ReprCast.lean`'s `vector_decode_encode_of`; a float vector without a NaN lane:
  `Vec.stridedEnc_float_decode_encode`);
* `Vec.stridedEnc_cell`: the bytes at `[i * s, (i + 1) * s)` are lane `i`'s (`s` the lane size),
  so a load of the lane type at that offset reads lane `i`;
* `Vec.stridedEnc_set`: a store of the lane's bytes at offset `i * s` leaves the image of
  `v.set i x`: it replaces lane `i` and no other byte (`Vec.set_lane_ne`).

Evidence: `tests/roadmap/vector-layouts/probe_strided.zig` (the stock compilers of Zig
0.14.1–0.17.1, `-fno-llvm`, x86_64-linux, at the baseline CPU, `sandybridge`, `x86_64_v3` and
`x86_64_v4`; with `-ofmt=c`, the C backend) against `ModelStrided.lean`
(`docs/vector-proofs.md` §Element-stride layout). The translator uses these encodings for a
profile of the self-hosted x86_64 backend and of the C backend on x86_64-linux in Debug and
ReleaseSafe (`Dialect.stridedVectorLanes`): `tests/roadmap/vector-layouts/strided_mem.zig`,
`c_mem.zig`.
-/

namespace Zig

/-! ## Layout -/

/-- Up to 64 lanes, a `bool` vector has the LLVM backend's size and alignment. -/
theorem x86BoolVec_eq (cpu : X86VecCpu) {n : Nat} (h0 : 0 < n) (h : n ≤ 64) :
    x86BoolVecSize cpu n = boolVecLayout n ∧ x86BoolVecAlign cpu n = boolVecLayout n := by
  have hcpu : x86BoolVecAlign cpu n = x86BoolVecAlign {} n := by
    have h1 : ¬ 256 < n := by omega
    have h2 : ¬ 128 < n := by omega
    simp [x86BoolVecAlign, h1, h2]
  have key : ∀ k < 65, 0 < k →
      x86BoolVecSize {} k = boolVecLayout k ∧ x86BoolVecAlign {} k = boolVecLayout k := by decide
  simp only [x86BoolVecSize, hcpu]
  exact key n (by omega) h0

/-- The self-hosted x86_64 backend's size of an integer or float vector. -/
theorem VecStride.x86_size (cpu : X86VecCpu) (n s a : Nat) :
    (VecStride.x86 cpu).size n s a = x86VecSize cpu n s := rfl

/-- The C backend's vector is the array `[n]T`: `n * @sizeOf(T)` bytes, whenever the lane's
alignment divides its size (every Zig type's does), so no padding follows the lanes. -/
theorem VecStride.array_size (n s a : Nat) (h : a ∣ s) : VecStride.array.size n s a = n * s := by
  have hd : a ∣ n * s := Nat.dvd_trans h (Nat.dvd_mul_left s n)
  simp only [VecStride.size, VecStride.align, arrayVecAlign]
  split
  · subst_vars
    simp [alignUp]
  · unfold alignUp
    split
    · rfl
    · rename_i ha
      obtain ⟨k, hk⟩ := hd
      have ha' : 0 < a := Nat.pos_of_ne_zero ha
      rw [hk, show a * k + a - 1 = a * k + (a - 1) by omega, Nat.mul_add_div ha',
        Nat.div_eq_of_lt (by omega), Nat.add_zero, Nat.mul_comm]

/-- The LLVM layout is `Vec.packedEncAt` at `packedVecLayout`. -/
theorem Vec.packedEnc_eq_packedEncAt {α : Type} (n w : Nat) (toBits : α → BitVec w)
    (ofBits : BitVec w → α) :
    Vec.packedEnc n w toBits ofBits =
      Vec.packedEncAt n w (packedVecLayout n w) (packedVecLayout n w) toBits ofBits := rfl

/-- The bit-packed encoding round-trips at every size that holds the lanes' bits, whenever a
lane's bits do (`ofBits ∘ toBits = id`). -/
theorem Vec.packedEncAt_lawful {α : Type} (n w size align : Nat) (toBits : α → BitVec w)
    (ofBits : BitVec w → α) (h : ∀ x, ofBits (toBits x) = x) (hsize : (n * w + 7) / 8 ≤ size) :
    @LawfulEnc (Vec α n) (Vec.packedEncAt n w size align toBits ofBits) := by
  letI := Vec.packedEncAt n w size align toBits ofBits
  refine ⟨fun v => ?_, fun v => ?_⟩
  · simp [Enc.encode, Enc.size, padTo, intBytes]
    omega
  · have hb : (intBytes (v.packBits w toBits)).size = (n * w + 7) / 8 := by simp [intBytes]
    have hx := intOfBytes_of_extract (v.packBits w toBits)
      (bs := padTo size (intBytes (v.packBits w toBits)))
      (by rw [← hb]; simp [padTo])
    simp only [Enc.decode, Enc.encode, hx, bind, ExceptT.bind, pure, ExceptT.pure, ExceptT.mk,
      ExceptT.bindCont, Option.bind_some]
    congr
    rcases v with ⟨lanes⟩
    congr 1
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn, Vec.packBits_toNat]
    rw [laneOf_packLanes _ _ (by simpa using hi)]
    simp [h]

/-- A `bool` vector of the self-hosted x86_64 backend reads back as stored, at every lane count. -/
theorem Vec.x86BoolEnc_lawful (n align : Nat) :
    @LawfulEnc (Vec Bool n) (Vec.x86BoolEnc n align) :=
  Vec.packedEncAt_lawful n 1 _ _ boolBit (· == 1#1) (fun b => by cases b <;> rfl) (by
    simp only [Nat.mul_one]
    exact le_alignUp _ _)

/-- At the backend's alignment, the encoding has the backend's size. -/
theorem Vec.x86BoolEnc_size (cpu : X86VecCpu) (n : Nat) :
    (Vec.x86BoolEnc n (x86BoolVecAlign cpu n)).size = x86BoolVecSize cpu n := rfl

/-! ## Encoding -/

private theorem flatten_set {s : Nat} :
    ∀ (l : List (List Byte)) (i : Nat) (a : List Byte), (∀ b ∈ l, b.length = s) → i < l.length →
      (l.set i a).flatten = l.flatten.take (i * s) ++ a ++ l.flatten.drop ((i + 1) * s)
  | [], _, _, _, hi => by simp at hi
  | b :: t, 0, a, h, _ => by
    have hb := h b (by simp)
    simp [List.flatten_cons, ← hb]
  | b :: t, i + 1, a, h, hi => by
    have hb := h b (by simp)
    have ih := flatten_set t i a (fun c hc => h c (by simp [hc])) (by simpa using hi)
    have ht : List.take ((i + 1) * s) (b ++ t.flatten) = b ++ List.take (i * s) t.flatten := by
      rw [show (i + 1) * s = b.length + i * s by rw [hb, Nat.succ_mul]; omega,
        List.take_length_add_append]
    have hd : List.drop ((i + 1 + 1) * s) (b ++ t.flatten) = List.drop ((i + 1) * s) t.flatten := by
      rw [show (i + 1 + 1) * s = b.length + (i + 1) * s by rw [hb, Nat.succ_mul (i + 1)]; omega,
        List.drop_length_add_append]
    simp only [List.set_cons_succ, List.flatten_cons, ih, ht, hd, List.append_assoc]

private theorem extract_padTo_size (size : Nat) (a : Array Byte) :
    (padTo size a).extract 0 a.size = a := by
  simp [padTo]

section
variable {α : Type} [Enc α] {n : Nat}

/-- The image has exactly the encoding's size. -/
theorem Vec.stridedEnc_size_encode (align : Nat) (v : Vec α n)
    (hs : ∀ x ∈ v.lanes.toArray, (Enc.encode x).size = Enc.size α) :
    ((Vec.stridedEnc n align).encode v).size = (Vec.stridedEnc (α := α) n align).size := by
  show (padTo (alignUp (n * Enc.size α) align) (Enc.encode v.lanes)).size = alignUp _ _
  have := vector_size_encode_of v.lanes hs
  have := le_alignUp (n * Enc.size α) align
  simp only [padTo, Array.size_append, Array.size_replicate]
  omega

/-- A vector reads back as stored when each of its lanes does. -/
theorem Vec.stridedEnc_decode_encode (align : Nat) (v : Vec α n)
    (hs : ∀ x ∈ v.lanes.toArray, (Enc.encode x).size = Enc.size α)
    (hd : ∀ x ∈ v.lanes.toArray, (Enc.decode (Enc.encode x) : Result α) = pure x) :
    (Vec.stridedEnc n align).decode ((Vec.stridedEnc n align).encode v) = pure v := by
  show (do
    let lanes ← (Enc.decode ((padTo (alignUp (n * Enc.size α) align)
      (Enc.encode v.lanes)).extract 0 (n * Enc.size α)) : Result (Vector α n))
    pure (⟨lanes⟩ : Vec α n)) = pure v
  rw [← vector_size_encode_of v.lanes hs, extract_padTo_size, vector_decode_encode_of v.lanes hs hd]
  rfl

/-- The element-stride encoding of lawful lanes is lawful. -/
theorem Vec.stridedEnc_lawful [LawfulEnc α] (n align : Nat) :
    @LawfulEnc (Vec α n) (Vec.stridedEnc n align) :=
  letI := Vec.stridedEnc (α := α) n align
  ⟨fun v => Vec.stridedEnc_size_encode align v fun x _ => LawfulEnc.size_encode x,
    fun v => Vec.stridedEnc_decode_encode align v (fun x _ => LawfulEnc.size_encode x)
      fun x _ => LawfulEnc.decode_encode x⟩

/-- Lane `i`'s cell of the image, the bytes at `[i * s, (i + 1) * s)`, is the lane's image. -/
theorem Vec.stridedEnc_cell (align : Nat) (v : Vec α n)
    (hs : ∀ x ∈ v.lanes.toArray, (Enc.encode x).size = Enc.size α) (i : Nat) (hi : i < n) :
    ((Vec.stridedEnc n align).encode v).extract (i * Enc.size α) ((i + 1) * Enc.size α) =
      Enc.encode v.lanes[i] := by
  show (padTo (alignUp (n * Enc.size α) align) (Enc.encode v.lanes)).extract _ _ = _
  generalize alignUp (n * Enc.size α) align = size
  have hsize := vector_size_encode_of v.lanes hs
  have hle : (i + 1) * Enc.size α ≤ (Enc.encode v.lanes).size := by
    rw [hsize]; exact Nat.mul_le_mul_right _ hi
  have hchunk := flatten_chunk (s := Enc.size α) (v.lanes.toArray.map Enc.encode) i (by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Array.mem_map.1 ha
    exact hs x hx) (by simpa using hi)
  have hpre : (padTo size (Enc.encode v.lanes)).extract (i * Enc.size α) ((i + 1) * Enc.size α) =
      (Enc.encode v.lanes).extract (i * Enc.size α) ((i + 1) * Enc.size α) := by
    apply Array.ext'
    simp only [padTo, Array.toList_extract, Array.toList_append, List.extract_eq_take_drop]
    rw [List.drop_append_of_le_length (by simp; rw [Nat.succ_mul] at hle; omega),
      List.take_append_of_le_length (by simp; rw [Nat.succ_mul] at hle ⊢; omega)]
  rw [hpre]
  show (v.lanes.toArray.map Enc.encode).flatten.extract _ _ = _
  simpa using hchunk

/-- A store of lane `i`'s bytes at its cell (offset `i * s`) leaves the image of `v.set i x`:
the store replaces lane `i` and no other byte. -/
theorem Vec.stridedEnc_set (align : Nat) (v : Vec α n)
    (i : Fin n) (x : α) (hs : ∀ y ∈ v.lanes.toArray, (Enc.encode y).size = Enc.size α)
    (hx : (Enc.encode x).size = Enc.size α) :
    (Vec.stridedEnc n align).encode (v.set i x) =
      writeBytes ((Vec.stridedEnc n align).encode v) (i * Enc.size α) (Enc.encode x) := by
  have hs' : ∀ y ∈ (v.set i x).lanes.toArray, (Enc.encode y).size = Enc.size α := by
    intro y hy
    simp only [Vec.set, Vector.toArray_set] at hy
    rcases Array.mem_or_eq_of_mem_set hy with h | rfl
    · exact hs y h
    · exact hx
  have hsize := vector_size_encode_of v.lanes hs
  have hsize' := vector_size_encode_of (v.set i x).lanes hs'
  have hi : (i + 1) * Enc.size α ≤ n * Enc.size α := Nat.mul_le_mul_right _ i.isLt
  have hlists : ∀ a ∈ (v.lanes.toArray.map Enc.encode).toList.map Array.toList,
      a.length = Enc.size α := by
    intro a ha
    simp only [Array.toList_map, List.map_map, List.mem_map, Array.mem_toList_iff] at ha
    obtain ⟨y, hy, rfl⟩ := ha
    simpa using hs y hy
  have hflat : (Enc.encode (v.set i x).lanes : Array Byte).toList =
      (Enc.encode v.lanes : Array Byte).toList.take (i * Enc.size α) ++ (Enc.encode x).toList ++
        (Enc.encode v.lanes : Array Byte).toList.drop ((i + 1) * Enc.size α) := by
    show (((v.set i x).lanes.toArray.map Enc.encode).flatten).toList =
      ((v.lanes.toArray.map Enc.encode).flatten).toList.take _ ++ _ ++
        ((v.lanes.toArray.map Enc.encode).flatten).toList.drop _
    rw [Array.toList_flatten, Array.toList_flatten,
      ← flatten_set _ i (Enc.encode x).toList hlists (by simp)]
    simp [Vec.set, List.map_set]
  show padTo (alignUp (n * Enc.size α) align) (Enc.encode (v.set i x).lanes) =
    writeBytes (padTo (alignUp (n * Enc.size α) align) (Enc.encode v.lanes)) (i * Enc.size α)
      (Enc.encode x)
  generalize alignUp (n * Enc.size α) align = size
  rw [writeBytes_eq]
  apply Array.ext'
  have hlen : (Enc.encode v.lanes : Array Byte).toList.length = n * Enc.size α := by
    simpa using hsize
  have hk1 : ((i : Nat) + 1) * Enc.size α = i * Enc.size α + Enc.size α := Nat.succ_mul _ _
  simp only [padTo, Array.toList_append, Array.toList_extract, List.extract_eq_take_drop,
    Array.size_append, Array.size_replicate, Array.toList_replicate, hsize, hsize', hx, hflat,
    Nat.sub_zero, List.drop_zero]
  rw [List.take_append_of_le_length (by omega), ← hk1,
    List.drop_append_of_le_length (by omega)]
  simp only [List.append_assoc, List.append_cancel_left_eq]
  symm
  apply List.take_of_length_le
  simp only [List.length_append, List.length_drop, List.length_replicate, hlen]
  omega

end

/-- A `bool` vector of the C backend (`VecStride.array`: a lane in a byte, `Enc Bool`) reads back
as stored, at every lane count and alignment. -/
theorem Vec.arrayBoolEnc_lawful (n align : Nat) :
    @LawfulEnc (Vec Bool n) (@Vec.stridedEnc Bool _ n align) :=
  Vec.stridedEnc_lawful n align

/-- A float vector without a NaN lane reads back as stored, at either byte order (a NaN lane's
bits are undefined in memory, `Float.detMask`). -/
theorem Vec.stridedEnc_float_decode_encode (o : ByteOrder) {fmt : FloatFmt} {n : Nat}
    (align : Nat) (v : Vec (Float fmt) n) (h : ∀ x ∈ v.lanes.toArray, x.isNaN = false) :
    (@Vec.stridedEnc _ (Zig.floatEncOf o fmt) n align).decode
      ((@Vec.stridedEnc _ (Zig.floatEncOf o fmt) n align).encode v) = pure v :=
  @Vec.stridedEnc_decode_encode _ (Zig.floatEncOf o fmt) n align v
    (fun x _ => floatEncOf_size_encode o fmt x) fun x hx => floatEncOf_decode_encode o fmt (h x hx)

end Zig
