import ZigLean.Mem.Lemmas
import ZigLean.Mem.Null

/-!
# Proof rules for stored and projected C/allowzero pointers (L05)

Proof-only: this module imports `ZigLean.Mem.Lemmas`, so it stays out of the `ZigLean`
runtime umbrella (as `ZigLean.VecMem`). The runtime operations are in `ZigLean/Mem/Null.lean`.

* `nullablePtrEnc_lawful`: the storage dictionary reads back what it writes, including
  address zero, so the generic `load_store_same`/`store_run` rules apply to stored C pointers.
* `nullablePtrEnc_encode_eq_optional`: a stored C pointer has the bytes of the ordinary
  optional pointer that is `none` exactly for `Ptr.null` (eight zero bytes). This is the
  structural test, not `ptrToOptional`'s address test: they differ only for a pointer that
  reaches address zero by arithmetic on its provenance.
* `nullablePtrEnc_decode_zero`: zero bytes read as `Ptr.null` (no allocation is invented).
* `load_store_null`: storing null and loading it back gives null; the access premises are the
  usual ones for the *storage* location, never for address zero.
* `ptrProjectNonnull_ok`/`projected_access_block`: a nonnullable-typed projection from a
  nonnull base is ordinary pointer formation (`ptrProject`, whose rules are in
  `ZigLean.Mem.Lemmas`); an access through any projection succeeds only inside a live block of
  the base's own provenance, so a projection never acquires an allocation.
-/

namespace Zig

private theorem finRange8 : Array.finRange 8 = #[0, 1, 2, 3, 4, 5, 6, 7] := by decide

theorem nullablePtrEnc_size : nullablePtrEnc.size = 8 := rfl

theorem nullablePtrEnc_encode_def (p : Ptr) : nullablePtrEnc.encode p =
    if p = Ptr.null then Array.replicate 8 (.int 0) else Enc.encode p := rfl

theorem nullablePtrEnc_decode_def (bs : Array Byte) : nullablePtrEnc.decode bs =
    if bs.extract 0 8 == Array.replicate 8 (.int 0) then pure Ptr.null else Enc.decode bs := rfl

theorem nullablePtrEnc_size_encode (p : Ptr) :
    (nullablePtrEnc.encode p).size = nullablePtrEnc.size := by
  rw [nullablePtrEnc_encode_def, nullablePtrEnc_size]
  split <;> simp [Enc.encode]

theorem nullablePtrEnc_decode_encode (p : Ptr) :
    nullablePtrEnc.decode (nullablePtrEnc.encode p) = pure p := by
  rw [nullablePtrEnc_encode_def, nullablePtrEnc_decode_def]
  by_cases h : p = Ptr.null
  · subst h; simp [pure, ExceptT.pure, ExceptT.mk]
  · have hx : ¬ ((Enc.encode p : Array Byte).extract 0 8 = Array.replicate 8 (.int 0)) := by
      intro he
      have := congrArg (·[0]?) he
      simp [Enc.encode, finRange8] at this
    simp only [h, ite_false, beq_iff_eq, hx]
    exact LawfulEnc.decode_encode p

/-- The C/allowzero storage dictionary is lawful: it reads back every pointer it writes. -/
theorem nullablePtrEnc_lawful : @LawfulEnc Ptr nullablePtrEnc :=
  @LawfulEnc.mk Ptr nullablePtrEnc nullablePtrEnc_size_encode nullablePtrEnc_decode_encode

/-- The nullable-slice storage dictionary (`[]allowzero T`) reads back every slice it writes,
including one at address zero. -/
theorem nullableSliceEnc_lawful : @LawfulEnc Slice nullableSliceEnc := by
  refine @LawfulEnc.mk Slice nullableSliceEnc (fun s => ?_) (fun s => ?_)
  · change (nullablePtrEnc.encode s.ptr ++ Enc.encode s.len).size = 16
    rw [Array.size_append, nullablePtrEnc_size_encode, LawfulEnc.size_encode]; rfl
  · change (do pure ⟨← nullablePtrEnc.decode ((nullablePtrEnc.encode s.ptr ++ Enc.encode s.len).extract 0 8),
        ← Enc.decode ((nullablePtrEnc.encode s.ptr ++ Enc.encode s.len).extract 8 16)⟩ : Result Slice) = pure s
    have hp : (nullablePtrEnc.encode s.ptr).size = 8 := nullablePtrEnc_size_encode s.ptr
    have hl : (Enc.encode s.len).size = 8 := LawfulEnc.size_encode s.len
    have h0 : (nullablePtrEnc.encode s.ptr ++ Enc.encode s.len).extract 0 8 = nullablePtrEnc.encode s.ptr := by
      rw [Array.extract_append, hp]; simp [hp]
    have h1 : (nullablePtrEnc.encode s.ptr ++ Enc.encode s.len).extract 8 16 = Enc.encode s.len := by
      rw [Array.extract_append, hp]
      have e : (Enc.encode s.len).extract 0 8 = Enc.encode s.len := by
        rw [← hl]; exact Array.extract_size
      simp [e, hp]
    rw [h0, h1, nullablePtrEnc_decode_encode, LawfulEnc.decode_encode]
    rfl

/-- The C/allowzero storage of any alignment reads back every pointer it writes: the alignment
only restricts integer bytes other than zero. -/
theorem nullablePtrEncAligned_decode_encode (a : Nat) (p : Ptr) :
    (nullablePtrEncAligned a).decode ((nullablePtrEncAligned a).encode p) = pure p := by
  change (if (nullablePtrEnc.encode p).extract 0 8 == Array.replicate 8 (.int 0) then pure Ptr.null
    else ptrDecode a (nullablePtrEnc.encode p)) = pure p
  rw [nullablePtrEnc_encode_def]
  by_cases h : p = Ptr.null
  · subst h; simp [pure, ExceptT.pure, ExceptT.mk]
  · simp only [h, ite_false, ptr_encode_ne_zero, Bool.false_eq_true]
    exact ptrDecode_encode a p

theorem nullablePtrEncAligned_lawful (a : Nat) : @LawfulEnc Ptr (nullablePtrEncAligned a) :=
  @LawfulEnc.mk Ptr (nullablePtrEncAligned a) nullablePtrEnc_size_encode
    (nullablePtrEncAligned_decode_encode a)

theorem nullableSliceEncAligned_lawful (a : Nat) : @LawfulEnc Slice (nullableSliceEncAligned a) := by
  refine @LawfulEnc.mk Slice (nullableSliceEncAligned a) (fun s => ?_) (fun s => ?_)
  · exact nullableSliceEnc_lawful.size_encode s
  · change (do pure ⟨← (nullablePtrEncAligned a).decode
          ((nullablePtrEnc.encode s.ptr ++ Enc.encode s.len).extract 0 8),
        ← Enc.decode ((nullablePtrEnc.encode s.ptr ++ Enc.encode s.len).extract 8 16)⟩ :
        Result Slice) = pure s
    have hp : (nullablePtrEnc.encode s.ptr).size = 8 := nullablePtrEnc_size_encode s.ptr
    have hl : (Enc.encode s.len).size = 8 := LawfulEnc.size_encode s.len
    have h0 : (nullablePtrEnc.encode s.ptr ++ Enc.encode s.len).extract 0 8 = nullablePtrEnc.encode s.ptr := by
      rw [Array.extract_append, hp]; simp [hp]
    have h1 : (nullablePtrEnc.encode s.ptr ++ Enc.encode s.len).extract 8 16 = Enc.encode s.len := by
      rw [Array.extract_append, hp]
      have e : (Enc.encode s.len).extract 0 8 = Enc.encode s.len := by
        rw [← hl]; exact Array.extract_size
      simp [e, hp]
    rw [h0, h1, show (nullablePtrEnc.encode s.ptr) = (nullablePtrEncAligned a).encode s.ptr from rfl,
      nullablePtrEncAligned_decode_encode, LawfulEnc.decode_encode]
    rfl

instance (a : Nat) : @LawfulEnc Ptr (nullablePtrEncAligned a) := nullablePtrEncAligned_lawful a
instance (a : Nat) : @LawfulEnc Slice (nullableSliceEncAligned a) := nullableSliceEncAligned_lawful a

/-- A null slice of any length is stored as eight zero bytes and its length. -/
theorem nullableSliceEnc_encode_null (len : BitVec 64) :
    nullableSliceEnc.encode ⟨Ptr.null, len⟩ = Array.replicate 8 (.int 0) ++ Enc.encode len := rfl

/-- Stored C pointers and ordinary optional pointers share one byte representation:
`Ptr.null` is `none`'s eight zero bytes; every other pointer is `some`'s fragments. -/
theorem nullablePtrEnc_encode_eq_optional (p : Ptr) :
    nullablePtrEnc.encode p = Enc.encode (if p = Ptr.null then none else some p : Option Ptr) := by
  rw [nullablePtrEnc_encode_def]
  by_cases h : p = Ptr.null <;> simp [h, Enc.encode]

/-- Eight zero bytes (from `@memset`, a zero-initialised global or a null `?*T`) read as
address zero, never as an allocation. -/
theorem nullablePtrEnc_decode_zero :
    nullablePtrEnc.decode (Array.replicate 8 (.int 0)) = pure Ptr.null := by
  rw [nullablePtrEnc_decode_def]
  simp [pure, ExceptT.pure, ExceptT.mk]

/-- After storing address zero through a valid storage location, a load of the same location
returns address zero. The access premises concern the storage location only. -/
theorem load_store_null {m : Mem} {p : Ptr} {a a' : Nat} {b : BlockId} {blk : Block} {o : Nat}
    (h : m.access p 8 a = pure (b, blk, o)) (h' : m.access p 8 a' = pure (b, blk, o))
    (hK : blk.kind ≠ .constGlobal)
    (hnr : NoRace (m.write b blk o (nullablePtrEnc.encode Ptr.null)) b o 8 .read) :
    (@load Ptr nullablePtrEnc a' p).run (m.write b blk o (nullablePtrEnc.encode Ptr.null)) =
      pure (Ptr.null, (m.write b blk o (nullablePtrEnc.encode Ptr.null)).recordAt b o 8 .read) :=
  @load_store_same Ptr nullablePtrEnc nullablePtrEnc_lawful m p a a' b blk o Ptr.null h h' hK hnr

/-- A pointer whose address is nonzero is not null; memory is unchanged. -/
theorem ptrIsNull_nonzero {m : Mem} {p : Ptr} {addr : Int}
    (ha : (ptrAddr p).run m = pure (addr, m)) (hz : addr ≠ 0) :
    (ptrIsNull p).run m = pure (false, m) := by
  simp only [ptrIsNull, StateT.run_bind, ha]
  simp [hz, pure, ExceptT.pure, ExceptT.mk, bind, ExceptT.bind, ExceptT.bindCont, StateT.run,
    StateT.pure]

/-- A nonnullable-typed projection whose base address is nonzero is pointer formation
(`ptrProject`); memory is unchanged by the null test. -/
theorem ptrProjectNonnull_ok {m : Mem} {p : Ptr} {addr : Int} (project : Ptr → Ptr)
    (ha : (ptrAddr p).run m = pure (addr, m)) (hz : addr ≠ 0) :
    (ptrProjectNonnull p project).run m = (ptrProject p project).run m := by
  have hn := ptrIsNull_nonzero ha hz
  simp only [ptrProjectNonnull, StateT.run_bind, hn]
  simp [pure, ExceptT.pure, ExceptT.mk, bind, ExceptT.bind, ExceptT.bindCont, StateT.run,
    StateT.pure]

/-- An access through any offset of `p` succeeds only inside a live block that is `p`'s own
provenance: a projection never acquires an allocation, in particular not at address zero. -/
theorem projected_access_block {m : Mem} {p : Ptr} {off : Int} {n a : Nat} {b : BlockId}
    {blk : Block} {o : Nat} (h : m.access (p.add off) n a = pure (b, blk, o)) :
    p.block = some b ∧ m.blocks[b]? = some blk ∧ blk.live := by
  obtain ⟨hb, hblk, hl, -⟩ := access_eq h
  exact ⟨hb, hblk, hl⟩

/-- A nonnull C pointer converted to an ordinary optional pointer and back is unchanged. -/
theorem ptrOfOptional_toOptional {m : Mem} {p : Ptr} {addr : Int}
    (ha : (ptrAddr p).run m = pure (addr, m)) (hz : addr ≠ 0) :
    (do pure (ptrOfOptional (← ptrToOptional p)) : MemM Ptr).run m = pure (p, m) := by
  have hn := ptrIsNull_nonzero ha hz
  simp only [ptrToOptional, StateT.run_bind, hn]
  simp [ptrOfOptional, pure, ExceptT.pure, ExceptT.mk, bind, ExceptT.bind, ExceptT.bindCont,
    StateT.run, StateT.pure]

end Zig
