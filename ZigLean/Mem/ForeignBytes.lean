import ZigLean.Mem.ErrWidth

/-!
# Foreign bytes: every decoder is exact on its own encoding, never a value on another's

The byte kinds of the model (`Zig.Byte`) say which encoder wrote them: integer bits (`.int`,
`.part`, `.mask`), an error fragment (`.errFrag`: the error's name, not a compiler ordinal), a
pointer fragment (`.ptrFrag`), a model-handle byte (`.handle`). A decoder reads only its own
kinds. Bytes of another kind give `.unspecified` (a non-stopping failure that no partial or total
correctness proof may drop, `Error.nativeStops`), or `.illegal` for integer bytes read as a
pointer, which is the documented over-approximation of `Enc Ptr`
(`docs/architecture-audit/2026-12-08-pointer-from-int-bytes.md`). The zero error code is the
only integer content an error decoder reads, and it reads it as "no error", as natively.

This is what makes a typed view of storage that another type wrote sound without tracking
the writer: the opaque round trip `*T → *anyopaque → *U` and a global seen through another
type (`Air2Lean/Check.lean`, `CheckCtx.bitcast`; `docs/architecture-audit/
2026-12-17-error-storage-cast-rules.md`). Every generated decoder of a struct, union, array,
optional or error union decodes its parts with these leaf decoders, so the statements below
cover the leaves for every width, error domain and handle. A part that reads a foreign byte
fails, and so does the whole value.
-/

namespace Zig

/-- A byte without integer bits: an error fragment, a pointer fragment, or a model-handle byte. -/
def Byte.symbolic : Byte → Bool
  | .errFrag .. | .ptrFrag .. | .handle .. => true
  | _ => false

theorem byteBits_symbolic {b : Byte} (h : b.symbolic) (n i : Nat) (trunc : Bool) :
    byteBits n i trunc b = none := by
  cases b <;> simp_all [Byte.symbolic, byteBits]

/-- The step of `intOfBytes`. -/
private def intStep (n : Nat) (trunc : Bool) (bi : Byte × Nat) (acc : Result (BitVec n)) :
    Result (BitVec n) := do
  let hi ← acc
  match byteBits n bi.2 trunc bi.1 with
  | some x => pure (BitVec.ofNat n (x.toNat + 256 * hi.toNat))
  | none => throw .unspecified

/-- Every failure of the integer fold is `.unspecified`. -/
private theorem intFold_cases (n : Nat) (trunc : Bool) (l : List (Byte × Nat)) :
    (l.foldr (intStep n trunc) (pure 0)).run = some (.error .unspecified) ∨
      ∃ v, (l.foldr (intStep n trunc) (pure 0)).run = some (.ok v) := by
  induction l with
  | nil => exact .inr ⟨0, rfl⟩
  | cons x xs ih =>
    simp only [List.foldr_cons, intStep]
    rcases ih with h | ⟨v, h⟩
    · left; rw [ExceptT.run_bind, h]; rfl
    · rw [ExceptT.run_bind, h]
      split
      · exact .inr ⟨_, rfl⟩
      · exact .inl rfl

/-- A byte of the fold that has no integer bits makes the whole fold `.unspecified`. -/
private theorem intFold_bad (n : Nat) (trunc : Bool) (l : List (Byte × Nat))
    (h : ∃ x ∈ l, byteBits n x.2 trunc x.1 = none) :
    (l.foldr (intStep n trunc) (pure 0)).run = some (.error .unspecified) := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.foldr_cons, intStep]
    rw [ExceptT.run_bind]
    obtain ⟨y, hy, hb⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · rcases intFold_cases n trunc xs with h' | ⟨v, h'⟩
      · rw [h']; rfl
      · rw [h']; simp [hb]
    · rw [ih ⟨y, hy, hb⟩]; rfl

theorem intOfBytes_eq_fold (n : Nat) (bs : Array Byte) (trunc : Bool) :
    intOfBytes n bs trunc =
      ((bs.extract 0 ((n + 7) / 8)).zipIdx.toList.foldr (intStep n trunc) (pure 0)) := by
  unfold intOfBytes
  rw [← Array.foldr_toList]
  rfl

/-- An integer read (any width, also a float's bits) of bytes one of which is an error, pointer
or handle byte: `.unspecified`, never a value. -/
theorem intOfBytes_symbolic (n : Nat) (bs : Array Byte) (trunc : Bool) {i : Nat}
    (hi : i < (n + 7) / 8) {b : Byte} (hb : bs[i]? = some b) (hs : b.symbolic) :
    (intOfBytes n bs trunc).run = some (.error .unspecified) := by
  rw [intOfBytes_eq_fold]
  apply intFold_bad
  have hlt : i < bs.size := by
    rcases Nat.lt_or_ge i bs.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hb
  have hlt' : i < (bs.extract 0 ((n + 7) / 8)).size := by simp; omega
  refine ⟨(b, i), ?_, byteBits_symbolic hs n i trunc⟩
  rw [Array.mem_toList_iff, Array.mem_iff_getElem]
  refine ⟨i, by simpa using hlt', ?_⟩
  have hbi : bs[i] = b := by simpa [Array.getElem?_eq_getElem hlt] using hb
  simp [Array.getElem_zipIdx, hbi]

/-- The 16-bit error code (`errOfBytes`): integer bytes read as an error give "no error" for
the zero code and `.unspecified` for any other code. -/
theorem errOfBytes_int (bs : Array Byte) {a b : BitVec 8} (h0 : bs[0]? = some (.int a))
    (h1 : bs[1]? = some (.int b)) :
    errOfBytes bs = if a = 0 ∧ b = 0 then pure none else throw .unspecified := by
  first
    | (unfold errOfBytes; rw [h0, h1]; done)
    | (unfold errOfBytes; rw [h0, h1]; rfl)
    | simp [errOfBytes, h0, h1]

/-- `errOfBytes`: a first byte that is not an error fragment or integer bits gives
`.unspecified` (a pointer or handle byte, undefined or partial bits). -/
theorem errOfBytes_other (bs : Array Byte) {c : Byte} (h0 : bs[0]? = some c)
    (hc : ∀ e i, c ≠ .errFrag e i) (hi : ∀ x, c ≠ .int x) :
    errOfBytes bs = throw .unspecified := by
  unfold errOfBytes
  rw [h0]
  cases c <;> simp_all

/-- The error code at any width (`errOfBytesW`): every content that is not the zero code and
not one name's own fragments (integer bytes of a nonzero code, a pointer or handle byte,
undefined bits, mixed fragments) gives `.unspecified`; the zero code is "no error". -/
theorem errOfBytesW_foreign (bits : Nat) (bs : Array Byte)
    (hz : bs.extract 0 (errValueSize bits) ≠ errValueW bits none)
    (hown : ∀ e, bs.extract 0 (errValueSize bits) ≠ errValueW bits (some e)) :
    errOfBytesW bits bs = throw .unspecified := by
  unfold errOfBytesW
  simp only [hz, if_false]
  split
  · rfl
  · split
    · rename_i e _ _
      simp [hown e]
    · rfl

theorem errOfBytesW_zero (bits : Nat) (bs : Array Byte) (hw : errCodeSize bits ≤ 4)
    (hz : bs.extract 0 (errValueSize bits) = errValueW bits none) :
    errOfBytesW bits bs = pure none := by
  unfold errOfBytesW
  simp [hz, Nat.not_lt.mpr hw]

/-- A pointer read (`Enc Ptr`) of an error fragment, a handle byte or undefined bits:
`.unspecified`; of integer bytes: `.illegal` (the documented over-approximation). -/
theorem ptr_decode_errFrag (bs : Array Byte) {e : ErrName} {i : Fin 4}
    (h0 : bs[0]? = some (.errFrag e i)) : (Enc.decode bs : Result Ptr) = throw .unspecified := by
  simp [Enc.decode, h0]

theorem ptr_decode_handle (bs : Array Byte) {h : ModelHandle} {i : Fin 16}
    (h0 : bs[0]? = some (.handle h i)) : (Enc.decode bs : Result Ptr) = throw .unspecified := by
  simp [Enc.decode, h0]

theorem ptr_decode_int (bs : Array Byte) {x : BitVec 8}
    (h0 : bs[0]? = some (.int x)) : (Enc.decode bs : Result Ptr) = throw .illegal := by
  simp [Enc.decode, h0]

/-- A model handle is read only from its own bytes: any other first byte is `.unspecified`. -/
theorem handleOfBytes_foreign (n : Nat) (bs : Array Byte) {c : Byte} (h0 : bs[0]? = some c)
    (hc : ∀ h i, c ≠ .handle h i) : handleOfBytes n bs = throw .unspecified := by
  unfold handleOfBytes
  rw [h0]
  cases c <;> simp_all

/-- A `bool` read of an error, pointer or handle byte: `.unspecified`. -/
theorem bool_decode_symbolic (bs : Array Byte) {c : Byte} (h0 : bs[0]? = some c)
    (hs : c.symbolic) : (Enc.decode bs : Result Bool) = throw .unspecified := by
  cases c <;> simp_all [Byte.symbolic, Enc.decode]

end Zig
