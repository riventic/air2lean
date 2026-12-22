module

public import ZigLean.Mem.Basic
public import ZigLean.Float.Value

/-!
# Memory encodings

`Zig.Enc` instances for the types whose layout does not depend on the program: integers,
`bool`, floats, pointers and optionals. All values are little-endian, and the sizes and
alignments are the ones of the reference target (x86_64). `Check.lean` compares them with the
exporter's `abi_size`/`abi_align` of each type, so a wrong rule here stops the translation.
The translator writes the instances of structs and enums (`Emit.lean`), from the offsets that
the exporter writes.
-/

@[expose] public section

namespace Zig

/-- The alignment of `uN`/`iN` on x86_64: the byte count rounded up to a power of 2, at most
16. -/
def intAlign (n : Nat) : Nat :=
  let bytes := (n + 7) / 8
  if bytes ≤ 1 then 1 else if bytes ≤ 2 then 2 else if bytes ≤ 4 then 4
  else if bytes ≤ 8 then 8 else 16

/-- The ABI size of `uN`/`iN`: the byte count rounded up to the alignment. -/
def intSize (n : Nat) : Nat := alignUp ((n + 7) / 8) (intAlign n)

/-- The value bytes of `v`, little-endian. In a partly used last byte (`n % 8 ≠ 0`), only the
low bits are defined (`Byte.part`): Zig stores a `uN` as its integer type, and the bits above
are padding. -/
def intBytes {n : Nat} (v : BitVec n) : Array Byte :=
  (Array.range ((n + 7) / 8)).map fun i =>
    let x := (v.toNat >>> (8 * i)) % 256 |> BitVec.ofNat 8
    if n - 8 * i < 8 then .part (n - 8 * i) x else .int x

/-- Byte `i` of an `n`-bit integer: `.int`, or `.part m` if its `m` defined bits hold all of
the integer's bits in this byte. In the last byte of a `uN` with `N % 8 ≠ 0`, a bit above the
integer that is set gives no value (LLVM: a load of `iN` that no `iN` store wrote is undefined),
except if `trunc` (a bit-cast of a wider integer: a `packed` union field).

`.part m` is read only for `m < 8`, the invariant of the constructor (`Byte.part`): every write
makes such bytes (`Byte.PartLt`, `ZigLean/ByteViews.lean`), and a byte with all 8 bits defined is
`.int`. So a byte in which the integer has 8 bits or more is read the same at every position of
every width (`byteBits_whole`), which the views of an integer's bytes at another element type
rest on (`ZigLean/Sep/Mem/EncViews.lean`). -/
def byteBits (n i : Nat) (trunc : Bool) : Byte → Option (BitVec 8)
  | .int x => if !trunc ∧ n - 8 * i < 8 ∧ 2 ^ (n - 8 * i) ≤ x.toNat then none else some x
  | .part m x =>
    if m < 8 ∧ n - 8 * i ≤ m ∧ (trunc ∨ x.toNat < 2 ^ (n - 8 * i)) then some x else none
  | .mask d x =>
    -- The integer's bits in this byte must be defined; a defined bit above it must be 0.
    let need := if n - 8 * i < 8 then 2 ^ (n - 8 * i) - 1 else 255
    if d.toNat &&& need = need ∧ (trunc ∨ 8 ≤ n - 8 * i ∨ x.toNat < 2 ^ (n - 8 * i)) then some x
    else none
  | _ => none

/-- The integer in the first `(n + 7) / 8` bytes. An undefined bit, a pointer byte, an error
byte, or (without `trunc`) a set bit above the integer throws `.unspecified`. -/
def intOfBytes (n : Nat) (bs : Array Byte) (trunc : Bool := false) : Result (BitVec n) :=
  (bs.extract 0 ((n + 7) / 8)).zipIdx.foldr (init := pure 0) fun (b, i) acc => do
    let hi ← acc
    match byteBits n i trunc b with
    | some x => pure (BitVec.ofNat n (x.toNat + 256 * hi.toNat))
    | none => throw .unspecified

/-- Integer decoding returns a value or an error for every width, byte array and truncation mode. -/
theorem intOfBytes_run_ne_none (n : Nat) (bs : Array Byte) (trunc : Bool) :
    (intOfBytes n bs trunc).run ≠ none := by
  unfold intOfBytes
  rw [← Array.foldr_toList]
  generalize (bs.extract 0 ((n + 7) / 8)).zipIdx.toList = l
  induction l with
  | nil => exact Result.pure_run_ne_none _
  | cons x xs ih =>
    obtain ⟨b, i⟩ := x
    simp only [List.foldr_cons]
    refine Result.bind_run_ne_none ih fun hi => ?_
    split
    · exact Result.pure_run_ne_none _
    · exact Result.throw_run_ne_none _

private abbrev intStep (n : Nat) (trunc : Bool) :
    Byte × Nat → Result (BitVec n) → Result (BitVec n) :=
  fun (b, i) acc => do
    let hi ← acc
    match byteBits n i trunc b with
    | some x => pure (BitVec.ofNat n (x.toNat + 256 * hi.toNat))
    | none => throw .unspecified

/-- `intOfBytes`' fold only returns a value or `.unspecified`. -/
private theorem intFold_cases (n : Nat) (trunc : Bool) (l : List (Byte × Nat)) :
    (∃ v, l.foldr (intStep n trunc) (pure 0) = pure v) ∨
      l.foldr (intStep n trunc) (pure 0) = throw .unspecified := by
  induction l with
  | nil => exact .inl ⟨0, rfl⟩
  | cons p t ih =>
    obtain ⟨b, i⟩ := p
    simp only [List.foldr_cons]
    rcases ih with ⟨v, hv⟩ | hv <;> rw [hv]
    · have e : intStep n trunc (b, i) (pure v) = (match byteBits n i trunc b with
          | some x => pure (BitVec.ofNat n (x.toNat + 256 * v.toNat))
          | none => throw .unspecified : Result (BitVec n)) := rfl
      rw [e]; split
      · exact .inl ⟨_, rfl⟩
      · exact .inr rfl
    · exact .inr rfl

private theorem intFold_bad (n : Nat) (trunc : Bool) (l : List (Byte × Nat)) (b : Byte) (i : Nat)
    (hm : (b, i) ∈ l) (hb : byteBits n i trunc b = none) :
    l.foldr (intStep n trunc) (pure 0) = throw .unspecified := by
  induction l with
  | nil => cases hm
  | cons p t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hm with rfl | ht
    · rcases intFold_cases n trunc t with ⟨v, hv⟩ | hv <;> rw [hv]
      · show (match byteBits n i trunc b with
          | some x => pure (BitVec.ofNat n (x.toNat + 256 * v.toNat))
          | none => throw .unspecified : Result (BitVec n)) = _
        rw [hb]
      · rfl
    · rw [ih ht]; rfl

/-- An integer that needs a byte without integer bits at its position (an undefined byte, an
error, pointer or handle byte, an out-of-range high bit) throws `.unspecified`. -/
theorem intOfBytes_noBits {n : Nat} {bs : Array Byte} {i : Nat} {b : Byte} (trunc : Bool)
    (hi : i < (n + 7) / 8) (hb : bs[i]? = some b) (hn : byteBits n i trunc b = none) :
    intOfBytes n bs trunc = throw .unspecified := by
  unfold intOfBytes
  rw [← Array.foldr_toList]
  apply intFold_bad n trunc _ b i _ hn
  have hs : i < bs.size := by
    rcases Nat.lt_or_ge i bs.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hb
  rw [Array.mem_toList_iff, Array.mem_zipIdx_iff_getElem?]
  have hb' : bs[i] = b := by simpa [Array.getElem?_eq_getElem hs] using hb
  simp [Nat.lt_min, hi, hs, hb']

/-- The bytes after the value bytes up to `size` are padding: undefined. -/
def padTo (size : Nat) (bs : Array Byte) : Array Byte :=
  bs ++ Array.replicate (size - bs.size) .undef

/-! ## Defined bits

A byte is a defined-bit mask and a value (`Byte.defBits`). `maskedBytes` makes the bytes of a
value with only some bits determined: a NaN's bits (`Float.detMask`), a packed struct or union
with such a field (`Zig.Packed.mask`, `ZigLean/Packed.lean`). -/

/-- The low `m` bits of a byte. -/
def lowMask8 (m : Nat) : BitVec 8 := BitVec.ofNat 8 (2 ^ m - 1)

/-- A byte as its defined-bit mask and its value (0 in undefined bits); `none` for a pointer
or error byte, which has no integer bits. -/
def Byte.defBits : Byte → Option (BitVec 8 × BitVec 8)
  | .undef => some (0, 0)
  | .int x => some (BitVec.allOnes 8, x)
  | .part m x => some (lowMask8 m, x &&& lowMask8 m)
  | .mask d x => some (d, x &&& d)
  | _ => none

/-- The byte with the defined bits `d` and the values `x` there, in its canonical form:
`.int`, `.undef`, `.part m` for the low `m` bits, else `.mask`. -/
def Byte.ofDefBits (d x : BitVec 8) : Byte :=
  if d = BitVec.allOnes 8 then .int x
  else if d = 0 then .undef
  else match [1, 2, 3, 4, 5, 6, 7].find? (lowMask8 · = d) with
    | some m => .part m (x &&& d)
    | none => .mask d (x &&& d)

/-- The `(n + 7) / 8` value bytes of the `n`-bit integer `v`, little-endian, with only the bits
of `m` defined (`Byte.ofDefBits`). -/
def maskedBytes {n : Nat} (v m : BitVec n) : Array Byte :=
  (Array.range ((n + 7) / 8)).map fun i =>
    Byte.ofDefBits (BitVec.ofNat 8 (m.toNat >>> (8 * i))) (BitVec.ofNat 8 (v.toNat >>> (8 * i)))

instance {n : Nat} : Enc (BitVec n) where
  size := intSize n
  align := intAlign n
  encode v := padTo (intSize n) (intBytes v)
  decode := intOfBytes n

/-- A byte other than 0 or 1 is not a `bool`: illegal behaviour. -/
instance : Enc Bool where
  size := 1
  align := 1
  encode b := #[.int (if b then 1 else 0)]
  decode bs := match (bs[0]? : Option Byte) with
    | some (.int x) => if x = 0 then pure false else if x = 1 then pure true else throw .illegal
    | _ => throw .unspecified

/-- The determined bits of a float: all of them, none for a NaN. A NaN that an operation makes
has a target-specific sign and payload (`docs/floats.md` §NaN); the model's canonical NaN stands
for every NaN, so its bits are not the native ones. -/
def Float.detMask {fmt : FloatFmt} (x : Float fmt) : BitVec fmt.width :=
  if x.isNaN then 0 else BitVec.allOnes fmt.width

/-- The float's bits as an integer of the same width: `f80` (10 bytes) has size 16. A NaN's
bits are undefined (`Float.detMask`): an integer load of them is `.unspecified`, never the
model's canonical NaN, and so is a float load (the model cannot say which NaN it reads;
`docs/floats.md` §NaN in memory). A NaN constant keeps its bits: the translator writes its exact
bytes (`Air2Lean/Memory.lean`'s `nanConstParts`). -/
instance {fmt : FloatFmt} : Enc (Float fmt) where
  size := intSize fmt.width
  align := intAlign fmt.width
  encode v := padTo (intSize fmt.width) (maskedBytes v.bits v.detMask)
  decode bs := do pure ⟨← intOfBytes fmt.width bs⟩

instance : Enc Unit where
  size := 0
  align := 1
  encode _ := #[]
  decode _ := pure ()

/-- `noreturn` (`Empty`): no values and no bytes. Zig has no `@sizeOf(noreturn)`, but every
container lays it out as zero bytes at alignment 1 (`?noreturn`, `E!noreturn`, a union variant;
`docs/generated-code.md` §Types). No value is ever encoded; a decode is `.illegal`, since a
`noreturn` value would be illegal behaviour. -/
instance : Enc Empty where
  size := 0
  align := 1
  encode e := e.elim
  decode _ := throw .illegal

/-- A pointer: 8 bytes that each remember the pointer; a pointer's own bytes read back as it.
Integer bytes (a reinterpretation of integer memory as a pointer, MM-11) are no pointer value:
`.illegal`. This over-approximates (docs/architecture-audit/2026-12-08-pointer-from-int-bytes.md):
natively the bytes are the pointer to that address, illegal behaviour only at address 0 for a
non-`allowzero` type or at an address that is not a multiple of the type's alignment, which
`Zig.Ptr` does not know. A nullable pointer's storage (`Zig.nullablePtrEnc`, `Enc (Option Ptr)`)
reads zero bytes as its null before this decode. -/
instance : Enc Ptr where
  size := 8
  align := 8
  encode p := (Array.finRange 8).map (.ptrFrag p)
  decode bs := match (bs[0]? : Option Byte) with
    | some (.ptrFrag p _) =>
      if bs.extract 0 8 == (Array.finRange 8).map (.ptrFrag p) then pure p else throw .unspecified
    | some (.int _) => throw .illegal
    | _ => throw .unspecified

/-- The `n` bytes (`n ≤ 16`) of the model handle `h` (`Byte.handle`). -/
def handleBytes (h : ModelHandle) (n : Nat) : Array Byte :=
  ((Array.finRange 16).extract 0 n).map (.handle h)

/-- The model handle in the first `n` bytes of `bs`: they must be one handle's own bytes
(`handleBytes`), else `.unspecified`. No other decoder reads a handle byte, so a model handle is
never read as other data, and other data never as a model handle. -/
def handleOfBytes (n : Nat) (bs : Array Byte) : Result ModelHandle :=
  match (bs[0]? : Option Byte) with
  | some (.handle h _) => if bs.extract 0 n == handleBytes h n then pure h else throw .unspecified
  | _ => throw .unspecified

theorem handleBytes_size (h : ModelHandle) {n : Nat} (hn : n ≤ 16) :
    (handleBytes h n).size = n := by
  simp [handleBytes]; omega

/-- A model handle's own bytes read back as the handle. -/
theorem handleOfBytes_handleBytes (h : ModelHandle) {n : Nat} (h0 : 0 < n) (hn : n ≤ 16) :
    handleOfBytes n (handleBytes h n) = pure h := by
  have hs := handleBytes_size h hn
  have h0' : (handleBytes h n)[0]? = some (.handle h ⟨0, by omega⟩) := by
    simp [handleBytes, Array.getElem?_extract, Nat.pos_iff_ne_zero.mp h0]
  simp only [handleOfBytes, h0']
  rw [Array.extract_eq_self_of_le (by omega)]
  simp

/-- `?*T`: `null` is address 0, 8 zero bytes. -/
instance (priority := high) : Enc (Option Ptr) where
  size := 8
  align := 8
  encode
    | none => Array.replicate 8 (.int 0)
    | some p => Enc.encode p
  decode bs :=
    if bs.extract 0 8 == Array.replicate 8 (.int 0) then pure none else some <$> Enc.decode bs

/-- `?T` for a `T` that is not a pointer: the payload at offset 0, then a flag byte (1 =
non-null), then padding to the alignment of `T`. -/
instance {α : Type} [Enc α] : Enc (Option α) where
  size := alignUp (Enc.size α + 1) (Enc.align α)
  align := Enc.align α
  encode v :=
    let size := alignUp (Enc.size α + 1) (Enc.align α)
    match v with
    | none => padTo size (Array.replicate (Enc.size α) .undef ++ #[.int 0])
    | some x => padTo size (Enc.encode x ++ #[.int 1])
  decode bs :=
    match (bs[Enc.size α]? : Option Byte) with
    | some (.int 0) => pure none
    | some (.int 1) => some <$> Enc.decode bs
    | some (.int _) => throw .illegal
    | _ => throw .unspecified

/-- `?noreturn`: always null, and no bytes, not even a flag (size 0, alignment 1 on Zig 0.14.1 to
0.17.1 and every target). -/
instance (priority := high) : Enc (Option Empty) where
  size := 0
  align := 1
  encode _ := #[]
  decode _ := pure none

/-- A slice: the pointer at offset 0, the length at offset 8. -/
instance : Enc Slice where
  size := 16
  align := 8
  encode s := Enc.encode s.ptr ++ Enc.encode s.len
  decode bs := do
    pure ⟨← Enc.decode (bs.extract 0 8), ← Enc.decode (bs.extract 8 16)⟩

/-- A bind of `Result`s that returns `b`: its first step returned some `a`. -/
theorem result_bind_eq_pure {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : x >>= f = pure b) : ∃ a, x = pure a ∧ f a = pure b := by
  have : ∀ y : Option (Except Error α), (ExceptT.mk y : Result α) >>= f = pure b →
      ∃ a, y = some (.ok a) ∧ f a = pure b := by
    intro y hy
    rcases y with _ | e | a
    · cases hy
    · cases hy
    · exact ⟨a, rfl, hy⟩
  obtain ⟨a, ha, hf⟩ := this x h
  exact ⟨a, ha, hf⟩

/-- The fields of a decoded slice: its pointer bytes and its length bytes decode to them. -/
theorem Slice.decode_fields {bs : Array Byte} {s : Slice} (h : Enc.decode bs = (pure s : Result Slice)) :
    Enc.decode (bs.extract 0 8) = (pure s.ptr : Result Ptr) ∧
      Enc.decode (bs.extract 8 16) = (pure s.len : Result (BitVec 64)) := by
  change (do pure ⟨← Enc.decode (bs.extract 0 8), ← Enc.decode (bs.extract 8 16)⟩ : Result Slice) =
    pure s at h
  obtain ⟨p, h1, h⟩ := result_bind_eq_pure h
  obtain ⟨l, h2, h⟩ := result_bind_eq_pure h
  have : (⟨p, l⟩ : Slice) = s := by
    have := congrArg (fun r : Result Slice => r.run) h
    simpa [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] using this
  subst this
  exact ⟨h1, h2⟩

/-- `?[]T`: `null` is a pointer with address 0; the length bytes are undefined. -/
instance (priority := high) : Enc (Option Slice) where
  size := 16
  align := 8
  encode
    | none => Array.replicate 8 (.int 0) ++ Array.replicate 8 .undef
    | some s => Enc.encode s
  decode bs :=
    if bs.extract 0 8 == Array.replicate 8 (.int 0) then pure none else some <$> Enc.decode bs

/-- `[n]T`: the items one after the other, each `Enc.size α` bytes. -/
instance {α : Type} {n : Nat} [Enc α] : Enc (Vector α n) where
  size := n * Enc.size α
  align := Enc.align α
  encode v := (v.toArray.map Enc.encode).flatten
  decode bs := do
    let xs ← (Array.range n).mapM fun i =>
      (Enc.decode (bs.extract (i * Enc.size α) ((i + 1) * Enc.size α)) : Result α)
    if h : xs.size = n then pure ⟨xs, h⟩ else throw .unspecified

/-! ## Error unions -/

/-- The 2 bytes of an error code (`anyerror` is `u16`): 0 for no error, else the name's
`errFrag` bytes. -/
def errBytes : Option ErrName → Array Byte
  | none => #[.int 0, .int 0]
  | some e => #[.errFrag e 0, .errFrag e 1]

/-- The error of the 2 bytes of an error code: `none` for 0. A code that is not 0 and not an
error of the model (e.g. bytes of a test input) throws `.unspecified`. -/
def errOfBytes (bs : Array Byte) : Result (Option ErrName) :=
  match (bs[0]? : Option Byte), (bs[1]? : Option Byte) with
  | some (.int a), some (.int b) => if a = 0 ∧ b = 0 then pure none else throw .unspecified
  | some (.errFrag e _), _ => if bs.extract 0 2 == errBytes (some e) then pure (some e) else throw .unspecified
  | _, _ => throw .unspecified

/-- A declared finite error domain. Its ordinals are witnesses of a bounded domain,
not the compiler's numeric error codes: names retain compilation-independent identity. -/
structure ErrorDomain where
  names : Array ErrName
  unique : names.toList.Nodup
  bounded : names.size ≤ 65535

/-- The finite semantic values on which the storage dictionary is lawful. -/
abbrev FiniteError (d : ErrorDomain) := { e : ErrName // d.names.contains e = true }

/-- An explicit dictionary, never a global `Enc String` instance. A foreign name cannot be
stored as a valid error. Zero and malformed/mixed name fragments cannot decode as `E`. -/
def errorEnc (d : ErrorDomain) : Enc ErrName where
  size := 2
  align := 2
  encode e := if d.names.contains e then errBytes (some e) else #[.undef, .undef]
  decode bs := do
    match ← errOfBytes bs with
    | some e => if d.names.contains e then pure e else throw .unspecified
    | none => throw .unspecified

/-- `?E` shares `E`'s two-byte representation. Its only null value is the zero code. -/
def optionalErrorEnc (d : ErrorDomain) : Enc (Option ErrName) where
  size := 2
  align := 2
  encode
    | none => errBytes none
    | some e => (errorEnc d).encode e
  decode bs := do
    match ← errOfBytes bs with
    | none => pure none
    | some e => if d.names.contains e then pure (some e) else throw .unspecified

instance (d : ErrorDomain) : Enc (FiniteError d) where
  size := 2
  align := 2
  encode e := errBytes (some e.val)
  decode bs := do
    match ← errOfBytes bs with
    | some e => if h : d.names.contains e = true then pure ⟨e, h⟩ else throw .unspecified
    | none => throw .unspecified

instance (priority := high) (d : ErrorDomain) : Enc (Option (FiniteError d)) where
  size := 2
  align := 2
  encode
    | none => errBytes none
    | some e => errBytes (some e.val)
  decode bs := do
    match ← errOfBytes bs with
    | none => pure none
    | some e => if h : d.names.contains e = true then pure (some ⟨e, h⟩) else throw .unspecified

/-- Select a payload dictionary without making its semantic Lean type globally encodable. -/
def Enc.optionWith {α : Type} (enc : Enc α) : Enc (Option α) :=
  letI : Enc α := enc
  inferInstance

def Enc.vectorWith {α : Type} (n : Nat) (enc : Enc α) : Enc (Vector α n) :=
  letI : Enc α := enc
  inferInstance

/-- The offsets of the error code and the payload in `E!T`, from the size and alignment of
`T` (the compiler's rule): a zero-sized payload has offset 0; otherwise the payload
comes first when its alignment is at least the error code's alignment (2). -/
def errUnionOffsets (size align : Nat) : Nat × Nat :=
  if size = 0 then (0, 0)
  else if align ≥ 2 then (alignUp size 2, 0) else (0, alignUp 2 align)

def errUnionSize (size align : Nat) : Nat :=
  let (eo, po) := errUnionOffsets size align
  alignUp (Nat.max (eo + 2) (po + size)) (Nat.max align 2)

/-- `E!T`: the error code and the payload at `errUnionOffsets`. -/
instance {α : Type} [Enc α] : Enc (Except ErrName α) where
  size := errUnionSize (Enc.size α) (Enc.align α)
  align := Nat.max (Enc.align α) 2
  encode v :=
    let (eo, po) := errUnionOffsets (Enc.size α) (Enc.align α)
    let size := errUnionSize (Enc.size α) (Enc.align α)
    match v with
    | .ok x => writeBytes (writeBytes (Array.replicate size .undef) eo (errBytes none)) po (Enc.encode x)
    | .error e => writeBytes (Array.replicate size .undef) eo (errBytes (some e))
  decode bs := do
    let (eo, po) := errUnionOffsets (Enc.size α) (Enc.align α)
    match ← errOfBytes (bs.extract eo (eo + 2)) with
    | none => .ok <$> Enc.decode (bs.extract po (po + Enc.size α))
    | some e => pure (.error e)

/-- Explicit payload selection for legacy symbolic error unions. -/
def Enc.errorUnionWith {α : Type} (enc : Enc α) : Enc (Except ErrName α) :=
  letI : Enc α := enc
  inferInstance

/-- A declared finite error union additionally checks its error-domain contract on load.
The code/payload offsets and existing `Except ErrName` API remain unchanged. -/
def errorUnionEnc {α : Type} (d : ErrorDomain) (payload : Enc α) : Enc (Except ErrName α) :=
  let base := Enc.errorUnionWith payload
  { base with
    encode := fun v => match v with
      | .ok _ => base.encode v
      | .error e => if d.names.contains e then base.encode v else Array.replicate base.size .undef
    decode := fun bs => do
      let v ← base.decode bs
      match v with
      | .ok _ => pure v
      | .error e => if d.names.contains e then pure v else throw .unspecified }

/-- Query `?E` through its shared error code, using the pointer's declared alignment. -/
def optionalErrorIsSome (d : ErrorDomain) (align : Nat) (p : Ptr) : MemM Bool := do
  pure (← (optionalErrorEnc d).decode (← loadBytes p 2 align)).isSome

/-- A finite-domain contract for values read by pointer-form error-union operations. -/
def requireError (d : ErrorDomain) (e : ErrName) : Result ErrName :=
  if d.names.contains e then pure e else throw .unspecified

def requireErrorUnion {α : Type} (d : ErrorDomain) (v : Except ErrName α) : Result (Except ErrName α) :=
  match v with
  | .ok _ => pure v
  | .error e => if d.names.contains e then pure v else throw .unspecified

/-- `is_err_ptr`: does the error union `E!α` at `p` (alignment `align`) hold an error? -/
def errIsErrAt (α : Type) [Enc α] (align : Nat) (p : Ptr) : MemM Bool := do
  let (eo, _) := errUnionOffsets (Enc.size α) (Enc.align α)
  pure (← errOfBytes (← loadBytes (p.add eo) 2 (Nat.min align 2))).isSome

/-- `unwrap_errunion_err_ptr`: the error of the error union `E!α` at `p` (alignment `align`). Sema checks for an
error first. -/
def errCodeAt (α : Type) [Enc α] (align : Nat) (p : Ptr) : MemM ErrName := do
  let (eo, _) := errUnionOffsets (Enc.size α) (Enc.align α)
  match ← errOfBytes (← loadBytes (p.add eo) 2 (Nat.min align 2)) with
  | some e => pure e
  | none => throw .unspecified

/-- `unwrap_errunion_payload_ptr`: the pointer to the payload of the error union `E!α` at `p`. -/
def errPayloadPtr (α : Type) [Enc α] (p : Ptr) : Ptr :=
  p.add (errUnionOffsets (Enc.size α) (Enc.align α)).2

/-- Pointer-form `try`: read only the error code. Success returns the addressed payload
in the same allocation, formed like every derived pointer (`ptrProject`, MM-3). Payload bytes
may be undefined until the caller writes them. -/
def tryPayloadPtr (α : Type) [Enc α] (align : Nat) (p : Ptr) : MemM (Except ErrName Ptr) := do
  let (eo, _) := errUnionOffsets (Enc.size α) (Enc.align α)
  match ← errOfBytes (← loadBytes (p.add eo) 2 (Nat.min align 2)) with
  | some e => pure (.error e)
  | none => .ok <$> ptrProject p (errPayloadPtr α)

/-- `errunion_payload_ptr_set`: set the error code to 0 (no error), then form the payload
pointer (`ptrProject`, MM-3). -/
def errSetOk (α : Type) [Enc α] (align : Nat) (p : Ptr) : MemM Ptr := do
  let (eo, _) := errUnionOffsets (Enc.size α) (Enc.align α)
  storeBytes (p.add eo) (Nat.min align 2) (errBytes none)
  ptrProject p (errPayloadPtr α)

def finiteErrIsErrAt (d : ErrorDomain) (α : Type) [Enc α] (align : Nat) (p : Ptr) : MemM Bool := do
  let (eo, _) := errUnionOffsets (Enc.size α) (Enc.align α)
  pure (← (optionalErrorEnc d).decode (← loadBytes (p.add eo) 2 (Nat.min align 2))).isSome

def finiteErrCodeAt (d : ErrorDomain) (α : Type) [Enc α] (align : Nat) (p : Ptr) : MemM ErrName := do
  requireError d (← errCodeAt α align p)

def finiteTryPayloadPtr (d : ErrorDomain) (α : Type) [Enc α] (align : Nat) (p : Ptr) : MemM (Except ErrName Ptr) := do
  requireErrorUnion d (← tryPayloadPtr α align p)

/-! ## Structs: helpers for the generated instances -/

/-- `size` bytes: each part at its offset, the rest (padding) undefined. -/
def Enc.fields (size : Nat) (parts : List (Nat × Array Byte)) : Array Byte :=
  parts.foldl (fun acc (o, bs) => writeBytes acc o bs) (Array.replicate size .undef)

/-- The value at offset `o` of `bs`. -/
def Enc.decodeAt {α : Type} [Enc α] (bs : Array Byte) (o : Nat) : Result α :=
  Enc.decode (bs.extract o (o + Enc.size α))

end Zig
