import ZigLean.Mem.ErrWidth

/-!
# Values with undefined parts

A value some of whose bytes are undefined (a struct returned with a field `undefined`) has no
Lean value of its type. The translator carries it as its bytes (`Zig.Bytes T`,
`Air2Lean/UndefFlow.lean`): the undefined part stays undefined, and a read of a part decodes only
that part.

* `Bytes.part`, `Bytes.item`, `Bytes.option`, `Bytes.errUnion`, `Bytes.variant`: the parts of such a
  value, without decoding them. The flag of an optional, the code of an error union and the tag of a
  union are decoded, so an undefined one throws `.unspecified`.
* `loadCopy`: a load of such a value from memory. A copy in Zig is a copy of the value, so the bytes
  that belong to no part (padding, the payload of `null` or of an inactive variant) are undefined in
  the copy, and a part whose bytes are no value of its type (`Bytes.Copy.leaf`) is as undefined or as
  illegal as in a load of that part alone. The copy is never more defined than `Zig.load`'s value.
-/

namespace Zig

/-! ## Parts -/

/-- The `n` bytes at `off`: a part of type `β`. -/
def Bytes.part (β : Type) {α : Type} (bs : Bytes α) (off n : Nat) : Bytes β :=
  bs.extract off (off + n)

/-- Item `i` of an array of `len` items of `n` bytes; `.illegal` out of bounds, as `Zig.vindex`. -/
def Bytes.item (β : Type) {α : Type} {w : Nat} (bs : Bytes α) (len n : Nat) (i : BitVec w) :
    Result (Bytes β) :=
  if i.toNat < len then pure (bs.part β (i.toNat * n) n) else throw .illegal

/-- An optional with a flag byte (`Enc (Option α)`) whose payload has `n` bytes. -/
def Bytes.option {α : Type} (n : Nat) (bs : Bytes (Option α)) : Result (Option (Bytes α)) :=
  match (bs[n]? : Option Byte) with
  | some (.int x) =>
    if x = 0 then pure none else if x = 1 then pure (some (bs.part α 0 n)) else throw .illegal
  | _ => throw .unspecified

/-- An error union with `bits`-bit codes and a payload of `n` bytes at alignment `align`. `dom`: the
declared error set, `none` for `anyerror`. -/
def Bytes.errUnion {α : Type} (bits : Nat) (dom : Option ErrorDomain) (n align : Nat)
    (bs : Bytes (Except ErrName α)) : Result (Except ErrName (Bytes α)) := do
  let (eo, po) := errUnionOffsetsW bits n align
  match ← errOfBytesW bits (bs.extract eo (eo + errCodeSize bits)) with
  | none => pure (.ok (bs.part α po n))
  | some e =>
    if dom.all (·.names.contains e) then pure (.error e) else throw .unspecified

/-- An error union's payload decoded from its bytes. -/
def Bytes.okValue (α : Type) [Enc α] : Except ErrName (Bytes α) → Result (Except ErrName α)
  | .error e => pure (.error e)
  | .ok bs => .ok <$> bs.get α 0

/-- The payload (`n` bytes at `off`) of the variant `tag` of a tagged union, whose tag is at `to`;
`.illegal` if another variant is active. -/
def Bytes.variant (β : Type) {α τ : Type} [Enc τ] [DecidableEq τ] (bs : Bytes α) (tag : τ)
    (to off n : Nat) : Result (Bytes β) := do
  let t ← Bytes.get τ bs to
  if t = tag then pure (bs.part β off n) else throw .illegal

/-! ## A copy from memory -/

/-- How the bytes of a value are copied: from the memory's blocks (`decodeLoad`) and the bytes read
to the bytes of the copy. -/
abbrev Bytes.Copy := Array Block → Array Byte → Result (Array Byte)

/-- A part copied as one value: the bytes of the value read; all undefined if it is unspecified. -/
def Bytes.Copy.leaf (α : Type) [Enc α] : Bytes.Copy := fun blocks bs =>
  tryCatch (Enc.encode <$> (decodeLoad blocks bs : Result α)) fun
    | .unspecified => pure (Array.replicate (Enc.size α) .undef)
    | e => throw e

/-- `len` items of `n` bytes, each copied by `c`. -/
def Bytes.Copy.items (len n : Nat) (c : Bytes.Copy) : Bytes.Copy := fun blocks bs => do
  let xs ← (Array.range len).mapM fun i => c blocks (bs.extract (i * n) (i * n + n))
  pure xs.flatten

/-- `size` bytes with a part of `n` bytes at each offset, copied by its own `Copy`; the other bytes
are padding. -/
def Bytes.Copy.fields (size : Nat) (parts : List (Nat × Nat × Bytes.Copy)) : Bytes.Copy :=
  fun blocks bs =>
    parts.foldlM (init := Array.replicate size .undef) fun acc (off, n, c) => do
      pure (writeBytes acc off (← c blocks (bs.extract off (off + n))))

/-- An optional of `size` bytes with a flag byte after its payload of `n` bytes. -/
def Bytes.Copy.option (size n : Nat) (c : Bytes.Copy) : Bytes.Copy := fun blocks bs =>
  match (bs[n]? : Option Byte) with
  | some (.int x) =>
    if x = 0 then pure (writeBytes (Array.replicate size .undef) n #[.int 0])
    else if x = 1 then
      Bytes.Copy.fields size [(0, n, c), (n, 1, fun _ _ => pure #[.int 1])] blocks bs
    else throw .illegal
  | _ => pure (Array.replicate size .undef)

/-- An error union of `size` bytes with `bits`-bit codes and a payload of `n` bytes at alignment
`align`; `dom` as in `Bytes.errUnion`. The payload is copied only without an error; all undefined
without a code. -/
def Bytes.Copy.errUnion (bits : Nat) (dom : Option ErrorDomain) (size n align : Nat)
    (c : Bytes.Copy) : Bytes.Copy := fun blocks bs =>
  let (eo, po) := errUnionOffsetsW bits n align
  let k := errCodeSize bits
  tryCatch (do
    match ← errOfBytesW bits (bs.extract eo (eo + k)) with
    | none => pure [(eo, k, fun _ _ => pure (errBytesW bits none)), (po, n, c)]
    | some e =>
      if dom.all (·.names.contains e) then pure [(eo, k, fun _ _ => pure (errBytesW bits (some e)))]
      else throw .unspecified) (fun
    | .unspecified => pure []
    | e => throw e) >>= fun parts => Bytes.Copy.fields size parts blocks bs

/-- A tagged union of `size` bytes with the tag at `to` and the payload at `po`: the active
variant's payload (its size and `Copy`) is copied. All undefined without a tag. -/
def Bytes.Copy.tagged (τ : Type) [Enc τ] (size to po : Nat) (variant : τ → Nat × Bytes.Copy) :
    Bytes.Copy := fun blocks bs =>
  let t := Enc.size τ
  tryCatch (do
    let tag ← (Enc.decode (bs.extract to (to + t)) : Result τ)
    let (n, c) := variant tag
    pure [(to, t, fun _ _ => pure (Enc.encode tag)), (po, n, c)]) (fun
    | .unspecified => pure []
    | e => throw e) >>= fun parts => Bytes.Copy.fields size parts blocks bs

/-- A load of a value of `size` bytes that can have undefined parts, copied by `c`. -/
def loadCopy (α : Type) (size align : Nat) (p : Ptr) (c : Bytes.Copy) : MemM (Bytes α) := do
  let bs ← loadBytes p size align
  c (← get).blocks bs

end Zig
