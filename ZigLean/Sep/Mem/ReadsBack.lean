import ZigLean.Mem.TupleLaws
import ZigLean.Mem.ErrWidthLemmas
import ZigLean.Sep.Mem.Struct
import ZigLean.Sep.Mem.Try

/-!
# A value stored with one dictionary and loaded with another (library `Mem/ReadsBack`)

An in-memory coercion (`docs/aggregate-casts.md` §In-memory coercions) goes through a stack slot on
Zig 0.17.1: `?E1` is stored and `?E2` loaded, with a larger error set `E2`; the same for error
unions and for tuples with such fields. The two dictionaries are not lawful on their whole Lean type
(an error is a name, and only the names of the set are stored as valid errors), so `LawfulEnc`
does not say what the load reads.

`Enc.ReadsBack enc d v` (`Mem/Local.lean`) says it for one value: `d` reads `v` from the bytes
`enc v` (`enc` is the `encode` of the dictionary that stored it). It is the proposition of `fsym`'s
pure lemmas (`@[fsym]`, `Fsym/AutoAttr.lean`), one for each kind of storage: a lawful dictionary, an
error set, an optional error, an error union and an optional from their payload, and a tuple and a
struct from their fields. A payload or field needs no law of its type: it is itself only read back,
so an error union may hold a struct or a tagged union that names errors, at any depth. A tagged union
is read back from its active field by `Enc.ReadsBack.tagged` (`Mem/Tagged.lean`), which `fsym` applies
at the union's arm.

* **Every error width**: `Enc.StoresErrorUnion D bits e ok` says that the dictionary `D` stores
  an error union as `Enc.errorUnionWithW bits e`, for the errors that `ok` admits. Each dictionary of
  the translator has it (a declared set or not, the default 16 bits or another `--error-limit`), so
  one lemma covers each pair of them, the type's own instance too.
* **Optionals** need prefix decoding of the payload (`PrefixDecode`, as the payload rules of
  `Mem/Try.lean` do): the payload is decoded from the whole optional's bytes.

The steps are a store into a stack block and the load from it (`storeBlock_readsBack`,
`loadBlock_readsBack`, `Mem/Local.lean`), the block's bytes as a typed cell, at which the typed rules
apply (`pts_fold_readsBack`, `Mem/Struct.lean`), and a store into a typed cell or a field of one
(`store_readsBack`, `encField_store_readsBack`). The `@[fsym_arith]` lemmas give the size of what
these dictionaries write, for any value: the extent of the store.
-/

namespace Zig

open FAssn

/-- A lawful dictionary reads back every value. -/
@[fsym] theorem Enc.ReadsBack.lawful {α : Type} [Enc α] [LawfulEnc α] (v : α) :
    Enc.ReadsBack Enc.encode (inferInstanceAs (Enc α)) v :=
  ⟨LawfulEnc.size_encode v, LawfulEnc.decode_encode v⟩

/-! ## Errors -/

attribute [fsym_arith] errorEnc_size_encode

@[fsym_arith] theorem optionalErrorEnc_size_encode (d : ErrorDomain) (o : Option ErrName) :
    ((optionalErrorEnc d).encode o).size = 2 := by
  cases o with
  | none => rfl
  | some e => exact errorEnc_size_encode d e

/-- An error set: the error is in both sets. -/
@[fsym] theorem Enc.ReadsBack.error {d d' : ErrorDomain} {e : ErrName}
    (h : d.names.contains e = true) (h' : d'.names.contains e = true) :
    Enc.ReadsBack (errorEnc d).encode (errorEnc d') e where
  size_encode := errorEnc_size_encode d e
  decode_encode := by
    have he : (errorEnc d).encode e = (errorEnc d').encode e := by
      show (if d.names.contains e then _ else _) = if d'.names.contains e then _ else _
      rw [h, h']
    rw [he]
    exact errorEnc_roundtrip d' e h'

/-- An optional error: null, or an error of both sets. -/
@[fsym] theorem Enc.ReadsBack.optionalError {d d' : ErrorDomain} {o : Option ErrName}
    (h : o.all d.names.contains = true) (h' : o.all d'.names.contains = true) :
    Enc.ReadsBack (optionalErrorEnc d).encode (optionalErrorEnc d') o where
  size_encode := optionalErrorEnc_size_encode d o
  decode_encode := by
    have he : (optionalErrorEnc d).encode o = (optionalErrorEnc d').encode o := by
      cases o with
      | none => rfl
      | some e =>
        simp only [Option.all_some] at h h'
        show (if d.names.contains e then _ else _) = if d'.names.contains e then _ else _
        rw [h, h']
    rw [he]
    refine optionalErrorEnc_roundtrip d' o fun x hx => ?_
    subst hx
    simpa only [Option.all_some] using h'

/-! ## Error unions -/

/-- The dictionary `D` stores an error union as `Enc.errorUnionWithW bits e` does (the payload by
`e`, an error integer of `bits` bits), for the errors that `ok` admits. -/
class Enc.StoresErrorUnion {α : Type} (D : Enc (Except ErrName α)) (bits : outParam Nat)
    (e : outParam (Enc α)) (ok : outParam (ErrName → Bool)) : Prop where
  size_eq : D.size = (Enc.errorUnionWithW bits e).size
  encode_eq : ∀ {w : Except ErrName α}, (errTagOf w).all ok = true →
    D.encode w = (Enc.errorUnionWithW bits e).encode w
  decode_eq : ∀ {bs : Array Byte} {w : Except ErrName α}, (errTagOf w).all ok = true →
    (Enc.errorUnionWithW bits e).decode bs = pure w → D.decode bs = pure w

instance {α : Type} {bits : Nat} {e : Enc α} :
    Enc.StoresErrorUnion (Enc.errorUnionWithW bits e) bits e (fun _ => true) :=
  ⟨rfl, fun _ => rfl, fun _ h => h⟩

instance {α : Type} {bits : Nat} {d : ErrorDomain} {e : Enc α} :
    Enc.StoresErrorUnion (errorUnionEncW bits d e) bits e d.names.contains where
  size_eq := rfl
  encode_eq {w} h := by
    cases w with
    | ok => rfl
    | error x =>
      simp only [errTagOf, Option.all_some] at h
      show (if d.names.contains x then _ else _) = _
      rw [ite_eq_left h]
  decode_eq {bs w} h hd := by
    show ((Enc.errorUnionWithW bits e).decode bs >>= _) = _
    rw [hd]
    cases w with
    | ok => rfl
    | error x =>
      simp only [errTagOf, Option.all_some] at h
      show (if d.names.contains x then _ else _) = _
      rw [ite_eq_left h]

instance {α : Type} {e : Enc α} : Enc.StoresErrorUnion (Enc.errorUnionWith e) 16 e (fun _ => true) := by
  rw [← errorUnionWithW_sixteen]; infer_instance

instance {α : Type} [e : Enc α] :
    Enc.StoresErrorUnion (inferInstanceAs (Enc (Except ErrName α))) 16 e (fun _ => true) :=
  inferInstanceAs (Enc.StoresErrorUnion (Enc.errorUnionWith e) 16 e (fun _ => true))

instance {α : Type} {d : ErrorDomain} {e : Enc α} :
    Enc.StoresErrorUnion (errorUnionEnc d e) 16 e d.names.contains := by
  rw [← errorUnionEncW_sixteen]; infer_instance

section ErrorUnion

variable {α : Type} {bits : Nat} {e e' : Enc α}

/-- The decode of an error union: its code, then on success its payload. -/
theorem Enc.errorUnionWithW_decode (bs : Array Byte) :
    (Enc.errorUnionWithW bits e).decode bs = (errOfBytesW bits
        (bs.extract (errUnionOffsetsW bits e.size e.align).1
          ((errUnionOffsetsW bits e.size e.align).1 + errCodeSize bits)) >>= fun
      | none => Except.ok <$> e.decode (bs.extract (errUnionOffsetsW bits e.size e.align).2
          ((errUnionOffsetsW bits e.size e.align).2 + e.size))
      | some x => pure (.error x)) := by
  unfold Enc.errorUnionWithW
  dsimp only
  congr 1

/-- The code and the payload that a union's dictionary wrote, read with another payload
dictionary of the same size and alignment. -/
theorem Enc.ReadsBack.errorUnionWithW_ok {y : α} (hb : ValidErrBits bits) (hs : e.size = e'.size)
    (ha : e.align = e'.align) (h : Enc.ReadsBack e.encode e' y) :
    Enc.ReadsBack (Enc.errorUnionWithW bits e).encode (Enc.errorUnionWithW bits e') (.ok y) := by
  obtain ⟨h1, h2, hd⟩ := errUnionW_bounds bits e'.size e'.align
  have hy := h.size_encode
  have he : (Enc.errorUnionWithW bits e).encode (.ok y) =
      writeBytes (writeBytes (Array.replicate (errUnionSizeW bits e'.size e'.align) .undef)
        (errUnionOffsetsW bits e'.size e'.align).1 (errBytesW bits none))
        (errUnionOffsetsW bits e'.size e'.align).2 (e.encode y) := by
    rw [← hs, ← ha]; rfl
  have hc : (errBytesW bits none).size = errCodeSize bits := errBytesW_size ..
  have ha1 : (writeBytes (Array.replicate (errUnionSizeW bits e'.size e'.align) Byte.undef)
      (errUnionOffsetsW bits e'.size e'.align).1 (errBytesW bits none)).size =
        errUnionSizeW bits e'.size e'.align := by
    rw [writeBytes_size _ _ _ (by rw [Array.size_replicate]; omega), Array.size_replicate]
  refine ⟨?_, ?_⟩
  · rw [he, writeBytes_size _ _ _ (by omega)]; exact ha1
  · have hp := extract_writeBytes (writeBytes (Array.replicate (errUnionSizeW bits e'.size e'.align)
      Byte.undef) (errUnionOffsetsW bits e'.size e'.align).1 (errBytesW bits none))
      (errUnionOffsetsW bits e'.size e'.align).2 (e.encode y) (by omega)
    have hx := extract_writeBytes_disjoint (writeBytes (Array.replicate
      (errUnionSizeW bits e'.size e'.align) Byte.undef) (errUnionOffsetsW bits e'.size e'.align).1
      (errBytesW bits none)) (errUnionOffsetsW bits e'.size e'.align).2 (e.encode y)
      (errUnionOffsetsW bits e'.size e'.align).1 (errCodeSize bits) (by omega) (by omega) (by omega)
    have hx' := extract_writeBytes (Array.replicate (errUnionSizeW bits e'.size e'.align) Byte.undef)
      (errUnionOffsetsW bits e'.size e'.align).1 (errBytesW bits none)
      (by rw [Array.size_replicate]; omega)
    rw [hc] at hx'
    rw [hy] at hp
    rw [he]
    rw [Enc.errorUnionWithW_decode, hx, hx', errOfBytesW_errBytesW hb]
    show Except.ok <$> e'.decode (Array.extract _ (errUnionOffsetsW bits e'.size e'.align).2 _) = _
    rw [hp, h.decode_encode]
    rfl

theorem Enc.ReadsBack.errorUnionWithW_error {x : ErrName} (hb : ValidErrBits bits)
    (hs : e.size = e'.size) (ha : e.align = e'.align) :
    Enc.ReadsBack (Enc.errorUnionWithW bits e).encode (Enc.errorUnionWithW bits e') (.error x) := by
  obtain ⟨h1, -, -⟩ := errUnionW_bounds bits e'.size e'.align
  have he : (Enc.errorUnionWithW bits e).encode (.error x) =
      writeBytes (Array.replicate (errUnionSizeW bits e'.size e'.align) .undef)
        (errUnionOffsetsW bits e'.size e'.align).1 (errBytesW bits (some x)) := by
    rw [← hs, ← ha]; rfl
  have hc : (errBytesW bits (some x)).size = errCodeSize bits := errBytesW_size ..
  refine ⟨?_, ?_⟩
  · rw [he, writeBytes_size _ _ _ (by rw [Array.size_replicate]; omega)]
    exact Array.size_replicate ..
  · have hx := extract_writeBytes (Array.replicate (errUnionSizeW bits e'.size e'.align) Byte.undef)
      (errUnionOffsetsW bits e'.size e'.align).1 (errBytesW bits (some x))
      (by rw [Array.size_replicate]; omega)
    rw [hc] at hx
    rw [he]
    rw [Enc.errorUnionWithW_decode, hx, errOfBytesW_errBytesW hb]
    rfl

variable {ok ok' : ErrName → Bool} {D D' : Enc (Except ErrName α)}

/-- Two dictionaries of error unions of one error width. -/
theorem Enc.ReadsBack.errorUnion_of [hD : Enc.StoresErrorUnion D bits e ok]
    [hD' : Enc.StoresErrorUnion D' bits e' ok'] {w : Except ErrName α}
    (hw : (errTagOf w).all ok = true) (hw' : (errTagOf w).all ok' = true)
    (h : Enc.ReadsBack (Enc.errorUnionWithW bits e).encode (Enc.errorUnionWithW bits e') w) :
    Enc.ReadsBack D.encode D' w :=
  ⟨by rw [hD.encode_eq hw, hD'.size_eq]; exact h.size_encode,
    hD'.decode_eq hw' (by rw [hD.encode_eq hw]; exact h.decode_encode)⟩

/-- **An error union whose payload dictionary is lawful**: a payload, or an error of both sets. -/
@[fsym] theorem Enc.ReadsBack.errorUnion [Enc.StoresErrorUnion D bits e ok]
    [Enc.StoresErrorUnion D' bits e ok'] [hl : @LawfulEnc α e] {w : Except ErrName α}
    (hb : ValidErrBits bits) (h : (errTagOf w).all ok = true) (h' : (errTagOf w).all ok' = true) :
    Enc.ReadsBack D.encode D' w :=
  .errorUnion_of h h' (by
    cases w with
    | ok y => exact .errorUnionWithW_ok hb rfl rfl ⟨hl.size_encode y, hl.decode_encode y⟩
    | error => exact .errorUnionWithW_error hb rfl rfl)

/-- **An error union that holds a payload**, which its own dictionaries only read back. -/
@[fsym] theorem Enc.ReadsBack.errorUnion_ok [Enc.StoresErrorUnion D bits e ok]
    [Enc.StoresErrorUnion D' bits e' ok'] {y : α} (hb : ValidErrBits bits)
    (hs : e.size = e'.size) (ha : e.align = e'.align) (h : Enc.ReadsBack e.encode e' y) :
    Enc.ReadsBack D.encode D' (.ok y) :=
  .errorUnion_of rfl rfl (.errorUnionWithW_ok hb hs ha h)

/-- **An error union that holds an error** of both sets: nothing about the payload's dictionaries
but their size and alignment. -/
@[fsym] theorem Enc.ReadsBack.errorUnion_error [Enc.StoresErrorUnion D bits e ok]
    [Enc.StoresErrorUnion D' bits e' ok'] {x : ErrName} (hb : ValidErrBits bits)
    (hs : e.size = e'.size) (ha : e.align = e'.align) (h : ok x = true) (h' : ok' x = true) :
    Enc.ReadsBack D.encode D' (.error x) :=
  .errorUnion_of h h' (.errorUnionWithW_error hb hs ha)

end ErrorUnion

/-! ## Optionals -/

/-- The dictionary `D` stores an optional as its payload by `e`, then a flag (`Enc.optionWith`). -/
class Enc.StoresOption {α : Type} (D : Enc (Option α)) (e : outParam (Enc α)) : Prop where
  eq : D = Enc.optionWith e

instance {α : Type} {e : Enc α} : Enc.StoresOption (Enc.optionWith e) e := ⟨rfl⟩
instance {α : Type} [e : Enc α] : Enc.StoresOption (instEncOption (α := α)) e := ⟨rfl⟩

instance {α : Type} {e : Enc α} : @PrefixDecode _ (Enc.errorUnionWith e) :=
  letI := e; inferInstanceAs (PrefixDecode (Except ErrName α))

instance {α : Type} {d : ErrorDomain} {e : Enc α} : @PrefixDecode _ (errorUnionEnc d e) :=
  letI := errorUnionEnc d e
  ⟨fun bs hs => by
    show ((Enc.errorUnionWith e).decode bs >>= _) = ((Enc.errorUnionWith e).decode _ >>= _)
    rw [@PrefixDecode.decode_prefix _ (Enc.errorUnionWith e) _ bs hs]
    rfl⟩

section Option

variable {α : Type} {e e' : Enc α} {D D' : Enc (Option α)}

@[fsym] theorem Enc.ReadsBack.option_some [hD : Enc.StoresOption D e] [hD' : Enc.StoresOption D' e']
    [hp : @PrefixDecode α e'] {y : α} (hs : e.size = e'.size) (ha : e.align = e'.align)
    (h : Enc.ReadsBack e.encode e' y) : Enc.ReadsBack D.encode D' (some y) := by
  rw [hD.eq, hD'.eq]
  have hy := h.size_encode
  have hle : e'.size + 1 ≤ alignUp (e'.size + 1) e'.align := le_alignUp _ _
  have he : (Enc.optionWith e).encode (some y) =
      (e.encode y ++ #[Byte.int 1]) ++ Array.replicate (alignUp (e'.size + 1) e'.align -
        (e.encode y ++ #[Byte.int 1]).size) .undef := by rw [← hs, ← ha]; rfl
  have hz : ((Enc.optionWith e).encode (some y)).size = alignUp (e'.size + 1) e'.align := by
    rw [he]; simp only [Array.size_append, Array.size_replicate, hy, List.size_toArray,
      List.length_cons, List.length_nil]; omega
  refine ⟨hz, ?_⟩
  letI := e'
  refine opt_decode_of (α := α) (by rw [hz]; exact hle) ?_ ?_
  · rw [he, Array.append_assoc, Array.getElem?_append_right (by rw [hy]; exact Nat.le_refl _), hy]
    rw [Nat.sub_self, Array.getElem?_append_left (by simp)]; rfl
  · rw [he, Array.append_assoc, show Enc.size α = (e.encode y).size from hy.symm,
      Array.extract_append_left]
    simpa using h.decode_encode

@[fsym] theorem Enc.ReadsBack.option_none [hD : Enc.StoresOption D e] [hD' : Enc.StoresOption D' e']
    (hs : e.size = e'.size) (ha : e.align = e'.align) : Enc.ReadsBack D.encode D' none := by
  rw [hD.eq, hD'.eq]
  have hle : e'.size + 1 ≤ alignUp (e'.size + 1) e'.align := le_alignUp _ _
  have he : (Enc.optionWith e).encode none =
      (Array.replicate e'.size .undef ++ #[Byte.int 0]) ++ Array.replicate (alignUp (e'.size + 1) e'.align -
        (Array.replicate e'.size Byte.undef ++ #[Byte.int 0]).size) .undef := by rw [← hs, ← ha]; rfl
  have hz : ((Enc.optionWith e).encode none).size = alignUp (e'.size + 1) e'.align := by
    rw [he]; simp only [Array.size_append, Array.size_replicate, List.size_toArray,
      List.length_cons, List.length_nil]; omega
  refine ⟨hz, ?_⟩
  have hf : ((Enc.optionWith e).encode none)[e'.size]? = some (.int 0) := by
    rw [he, Array.append_assoc, Array.getElem?_append_right (by simp), Array.size_replicate,
      Nat.sub_self, Array.getElem?_append_left (by simp)]; rfl
  show (match ((Enc.optionWith e).encode none)[e'.size]? with
    | some (.int 0) => _ | some (.int 1) => _ | some (.int _) => _ | _ => _) = _
  rw [hf]
  rfl

end Option

/-! ## Tuples -/

@[fsym_arith] theorem Enc.tupleLast_size_encode {α : Type} {size align off : Nat} (e : Enc α)
    (v : α) (h : off + (e.encode v).size ≤ size) :
    ((Enc.tupleLast size align off e).encode v).size = size := by
  show (writeBytes (Array.replicate size Byte.undef) off (e.encode v)).size = size
  rw [writeBytes_size _ _ _ (by rw [Array.size_replicate]; exact h)]
  exact Array.size_replicate ..

@[fsym_arith] theorem Enc.tupleCons_size_encode {α β : Type} {off : Nat} (e : Enc α) (r : Enc β)
    (p : α × β) (h : off + (e.encode p.1).size ≤ (r.encode p.2).size) :
    ((Enc.tupleCons off e r).encode p).size = (r.encode p.2).size :=
  writeBytes_size _ _ _ h

/-- The last field of a tuple. -/
@[fsym] theorem Enc.ReadsBack.tupleLast {α : Type} {size align off : Nat} {e d : Enc α} {v : α}
    (h : Enc.ReadsBack e.encode d v) (hfit : off + d.size ≤ size) :
    Enc.ReadsBack (Enc.tupleLast size align off e).encode (Enc.tupleLast size align off d) v where
  size_encode := Enc.tupleLast_size_encode e v (by rw [h.size_encode]; exact hfit)
  decode_encode :=
    Enc.tupleLast_decode_write (size := size) (align := align)
      (by rw [Array.size_replicate]; exact hfit) h.size_encode h.decode_encode

/-- A field before the others, whose bytes they do not read (`Enc.Ignores`). -/
@[fsym] theorem Enc.ReadsBack.tupleCons {α β : Type} {off : Nat} {e d : Enc α} {r s : Enc β}
    {p : α × β} (h : Enc.ReadsBack e.encode d p.1) (hr : Enc.ReadsBack r.encode s p.2)
    (hfit : off + d.size ≤ s.size) (hi : s.Ignores off d.size) :
    Enc.ReadsBack (Enc.tupleCons off e r).encode (Enc.tupleCons off d s) p where
  size_encode := (Enc.tupleCons_size_encode e r p
    (by rw [h.size_encode, hr.size_encode]; exact hfit)).trans hr.size_encode
  decode_encode := by
    have hx := extract_writeBytes (r.encode p.2) off (e.encode p.1)
      (by rw [h.size_encode, hr.size_encode]; exact hfit)
    rw [h.size_encode] at hx
    show (@Enc.decodeAt _ d (writeBytes (r.encode p.2) off (e.encode p.1)) off >>= fun a =>
      s.decode (writeBytes (r.encode p.2) off (e.encode p.1)) >>= fun b => pure (a, b)) = pure p
    rw [hi _ _ hr.size_encode h.size_encode (by rw [hr.size_encode]; exact hfit), hr.decode_encode]
    simp only [Enc.decodeAt, hx, h.decode_encode, pure_bind]

attribute [fsym] Enc.tupleLast_ignores Enc.tupleCons_ignores

/-! ## Structs -/

attribute [fsym] Enc.ReadsBack.record Enc.Parts.ReadsBack.last Enc.Parts.ReadsBack.cons

/-! ## The rules

They are for the dictionaries that name errors, which no `LawfulEnc` covers: `Enc.NamesErrors`
selects them (a rule without its instance is dropped before its precondition is planned), and every
other store keeps its own rule. -/

/-- The dictionary writes an error of a finite set somewhere. It says nothing more: the rules below
prove `Enc.ReadsBack` of the value. -/
class Enc.NamesErrors {α : Type} (d : Enc α) : Prop

instance {d : ErrorDomain} : Enc.NamesErrors (errorEnc d) := ⟨⟩
instance {d : ErrorDomain} : Enc.NamesErrors (optionalErrorEnc d) := ⟨⟩
instance {α : Type} {d : ErrorDomain} {e : Enc α} : Enc.NamesErrors (errorUnionEnc d e) := ⟨⟩
instance {α : Type} {bits : Nat} {d : ErrorDomain} {e : Enc α} :
    Enc.NamesErrors (errorUnionEncW bits d e) := ⟨⟩
instance {α : Type} {size align off : Nat} {e : Enc α} [Enc.NamesErrors e] :
    Enc.NamesErrors (Enc.tupleLast size align off e) := ⟨⟩
instance {α β : Type} {off : Nat} {e : Enc α} {r : Enc β} [Enc.NamesErrors e] :
    Enc.NamesErrors (Enc.tupleCons off e r) := ⟨⟩
instance {α β : Type} {off : Nat} {e : Enc α} {r : Enc β} [Enc.NamesErrors r] :
    Enc.NamesErrors (Enc.tupleCons off e r) := ⟨⟩

namespace FTotalTriple

variable {T : Type} {d : Enc T}

/-- **A store into a typed cell** of a value that its dictionary reads back. -/
@[fsym] theorem store_readsBack [Enc.NamesErrors d] {q : Ptr} {a : Nat} {v w : T}
    (h : Enc.ReadsBack d.encode d w) (hn : 0 < d.size) :
    FTotalTriple (up (@pts T d q a v)) (@Zig.store T d a q w) (fun _ => up (@pts T d q a w)) :=
  up_view' fun _ ⟨A, S, K, bs, ha, hsz, _, hb, hK⟩ => by
    have hw := h.size_encode
    letI := d
    have t := store_bytesAt (q := q) (k := 0) (al := a) (A := A) (S := S) (K := K) (bs := bs) w
      (hw ▸ hn) (by omega) (by simpa using ha) hK
    simp only [Int.natCast_zero, Ptr.add_zero, writeBytes_all (hw.trans hsz.symm)] at t
    exact ⟨_, _, t, hb, fun _ _ hb' => ⟨A, S, K, _, ha, hw, h.decode_encode, hb', hK⟩⟩

/-- **A store into a field** of a typed value `s` (`EncField`), of a value that the field's
dictionary reads back: the value becomes `set s w`. -/
@[fsym] theorem encField_store_readsBack [Enc.NamesErrors d] {V : Type} [Enc V] {q : Ptr}
    {a b : Nat} {k : Int} {s : V} {get : V → T} {set : V → T → V} {w : T}
    (hf : @EncField V T _ d k.toNat get set) (h : Enc.ReadsBack d.encode d w) (hn : 0 < d.size)
    (hb : b ∣ a) (h0 : 0 ≤ k) (ho : b ∣ k.toNat) :
    FTotalTriple (up (pts q a s)) (@Zig.store T d b (q.add k) w) (fun _ => up (pts q a (set s w))) :=
  up_view' fun _ ⟨A, S, K, bs, ha, hsz, hv, hbs, hK⟩ => by
    letI := d
    have hw := h.size_encode
    have hfit := hf.fit
    have t := store_bytesAt (q := q) (k := k.toNat) (al := b) (A := A) (S := S) (K := K) (bs := bs) w
      (hw ▸ hn) (by omega) (mod_add_dvd ha hb ho) hK
    rw [Int.toNat_of_nonneg h0] at t
    exact ⟨_, _, t, hbs, fun _ _ hb' => ⟨A, S, K, _, ha,
      (writeBytes_size _ _ _ (by omega)).trans hsz, hf.set_dec hsz hv hw h.decode_encode, hb', hK⟩⟩

/-- `encField_store_readsBack` at byte 0. -/
@[fsym] theorem encField_store0_readsBack [Enc.NamesErrors d] {V : Type} [Enc V] {q : Ptr}
    {a b : Nat} {s : V} {get : V → T} {set : V → T → V} {w : T}
    (hf : @EncField V T _ d 0 get set) (h : Enc.ReadsBack d.encode d w) (hn : 0 < d.size)
    (hb : b ∣ a) :
    FTotalTriple (up (pts q a s)) (@Zig.store T d b q w) (fun _ => up (pts q a (set s w))) := by
  have t := encField_store_readsBack (k := 0) (q := q) (s := s) hf h hn hb (Int.le_refl 0) (Nat.dvd_zero b)
  rwa [Ptr.add_zero] at t

end FTotalTriple

end Zig
