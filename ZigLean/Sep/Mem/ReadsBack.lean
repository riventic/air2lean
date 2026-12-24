import ZigLean.Mem.TupleLaws
import ZigLean.Sep.Mem.Try

/-!
# A value stored with one dictionary and loaded with another (library `Mem/ReadsBack`)

An in-memory coercion (`docs/aggregate-casts.md` §In-memory coercions) goes through a stack slot on
Zig 0.17.1: `?E1` is stored and `?E2` loaded, with a larger error set `E2`; the same for error
unions and for tuples with such fields. The two dictionaries are not lawful on their whole Lean type
(an error is a name, and only the names of the set are stored as valid errors), so `LawfulEnc`
does not say what the load reads.

`Enc.ReadsBack enc d v` says it for one value: `d` reads `v` from the bytes `enc v` (`enc` is the
`encode` of the dictionary that stored it). It is the proposition of `fsym`'s pure lemmas
(`@[fsym]`, `Fsym/AutoAttr.lean`), one for each kind of storage: a lawful dictionary, an error set,
an optional error, an error union, and a tuple from its fields. The steps are a store into a typed
cell or a field of one (`store_readsBack`, `encField_store_readsBack`) and the load from the stack slot
(`loadBlock_readsBack`). The `@[fsym_arith]` lemmas give the size of what these dictionaries write,
for any value: the extent of the store.
-/

namespace Zig

open FAssn

/-- `d` reads the value `v` from the bytes `enc v`. -/
structure Enc.ReadsBack {α : Type} (enc : α → Array Byte) (d : Enc α) (v : α) : Prop where
  size_encode : (enc v).size = d.size
  decode_encode : d.decode (enc v) = pure v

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

/-- An error union with a lawful payload: a payload, or an error of both sets. -/
@[fsym] theorem Enc.ReadsBack.errorUnion {α : Type} [Enc α] [LawfulEnc α] {d d' : ErrorDomain}
    {w : Except ErrName α} (h : (errTagOf w).all d.names.contains = true)
    (h' : (errTagOf w).all d'.names.contains = true) :
    Enc.ReadsBack (errorUnionEnc d (inferInstanceAs (Enc α))).encode
      (errorUnionEnc d' (inferInstanceAs (Enc α))) w where
  size_encode := errorUnionEnc_size_encode w
  decode_encode := by
    show (errorUnionEnc d' inferInstance).decode ((errorUnionEnc d inferInstance).encode w) = _
    rw [errorUnionEnc_encode h]
    exact errorUnionEnc_decode (LawfulEnc.decode_encode w) h'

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

/-! ## The rules

They are for the dictionaries that name errors, which no `LawfulEnc` covers: `Enc.NamesErrors`
selects them (a rule without its instance is dropped before its precondition is planned), and every
other load and store keeps its own rule. -/

/-- The dictionary writes an error of a finite set somewhere. It says nothing more: the rules below
prove `Enc.ReadsBack` of the value. -/
class Enc.NamesErrors {α : Type} (d : Enc α) : Prop

instance {d : ErrorDomain} : Enc.NamesErrors (errorEnc d) := ⟨⟩
instance {d : ErrorDomain} : Enc.NamesErrors (optionalErrorEnc d) := ⟨⟩
instance {α : Type} {d : ErrorDomain} {e : Enc α} : Enc.NamesErrors (errorUnionEnc d e) := ⟨⟩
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

/-- **A load, with the dictionary `d`, of the value that another dictionary stored** at the start of
a block's bytes (`storeBlock`): it reads that value. -/
@[fsym] theorem loadBlock_readsBack [Enc.NamesErrors d] {enc : T → Array Byte} {p : Ptr}
    {A S : Nat} {K : BlockKind} {bs : Array Byte} {b : BlockId} {al : Nat} {w : T}
    (hpb : p.block = some b) (h : Enc.ReadsBack enc d w) (hn : 0 < d.size) (hk : d.size ≤ bs.size)
    (ha : (A + p.off.toNat) % al = 0) :
    FTotalTriple (up (bytesAt p A S K (writeBytes bs 0 (enc w))) ⋆ bext b S K)
      (@Zig.load T d al p)
      (fun x => ⟪x = w⟫ ⋆ (up (bytesAt p A S K (writeBytes bs 0 (enc w))) ⋆ bext b S K)) := by
  have hw := h.size_encode
  refine @FTotalTriple.loadBlock T d p A S K _ b al w hpb hn
    (by rw [writeBytes_size _ _ _ (by omega)]; exact hk) ?_ ha
  have hx := extract_writeBytes bs 0 (enc w) (by omega)
  rw [hw, Nat.zero_add] at hx
  show d.decode ((writeBytes bs 0 (enc w)).extract 0 d.size) = pure w
  rw [hx]
  exact h.decode_encode

end FTotalTriple

end Zig
