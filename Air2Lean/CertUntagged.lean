import Air2Lean.CertPacked
import Air2Lean.SemCarried

/-!
# `extern` and `packed` unions in certificates

An `extern` or `packed` union has no tag. The interpreter holds its value as its bytes (`Value.bytes`), the generated
code as the structure `U` with the one field `bytes : Vector Zig.Byte size`. So the encoding is the one of the bytes,
whatever they are (`encRaw`, `decRaw`), at every size, byte order and pointer width. This file proves once, for every
such union and every field with a law:

* `Typed.rawUnion`, `Stored.rawUnion`, `Stored.paddedUnion`: the values of the type, and its dictionary in memory;
* `Cert.PackedLaw.union`: a packed union is a packed value, so its constant from bits, `==`, `@bitCast`, place in a
  packed struct and access through a pointer to bits are those of every packed value;
* `rawFieldVal_ext`, `rawFieldVal_pkd`, `rawInit_ext`, `rawInit_pkd`: a field read and `union_init`.
-/

namespace Air2Lean.Sem

open Zig (Result Packed)

/-! ## The bytes -/

section
variable {n : Nat}

theorem ofArray_toArray (b : Vector Zig.Byte n) : Zig.Raw.ofArray n b.toArray = b := by
  ext i hi
  simp [Zig.Raw.ofArray, Array.getD]

theorem toArray_ofArray {bs : Array Zig.Byte} (h : bs.size = n) : (Zig.Raw.ofArray n bs).toArray = bs := by
  subst h
  exact congrArg Vector.toArray (ofArray_toArray ⟨bs, rfl⟩)

/-- Undefined bytes after the end of `bs` are what `Raw.ofArray` puts there. -/
theorem ofArray_padTo (k : Nat) (bs : Array Zig.Byte) :
    Zig.Raw.ofArray n (Zig.padTo k bs) = Zig.Raw.ofArray n bs := by
  ext i hi
  simp only [Zig.Raw.ofArray, Vector.getElem_ofFn, Array.getD_eq_getD_getElem?, Zig.padTo, Array.getElem?_append]
  split
  · rfl
  · next h =>
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]
    by_cases hk : i - bs.size < k - bs.size <;> simp [hk]

/-- The bytes of the backing integer, in the order of the target. -/
theorem ofArray_intBytesOf {w : Nat} (k : Nat) (b : BitVec w) :
    Zig.Raw.ofArray n (Zig.PackedU.leBytes .big w (Zig.padTo k (Zig.intBytes b))) =
      Zig.Raw.ofArray n (Zig.intBytesOf .big b) := by
  have h : Zig.PackedU.leBytes .big w (Zig.padTo k (Zig.intBytes b)) = Zig.padTo k (Zig.intBytesOf .big b) := by
    have hs := Zig.intBytes_size b
    have hr : (Zig.intBytesOf .big b).size = (w + 7) / 8 := by
      simp [Zig.intBytesOf, Zig.ByteOrder.arrange, hs]
    simp only [Zig.PackedU.leBytes, Zig.padTo, hs, Zig.intBytesOf, Zig.ByteOrder.arrange]
    congr 1
    · rw [← hs]; simp
    · rw [← hs]; simp
  rw [h, ofArray_padTo]

end

/-! ## The bytes of an integer -/

/-- A byte of which the low `r` bits are defined. -/
private theorem ofDefBits_low {r : Nat} (h0 : 0 < r) (h8 : r < 8) {x : BitVec 8} (hx : x.toNat < 2 ^ r) :
    Zig.Byte.ofDefBits (Zig.lowMask8 r) x = .part r x := by
  have e : x &&& Zig.lowMask8 r = x := by
    have hr : 2 ^ r ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt h8)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, Zig.lowMask8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  have h : Zig.Byte.ofDefBits (Zig.lowMask8 r) x = .part r (x &&& Zig.lowMask8 r) := by
    match r, h0, h8 with
    | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ => rfl
  rw [h, e]

/-- The bytes of an integer, of which every bit is determined. -/
theorem bytes_int {w : Nat} (v : BitVec w) : Packed.bytes v = Zig.intBytes v := by
  show Zig.maskedBytes v (BitVec.allOnes w) = _
  apply Array.ext
  · simp [Zig.maskedBytes, Zig.intBytes]
  · intro i h1 _
    have hi : i < (w + 7) / 8 := by simpa [Zig.maskedBytes] using h1
    have hm : (BitVec.allOnes w).toNat >>> (8 * i) = 2 ^ (w - 8 * i) - 1 := by
      rw [BitVec.toNat_allOnes, Nat.shiftRight_eq_div_pow,
        show 2 ^ w = 2 ^ (8 * i) * 2 ^ (w - 8 * i) by rw [← Nat.pow_add]; congr 1; omega,
        Nat.mul_sub_div 0 _ _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)), Nat.zero_div]
    have hv : v.toNat >>> (8 * i) < 2 ^ (w - 8 * i) := by
      rw [Nat.shiftRight_eq_div_pow]
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add, show 8 * i + (w - 8 * i) = w by omega]
      exact v.isLt
    have hx : BitVec.ofNat 8 (v.toNat >>> (8 * i) % 256) = BitVec.ofNat 8 (v.toNat >>> (8 * i)) := by
      apply BitVec.eq_of_toNat_eq; simp
    simp only [Zig.maskedBytes, Zig.intBytes, Array.getElem_map, Array.getElem_range, hm, hx]
    generalize hr : w - 8 * i = r at hv ⊢
    split
    · next h8 =>
      have hp : 2 ^ r ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ h8)
      exact ofDefBits_low (by omega) h8 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hv)
    · next h8 =>
      have hm : BitVec.ofNat 8 (2 ^ r - 1) = BitVec.allOnes 8 := by
        apply BitVec.eq_of_toNat_eq
        have hp : 2 ^ r = 256 * 2 ^ (r - 8) := by rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_add]; congr 1; omega
        have := Nat.two_pow_pos (r - 8)
        simp only [BitVec.toNat_ofNat, BitVec.toNat_allOnes, hp]
        omega
      rw [hm, Zig.Byte.ofDefBits, ite_eq_left rfl]

section
variable {n w : Nat} (b : BitVec w)

/-- The translator makes a packed union of its backing integer with `PackedU.init`: what `Zig.Packed.ofBits` makes. -/
theorem init_int : Zig.PackedU.init n b = Zig.Raw.ofArray n (Zig.intBytes b) := by
  rw [Zig.PackedU.init, bytes_int]

theorem initOf_int : Zig.PackedU.initOf .big w n b = Zig.Raw.ofArray n (Zig.intBytesOf .big b) := by
  rw [Zig.PackedU.initOf, bytes_int, ofArray_intBytesOf]

theorem initOf_int_full :
    Zig.PackedU.initOf .big (8 * n) n b = Zig.Raw.ofArray n (Zig.PackedU.leBytes .big (8 * n) (Zig.padTo n (Zig.intBytes b))) := by
  rw [Zig.PackedU.initOf, bytes_int, show (8 * n + 7) / 8 = n by omega]

end

/-! ## Values -/

section
variable {U : Type} {size : Nat}

/-- The value of the union `u`: its bytes. -/
def encRaw (bytes : U → Vector Zig.Byte size) (u : U) : Value := .bytes (bytes u).toArray

def decRaw (mk : Vector Zig.Byte size → U) (v : Value) : U := mk (Zig.Raw.ofArray size v.toBytes)

variable {bytes : U → Vector Zig.Byte size} {mk : Vector Zig.Byte size → U}

theorem decRaw_encRaw (hm : ∀ u, mk (bytes u) = u) (u : U) : decRaw mk (encRaw bytes u) = u := by
  rw [decRaw, encRaw, Value.toBytes_bytes, ofArray_toArray, hm]

theorem encRaw_decRaw (hb : ∀ b, bytes (mk b) = b) {bs : Array Zig.Byte} (h : bs.size = size) :
    encRaw bytes (decRaw mk (.bytes bs)) = .bytes bs := by
  rw [decRaw, encRaw, Value.toBytes_bytes, hb, toArray_ofArray h]

variable {f : Func} {n al : Nat} {t : TyId} {name layout : String} {fields : Array (String × TyId)}

/-- The values of an `extern` or `packed` union: as many bytes as its size. -/
theorem Typed.rawUnion (h : f.types[t]? = some (.union name layout none fields)) (hu : untaggedUnion f t = true)
    (hl : layoutOf f t = some (size, al)) (hb : ∀ b, bytes (mk b) = b) :
    Typed f (n + 1) t (encRaw bytes) (decRaw mk) where
  ok_of {v} hv := by
    rw [← hv]
    simp [valOkIn, h, hu, hl, encRaw]
  inv v hv := by
    cases v with
    | bytes bs =>
      simp only [valOkIn, h, hu, hl, Option.any_some, Bool.true_and, beq_iff_eq] at hv
      exact (encRaw_decRaw hb hv.symm).symm
    | _ => simp [valOkIn, h, valOk] at hv

/-! ## Memory -/

variable {g : Zig.Enc U}

theorem encOf_rawUnion (h : f.types[t]? = some (.union name layout none fields)) (hu : untaggedUnion f t = true)
    (hl : layoutOf f t = some (size, al)) : encOf f (n + 1) t = untaggedEnc? f t size al := by
  simp only [encOf, h, hu, hl, ↓reduceIte, Option.bind_some]

/-- An `extern` union, or a packed one without padding bits, in memory: its bytes. -/
theorem Stored.rawUnion (h : f.types[t]? = some (.union name layout none fields)) (hu : untaggedUnion f t = true)
    (hl : layoutOf f t = some (size, al)) (he : untaggedEnc? f t size al = some (rawEnc size al))
    (hsz : g.size = size) (hal : g.align = al) (henc : ∀ u, g.encode u = (bytes u).toArray)
    (hdec : ∀ bs, g.decode bs = pure (mk (Zig.Raw.ofArray size bs))) (hb : ∀ b, bytes (mk b) = b) :
    Stored f (n + 1) t (encRaw bytes) g := by
  refine ⟨_, (encOf_rawUnion h hu hl).trans he, hsz.symm, hal.symm, fun u _ => ?_, fun bs => ?_⟩
  · rw [henc]
    exact congrArg Vector.toArray (ofArray_toArray _)
  · rw [hdec, map_pure, encRaw, hb]; rfl

/-- A packed union with padding bits in memory: its backing integer. -/
theorem Stored.paddedUnion {d : PackedDict} {i : Packed U d.bits} {s : PackedStore}
    (h : f.types[t]? = some (.union name layout none fields)) (hu : untaggedUnion f t = true)
    (hl : layoutOf f t = some (size, al)) (he : untaggedEnc? f t size al = some (paddedUnionEnc s d size al))
    (hv : Cert.PackedVia d i (encRaw bytes)) (hsz : g.size = size) (hal : g.align = al)
    (henc : ∀ u, g.encode u = if s.padFirst then Packed.encodeExt s.order u s.cap else Packed.encodeOf s.order u s.cap)
    (hdec : ∀ bs, g.decode bs = if s.padFirst then mk <$> Zig.PackedU.decodeExt s.order d.bits size bs
      else pure (mk (Zig.Raw.ofArray size bs))) (hb : ∀ b, bytes (mk b) = b) :
    Stored f (n + 1) t (encRaw bytes) g := by
  refine ⟨_, (encOf_rawUnion h hu hl).trans he, hsz.symm, hal.symm, fun u _ => ?_, fun bs => ?_⟩
  · rw [henc]
    exact packedImage_via hv s u
  · rw [hdec]
    show (if s.padFirst then _ else _) = _
    split
    · simp only [Functor.map_map, encRaw, hb]; exact bind_pure_comp ..
    · simp only [map_pure, encRaw, hb]

/-- An untagged union has its dictionary at every profile. -/
theorem encFor_raw (hu : untaggedUnion f t = true) : encFor f t = encOf f.noBody (f.types.size + 1) t := by
  simp only [encFor, hu, ↓reduceIte]

/-! ## A packed union as a packed value -/

/-- The bits of a packed union are those of its bytes, an undefined one not determined. -/
theorem Cert.PackedLaw.union {o : Zig.ByteOrder} {m w : Nat} {i : Packed U w}
    (hto : ∀ u, i.toBits u = Zig.PackedU.bitsOf w (Zig.PackedU.leBytes o m (bytes u).toArray))
    (hm : ∀ u, i.mask u = Zig.PackedU.maskOf w (Zig.PackedU.leBytes o m (bytes u).toArray))
    (hv : ∀ b, i.valid b = true)
    (hof : ∀ b, bytes (i.ofBits b) =
      Zig.Raw.ofArray size (Zig.PackedU.leBytes o m (Zig.padTo size (Zig.intBytes b))))
    (hb : ∀ b, bytes (mk b) = b) :
    Cert.PackedLaw (unionPacked o m w size) i (encRaw bytes) (decRaw mk) where
  via := {
    ok := fun u => by simp [unionPacked, encRaw]
    toBits := fun u => (hto u).symm
    mask := fun u => (hm u).symm
    ofBits := fun (b : BitVec w) => by
      have h : @Packed.ofBits? U w i b = pure (i.ofBits b) := by simp only [Packed.ofBits?, hv, ↓reduceIte]
      have e : (unionPacked o m w size).inst.ofBits b = encRaw bytes (i.ofBits b) :=
        congrArg (fun x : Vector Zig.Byte size => Value.bytes x.toArray) (hof b).symm
      exact (congrArg (pure : Value → Result Value) e).trans
        ((congrArg (encRaw bytes <$> ·) h).trans (map_pure ..)).symm }
  inv v h := by
    cases v with
    | bytes bs => exact (encRaw_decRaw hb (beq_iff_eq.1 h)).symm
    | _ => cases (h : false = true)
  cell _ := rfl

/-! ## Fields -/

variable {idx : Nat} {E : Type} {encE : E → Value} {decE : Value → E}

theorem getOf_little {w k : Nat} [Packed E k] (b : Vector Zig.Byte size) :
    Zig.PackedU.getOf .little w E b = Zig.PackedU.get E b := by
  rw [Zig.PackedU.getOf, Zig.PackedU.leBytes_little, ofArray_toArray]

theorem initOf_little {w k : Nat} [Packed E k] (a : E) :
    Zig.PackedU.initOf .little w size a = Zig.PackedU.init size a := by
  rw [Zig.PackedU.initOf, Zig.PackedU.leBytes_little, ofArray_padTo, Zig.PackedU.init]

/-- A field of a packed union is read from the low bits of the backing integer. -/
theorem rawFieldVal_pkd {o : Zig.ByteOrder} {m : Nat} {d : PackedDict} {i : Packed E d.bits}
    (hr : rawField? f t idx = some (size, .pkd o m d)) (h : Cert.PackedVia d i encE) {get : U → Result E}
    (hg : ∀ u, get u = @Zig.PackedU.getOf o m E d.bits i size (bytes u)) (u : U) :
    rawFieldVal f t idx (encRaw bytes u) = encE <$> get u := by
  simp only [rawFieldVal, hr, encRaw, ofArray_toArray, hg, Zig.PackedU.getOf, Zig.PackedU.get, map_bind]
  exact bind_congr fun b => h.ofBits b

theorem rawInit_pkd {o : Zig.ByteOrder} {m : Nat} {d : PackedDict} {i : Packed E d.bits}
    (hr : rawField? f t idx = some (size, .pkd o m d)) (h : Cert.PackedVia d i encE) {init : E → U}
    (hi : ∀ a, bytes (init a) = @Zig.PackedU.initOf o m E d.bits i size a) {w : Value} (hw : Encodes encE decE w) :
    rawInit f t idx w = pure (encRaw bytes (init (decE w))) := by
  have e : encE (decE w) = w := hw
  clear hw
  generalize decE w = a at e ⊢
  subst e
  simp only [rawInit, hr, h.ok, ↓reduceIte, encRaw, hi, Zig.PackedU.initOf, Packed.bytes, h.toBits, h.mask]

/-- The dictionary of a field of an `extern` union. -/
theorem rawField?_extern {ft : TyId} {fname : String} {e : Zig.Enc Value}
    (hT : f.types[t]? = some (.union name "extern" none fields)) (hl : layoutOf f t = some (size, al))
    (hf : fields[idx]? = some (fname, ft)) (hs : sliceFree f.noBody (f.types.size + 1) ft = true)
    (hd : hasDicts f = true) (he : encOf f.noBody (f.types.size + 1) ft = some e) :
    rawField? f t idx = some (size, .ext e ft) := by
  simp only [rawField?, hT, hl, hf, hs, itemEnc?, hd, he, beq_self_eq_true, ↓reduceIte, Bool.not_true,
    Bool.false_eq_true, Option.map_some]

/-- A field of an `extern` union is decoded from its first bytes. -/
theorem rawFieldVal_ext {ft : TyId} {fname : String} {e : Zig.Enc E}
    (hT : f.types[t]? = some (.union name "extern" none fields)) (hl : layoutOf f t = some (size, al))
    (hf : fields[idx]? = some (fname, ft)) (hs : sliceFree f.noBody (f.types.size + 1) ft = true)
    (hd : hasDicts f = true) (h : Stored f.noBody (f.types.size + 1) ft encE e) {get : U → Result E}
    (hg : ∀ u, get u = @Zig.Raw.get E e size (bytes u)) (u : U) :
    rawFieldVal f t idx (encRaw bytes u) = encE <$> get u := by
  obtain ⟨d, he, hv⟩ := h
  simp only [rawFieldVal, rawField?_extern hT hl hf hs hd he, encRaw, ofArray_toArray, hg, Zig.Raw.get, hv.size,
    hv.decode]

theorem rawInit_ext {ft : TyId} {fname : String} {e : Zig.Enc E}
    (hT : f.types[t]? = some (.union name "extern" none fields)) (hl : layoutOf f t = some (size, al))
    (hf : fields[idx]? = some (fname, ft)) (hs : sliceFree f.noBody (f.types.size + 1) ft = true)
    (hd : hasDicts f = true) (h : Stored f.noBody (f.types.size + 1) ft encE e)
    (hv : Typed f (f.types.size + 1) ft encE decE) {init : E → U}
    (hi : ∀ a, bytes (init a) = @Zig.Raw.init E e size a) {w : Value} (hw : Encodes encE decE w) :
    rawInit f t idx w = pure (encRaw bytes (init (decE w))) := by
  obtain ⟨d, he, hvia⟩ := h
  have e' : encE (decE w) = w := hw
  have ok : valOkIn f.noBody (f.types.size + 1) ft w = true := (valOkIn_noBody ..).trans (hv.ok_of e')
  have hb := hvia.encode (decE w) (by rw [e']; exact ok)
  rw [e'] at hb
  simp only [rawInit, rawField?_extern hT hl hf hs hd he, ok, ↓reduceIte, encRaw, hi, Zig.Raw.init, hb]

theorem rawInit_noBody (f : Func) (t : TyId) (idx : Nat) (v : Value) : rawInit f.noBody t idx v = rawInit f t idx v := rfl

/-- A constant: the bytes of its payload. -/
theorem constAgg_rawUnion {v : Val} {w w' : Value} (ht : unionTagVal? f t idx = none)
    (hc : constAgg f.noBody v = pure w) (hi : rawInit f t idx w = pure w') :
    constAgg f.noBody (.unionVal t idx v) = pure w' := by
  simp only [constAgg, unionTagVal?_noBody, ht, hc, pure_bind, rawInit_noBody, hi]

end

/-! ## Constants with such a union in them

A constant's value from those of its parts, for the constants in which `rfl` would compute the bytes of a union. -/

section
variable {f : Func} {t : TyId} {v : Val} {w : Value}

theorem constAggs_nil : constAggs f [] = pure [] := by simp only [constAggs]

theorem constAggs_cons {vs : List Val} {ws : List Value} (h : constAgg f v = pure w) (hs : constAggs f vs = pure ws) :
    constAggs f (v :: vs) = pure (w :: ws) := by simp only [constAggs, h, hs, pure_bind]

theorem constAgg_ofItems {vs : List Val} {ws : List Value} (hn : (aggCount? f t == some vs.length) = true)
    (h : constAggs f vs = pure ws) : constAgg f (.agg t ⟨vs⟩) = pure (.ofList ws) := by
  simp only [constAgg, hn, h, ↓reduceIte, pure_bind]

theorem constAgg_ofSome (ht : optTy f t = true) (h : constAgg f v = pure w) :
    constAgg f (.optSome t v) = pure (.optSome w) := by simp only [constAgg, ht, h, ↓reduceIte, pure_bind]

theorem constAgg_ofOk (ht : isErrorUnion f t = true) (h : constAgg f v = pure w) :
    constAgg f (.errUnionOk t v) = pure (.errOk w) := by simp only [constAgg, ht, h, ↓reduceIte, pure_bind]

theorem constAgg_ofUnion {k : Nat} {tag : Value} (hk : unionTagVal? f t k = some tag) (ht : unionTy f t = true)
    (h : constAgg f v = pure w) : constAgg f (.unionVal t k v) = pure (.ofList [tag, w]) := by
  simp only [constAgg, hk, ht, h, ↓reduceIte, pure_bind]

end

end Air2Lean.Sem
