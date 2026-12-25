import ZigLean.Mem.Tuple
import ZigLean.Sep.Mem.Typed
import ZigLean.Sep.Mem.Struct

/-!
# Tagged unions in memory: the encoding laws of a hidden or explicit tag (ledger #layout-types-case)

A tagged union `σ` (a `union(enum)`, or a bare `union` whose safety tag is hidden) is stored by
`Enc.tagged size align to tag tagOf arms` (`ZigLean/Mem/Tuple.lean`): the tag `tagOf v` at byte
`to`, the active field's payload at the union's payload offset, every other byte undefined. Its
laws are stated here once, for every tagged union, every tag encoding (each Zig version's integer
encoding of the tag) and every payload type, over an **arm** `c : U → σ` (a constructor with one
payload) whose decoding is the payload's at byte `po` (`hdec`, the translator's
`do pure (.c (← Enc.decodeAt bs po))`):

* `tagged_decode_of`: bytes whose tag decodes to the arm's tag and whose payload decodes to `y`
  decode to `c y`;
* `Decodes.tagged_tag_payload`, `Decodes.tagged_payload_tag`: the tag and the payload written
  over any bytes of the union's size, in either order, are the bytes of `c y` (the two stores of
  a union field write, which compilers emit in either order);
* `Decodes.tagged_encode`: the encoding of a value with a defined payload reads back;
* `UnionPayload.tagged`: every byte string of `c y` holds `y` at the payload offset, when each
  tag's decoding gives a value of that tag (`hresp`) and `c` is injective;
* `Enc.ReadsBack.tagged`, `Enc.ReadsBack.tagged_void`: one value is read back from its encoding when
  its payload is, for a payload type without a law (an error union over a finite set).

The per-union obligations (the instance is `Enc.tagged`, the arm's decoding, the offsets) are
discharged by `fsym` for any union the translator generates (`Auto.lean`, §Tagged unions): the
rules below then read a payload (`FTotalTriple.unionPayload_load`) and fold written tag and payload
bytes into the union's `pts` (`pts_fold_decodes`). A union of another encoding gets nothing (fail
closed). A payload that a retag left undefined (`undef_*`, MM-13) has no arm: it is not decodable.

Proof-only: not reachable from `ZigLean.lean`.
-/

namespace Zig

open FAssn

/-- `bs` are bytes of the value `v : T`: of `T`'s size, decoding to `v`. -/
structure Decodes (T : Type) [Enc T] (bs : Array Byte) (v : T) : Prop where
  size : bs.size = Enc.size T
  dec : Enc.decode bs = pure v

/-- The `U` at byte `o` of every byte string of `s : σ` is `x` (the payload of a union value). -/
structure UnionPayload (σ U : Type) [Enc σ] [Enc U] (o : Nat) (s : σ) (x : U) : Prop where
  fit : o + Enc.size U ≤ Enc.size σ
  get_dec : ∀ {bs : Array Byte}, bs.size = Enc.size σ → Enc.decode bs = pure s →
    Enc.decode (bs.extract o (o + Enc.size U)) = pure x

/-! ## The decoding of one arm's tag

The tag that an arm's decoding names, for each shape of the translator's arms: a payload decoded
(`arm_tag_bind`), a `void` field (`arm_tag_pure`), a `noreturn` field (`arm_tag_throw`). -/

section ArmTag

variable {σ T U : Type} {f : σ → T} {t : T} {v : σ}

theorem arm_tag_bind {r : Result U} {c : U → σ} (h : (r >>= fun x => pure (c x)) = pure v)
    (hc : ∀ x, f (c x) = t) : f v = t := by
  obtain ⟨x, -, hx⟩ := result_bind_eq_pure h
  rw [← Auto.result_pure_inj hx]; exact hc x

theorem arm_tag_pure {c₀ : σ} (h : (pure c₀ : Result σ) = pure v) (hc : f c₀ = t) : f v = t := by
  rw [← Auto.result_pure_inj h]; exact hc

theorem arm_tag_throw {e : Error} (h : (throw e : Result σ) = pure v) : f v = t := by
  cases h

end ArmTag

/-! ## The laws -/

section Laws

variable {σ T U : Type} [inst : Enc σ] [Enc U] {size align to po : Nat} {tagD : Enc T}
  {tagOf : σ → T} {arms : Enc.Arms σ T} {c : U → σ} {y : U}

/-- **A value from its tag and payload bytes**: bytes whose tag decodes to the arm's tag and whose
payload decodes to `y` decode to `c y`. -/
theorem tagged_decode_of (hinst : inst = Enc.tagged size align to tagD tagOf arms)
    (hdec : ∀ bs, arms.decode (tagOf (c y)) bs =
      (Enc.decodeAt bs po : Result U) >>= fun x => pure (c x))
    {bs : Array Byte} (ht : @Enc.decodeAt T tagD bs to = pure (tagOf (c y)))
    (hy : (Enc.decodeAt bs po : Result U) = pure y) : Enc.decode bs = pure (c y) := by
  subst hinst
  show (@Enc.decodeAt _ tagD bs to >>= fun t => arms.decode t bs) = _
  rw [ht]
  show arms.decode (tagOf (c y)) bs = _
  rw [hdec, hy]; rfl

/-- The tag at `to` and the payload at `po` written over bytes of the union's size, in either
order: each reads back. -/
theorem tagged_write_reads (hlt : @LawfulEnc T tagD) (hlu : LawfulEnc U) (t : T)
    (hfit : po + Enc.size U ≤ size) (htfit : to + tagD.size ≤ size)
    (hapart : po + Enc.size U ≤ to ∨ to + tagD.size ≤ po) {bs : Array Byte} (hs : bs.size = size) :
    let te := tagD.encode t
    let ye := Enc.encode y
    let w₁ := writeBytes (writeBytes bs to te) po ye
    let w₂ := writeBytes (writeBytes bs po ye) to te
    w₁.size = size ∧ w₂.size = size ∧
      @Enc.decodeAt T tagD w₁ to = pure t ∧ (Enc.decodeAt w₁ po : Result U) = pure y ∧
      @Enc.decodeAt T tagD w₂ to = pure t ∧ (Enc.decodeAt w₂ po : Result U) = pure y := by
  intro te ye w₁ w₂
  have ht : te.size = tagD.size := hlt.size_encode t
  have hy : ye.size = Enc.size U := hlu.size_encode y
  have hs₁ : (writeBytes bs to te).size = size := by rw [writeBytes_size _ _ _ (by omega), hs]
  have hs₂ : (writeBytes bs po ye).size = size := by rw [writeBytes_size _ _ _ (by omega), hs]
  have hw₁ : w₁.size = size := by
    show (writeBytes (writeBytes bs to te) po ye).size = size
    rw [writeBytes_size _ _ _ (by omega), hs₁]
  have hw₂ : w₂.size = size := by
    show (writeBytes (writeBytes bs po ye) to te).size = size
    rw [writeBytes_size _ _ _ (by omega), hs₂]
  refine ⟨hw₁, hw₂, ?_, ?_, ?_, ?_⟩
  · show @Enc.decode T tagD ((writeBytes (writeBytes bs to te) po ye).extract to (to + tagD.size)) = _
    rw [extract_writeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega)]
    have e := extract_writeBytes bs to te (by omega)
    rw [ht] at e
    rw [e]; exact hlt.decode_encode t
  · show Enc.decode ((writeBytes (writeBytes bs to te) po ye).extract po (po + Enc.size U)) = _
    have e := extract_writeBytes (writeBytes bs to te) po ye (by omega)
    rw [hy] at e
    rw [e]; exact hlu.decode_encode y
  · show @Enc.decode T tagD ((writeBytes (writeBytes bs po ye) to te).extract to (to + tagD.size)) = _
    have e := extract_writeBytes (writeBytes bs po ye) to te (by omega)
    rw [ht] at e
    rw [e]; exact hlt.decode_encode t
  · show Enc.decode ((writeBytes (writeBytes bs po ye) to te).extract po (po + Enc.size U)) = _
    rw [extract_writeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega)]
    have e := extract_writeBytes bs po ye (by omega)
    rw [hy] at e
    rw [e]; exact hlu.decode_encode y

/-- **The tag, then the payload**, written over any bytes of the union's size: the bytes of
`c y`. -/
theorem Decodes.tagged_tag_payload (hinst : inst = Enc.tagged size align to tagD tagOf arms)
    (hdec : ∀ bs, arms.decode (tagOf (c y)) bs =
      (Enc.decodeAt bs po : Result U) >>= fun x => pure (c x))
    (hlt : @LawfulEnc T tagD) (hlu : LawfulEnc U)
    (hfit : po + Enc.size U ≤ size) (htfit : to + tagD.size ≤ size)
    (hapart : po + Enc.size U ≤ to ∨ to + tagD.size ≤ po) {bs : Array Byte}
    (hs : bs.size = Enc.size σ) :
    Decodes σ (writeBytes (writeBytes bs to (tagD.encode (tagOf (c y)))) po (Enc.encode y)) (c y) := by
  have hs' : bs.size = size := by subst hinst; exact hs
  obtain ⟨hw, -, ht, hy, -⟩ := tagged_write_reads (y := y) hlt hlu (tagOf (c y)) hfit htfit hapart hs'
  exact ⟨by subst hinst; exact hw, tagged_decode_of hinst hdec ht hy⟩

/-- **The payload, then the tag**, written over any bytes of the union's size: the bytes of
`c y`. -/
theorem Decodes.tagged_payload_tag (hinst : inst = Enc.tagged size align to tagD tagOf arms)
    (hdec : ∀ bs, arms.decode (tagOf (c y)) bs =
      (Enc.decodeAt bs po : Result U) >>= fun x => pure (c x))
    (hlt : @LawfulEnc T tagD) (hlu : LawfulEnc U)
    (hfit : po + Enc.size U ≤ size) (htfit : to + tagD.size ≤ size)
    (hapart : po + Enc.size U ≤ to ∨ to + tagD.size ≤ po) {bs : Array Byte}
    (hs : bs.size = Enc.size σ) :
    Decodes σ (writeBytes (writeBytes bs po (Enc.encode y)) to (tagD.encode (tagOf (c y)))) (c y) := by
  have hs' : bs.size = size := by subst hinst; exact hs
  obtain ⟨-, hw, -, -, ht, hy⟩ := tagged_write_reads (y := y) hlt hlu (tagOf (c y)) hfit htfit hapart hs'
  exact ⟨by subst hinst; exact hw, tagged_decode_of hinst hdec ht hy⟩

/-- **The encoding of a value with a defined payload reads back** (the encoding writes the tag,
then the arm's one part). -/
theorem Decodes.tagged_encode (hinst : inst = Enc.tagged size align to tagD tagOf arms)
    (hdec : ∀ bs, arms.decode (tagOf (c y)) bs =
      (Enc.decodeAt bs po : Result U) >>= fun x => pure (c x))
    (hparts : arms.parts (c y) = [(po, Enc.encode y)])
    (hlt : @LawfulEnc T tagD) (hlu : LawfulEnc U)
    (hfit : po + Enc.size U ≤ size) (htfit : to + tagD.size ≤ size)
    (hapart : po + Enc.size U ≤ to ∨ to + tagD.size ≤ po) :
    Decodes σ (Enc.encode (c y)) (c y) := by
  have he : Enc.encode (c y) =
      writeBytes (writeBytes (Array.replicate size .undef) to (tagD.encode (tagOf (c y)))) po
        (Enc.encode y) := by
    subst hinst
    show Enc.fields size ((to, tagD.encode (tagOf (c y))) :: arms.parts (c y)) = _
    rw [hparts]; rfl
  rw [he]
  exact Decodes.tagged_tag_payload hinst hdec hlt hlu hfit htfit hapart
    (by subst hinst; exact Array.size_replicate)

/-- **The payload of a decoded value**: every byte string of `c y` holds `y` at the payload
offset, when each tag's decoding gives a value of that tag and `c` is injective. -/
theorem UnionPayload.tagged (hinst : inst = Enc.tagged size align to tagD tagOf arms)
    (hdec : ∀ bs, arms.decode (tagOf (c y)) bs =
      (Enc.decodeAt bs po : Result U) >>= fun x => pure (c x))
    (hresp : ∀ t bs v, arms.decode t bs = pure v → tagOf v = t)
    (hinj : ∀ x, c x = c y → x = y) (hfit : po + Enc.size U ≤ size) :
    UnionPayload σ U po (c y) y where
  fit := by subst hinst; exact hfit
  get_dec {bs} _ hd := by
    subst hinst
    obtain ⟨t, -, ha⟩ := result_bind_eq_pure (show (@Enc.decodeAt _ tagD bs to >>= fun t =>
      arms.decode t bs) = pure (c y) from hd)
    obtain rfl := hresp t bs _ ha
    rw [hdec] at ha
    obtain ⟨x, hx, hc⟩ := result_bind_eq_pure ha
    obtain rfl := hinj x (Auto.result_pure_inj hc)
    exact hx

/-! ### One value read back (`Enc.ReadsBack`) -/

variable {arms' : Enc.Arms σ T}

omit inst [Enc U] in
/-- **A tagged union reads back** when the payload `y` of its active field does: the dictionary with
the arms `arms` reads `c y` from what the one with the arms `arms'` wrote. No law of the payload's
type is needed (`Enc.ReadsBack` of the one value). -/
theorem Enc.ReadsBack.tagged {e d : Enc U} {enc : σ → Array Byte} {inst : Enc σ}
    (henc : enc = (Enc.tagged size align to tagD tagOf arms').encode)
    (hinst : inst = Enc.tagged size align to tagD tagOf arms)
    (hparts : arms'.parts (c y) = [(po, e.encode y)])
    (hdec : ∀ bs, arms.decode (tagOf (c y)) bs =
      (@Enc.decodeAt U d bs po : Result U) >>= fun x => pure (c x))
    (hlt : @LawfulEnc T tagD) (hy : Enc.ReadsBack e.encode d y)
    (hfit : po + d.size ≤ size) (htfit : to + tagD.size ≤ size)
    (hapart : po + d.size ≤ to ∨ to + tagD.size ≤ po) : Enc.ReadsBack enc inst (c y) := by
  subst henc hinst
  have ht : (tagD.encode (tagOf (c y))).size = tagD.size := hlt.size_encode _
  have hs := hy.size_encode
  have he : (Enc.tagged size align to tagD tagOf arms').encode (c y) =
      writeBytes (writeBytes (Array.replicate size .undef) to (tagD.encode (tagOf (c y)))) po
        (e.encode y) := by
    show Enc.fields size ((to, tagD.encode (tagOf (c y))) :: arms'.parts (c y)) = _
    rw [hparts]; rfl
  have h1 : (writeBytes (Array.replicate size Byte.undef) to (tagD.encode (tagOf (c y)))).size = size := by
    rw [writeBytes_size _ _ _ (by rw [Array.size_replicate]; omega), Array.size_replicate]
  refine ⟨by rw [he, writeBytes_size _ _ _ (by omega)]; exact h1, ?_⟩
  have hx := extract_writeBytes (Array.replicate size Byte.undef) to (tagD.encode (tagOf (c y)))
    (by rw [Array.size_replicate]; omega)
  have hp := extract_writeBytes (writeBytes (Array.replicate size Byte.undef) to
    (tagD.encode (tagOf (c y)))) po (e.encode y) (by omega)
  rw [he, Enc.tagged_decode]
  simp only [Enc.decodeAt]
  rw [extract_writeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega), ← ht, hx,
    show tagD.decode (tagD.encode (tagOf (c y))) = pure (tagOf (c y)) from hlt.decode_encode _,
    pure_bind, hdec]
  simp only [Enc.decodeAt]
  rw [← hs, hp, hy.decode_encode, pure_bind]

omit inst [Enc U] in
/-- `ReadsBack.tagged` for a field without a payload (`void`). -/
theorem Enc.ReadsBack.tagged_void {v : σ} {enc : σ → Array Byte} {inst : Enc σ}
    (henc : enc = (Enc.tagged size align to tagD tagOf arms').encode)
    (hinst : inst = Enc.tagged size align to tagD tagOf arms)
    (hparts : arms'.parts v = []) (hdec : ∀ bs, arms.decode (tagOf v) bs = pure v)
    (hlt : @LawfulEnc T tagD) (htfit : to + tagD.size ≤ size) : Enc.ReadsBack enc inst v := by
  subst henc hinst
  have ht : (tagD.encode (tagOf v)).size = tagD.size := hlt.size_encode _
  have he : (Enc.tagged size align to tagD tagOf arms').encode v =
      writeBytes (Array.replicate size .undef) to (tagD.encode (tagOf v)) := by
    show Enc.fields size ((to, tagD.encode (tagOf v)) :: arms'.parts v) = _
    rw [hparts]; rfl
  have hx := extract_writeBytes (Array.replicate size Byte.undef) to (tagD.encode (tagOf v))
    (by rw [Array.size_replicate]; omega)
  refine ⟨?_, ?_⟩
  · rw [he, writeBytes_size _ _ _ (by rw [Array.size_replicate]; omega)]
    exact Array.size_replicate ..
  rw [he, Enc.tagged_decode]
  simp only [Enc.decodeAt]
  rw [← ht, hx, show tagD.decode (tagD.encode (tagOf v)) = pure (tagOf v) from hlt.decode_encode _,
    pure_bind, hdec]

end Laws

/-! ## Rules (`@[fsym]`) -/

section Rules

variable {σ U : Type} [Enc σ] [Enc U] {q : Ptr} {a b : Nat} {s : σ} {x : U}

/-- **Load of a union's payload** `x` at the offset `k` of generated code. -/
@[fsym] theorem FTotalTriple.unionPayload_load {k : Int} (hp : UnionPayload σ U k.toNat s x)
    (hn : 0 < Enc.size U) (hb : b ∣ a) (h0 : 0 ≤ k) (ho : b ∣ k.toNat) :
    FTotalTriple (up (pts q a s)) (Zig.load U b (q.add k)) (fun r => ⟪r = x⟫ ⋆ up (pts q a s)) :=
  FTotalTriple.field_load hn hb h0 ho hp.fit fun _ hs hd => hp.get_dec hs hd

/-- `unionPayload_load` at byte 0. -/
@[fsym] theorem FTotalTriple.unionPayload_load0 (hp : UnionPayload σ U 0 s x)
    (hn : 0 < Enc.size U) (hb : b ∣ a) :
    FTotalTriple (up (pts q a s)) (Zig.load U b q) (fun r => ⟪r = x⟫ ⋆ up (pts q a s)) :=
  FTotalTriple.field_load0 hn hb (by have := hp.fit; omega) fun _ hs hd => by
    simpa using hp.get_dec hs hd

end Rules

/-- **Owned bytes of a value are its `pts`** (`@[fsym_view]`, the view a postcondition names): the
bytes of written fields of a tagged union (`Decodes`, derived by `fsym` for the translator's
unions). -/
@[fsym_view] theorem pts_fold_decodes {T : Type} [Enc T] {p : Ptr} {A S a : Nat} {K : BlockKind}
    {bs : Array Byte} {v : T} (hd : Decodes T bs v) (ha : (A + p.off.toNat) % a = 0)
    (hK : K ≠ .constGlobal) : EUpd (up (bytesAt p A S K bs)) (up (Zig.pts p a v)) :=
  EUpd.of_imp fun _ h => FTotalTriple.up_pts_iff_bytesAt.mpr ⟨A, S, K, _, ⟨ha, hd.size, hd.dec, hK⟩, h⟩

/-- **A region of a value's bytes is its `pts`** (`@[fsym_view]`): `pts_fold_decodes` for the
written region that the stores into a union's own region leave (`regionStoreEnc0`,
`regionStoreAddEnc`); the region carries the alignment and the kind. -/
@[fsym_view] theorem pts_fold_decodes_region {T : Type} [Enc T] {p : Ptr} {A S a : Nat}
    {K : BlockKind} {bs : Array Byte} {v : T} (hd : Decodes T bs v) :
    EUpd (up (regionIn p A S K a bs)) (up (Zig.pts p a v)) :=
  EUpd.of_imp fun _ h => FTotalTriple.up_pts_iff_bytesAt.mpr
    ⟨A, S, K, _, ⟨h.1.1, hd.size, hd.dec, h.1.2.1⟩, ⟨h.1.2.2, h.2⟩⟩

/-- **A value stored over all of a region is its `pts`** (`@[fsym_view]`): `pts_fold_readsBack` for a
region, which carries the alignment and the kind. -/
@[fsym_view] theorem pts_fold_readsBack_region {T : Type} {e : Enc T} [d : Enc T] {p : Ptr}
    {A S a : Nat} {K : BlockKind} {bs : Array Byte} {v : T} (hs : bs.size = Enc.size T)
    (h : Enc.ReadsBack e.encode d v) :
    EUpd (up (regionIn p A S K a (writeBytes bs 0 (e.encode v)))) (up (Zig.pts p a v)) := by
  rw [writeBytes_all (h.size_encode.trans hs.symm)]
  exact EUpd.of_imp fun _ hb => FTotalTriple.up_pts_iff_bytesAt.mpr
    ⟨A, S, K, _, ⟨hb.1.1, h.size_encode, h.decode_encode, hb.1.2.1⟩, ⟨hb.1.2.2, hb.2⟩⟩

end Zig
