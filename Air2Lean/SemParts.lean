import Air2Lean.SemEnc
import ZigLean.Mem.Lemmas

/-!
# Predicates on the parts of a value (V01)

A predicate that a generic theorem keeps over a run (no pointer inside:
`Air2Lean/SemView.lean`; no register address inside: `Air2Lean/Renumber.lean`) holds of an
aggregate exactly when it holds of its parts. The aggregate operations of the interpreter
(`Air2Lean/Sem.lean`: constants, `struct_field_val`, `array_elem_val`, `aggregate_init`, a load
through a memory dictionary of `encOf`) keep every such predicate; that is stated once, here, and
each theorem supplies its predicate (`PartWise`).

The lemmas are in a module of their own, not in `Sem.lean`: the interpreter stays a definition
that a mutant can change without a proof of this file failing to build
(tests/roadmap/air-semantics/mutations.py).
-/

namespace Air2Lean.Sem

/-- No byte of `bs` is a pointer's (`Zig.Byte.ptrFrag`): the bytes of an `extern` or `packed` union
that hold no pointer. -/
def noFrag (bs : Array Zig.Byte) : Bool := bs.all fun b => !b.isPtrFrag

theorem noFrag_iff (bs : Array Zig.Byte) : noFrag bs = true ↔ ∀ b ∈ bs, b.isPtrFrag = false := by
  simp only [noFrag, Array.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · intro h b hb
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hb
    exact h i hi
  · intro h i hi
    exact h _ (Array.getElem_mem hi)

theorem noFrag_append {a b : Array Zig.Byte} (ha : noFrag a = true) (hb : noFrag b = true) :
    noFrag (a ++ b) = true := by
  rw [noFrag_iff] at *
  intro x hx
  rcases Array.mem_append.1 hx with h | h
  · exact ha x h
  · exact hb x h

theorem noFrag_extract {a : Array Zig.Byte} (ha : noFrag a = true) (i j : Nat) :
    noFrag (a.extract i j) = true := by
  rw [noFrag_iff] at *
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hx
  rw [Array.getElem_extract]
  exact ha _ (Array.getElem_mem _)

theorem noFrag_replicate_undef (n : Nat) : noFrag (Array.replicate n Zig.Byte.undef) = true := by
  rw [noFrag_iff]
  intro x hx
  rw [(Array.mem_replicate.1 hx).2]; rfl

theorem noFrag_reverse {a : Array Zig.Byte} (ha : noFrag a = true) : noFrag a.reverse = true := by
  rw [noFrag_iff] at *
  intro x hx
  exact ha x (Array.mem_reverse.1 hx)

theorem noFrag_arrange (o : Zig.ByteOrder) {a : Array Zig.Byte} (ha : noFrag a = true) :
    noFrag (o.arrange a) = true := by
  cases o
  · exact ha
  · exact noFrag_reverse ha

theorem noFrag_arrangeWords (o : Zig.ByteOrder) (ws : List Nat) {a : Array Zig.Byte} (ha : noFrag a = true) :
    noFrag (o.arrangeWords ws a) = true := by
  induction ws generalizing a with
  | nil => exact noFrag_arrange o ha
  | cons k ks ih => exact noFrag_append (noFrag_arrange o (noFrag_extract ha _ _)) (ih (noFrag_extract ha _ _))

/-- `Zig.Raw.ofArray` takes bytes of `bs`, and undefined ones after its end. -/
theorem noFrag_ofArray {bs : Array Zig.Byte} (h : noFrag bs = true) (n : Nat) :
    noFrag (Zig.Raw.ofArray n bs).toArray = true := by
  rw [noFrag_iff] at *
  intro b hb
  simp only [Zig.Raw.ofArray, Vector.toArray_ofFn, Array.mem_ofFn] at hb
  obtain ⟨i, rfl⟩ := hb
  rw [Array.getD_eq_getD_getElem?]
  cases hi : bs[i.1]? with
  | none => rfl
  | some b => exact h b (Array.mem_of_getElem? hi)

theorem noFrag_intBytes {n : Nat} (v : BitVec n) : noFrag (Zig.intBytes v) = true := by
  rw [noFrag_iff]
  intro b hb
  simp only [Zig.intBytes, Array.mem_map, Array.mem_range] at hb
  obtain ⟨i, _, rfl⟩ := hb
  split <;> rfl

theorem noFrag_intBytesOf (o : Zig.ByteOrder) {n : Nat} (v : BitVec n) :
    noFrag (Zig.intBytesOf o v) = true := by
  cases o
  · exact noFrag_intBytes v
  · exact noFrag_reverse (noFrag_intBytes v)

theorem ofDefBits_noFrag (d x : BitVec 8) : (Zig.Byte.ofDefBits d x).isPtrFrag = false := by
  unfold Zig.Byte.ofDefBits
  repeat' split
  all_goals rfl

theorem noFrag_maskedBytes {n : Nat} (v m : BitVec n) : noFrag (Zig.maskedBytes v m) = true := by
  rw [noFrag_iff]
  intro b hb
  simp only [Zig.maskedBytes, Array.mem_map, Array.mem_range] at hb
  obtain ⟨i, _, rfl⟩ := hb
  exact ofDefBits_noFrag _ _

theorem noFrag_padTo {a : Array Zig.Byte} (ha : noFrag a = true) (n : Nat) :
    noFrag (Zig.padTo n a) = true :=
  noFrag_append ha (noFrag_replicate_undef _)

theorem noFrag_writeBytes {a b : Array Zig.Byte} (ha : noFrag a = true) (hb : noFrag b = true)
    (o : Nat) : noFrag (Zig.writeBytes a o b) = true := by
  rw [Zig.writeBytes_eq]
  exact noFrag_append (noFrag_append (noFrag_extract ha _ _) hb) (noFrag_extract ha _ _)

theorem noFrag_leBytes (o : Zig.ByteOrder) (w : Nat) {a : Array Zig.Byte} (ha : noFrag a = true) :
    noFrag (Zig.PackedU.leBytes o w a) = true := by
  cases o
  · exact ha
  · exact noFrag_append (noFrag_reverse (noFrag_extract ha _ _)) (noFrag_extract ha _ _)

/-- A stored error code holds no pointer. -/
theorem noFrag_errBytesW (b : Nat) (n : Option Zig.ErrName) :
    noFrag (Zig.errBytesW b n) = true := by
  refine noFrag_padTo ?_ _
  rw [noFrag_iff]
  intro x hx
  cases n with
  | none => rw [(Array.mem_replicate.1 hx).2]; rfl
  | some e =>
    obtain ⟨i, rfl⟩ := Array.mem_ofFn.1 hx
    split <;> rfl

theorem noFrag_errorEncW (b : Nat) (d : Zig.ErrorDomain) (n : Zig.ErrName) :
    noFrag ((Zig.errorEncW b d).encode n) = true := by
  change noFrag (if d.names.contains n then Zig.errBytesW b (some n)
    else Array.replicate (Zig.errCodeSize b) .undef) = true
  split
  · exact noFrag_errBytesW b _
  · exact noFrag_replicate_undef _

theorem noFrag_optionalErrorEncW (b : Nat) (d : Zig.ErrorDomain) (n : Option Zig.ErrName) :
    noFrag ((Zig.optionalErrorEncW b d).encode n) = true := by
  cases n with
  | none => exact noFrag_errBytesW b none
  | some e => exact noFrag_errorEncW b d e

theorem noFrag_flatten {as : Array (Array Zig.Byte)} (h : ∀ a ∈ as, noFrag a = true) :
    noFrag as.flatten = true := by
  rw [noFrag_iff]
  intro x hx
  obtain ⟨a, ha, hx⟩ := Array.mem_flatten.1 hx
  exact (noFrag_iff a).1 (h a ha) x hx

/-- An `extern` union's field is read and written through its memory dictionary, of a type
without a slice. -/
theorem rawField?_ext {f : Func} {t : TyId} {idx size : Nat} {e : Zig.Enc Value} {ft : TyId}
    (h : rawField? f t idx = some (size, .ext e ft)) :
    itemEnc? f ft = some e ∧ sliceFree f.noBody (f.types.size + 1) ft = true := by
  unfold rawField? at h
  repeat' split at h
  all_goals (try simp only [Option.map_eq_some_iff] at h)
  all_goals first
    | (cases h; done)
    | (obtain ⟨_, _, h⟩ := h; cases h; done)
    | (obtain ⟨_, he, h⟩ := h; cases h; exact ⟨he, ‹_›⟩)

/-- What a decode of an `extern` or `packed` union gives is its bytes (a packed union's whose padding is
not a store's has none: `Zig.PackedU.decodeExt`). -/
theorem untaggedEnc?_decode {f : Func} {t : TyId} {size align : Nat} {e : Zig.Enc Value}
    (h : untaggedEnc? f t size align = some e) {bs : Array Zig.Byte} {v : Value}
    (hv : (e.decode bs).run = some (.ok v)) : v = .bytes (Zig.Raw.ofArray size bs).toArray := by
  unfold untaggedEnc? at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; cases hv; rfl)
    | (dsimp only at h
       repeat' split at h
       all_goals first
         | (cases h; done)
         | (cases h; cases hv; rfl)
         | (cases h
            change (if _ then (do pure (.bytes (← Zig.PackedU.decodeExt _ _ size bs).toArray) : Zig.Result Value)
              else pure (.bytes (Zig.Raw.ofArray size bs).toArray)).run = some (.ok v) at hv
            split at hv
            · obtain ⟨u, hu, hv⟩ := Result.bind_ok hv
              cases hv
              unfold Zig.PackedU.decodeExt at hu
              dsimp only at hu
              split at hu <;> cases hu
              rfl
            · cases hv; rfl))

/-- A `packed` union's field is read and written through a packable type's dictionary. -/
theorem rawField?_pkd {f : Func} {t : TyId} {idx size : Nat} {o : Zig.ByteOrder} {w : Nat}
    {d : PackedDict} (h : rawField? f t idx = some (size, .pkd o w d)) :
    ∃ ft, packable? f ft = some d := by
  unfold rawField? at h
  repeat' split at h
  all_goals (try simp only [Option.map_eq_some_iff] at h)
  all_goals first
    | (cases h; done)
    | (obtain ⟨_, _, h⟩ := h; cases h; done)
    | (cases h; exact ⟨_, ‹_›⟩)

/-- `union_init` of an `extern` or `packed` union never panics: it has a value or is stuck. -/
theorem rawInit_run (f : Func) (t : TyId) (idx : Nat) (v : Value) :
    (rawInit f t idx v).run = none ∨ ∃ w, (rawInit f t idx v).run = some (.ok w) := by
  unfold rawInit; repeat' split
  all_goals first | exact .inl rfl | exact .inr ⟨_, rfl⟩

/-- `union_init` of an `extern` or `packed` union gives bytes. -/
theorem rawInit_bytes {f : Func} {t : TyId} {idx : Nat} {v r : Value}
    (h : (rawInit f t idx v).run = some (.ok r)) : ∃ bs, r = .bytes bs := by
  unfold rawInit at h; repeat' split at h
  all_goals first | (cases h; exact ⟨_, rfl⟩) | cases h

/-- `P` holds of the scalars that are neither a pointer nor a register address (bytes without a
pointer's byte among them), of an optional whose payload has it, and of an aggregate exactly when
its fields or items have it; `union_init` of an `extern` or `packed` union keeps it. -/
structure PartWise (P : Value → Prop) : Prop where
  int : ∀ s w x, P (.int s w x)
  float : ∀ fmt x, P (.float fmt x)
  bool : ∀ b, P (.bool b)
  void : P .void
  handle : ∀ m, P (.handle m)
  optNone : P .optNone
  optSome : ∀ v, P v → P (.optSome v)
  errName : ∀ n, P (.errName n)
  errErr : ∀ n, P (.errErr n)
  errOk : ∀ v, P v → P (.errOk v)
  nil : P .aggNil
  cons : ∀ a b, P (.aggCons a b) ↔ P a ∧ P b
  bytes : ∀ bs, noFrag bs = true → P (.bytes bs)
  init : ∀ f t idx v r, P v → (rawInit f t idx v).run = some (.ok r) → P r

/-- The values of a `mapM` have what each step's value has. -/
theorem Result.mapM_ok {α β : Type} {P : β → Prop} (g : α → Zig.Result β) :
    ∀ (l : List α) (rs : List β), (l.mapM g).run = some (.ok rs) →
      (∀ a ∈ l, ∀ r, (g a).run = some (.ok r) → P r) → ∀ r ∈ rs, P r
  | [], rs, hr, _ => by
    simp only [List.mapM_nil] at hr; cases hr; simp
  | a :: l, rs, hr, hg => by
    simp only [List.mapM_cons] at hr
    obtain ⟨x, hx, hr⟩ := Result.bind_ok hr
    obtain ⟨xs, hxs, hr⟩ := Result.bind_ok hr
    cases hr
    intro r hmem
    rcases List.mem_cons.1 hmem with rfl | hmem
    · exact hg a (by simp) _ hx
    · exact Result.mapM_ok g l xs hxs (fun b hb => hg b (by simp [hb])) r hmem

/-- Item `j` of a `mapM`'s values is the step's value of item `j`. -/
theorem Result.mapM_getElem? {α β : Type} (g : α → Zig.Result β) :
    ∀ (l : List α) (rs : List β), (l.mapM g).run = some (.ok rs) →
      ∀ (j : Nat) (a : α), l[j]? = some a → ∃ r, rs[j]? = some r ∧ (g a).run = some (.ok r)
  | [], _, _, _, _, ha => by simp at ha
  | b :: l, rs, hr, j, a, ha => by
    simp only [List.mapM_cons] at hr
    obtain ⟨x, hx, hr⟩ := Result.bind_ok hr
    obtain ⟨xs, hxs, hr⟩ := Result.bind_ok hr
    cases hr
    cases j with
    | zero => cases ha; exact ⟨x, rfl, hx⟩
    | succ j =>
      simpa only [List.getElem?_cons_succ] using
        Result.mapM_getElem? g l xs hxs j a (by simpa only [List.getElem?_cons_succ] using ha)

theorem Result.map_ok_inv {α β : Type} {f : α → β} {x : Zig.Result α} {b : β}
    (h : (f <$> x).run = some (.ok b)) : ∃ a, x.run = some (.ok a) ∧ f a = b := by
  rw [← bind_pure_comp] at h
  obtain ⟨a, ha, hb⟩ := Result.bind_ok h
  cases hb
  exact ⟨a, ha, rfl⟩

/-- A bind whose first step is stuck is stuck; one whose first step has a value continues with
it. -/
theorem Result.bind_run {α β : Type} (x : Zig.Result α) (k : α → Zig.Result β) :
    (x.run = none → (x >>= k).run = none) ∧
      ∀ a, x.run = some (.ok a) → (x >>= k).run = (k a).run := by
  constructor
  · intro h; rw [ExceptT.run_bind, h]; rfl
  · intro a h; rw [ExceptT.run_bind, h]; rfl

theorem constOf_run (v : Option Value) :
    (constOf v).run = none ∨ ∃ w, (constOf v).run = some (.ok w) := by
  cases v <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩

theorem constOf_ok {v : Option Value} {r : Value} (h : (constOf v).run = some (.ok r)) : v = some r := by
  cases v <;> cases h; rfl

mutual

/-- A constant never panics: it has a value or is stuck. -/
theorem constAgg_run (f : Func) :
    ∀ v : Val, (constAgg f v).run = none ∨ ∃ w, (constAgg f v).run = some (.ok w)
  | .int t n => by
    simp only [constAgg, packedConst]; repeat' split
    all_goals first | exact .inl rfl | exact .inr ⟨_, rfl⟩
  | .enumTag t n => by
    simp only [constAgg, constVal]; split <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
  | .float t bits => by
    simp only [constAgg, constVal]; split <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
  | .bool _ => by simp only [constAgg]; exact .inr ⟨_, rfl⟩
  | .void => by simp only [constAgg]; exact .inr ⟨_, rfl⟩
  | .optNull t => by
    simp only [constAgg]; split <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
  | .optSome t v => by
    simp only [constAgg]; split
    · rcases constAgg_run f v with h | ⟨w, h⟩
      · exact .inl ((Result.bind_run _ _).1 h)
      · exact .inr ⟨.optSome w, ((Result.bind_run _ _).2 w h).trans rfl⟩
    · exact .inl rfl
  | .err t n => by
    simp only [constAgg]; split <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
  | .errUnionErr t n => by
    simp only [constAgg]; split <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
  | .errUnionOk t v => by
    simp only [constAgg]; split
    · rcases constAgg_run f v with h | ⟨w, h⟩
      · exact .inl ((Result.bind_run _ _).1 h)
      · exact .inr ⟨.errOk w, ((Result.bind_run _ _).2 w h).trans rfl⟩
    · exact .inl rfl
  | .agg t ⟨elems⟩ => by
    simp only [constAgg]; split
    · rcases constAggs_run f elems with h | ⟨ws, h⟩
      · exact .inl ((Result.bind_run _ _).1 h)
      · exact .inr ⟨.ofList ws, ((Result.bind_run _ _).2 ws h).trans rfl⟩
    · exact .inl rfl
  | .unionVal t idx v => by
    simp only [constAgg]; split
    · split
      · rcases constAgg_run f v with h | ⟨w, h⟩
        · exact .inl ((Result.bind_run _ _).1 h)
        · exact .inr ⟨_, ((Result.bind_run _ _).2 w h).trans rfl⟩
      · exact .inl rfl
    · rcases constAgg_run f v with h | ⟨w, h⟩
      · exact .inl ((Result.bind_run _ _).1 h)
      · rw [(Result.bind_run _ _).2 w h]; exact rawInit_run f t idx w
  | .ptrConst .. | .ptrNull .. | .ptrInt .. | .sliceConst .. => by
    simp only [constAgg]; exact constOf_run _
  | .inst .. | .undef .. | .func .. | .ptrOther .. => by simp only [constAgg]; exact .inl rfl

theorem constAggs_run (f : Func) :
    ∀ l : List Val, (constAggs f l).run = none ∨ ∃ ws, (constAggs f l).run = some (.ok ws)
  | [] => by simp only [constAggs]; exact .inr ⟨_, rfl⟩
  | e :: es => by
    simp only [constAggs]
    rcases constAgg_run f e with h | ⟨w, h⟩
    · exact .inl ((Result.bind_run _ _).1 h)
    · rw [(Result.bind_run _ _).2 w h]
      rcases constAggs_run f es with h' | ⟨ws, h'⟩
      · exact .inl ((Result.bind_run _ _).1 h')
      · exact .inr ⟨w :: ws, ((Result.bind_run _ _).2 ws h').trans rfl⟩

end

/-- The values of a `mapM` in `Option` are values of its steps. -/
theorem Option.mapM_mem {α β : Type} (g : α → Option β) :
    ∀ (l : List α) (rs : List β), l.mapM g = some rs → ∀ r ∈ rs, ∃ a ∈ l, g a = some r
  | [], rs, hr => by
    simp only [List.mapM_nil] at hr; cases hr; simp
  | a :: l, rs, hr => by
    simp only [List.mapM_cons] at hr
    cases hx : g a with
    | none => rw [hx] at hr; cases hr
    | some x =>
      cases hxs : l.mapM g with
      | none => rw [hx, hxs] at hr; cases hr
      | some xs =>
        rw [hx, hxs] at hr; cases hr
        intro r hmem
        rcases List.mem_cons.1 hmem with rfl | hmem
        · exact ⟨a, by simp, hx⟩
        · obtain ⟨b, hb, hgb⟩ := Option.mapM_mem g l xs hxs r hmem
          exact ⟨b, by simp [hb], hgb⟩

/-! ## What a memory dictionary decodes

Each lemma: when every value that the part dictionaries decode has a property, every value that
the built dictionary decodes has the built property. The bytes decoded have their pointer bytes
from pointers with `R` (`BytesIn`): a decoded pointer is one of them (`decode_ptr_in`), and a
property of values may ask that of its pointers. `R := fun _ => True` asks nothing. -/

/-- Every pointer byte of `bs` is a byte of a pointer with `R`. -/
def BytesIn (R : Zig.Ptr → Prop) (bs : Array Zig.Byte) : Prop :=
  ∀ q i, Zig.Byte.ptrFrag q i ∈ bs → R q

theorem BytesIn.true (bs : Array Zig.Byte) : BytesIn (fun _ => True) bs := fun _ _ _ => trivial

theorem BytesIn.extract {R : Zig.Ptr → Prop} {bs : Array Zig.Byte} (h : BytesIn R bs) (i j : Nat) :
    BytesIn R (bs.extract i j) := by
  intro q k hm
  apply h q k
  rw [← Array.mem_toList_iff, Array.toList_extract] at hm
  exact Array.mem_toList_iff.mp (List.mem_of_mem_drop (List.mem_of_mem_take hm))

theorem BytesIn.of_noFrag {R : Zig.Ptr → Prop} {bs : Array Zig.Byte}
    (h : noFrag bs = Bool.true) : BytesIn R bs := by
  intro q i hm
  have h' := (noFrag_iff bs).1 h _ hm
  cases h'

/-- Raw values copy bytes and fill any missing tail with undefined bytes. -/
theorem BytesIn.ofArray {R : Zig.Ptr → Prop} {bs : Array Zig.Byte} (h : BytesIn R bs) (n : Nat) :
    BytesIn R (Zig.Raw.ofArray n bs).toArray := by
  intro q k hm
  simp only [Zig.Raw.ofArray, Vector.toArray_ofFn, Array.mem_ofFn] at hm
  obtain ⟨i, hi⟩ := hm
  rw [Array.getD_eq_getD_getElem?] at hi
  cases he : bs[i.1]? with
  | none => rw [he] at hi; cases hi
  | some b =>
    rw [he] at hi
    apply h q k
    rw [← hi]
    exact Array.mem_of_getElem? he


/-- A load's retry with the pointer bytes as addresses (`Zig.exposeBytes`) keeps the pointer
bytes it does not replace. -/
theorem BytesIn.expose {R : Zig.Ptr → Prop} {bs : Array Zig.Byte} (h : BytesIn R bs)
    (blocks : Array Zig.Block) : BytesIn R (Zig.exposeBytes blocks bs) := by
  intro q k hm
  simp only [Zig.exposeBytes, Array.mem_map] at hm
  obtain ⟨b, hb, he⟩ := hm
  cases b with
  | ptrFrag q' k' =>
    dsimp only at he
    split at he
    · cases he
    · cases he; exact h _ _ hb
  | _ => cases he

/-- A decoded pointer of either width is one whose bytes were decoded (`Zig.ptrEnc`). -/
theorem decode_ptr_in {R : Zig.Ptr → Prop} (w : Zig.PtrWidth) {bs : Array Zig.Byte} {p : Zig.Ptr}
    (h : BytesIn R bs) (hd : ((Zig.ptrEnc w).decode bs).run = some (.ok p)) : R p := by
  change (match (bs[0]? : Option Zig.Byte) with
    | some (.ptrFrag p _) =>
      if bs.extract 0 w.bytes == Zig.ptrFrags w p then pure p else throw .unspecified
    | some (.int _) => throw .illegal
    | _ => throw .unspecified : Zig.Result Zig.Ptr).run = some (.ok p) at hd
  split at hd
  · rename_i q k hq
    split at hd
    · cases hd; exact h _ k (Array.mem_of_getElem? hq)
    · cases hd
  all_goals cases hd

/-- A decoded nullable pointer (`Zig.nullablePtrEncOf`) is address zero or a decoded pointer. -/
theorem decode_nullPtr_in {R : Zig.Ptr → Prop} (h0 : R Zig.Ptr.null) (w : Zig.PtrWidth) {bs : Array Zig.Byte}
    {p : Zig.Ptr} (h : BytesIn R bs) (hd : ((Zig.nullablePtrEncOf w).decode bs).run = some (.ok p)) :
    R p := by
  change (if bs.extract 0 w.bytes == Array.replicate w.bytes (.int 0) then pure Zig.Ptr.null
    else (Zig.ptrEnc w).decode bs).run = some (.ok p) at hd
  split at hd
  · cases hd; exact h0
  · exact decode_ptr_in w h hd

/-- What an `if` gives, one of its branches gives. -/
theorem ite_eq_or {α : Type} {c : Prop} [Decidable c] {a b x : α} (h : (if c then a else b) = x) :
    a = x ∨ b = x := by
  split at h
  · exact .inl h
  · exact .inr h

/-- What a decode gives that is null at some bytes (`c`) and else reads with `d`. -/
theorem decode_orNull {α : Type} {c : Prop} [Decidable c] {d : Zig.Result α} {o : Option α}
    (hd : (if c then pure none else some <$> d : Zig.Result (Option α)).run = some (.ok o)) :
    ∀ a, o = some a → d.run = some (.ok a) := by
  split at hd
  · cases hd; intro a ha; cases ha
  · obtain ⟨q, hq, rfl⟩ := Result.map_ok_inv hd
    intro a ha; cases ha; exact hq

/-- The item pointer of a decoded slice is what the decode `dp` of its pointer half gives. -/
theorem decode_slice_ptr {α σ : Type} {dp : Zig.Result Zig.Ptr} {dl : Zig.Result α} {mk : Zig.Ptr → α → σ}
    {s : σ} (hd : (do pure (mk (← dp) (← dl)) : Zig.Result σ).run = some (.ok s)) :
    ∃ p l, dp.run = some (.ok p) ∧ s = mk p l := by
  obtain ⟨p, hp, hd⟩ := Result.bind_ok hd
  obtain ⟨l, _, hd⟩ := Result.bind_ok hd
  cases hd
  exact ⟨p, l, hp, rfl⟩

/-- A decoded slice's item pointer is decoded, at 64-bit pointers of either byte order. -/
theorem decode_slice_in {R : Zig.Ptr → Prop} (o : Zig.ByteOrder) {bs : Array Zig.Byte} {s : Zig.Slice}
    (h : BytesIn R bs) (hd : ((Zig.sliceEncOf o).decode bs).run = some (.ok s)) : R s.ptr := by
  obtain ⟨p, l, hp, rfl⟩ := decode_slice_ptr (mk := Zig.Slice.mk) hd
  exact decode_ptr_in .w64 (h.extract 0 8) (by rw [Zig.ptrEnc_w64]; exact hp)

/-- `decode_slice_in` at 32-bit pointers. -/
theorem decode_slice32_in {R : Zig.Ptr → Prop} {bs : Array Zig.Byte} {s : Zig.Slice32}
    (h : BytesIn R bs) (hd : ((Zig.sliceEnc .w32).decode bs).run = some (.ok s)) : R s.ptr := by
  obtain ⟨p, l, hp, rfl⟩ := decode_slice_ptr (mk := Zig.SliceOf.mk) hd
  exact decode_ptr_in .w32 (h.extract 0 4) hp

/-- The pointer of a decoded nullable slice is a decoded nullable one. -/
theorem decode_nullSlice_in {R : Zig.Ptr → Prop} (h0 : R Zig.Ptr.null) (o : Zig.ByteOrder) {bs : Array Zig.Byte}
    {s : Zig.Slice} (h : BytesIn R bs) (hd : ((Zig.nullableSliceEncAt o).decode bs).run = some (.ok s)) :
    R s.ptr := by
  obtain ⟨p, l, hp, rfl⟩ := decode_slice_ptr (mk := Zig.Slice.mk) hd
  exact decode_nullPtr_in h0 .w64 (h.extract 0 8) (by rw [Zig.nullablePtrEncOf_w64]; exact hp)

/-- `decode_nullSlice_in` at 32-bit pointers. -/
theorem decode_nullSlice32_in {R : Zig.Ptr → Prop} (h0 : R Zig.Ptr.null) {bs : Array Zig.Byte}
    {s : Zig.Slice32} (h : BytesIn R bs) (hd : ((Zig.nullableSliceEncOf .w32).decode bs).run = some (.ok s)) :
    R s.ptr := by
  obtain ⟨p, l, hp, rfl⟩ := decode_slice_ptr (mk := Zig.SliceOf.mk) hd
  exact decode_nullPtr_in h0 .w32 (h.extract 0 4) hp

/-- A decoded optional pointer is null or a decoded pointer. -/
theorem decode_optPtr_in {R : Zig.Ptr → Prop} (w : Zig.PtrWidth) {bs : Array Zig.Byte} {p : Zig.Ptr}
    (h : BytesIn R bs) (hd : ((Zig.optPtrEnc w).decode bs).run = some (.ok (some p))) : R p := by
  change (if bs.extract 0 w.bytes == Array.replicate w.bytes (.int 0) then pure none
    else some <$> (Zig.ptrEnc w).decode bs).run = some (.ok (some p)) at hd
  exact decode_ptr_in w h (decode_orNull hd p rfl)

/-- A decoded optional slice is null or a decoded slice, at 64-bit pointers of either byte order. -/
theorem decode_optSlice_in {R : Zig.Ptr → Prop} (o : Zig.ByteOrder) {bs : Array Zig.Byte} {s : Zig.Slice}
    (h : BytesIn R bs) (hd : ((Zig.optSliceEncOf o).decode bs).run = some (.ok (some s))) : R s.ptr := by
  change (if bs.extract 0 8 == Array.replicate 8 (.int 0) then pure none
    else some <$> (Zig.sliceEncOf o).decode bs).run = some (.ok (some s)) at hd
  exact decode_slice_in o h (decode_orNull hd s rfl)

/-- `decode_optSlice_in` at 32-bit pointers. -/
theorem decode_optSlice32_in {R : Zig.Ptr → Prop} {bs : Array Zig.Byte} {s : Zig.Slice32}
    (h : BytesIn R bs) (hd : ((Zig.optSliceEnc .w32).decode bs).run = some (.ok (some s))) : R s.ptr := by
  change (if bs.extract 0 4 == Array.replicate 4 (.int 0) then pure none
    else some <$> (Zig.sliceEnc .w32).decode bs).run = some (.ok (some s)) at hd
  exact decode_slice32_in h (decode_orNull hd s rfl)

theorem decodes_encVia {α : Type} {R : Zig.Ptr → Prop} {P : Value → Prop} {Q : α → Prop}
    {e : Zig.Enc α} (he : ∀ bs a, BytesIn R bs → (e.decode bs).run = some (.ok a) → Q a)
    (inj : α → Value) (proj : Value → Option α) (hinj : ∀ a, Q a → P (inj a)) :
    ∀ bs v, BytesIn R bs → ((encVia e inj proj).decode bs).run = some (.ok v) → P v := by
  intro bs v hbs hv
  obtain ⟨a, ha, rfl⟩ := Result.map_ok_inv hv
  exact hinj a (he bs a hbs ha)

/-- `decodes_encVia` for an injection whose every value has `P`. -/
theorem decodes_encVia_of {α : Type} {R : Zig.Ptr → Prop} {P : Value → Prop} (e : Zig.Enc α)
    (inj : α → Value) (proj : Value → Option α) (hinj : ∀ a, P (inj a)) :
    ∀ bs v, BytesIn R bs → ((encVia e inj proj).decode bs).run = some (.ok v) → P v :=
  decodes_encVia (Q := fun _ => True) (fun _ _ _ _ => trivial) inj proj fun a _ => hinj a

/-- An enum's dictionary decodes an integer, its tag. -/
theorem decodes_enumEnc {R : Zig.Ptr → Prop} {P : Value → Prop} (s : Bool) (w : Nat)
    (e : Zig.Enc (BitVec w)) (exhaustive : Bool) (fields : Array (String × Int))
    (hint : ∀ x, P (.int s w x)) :
    ∀ bs v, BytesIn R bs → ((enumEnc s w e exhaustive fields).decode bs).run = some (.ok v) → P v := by
  intro bs v _ hv
  have hv' : ((e.decode bs) >>= fun x =>
      if !exhaustive || (Value.int s w x).named fields then (pure (.int s w x) : Zig.Result Value)
      else throw .illegal).run = some (.ok v) := hv
  obtain ⟨x, _, hv'⟩ := Result.bind_ok hv'
  split at hv'
  · cases hv'; exact hint x
  · cases hv'

/-- A decoded optional holds a payload that its payload dictionary decodes. -/
theorem decodes_optionWith {α : Type} {R : Zig.Ptr → Prop} {P : α → Prop} {e : Zig.Enc α}
    (he : ∀ bs a, BytesIn R bs → (e.decode bs).run = some (.ok a) → P a) :
    ∀ bs o, BytesIn R bs → ((Zig.Enc.optionWith e).decode bs).run = some (.ok o) →
      ∀ a, o = some a → P a := by
  intro bs o hbs h
  rw [show (Zig.Enc.optionWith e).decode bs =
    (match (bs[e.size]? : Option Zig.Byte) with
      | some (.int 0) => pure none
      | some (.int 1) => some <$> e.decode bs
      | some (.int _) => throw .illegal
      | _ => throw .unspecified) from rfl] at h
  split at h
  · cases h; intro a ha; cases ha
  · obtain ⟨b, hb, rfl⟩ := Result.map_ok_inv h
    intro a ha; cases ha; exact he bs _ hbs hb
  · cases h
  · cases h

/-- A decoded error union holds an error or a payload that its payload dictionary decodes. -/
theorem decodes_errorUnionWithW {α : Type} {R : Zig.Ptr → Prop} {P : α → Prop} {e : Zig.Enc α}
    (he : ∀ bs a, BytesIn R bs → (e.decode bs).run = some (.ok a) → P a) (b : Nat) :
    ∀ bs r, BytesIn R bs → ((Zig.Enc.errorUnionWithW b e).decode bs).run = some (.ok r) →
      ∀ a, r = .ok a → P a := by
  intro bs r hbs hr
  have hr' : (Zig.errOfBytesW b (bs.extract (Zig.errUnionOffsetsW b e.size e.align).1
        ((Zig.errUnionOffsetsW b e.size e.align).1 + Zig.errCodeSize b)) >>= fun o => (match o with
      | none => .ok <$> e.decode (bs.extract (Zig.errUnionOffsetsW b e.size e.align).2
          ((Zig.errUnionOffsetsW b e.size e.align).2 + e.size))
      | some n => pure (.error n) : Zig.Result (Except Zig.ErrName α))).run = some (.ok r) := hr
  obtain ⟨o, _, hr'⟩ := Result.bind_ok hr'
  cases o with
  | none =>
    obtain ⟨v, hv, rfl⟩ := Result.map_ok_inv hr'
    intro a ha; cases ha; exact he _ _ (hbs.extract _ _) hv
  | some n => cases hr'; intro a ha; cases ha

/-- The declared set only adds a check of the error. -/
theorem decodes_errorUnionEncW {α : Type} {R : Zig.Ptr → Prop} {P : α → Prop} {e : Zig.Enc α}
    {b : Nat} {d : Zig.ErrorDomain}
    (he : ∀ bs r, BytesIn R bs → ((Zig.Enc.errorUnionWithW b e).decode bs).run = some (.ok r) →
      ∀ a, r = .ok a → P a) :
    ∀ bs r, BytesIn R bs → ((Zig.errorUnionEncW b d e).decode bs).run = some (.ok r) →
      ∀ a, r = .ok a → P a := by
  intro bs r hbs hr a ha
  subst ha
  obtain ⟨w, hw, hr⟩ := Result.bind_ok (x := (Zig.Enc.errorUnionWithW b e).decode bs) hr
  cases w with
  | ok v => cases hr; exact he bs _ hbs hw _ rfl
  | error n =>
    dsimp only at hr
    split at hr <;> cases hr

/-- A decoded array holds items that its item dictionary decodes. -/
theorem decodes_vectorWith {α : Type} {R : Zig.Ptr → Prop} {P : α → Prop} {e : Zig.Enc α}
    (he : ∀ bs a, BytesIn R bs → (e.decode bs).run = some (.ok a) → P a) (n : Nat) :
    ∀ bs (v : Vector α n), BytesIn R bs → ((Zig.Enc.vectorWith n e).decode bs).run = some (.ok v) →
      ∀ a ∈ v.toList, P a := by
  intro bs v hbs h
  rw [show (Zig.Enc.vectorWith n e).decode bs =
    (do
      let xs ← (Array.range n).mapM fun i =>
        (e.decode (bs.extract (i * e.size) ((i + 1) * e.size)) : Zig.Result α)
      if h : xs.size = n then pure ⟨xs, h⟩ else throw .unspecified) from rfl] at h
  obtain ⟨xs, hxs, h⟩ := Result.bind_ok h
  rw [Array.mapM_eq_mapM_toList] at hxs
  obtain ⟨l, hl, rfl⟩ := Result.map_ok_inv hxs
  split at h
  · cases h
    intro a ha
    exact Result.mapM_ok _ _ l hl (fun _ _ r hr => he _ r (hbs.extract _ _) hr) a (by simpa using ha)
  · cases h

/-- The bytes of `p`'s block in `m` have their pointer bytes from pointers with `R`. -/
def BlockBytesIn (R : Zig.Ptr → Prop) (m : Zig.Mem) (p : Zig.Ptr) : Prop :=
  ∀ b blk, p.block = some b → m.blocks[b]? = some blk → BytesIn R blk.bytes

theorem BlockBytesIn.true (m : Zig.Mem) (p : Zig.Ptr) : BlockBytesIn (fun _ => True) m p :=
  fun _ _ _ _ => BytesIn.true _

/-- The bytes that a load reads are a range of its block's (`Zig.loadBytes`). -/
theorem loadBytes_in {R : Zig.Ptr → Prop} {p : Zig.Ptr} {n al : Nat} {m m' : Zig.Mem}
    {bs : Array Zig.Byte} (hb : BlockBytesIn R m p)
    (h : ((Zig.loadBytes p n al).run m).run = some (.ok (bs, m'))) :
    BytesIn R bs ∧ m'.blocks = m.blocks := by
  obtain ⟨b, blk, o, hacc, -, rfl, rfl⟩ := Zig.loadBytes_inv (m := m) (m' := m') (ExceptT.ext h)
  obtain ⟨hpb, hblk, -⟩ := Zig.access_eq hacc
  exact ⟨(hb b blk hpb hblk).extract _ _, by simp⟩

/-- A load through a dictionary gives a value that the dictionary decodes (`Zig.decodeLoad`: of
the bytes read, or of those bytes with the pointer bytes as addresses). -/
theorem load_decodes {R : Zig.Ptr → Prop} {P : Value → Prop} {e : Zig.Enc Value}
    (he : ∀ bs a, BytesIn R bs → (e.decode bs).run = some (.ok a) → P a) (align : Nat)
    (p : Zig.Ptr) (m : Zig.Mem) (hb : BlockBytesIn R m p) :
    ∀ r, ((@Zig.load Value e align p).run m).run = some (.ok r) → P r.1 := by
  intro r hr
  unfold Zig.load at hr
  rw [StateT.run_bind] at hr
  obtain ⟨⟨bs, m'⟩, hbs, hr⟩ := Result.bind_ok hr
  have hin := (loadBytes_in hb hbs).1
  have hr' : ((get >>= fun s : Zig.Mem =>
      (StateT.lift (@Zig.decodeLoad Value e s.blocks bs) : Zig.MemM Value)).run m').run =
        some (.ok r) := hr
  rw [StateT.run_bind] at hr'
  obtain ⟨⟨s, m''⟩, hs, hr'⟩ := Result.bind_ok hr'
  cases hs
  rw [StateT.run_lift] at hr'
  obtain ⟨a, ha, hk⟩ := Result.bind_ok hr'
  cases hk
  unfold Zig.decodeLoad at ha
  cases hd : (e.decode bs).run with
  | none => rw [hd] at ha; cases ha
  | some x =>
    rw [hd] at ha
    cases x with
    | ok v => cases ha; exact he _ _ hin hd
    | error err =>
      by_cases hu : err = .unspecified
      · subst hu
        by_cases hb : bs.any Zig.Byte.isPtrFrag = true
        · have hx : (e.decode (Zig.exposeBytes m'.blocks bs)).run = some (.ok a) := by
            simpa [hb] using ha
          exact he _ _ (hin.expose _) hx
        · simp [hb] at ha
      · cases err <;> first | exact absurd rfl hu | cases ha

/-- A packed struct constant never panics: it has a value or is stuck. -/
theorem packedConst_run (f : Func) (t : TyId) (n : Int) :
    (packedConst f t n).run = none ∨ ∃ w, (packedConst f t n).run = some (.ok w) := by
  unfold packedConst; split <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩

/-- The result dictionary of a packed `@bitCast` is the result type's. -/
theorem packedCast?_snd {f : Func} {src dst : TyId} {d₁ d₂ : PackedDict}
    (hc : packedCast? f src dst = some (d₁, d₂)) : packable? f dst = some d₂ := by
  unfold packedCast? at hc
  split at hc
  · split at hc
    · rename_i h₂
      split at hc
      · cases hc; exact h₂
      · cases hc
    · cases hc
  · cases hc

namespace PartWise

variable {P : Value → Prop} (h : PartWise P)
include h

theorem ofList : ∀ vs : List Value, P (.ofList vs) ↔ ∀ v ∈ vs, P v
  | [] => by simp [Value.ofList, h.nil]
  | v :: vs => by simp [Value.ofList, h.cons, ofList vs]

theorem items {w : Value} : ∀ {vs : List Value}, w.items? = some vs → (P w ↔ ∀ v ∈ vs, P v) := by
  induction w with
  | aggNil => intro vs hv; simp only [Value.items?, Option.some.injEq] at hv; subst hv; simp [h.nil]
  | aggCons a t _ iht =>
    intro vs hv
    simp only [Value.items?, Option.map_eq_map, Option.map_eq_some_iff] at hv
    obtain ⟨ts, hts, rfl⟩ := hv
    simp [h.cons, iht hts]
  | _ => intro vs hv; simp [Value.items?] at hv

/-- `struct_field_val` of a value with `P` has `P`. -/
theorem field : ∀ (idx : Nat) (w : Value), P w → ∀ r, (w.field idx).run = some (.ok r) → P r := by
  intro idx
  induction idx with
  | zero =>
    intro w hw r hr
    cases w <;> simp only [Value.field] at hr <;> cases hr
    exact ((h.cons _ _).1 hw).1
  | succ n ih =>
    intro w hw r hr
    cases w <;> simp only [Value.field] at hr <;> first | (cases hr; done) | skip
    exact ih _ ((h.cons _ _).1 hw).2 r hr

/-- `array_elem_val` of a value with `P` has `P`. -/
theorem item (k : BitVec 64) (w : Value) (hw : P w) :
    ∀ r, (w.item k).run = some (.ok r) → P r := by
  intro r hr
  unfold Value.item at hr
  split at hr
  · rename_i vs hvs
    unfold Zig.index at hr
    split at hr
    · cases hr; exact (h.items hvs).1 hw _ (by simp)
    · cases hr
  · cases hr

/-! ### Tagged unions -/

/-- A tagged union value, its tag and its payload, has `P` when they have. -/
theorem pair {a b : Value} (ha : P a) (hb : P b) : P (.ofList [a, b]) :=
  (h.ofList _).2 fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb

/-- A union's tag value is an integer. -/
theorem unionTagVal {f : Func} {t : TyId} {idx : Nat} {tag : Value}
    (ht : unionTagVal? f t idx = some tag) : P tag := by
  unfold unionTagVal? at ht
  obtain ⟨⟨s, w, v⟩, _, rfl⟩ := Option.map_eq_some_iff.1 ht
  exact h.int _ _ _

/-- `get_union_tag` and `struct_field_val` of a tagged union value with `P` have `P`. -/
theorem unionField (f : Func) (t : TyId) (idx : Nat) (w : Value) (hw : P w) :
    ∀ r, (Sem.unionField f t idx w).run = some (.ok r) → P r := by
  intro r hr
  unfold Sem.unionField at hr
  obtain ⟨tag, _, hr⟩ := Result.bind_ok hr
  split at hr
  · split at hr
    · exact h.field 1 w hw r hr
    · cases hr
  · cases hr

/-- A tagged union's dictionary decodes a tag and a payload that its parts decode. -/
theorem decodes_unionEnc {R : Zig.Ptr → Prop} (size align to po : Nat) (te : Zig.Enc Value)
    (parts : List (Value × Zig.Enc Value))
    (hte : ∀ bs v, BytesIn R bs → (te.decode bs).run = some (.ok v) → P v)
    (hparts : ∀ part ∈ parts, ∀ bs v, BytesIn R bs → (part.2.decode bs).run = some (.ok v) → P v) :
    ∀ bs v, BytesIn R bs → ((unionEnc size align to po te parts).decode bs).run = some (.ok v) → P v := by
  intro bs v hbs hv
  have hv' : ((do
      let tag ← @Zig.Enc.decodeAt Value te bs to
      match parts.find? (·.1 == tag) with
      | some (_, e) => do pure (Value.ofList [tag, ← @Zig.Enc.decodeAt Value e bs po])
      | none => throw .illegal : Zig.Result Value)).run = some (.ok v) := hv
  obtain ⟨tag, htag, hv'⟩ := Result.bind_ok hv'
  cases hf : parts.find? (·.1 == tag) with
  | none => rw [hf] at hv'; cases hv'
  | some pe =>
    obtain ⟨k, e⟩ := pe
    rw [hf] at hv'
    dsimp only at hv'
    obtain ⟨x, hx, hv'⟩ := Result.bind_ok hv'
    cases hv'
    exact h.pair (hte _ _ (hbs.extract _ _) htag)
      (hparts _ (List.mem_of_find?_eq_some hf) _ _ (hbs.extract _ _) hx)

theorem decodes_unionEncOf {R : Zig.Ptr → Prop} {te : Option (Zig.Enc Value)} {offs l : Option (Nat × Nat)}
    {parts : Option (List (Value × Zig.Enc Value))} {e : Zig.Enc Value}
    (he : unionEncOf te offs l parts = some e)
    (hte : ∀ t', te = some t' → ∀ bs v, BytesIn R bs → (t'.decode bs).run = some (.ok v) → P v)
    (hparts : ∀ ps, parts = some ps → ∀ part ∈ ps, ∀ bs v, BytesIn R bs → (part.2.decode bs).run = some (.ok v) → P v) :
    ∀ bs v, BytesIn R bs → (e.decode bs).run = some (.ok v) → P v := by
  unfold unionEncOf at he
  split at he
  · cases he
    exact h.decodes_unionEnc _ _ _ _ _ _ (hte _ rfl) (hparts _ rfl)
  · cases he

/-! ### Packed structs -/

omit h in
theorem packedOffsets_fst : ∀ (ds : List PackedDict) (o : Nat), (packedOffsets ds o).map (·.1) = ds
  | [], _ => rfl
  | d :: ds, o => by simp only [packedOffsets, List.map_cons, packedOffsets_fst ds]

/-- Every value that a packed aggregate's dictionary makes of bits has `P` when its parts' values
have it. -/
theorem ofBits_structPacked {ds : List PackedDict}
    (hds : ∀ d ∈ ds, ∀ b, P (@Zig.Packed.ofBits Value d.bits d.inst b)) :
    ∀ b, P (@Zig.Packed.ofBits Value (structPacked ds).bits (structPacked ds).inst b) := by
  intro b
  refine (h.ofList _).2 fun v hv => ?_
  obtain ⟨⟨d, o⟩, hmem, rfl⟩ := List.mem_map.1 hv
  exact hds d (by rw [← packedOffsets_fst ds 0]; exact List.mem_map_of_mem hmem) _

/-- Every value that a `packedOf` dictionary makes of bits has `P`: integers, `bool`s, floats, `void`,
a packed union's bytes and aggregates of these. -/
theorem ofBits_packedOf (f : Func) :
    ∀ n t d, packedOf f n t = some d → ∀ b, P (@Zig.Packed.ofBits Value d.bits d.inst b) := by
  intro n
  induction n with
  | zero => intro t d hd; cases hd
  | succ n ih =>
    intro t d hd b
    rw [packedOf] at hd
    split at hd
    · cases hd; exact h.int _ _ _
    · cases hd; exact h.bool _
    · obtain ⟨fmt, _, rfl⟩ := Option.map_eq_some_iff.1 hd
      exact h.float _ _
    · cases hd; exact h.void
    · obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 hd
      exact h.ofBits_structPacked (fun e he => (List.eq_of_mem_replicate he) ▸ ih _ _ hd') _
    · obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 hd
      exact h.ofBits_structPacked (fun e he => (List.eq_of_mem_replicate he) ▸ ih _ _ hd') _
    · split at hd
      · cases hd; exact h.int _ _ _
      · cases hd
    · split at hd
      · split at hd
        · dsimp only at hd
          split at hd
          · cases hd
          · cases hd
            exact h.bytes _ (noFrag_ofArray (noFrag_leBytes _ _ (noFrag_padTo (noFrag_intBytes b) _)) _)
        · cases hd
      · cases hd
    · split at hd
      · obtain ⟨ds, hds, rfl⟩ := Option.map_eq_some_iff.1 hd
        refine h.ofBits_structPacked (fun d' hd' => ?_) _
        obtain ⟨ft, _, hft⟩ := Option.mapM_mem _ _ ds hds d' hd'
        exact ih _ _ hft
      · cases hd
    · cases hd

/-- Every value that a packed struct's dictionary makes of bits has `P`. -/
theorem ofBits_packedStruct {f : Func} {t : TyId} {d : PackedDict} (hd : packedStruct? f t = some d) :
    ∀ b, P (@Zig.Packed.ofBits Value d.bits d.inst b) := by
  unfold packedStruct? at hd
  split at hd
  · split at hd
    · exact h.ofBits_packedOf _ _ _ _ hd
    · cases hd
  · cases hd

/-- Every value that a packed union's dictionary makes of bits, its bytes, has `P`. -/
theorem ofBits_packedUnion {f : Func} {t : TyId} {d : PackedDict} (hd : packedUnion? f t = some d) :
    ∀ b, P (@Zig.Packed.ofBits Value d.bits d.inst b) := by
  unfold packedUnion? at hd
  split at hd
  · split at hd
    · exact h.ofBits_packedOf _ _ _ _ hd
    · cases hd
  · cases hd

/-- Every value that the dictionary of a packed struct or union makes of bits has `P`. -/
theorem ofBits_packedVal {f : Func} {t : TyId} {d : PackedDict} (hd : packedVal? f t = some d) :
    ∀ b, P (@Zig.Packed.ofBits Value d.bits d.inst b) := by
  unfold packedVal? at hd
  cases hs : packedStruct? f t with
  | some d' => rw [hs] at hd; cases hd; exact h.ofBits_packedStruct hs
  | none => rw [hs] at hd; exact h.ofBits_packedUnion hd

/-- The value of a packed struct or packed union constant has `P`. -/
theorem packedConst_ok (f : Func) (t : TyId) (n : Int) :
    ∀ r, (packedConst f t n).run = some (.ok r) → P r := by
  intro r hr
  unfold packedConst at hr
  split at hr
  · rename_i d hd
    cases hr
    exact h.ofBits_packedVal hd _
  · cases hr

/-- The value of a packed `@bitCast` has `P`. -/
theorem packedBitCast_ok {f : Func} {src dst : TyId} {d₁ d₂ : PackedDict}
    (hc : packedCast? f src dst = some (d₁, d₂)) (x : Value) :
    ∀ r, (packedBitCast d₁ d₂ x).run = some (.ok r) → P r := by
  intro r hr
  unfold packedBitCast at hr
  split at hr
  · obtain ⟨b, _, hr⟩ := Result.bind_ok hr
    unfold Zig.Packed.ofBits? at hr
    split at hr
    · cases hr; exact h.ofBits_packedOf _ _ _ _ (packedCast?_snd hc) _
    · cases hr
  · cases hr

/-- The pointee dictionary of a place makes values with `P` of bits. -/
theorem place_ofBits {f : Func} {t : TyId} {r : BitRule} {host off : Nat} {d : PackedDict}
    (hb : place? f t = some (.bits r host off d)) :
    ∀ b, P (@Zig.Packed.ofBits Value d.bits d.inst b) := by
  obtain ⟨c, hc⟩ := place?_packable hb
  exact h.ofBits_packedOf _ _ _ _ hc

/-- A load of some bits of a host gives a value of its dictionary's bits. -/
theorem loadBits_ok {d : PackedDict} (hd : ∀ b, P (@Zig.Packed.ofBits Value d.bits d.inst b))
    (rule : BitRule) (o : Zig.ByteOrder) (host align off : Nat) (p : Zig.Ptr) (m : Zig.Mem) :
    ∀ r, ((@BitRule.load rule o Value d.bits d.inst host align off p).run m).run = some (.ok r) →
      P r.1 := by
  intro r hr
  obtain ⟨get, hget⟩ := @BitRule.load_eq rule o Value d.bits d.inst host align off p
  rw [hget] at hr
  unfold readPart at hr
  rw [StateT.run_bind] at hr
  obtain ⟨⟨bs, m'⟩, _, hr⟩ := Result.bind_ok hr
  try dsimp only at hr
  split at hr
  · change ((StateT.lift (@Zig.Packed.ofBits? Value d.bits d.inst _) : Zig.MemM Value).run m').run =
      some (.ok r) at hr
    rw [StateT.run_lift] at hr
    obtain ⟨a, ha, hk⟩ := Result.bind_ok hr
    cases hk
    unfold Zig.Packed.ofBits? at ha
    split at ha
    · cases ha; exact hd _
    · cases ha
  · change ((StateT.lift (throw .unspecified : Zig.Result Value) : Zig.MemM Value).run m').run =
      some (.ok r) at hr
    rw [StateT.run_lift] at hr
    obtain ⟨a, ha, _⟩ := Result.bind_ok hr
    cases ha

/-- A packed struct's dictionary decodes a value of its bits. -/
theorem decodes_packedEnc {R : Zig.Ptr → Prop} (s : PackedStore) (d : PackedDict)
    (hd : ∀ b, P (@Zig.Packed.ofBits Value d.bits d.inst b)) :
    ∀ bs v, BytesIn R bs → ((packedEnc s d).decode bs).run = some (.ok v) → P v := by
  intro bs v _ hv
  have hv' : ((backingEnc s d.bits).decode bs >>= fun b =>
      @Zig.Packed.ofBits? Value d.bits d.inst b).run = some (.ok v) := hv
  obtain ⟨b, _, hv'⟩ := Result.bind_ok hv'
  unfold Zig.Packed.ofBits? at hv'
  split at hv'
  · cases hv'; exact hd b
  · cases hv'

theorem decodes_packedEncOf {R : Zig.Ptr → Prop} {f : Func} {t : TyId}
    {d : Option PackedDict} {e : Zig.Enc Value} (he : packedEncOf f t d = some e)
    (hd : ∀ d', d = some d' → ∀ b, P (@Zig.Packed.ofBits Value d'.bits d'.inst b)) :
    ∀ bs v, BytesIn R bs → (e.decode bs).run = some (.ok v) → P v := by
  unfold packedEncOf at he
  split at he
  · dsimp only at he
    split at he
    · cases he
      exact h.decodes_packedEnc _ _ (hd _ rfl)
    · cases he
  · cases he

section
variable {f : Func} (hp : ∀ v p, ptrInit f (globalBlock f) v = some p → P (.ptr p) ∧ ∀ n, P (.slice ⟨p, n⟩))
include hp

mutual

/-- A constant has `P`, if its pointers and slices have (`hp`). -/
theorem constAgg_ok :
    ∀ (v : Val) (r : Value), (Sem.constAgg f v).run = some (.ok r) → P r
  | .int t n, r, hr => by
    simp only [Sem.constAgg] at hr; split at hr
    · cases hr; exact h.int ..
    · exact h.packedConst_ok f t n r hr
  | .enumTag t n, r, hr => by
    simp only [Sem.constAgg, Sem.constVal] at hr; split at hr <;> cases hr; exact h.int ..
  | .float t bits, r, hr => by
    simp only [Sem.constAgg, Sem.constVal] at hr; split at hr <;> cases hr; exact h.float ..
  | .bool b, r, hr => by simp only [Sem.constAgg] at hr; cases hr; exact h.bool _
  | .void, r, hr => by simp only [Sem.constAgg] at hr; cases hr; exact h.void
  | .optNull t, r, hr => by
    simp only [Sem.constAgg] at hr; split at hr <;> cases hr; exact h.optNone
  | .optSome t v, r, hr => by
    simp only [Sem.constAgg] at hr; split at hr
    · obtain ⟨a, ha, hr⟩ := Result.bind_ok hr; cases hr; exact h.optSome _ (constAgg_ok v a ha)
    · cases hr
  | .err t n, r, hr => by
    simp only [Sem.constAgg] at hr; split at hr <;> cases hr; exact h.errName _
  | .errUnionErr t n, r, hr => by
    simp only [Sem.constAgg] at hr; split at hr <;> cases hr; exact h.errErr _
  | .errUnionOk t v, r, hr => by
    simp only [Sem.constAgg] at hr; split at hr
    · obtain ⟨a, ha, hr⟩ := Result.bind_ok hr; cases hr; exact h.errOk _ (constAgg_ok v a ha)
    · cases hr
  | .agg t ⟨elems⟩, r, hr => by
    simp only [Sem.constAgg] at hr; split at hr
    · obtain ⟨vs, hvs, hr⟩ := Result.bind_ok hr; cases hr
      exact (h.ofList vs).2 (constAggs_ok elems vs hvs)
    · cases hr
  | .unionVal t idx v, r, hr => by
    simp only [Sem.constAgg] at hr; split at hr
    · rename_i tag htag
      split at hr
      · obtain ⟨a, ha, hr⟩ := Result.bind_ok hr; cases hr
        exact h.pair (h.unionTagVal htag) (constAgg_ok v a ha)
      · cases hr
    · obtain ⟨a, ha, hr⟩ := Result.bind_ok hr
      exact h.init _ _ _ _ _ (constAgg_ok v a ha) hr
  | .ptrConst .., r, hr | .ptrNull .., r, hr | .ptrInt .., r, hr => by
    simp only [Sem.constAgg] at hr
    obtain ⟨p, h', rfl⟩ := Option.map_eq_some_iff.1 (constOf_ok hr)
    exact (hp _ p h').1
  | .sliceConst t p n, r, hr => by
    simp only [Sem.constAgg] at hr
    obtain ⟨s, h', rfl⟩ := Option.map_eq_some_iff.1 (constOf_ok hr)
    unfold sliceInit at h'
    split at h'
    · split at h'
      · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h'
        exact (hp _ q hq).2 _
      · cases h'
    · cases h'
  | .inst .., r, hr | .undef .., r, hr | .func .., r, hr | .ptrOther .., r, hr => by
    simp only [Sem.constAgg] at hr; cases hr

theorem constAggs_ok :
    ∀ (l : List Val) (rs : List Value), (Sem.constAggs f l).run = some (.ok rs) → ∀ r ∈ rs, P r
  | [], rs, hr => by simp only [Sem.constAggs] at hr; cases hr; simp
  | e :: es, rs, hr => by
    simp only [Sem.constAggs] at hr
    obtain ⟨a, ha, hr⟩ := Result.bind_ok hr
    obtain ⟨as, has, hr⟩ := Result.bind_ok hr
    cases hr
    intro r hmem
    rcases List.mem_cons.1 hmem with rfl | hmem
    · exact constAgg_ok e _ ha
    · exact constAggs_ok es as has r hmem

end

end

/-- The constant of a sentinel (`arraySentinel?`), which holds no pointer, has `P`. -/
theorem constSentinel_ok (f f' : Func) {t : TyId} {s : Val} (hs : arraySentinel? f'.types f'.layouts t = some (some s)) :
    ∀ r, (Sem.constAgg f s).run = some (.ok r) → P r := by
  unfold arraySentinel? at hs
  split at hs
  · obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.1 (Option.some.inj hs)
    intro r hr
    cases i <;> simp only [SentinelItem.toVal, Sem.constAgg, Sem.constVal] at hr
    case int n =>
      split at hr
      · cases hr; exact h.int ..
      · exact h.packedConst_ok _ _ _ r hr
    case bool => cases hr; exact h.bool _
    all_goals split at hr <;> cases hr
    · exact h.float ..
    · exact h.int ..
    · exact h.errName _
    · exact h.optNone
  · cases hs

/-- The sentinel of an array type (`sentinelValue?`) has `P`. -/
theorem sentinel (f : Func) (t : TyId) : ∀ v ∈ (sentinelValue? f t).toList, P v := by
  intro v hv
  unfold sentinelValue? at hv
  split at hv
  · rename_i hj
    split at hv
    · rename_i hs; simp only [Option.toList_some, List.mem_singleton] at hv; subst hv
      exact h.constSentinel_ok _ f (Option.join_eq_some_iff.1 hj) _ hs
    · simp at hv
  · simp at hv

/-- An `aggregate_init`'s value, its operands' values and then its type's sentinel, has `P` when
they have. -/
theorem ofList_sentinel (f : Func) (t : TyId) (vs : List Value) (hvs : ∀ v ∈ vs, P v) :
    P (.ofList (vs ++ (sentinelValue? f t).toList)) :=
  (h.ofList _).2 fun v hv => (List.mem_append.1 hv).elim (hvs v) (h.sentinel f t v)


theorem decodes_structEnc {R : Zig.Ptr → Prop} (size align : Nat) (parts : List (Nat × Zig.Enc Value))
    (hparts : ∀ part ∈ parts, ∀ bs v, BytesIn R bs → (part.2.decode bs).run = some (.ok v) → P v) :
    ∀ bs v, BytesIn R bs → ((structEnc size align parts).decode bs).run = some (.ok v) → P v := by
  intro bs v hbs hv
  have hv' : ((parts.mapM fun part => @Zig.Enc.decodeAt Value part.2 bs part.1) >>= fun vs =>
      (pure (Value.ofList vs) : Zig.Result Value)).run = some (.ok v) := hv
  obtain ⟨vs, hvs, hv'⟩ := Result.bind_ok hv'
  cases hv'
  exact (h.ofList vs).2 (Result.mapM_ok _ parts vs hvs fun part hp r hr =>
    hparts part hp _ r (hbs.extract _ _) hr)

theorem decodes_structEncOf {R : Zig.Ptr → Prop} {l : Option Layout} {n : Nat}
    {encs : Option (List (Zig.Enc Value))} {e : Zig.Enc Value} (he : structEncOf l n encs = some e)
    (hencs : ∀ es, encs = some es → ∀ e' ∈ es, ∀ bs v, BytesIn R bs →
      (e'.decode bs).run = some (.ok v) → P v) :
    ∀ bs v, BytesIn R bs → (e.decode bs).run = some (.ok v) → P v := by
  unfold structEncOf at he
  split at he
  · split at he
    · split at he
      · cases he
        exact h.decodes_structEnc _ _ _ fun part hp =>
          hencs _ rfl part.2 (List.of_mem_zip (a := part.1) (b := part.2) hp).2
      · cases he
    · cases he
  · cases he

/-- A dictionary of optionals (`Value.ofOpt`) decodes `null` or a payload with `P`. -/
theorem decodes_optVia {α : Type} {R : Zig.Ptr → Prop} {e : Zig.Enc (Option α)} {inj : α → Value}
    (he : ∀ bs a, BytesIn R bs → (e.decode bs).run = some (.ok (some a)) → P (inj a))
    (proj : Value → Option (Option α)) :
    ∀ bs v, BytesIn R bs → ((encVia e (Value.ofOpt inj) proj).decode bs).run = some (.ok v) → P v :=
  decodes_encVia (Q := fun o => ∀ a, o = some a → P (inj a))
    (fun bs o hbs hd a ha => he bs a hbs (by rw [hd, ha])) _ _ fun o ho => by
      cases o with
      | none => exact h.optNone
      | some a => exact h.optSome _ (ho a rfl)

/-- An optional's dictionary (`optEncOf`) decodes `null` or a payload: a pointer or a slice for an
optional pointer or slice, else what the payload's dictionary `e0` decodes. -/
theorem decodes_optEncOf {R : Zig.Ptr → Prop} (hp : ∀ p, R p → P (.ptr p))
    (hs : ∀ s : Zig.Slice, R s.ptr → P (.slice s)) {f : Func} {t c : TyId}
    {e0 : Option (Zig.Enc Value)} {e : Zig.Enc Value} (he : optEncOf f t c e0 = some e)
    (he0 : ∀ e', e0 = some e' → ∀ bs v, BytesIn R bs → (e'.decode bs).run = some (.ok v) → P v) :
    ∀ bs v, BytesIn R bs → (e.decode bs).run = some (.ok v) → P v := by
  unfold optEncOf at he
  obtain he | he := ite_eq_or he
  · obtain ⟨w, rfl⟩ := optPtrEnc_some he
    exact h.decodes_optVia (e := Zig.optPtrEnc w) (fun _ p hbs hd => hp p (decode_optPtr_in w hbs hd)) _
  obtain he | he := ite_eq_or he
  · obtain ⟨o, rfl⟩ | rfl := optSliceEnc_some he
    · exact h.decodes_optVia (e := Zig.optSliceEncOf o) (fun _ s hbs hd => hs s (decode_optSlice_in o hbs hd)) _
    · exact h.decodes_optVia (e := Zig.optSliceEnc .w32)
        (fun _ s hbs hd => hs (wideSlice s) (decode_optSlice32_in hbs hd)) _
  obtain he | he := ite_eq_or he
  · obtain ⟨⟨b, d⟩, _, rfl⟩ := Option.map_eq_some_iff.1 he
    exact decodes_encVia_of _ _ _ fun o => by
      cases o with
      | none => exact h.optNone
      | some n => exact h.optSome _ (h.errName n)
  obtain he | he := ite_eq_or he
  · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he
    exact decodes_encVia (decodes_optionWith (he0 _ he')) _ _ fun o ho => by
      cases o with
      | none => exact h.optNone
      | some a => exact h.optSome a (ho a rfl)
  · cases he

/-- An error union's dictionary (`errUnionEncOf`) decodes an error or what the payload's
dictionary `e0` decodes. -/
theorem decodes_errUnionEncOf {R : Zig.Ptr → Prop} {f : Func} {t s : TyId}
    {e0 : Option (Zig.Enc Value)} {e : Zig.Enc Value} (he : errUnionEncOf f t s e0 = some e)
    (he0 : ∀ e', e0 = some e' → ∀ bs v, BytesIn R bs → (e'.decode bs).run = some (.ok v) → P v) :
    ∀ bs v, BytesIn R bs → (e.decode bs).run = some (.ok v) → P v := by
  unfold errUnionEncOf at he
  split at he
  · next b d e' _ =>
    split at he
    · cases he
      unfold errUnionEnc
      refine decodes_encVia (Q := fun r => ∀ v, r = .ok v → P v) ?_ _ _ fun r hr => by
        cases r with
        | ok v => exact h.errOk v (hr v rfl)
        | error n => exact h.errErr n
      have hbase := decodes_errorUnionWithW (R := R) (he0 _ rfl) b
      cases d with
      | none => exact hbase
      | some d => exact decodes_errorUnionEncW hbase
    · cases he
  · cases he

/-- A decoded vector is the aggregate of its decoded lanes, each made by `inj`. -/
theorem decodes_vecEnc {R : Zig.Ptr → Prop} {α : Type} (n : Nat) (e : Zig.Enc (Zig.Vec α n)) (inj : α → Value)
    (proj : Value → Option α) (hinj : ∀ a, P (inj a)) :
    ∀ bs v, BytesIn R bs → ((vecEnc n e inj proj).decode bs).run = some (.ok v) → P v :=
  decodes_encVia_of _ _ _ fun v => (h.ofList _).2 fun x hx => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    exact hinj a

/-- A vector of integer, float or `bool` lanes (`vecEncOf`) decodes values with `P`. -/
theorem decodes_vecEncOf {R : Zig.Ptr → Prop} {f : Func} {t : TyId} {n : Nat} {c : TyId} {e : Zig.Enc Value}
    (he : vecEncOf f t n c = some e) : ∀ bs v, BytesIn R bs → (e.decode bs).run = some (.ok v) → P v := by
  unfold vecEncOf at he
  have he' := Option.eq_some_of_filter_eq_some he
  unfold vecLaneEnc at he'
  dsimp only at he'
  split at he'
  · split at he'
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 he'
      exact h.decodes_vecEnc _ _ _ _ (h.int _ _)
    · cases he'
  · split at he' <;> cases he'
    exact h.decodes_vecEnc _ _ _ _ (h.int _ _)
  · obtain ⟨fmt, _, he'⟩ := Option.bind_eq_some_iff.1 he'
    split at he' <;> split at he' <;> cases he' <;> exact h.decodes_vecEnc _ _ _ _ (h.float fmt)
  · split at he'
    · cases he'
    · split at he' <;> cases he' <;> exact h.decodes_vecEnc _ _ _ _ h.bool
  · cases he'

/-- A value that a memory dictionary of `encOf` decodes has `P`, when pointers and slices whose
pointers have `R` have it, and address zero has `R` (a nullable pointer). -/
theorem decodes_encOf {R : Zig.Ptr → Prop} (h0 : R Zig.Ptr.null)
    (hp : ∀ p, R p → P (.ptr p))
    (hs : ∀ s : Zig.Slice, R s.ptr → P (.slice s))
    (hb : ∀ n bs, BytesIn R bs → P (.bytes (Zig.Raw.ofArray n bs).toArray)) (f : Func) :
    ∀ n t e, encOf f n t = some e → ∀ bs v, BytesIn R bs → (e.decode bs).run = some (.ok v) → P v := by
  intro n
  induction n with
  | zero => intro t e he; cases he
  | succ n ih =>
    intro t e he
    rw [encOf] at he
    split at he
    · obtain ⟨e0, _, rfl⟩ := Option.map_eq_some_iff.1 he
      exact decodes_encVia_of _ _ _ (h.int _ _)
    · obtain ⟨fmt, _, he⟩ := Option.bind_eq_some_iff.1 he
      unfold floatEnc at he
      dsimp only at he
      split at he
      · cases he
        exact decodes_encVia_of _ _ _ (h.float fmt)
      · cases he
    · cases he
      exact decodes_encVia_of _ _ _ h.bool
    · cases he
      exact decodes_encVia_of _ _ _ fun _ => h.void
    · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.1 he
      exact decodes_encVia_of _ _ _ fun _ => h.handle _
    · split at he <;> cases he
      exact decodes_encVia_of _ _ _ fun _ => h.handle _
    · split at he
      · obtain ⟨w, rfl⟩ := ptrValEnc_some he
        exact decodes_encVia (fun _ _ hbs hd => decode_ptr_in w hbs hd) _ _ hp
      · split at he
        · obtain ⟨o, rfl⟩ | rfl := sliceEncBy_some he
          · exact decodes_encVia (Q := fun s : Zig.Slice => R s.ptr)
              (fun _ _ hbs hd => decode_slice_in o hbs hd) _ _ hs
          · exact decodes_encVia (Q := fun s : Zig.Slice32 => R s.ptr)
              (fun _ _ hbs hd => decode_slice32_in hbs hd) _ _ fun s h => hs (wideSlice s) h
        · split at he
          · obtain ⟨w, rfl⟩ := nullPtrEnc_some he
            exact decodes_encVia (fun _ _ hbs hd => decode_nullPtr_in h0 w hbs hd) _ _ hp
          · split at he
            · obtain ⟨o, rfl⟩ | rfl := sliceEncBy_some he
              · exact decodes_encVia (Q := fun s : Zig.Slice => R s.ptr)
                  (fun _ _ hbs hd => decode_nullSlice_in h0 o hbs hd) _ _ hs
              · exact decodes_encVia (Q := fun s : Zig.Slice32 => R s.ptr)
                  (fun _ _ hbs hd => decode_nullSlice32_in h0 hbs hd) _ _ fun s h => hs (wideSlice s) h
            · split at he
              · obtain ⟨w, rfl⟩ := ptrValEnc_some he
                exact decodes_encVia (fun _ _ hbs hd => decode_ptr_in w hbs hd) _ _ hp
              · cases he
    · exact h.decodes_optEncOf hp hs he fun e' he' => ih _ _ he'
    · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he
      exact decodes_encVia (decodes_vectorWith (ih _ _ he') _) _ _ fun v hv => (h.ofList _).2 hv
    · exact h.decodes_vecEncOf he
    · split at he
      · exact h.decodes_packedEncOf he fun d hd => h.ofBits_packedOf _ _ _ _ hd
      · exact h.decodes_structEncOf he fun es hes e' he' => by
          obtain ⟨ft, _, hft⟩ := Option.mapM_mem _ _ es hes e' he'
          exact ih _ _ hft
    · exact h.decodes_structEncOf he fun es hes e' he' => by
        obtain ⟨ft, _, hft⟩ := Option.mapM_mem _ _ es hes e' he'
        exact ih _ _ hft
    · split at he
      · obtain ⟨e0, _, rfl⟩ := Option.map_eq_some_iff.1 he
        exact decodes_enumEnc _ _ _ _ _ (h.int _ _)
      · cases he
    · split at he
      · exact h.decodes_unionEncOf he (fun _ hte => ih _ _ hte) fun ps hps part hp => by
          obtain ⟨⟨⟨_, ft⟩, k⟩, _, hft⟩ := Option.mapM_mem _ _ ps hps part hp
          dsimp only at hft
          obtain ⟨tv, _, he'⟩ := Option.bind_eq_some_iff.1 hft
          obtain ⟨e', he'', rfl⟩ := Option.map_eq_some_iff.1 he'
          exact ih _ _ he''
      · cases he
    -- An `extern` or `packed` union: its bytes (`untaggedEnc?`).
    · split at he
      · obtain ⟨⟨size, align⟩, _, he⟩ := Option.bind_eq_some_iff.1 he
        intro bs v hbs hv
        rw [untaggedEnc?_decode he hv]
        exact hb size bs hbs
      · cases he
    -- An error set and an error union.
    · unfold errSetEncOf at he
      repeat' split at he
      all_goals first
        | (cases he; done)
        | (cases he; exact decodes_encVia_of _ _ _ h.errName)
    · exact h.decodes_errUnionEncOf he fun e' he' => ih _ _ he'
    · cases he

omit h in
/-- A decoded optional of a representation cast (`Zig.Enc.optionRepr`): `decodes_optionWith`, whose decode it
is at a flag of 0 or 1. -/
theorem decodes_optionRepr {α : Type} {R : Zig.Ptr → Prop} {P : α → Prop} {e : Zig.Enc α}
    (he : ∀ bs a, BytesIn R bs → (e.decode bs).run = some (.ok a) → P a) :
    ∀ bs o, BytesIn R bs → ((Zig.Enc.optionRepr e).decode bs).run = some (.ok o) →
      ∀ a, o = some a → P a := by
  intro bs o hbs hd
  rw [show (Zig.Enc.optionRepr e).decode bs =
    (match (bs[e.size]? : Option Zig.Byte) with
      | some (.int 0) | some (.int 1) => (Zig.Enc.optionWith e).decode bs
      | _ => throw .unspecified) from rfl] at hd
  split at hd
  · exact decodes_optionWith he bs o hbs hd
  · exact decodes_optionWith he bs o hbs hd
  · cases hd

omit h in
/-- A decoded error union of a representation cast holds an error or a payload that its payload dictionary
decodes. -/
theorem decodes_errorUnionCode {α : Type} {R : Zig.Ptr → Prop} {P : α → Prop} {e : Zig.Enc α}
    (he : ∀ bs a, BytesIn R bs → (e.decode bs).run = some (.ok a) → P a) (b : Nat) (names : Array String)
    (d : Option Zig.ErrorDomain) (o : Zig.ByteOrder) :
    ∀ bs r, BytesIn R bs → ((Zig.errorUnionCodeEnc b names d e o).decode bs).run = some (.ok r) →
      ∀ a, r = .ok a → P a := by
  intro bs r hbs hr
  have hr' : (Zig.errOfCodeBytes b names d (bs.extract (Zig.errUnionOffsetsW b e.size e.align).1
        ((Zig.errUnionOffsetsW b e.size e.align).1 + Zig.errCodeSize b)) o >>= fun n => (match n with
      | none => .ok <$> e.decode (bs.extract (Zig.errUnionOffsetsW b e.size e.align).2
          ((Zig.errUnionOffsetsW b e.size e.align).2 + e.size))
      | some n => pure (.error n) : Zig.Result (Except Zig.ErrName α))).run = some (.ok r) := hr
  obtain ⟨n, _, hr'⟩ := Result.bind_ok hr'
  cases n with
  | none =>
    obtain ⟨v, hv, rfl⟩ := Result.map_ok_inv hr'
    intro a ha; cases ha; exact he _ _ (hbs.extract _ _) hv
  | some n => cases hr'; intro a ha; cases ha

/-- A value that a dictionary of a representation cast decodes has `P` (`decodes_encOf`). -/
theorem decodes_reprEncOf {R : Zig.Ptr → Prop} (h0 : R Zig.Ptr.null)
    (hp : ∀ p, R p → P (.ptr p))
    (hs : ∀ s : Zig.Slice, R s.ptr → P (.slice s))
    (hb : ∀ n bs, BytesIn R bs → P (.bytes (Zig.Raw.ofArray n bs).toArray)) (f : Func) :
    ∀ n t e, reprEncOf f n t = some e → ∀ bs v, BytesIn R bs → (e.decode bs).run = some (.ok v) → P v := by
  intro n
  induction n with
  | zero => intro t e he; cases he
  | succ n ih =>
    intro t e he
    rw [reprEncOf] at he
    split at he
    · cases he
    · obtain ⟨⟨b, names, d⟩, _, rfl⟩ := Option.map_eq_some_iff.1 he
      exact decodes_encVia_of _ _ _ h.errName
    · split at he
      · cases he
      · split at he
        · obtain ⟨⟨b, names, d⟩, _, rfl⟩ := Option.map_eq_some_iff.1 he
          exact decodes_encVia_of _ _ _ fun o => by
            cases o with
            | none => exact h.optNone
            | some n => exact h.optSome _ (h.errName n)
        · cases he
      · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he
        exact decodes_encVia (decodes_optionRepr (ih _ _ he')) _ _ fun o ho => by
          cases o with
          | none => exact h.optNone
          | some a => exact h.optSome a (ho a rfl)
    · split at he
      · next b names d e' _ he' =>
        split at he
        · cases he
          exact decodes_encVia (decodes_errorUnionCode (ih _ _ he') _ _ _ _) _ _ fun r hr => by
            cases r with
            | ok v => exact h.errOk v (hr v rfl)
            | error n => exact h.errErr n
        · cases he
      · cases he
    · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he
      exact decodes_encVia (decodes_vectorWith (ih _ _ he') _) _ _ fun v hv => (h.ofList _).2 hv
    · split at he
      · exact h.decodes_structEncOf he fun es hes e' he' => by
          obtain ⟨ft, _, hft⟩ := Option.mapM_mem _ _ es hes e' he'
          exact ih _ _ hft
      · split at he
        · exact h.decodes_encOf h0 hp hs hb _ _ _ _ he
        · cases he
    · exact h.decodes_structEncOf he fun es hes e' he' => by
        obtain ⟨ft, _, hft⟩ := Option.mapM_mem _ _ es hes e' he'
        exact ih _ _ hft
    · split at he
      · exact h.decodes_unionEncOf he (fun _ hte => ih _ _ hte) fun ps hps part hp => by
          obtain ⟨⟨⟨_, ft⟩, k⟩, _, hft⟩ := Option.mapM_mem _ _ ps hps part hp
          dsimp only at hft
          obtain ⟨tv, _, he'⟩ := Option.bind_eq_some_iff.1 hft
          obtain ⟨e', he'', rfl⟩ := Option.map_eq_some_iff.1 he'
          exact ih _ _ he''
      · cases he
    · split at he
      · exact h.decodes_encOf h0 hp hs hb _ _ _ _ he
      · cases he

/-- The value of a representation cast has `P`, when the source's bytes are `BytesIn R`. -/
theorem reprCast_ok {R : Zig.Ptr → Prop} (h0 : R Zig.Ptr.null)
    (hp : ∀ p, R p → P (.ptr p))
    (hs : ∀ s : Zig.Slice, R s.ptr → P (.slice s))
    (hb : ∀ n bs, BytesIn R bs → P (.bytes (Zig.Raw.ofArray n bs).toArray)) (f : Func) (s t : TyId) {v : Value}
    (hv : ∀ e, reprEnc? f s = some e → ∀ n, BytesIn R (Zig.padTo n (e.encode v))) :
    ∀ r, (reprCast f s t v).run = some (.ok r) → P r := by
  intro r hr
  unfold reprCast at hr
  split at hr
  · next e₁ e₂ h₁ h₂ =>
    split at hr
    · unfold reprEnc? at h₂
      split at h₂
      · exact h.decodes_reprEncOf h0 hp hs hb _ _ _ _ h₂ _ _ (hv _ h₁ _) hr
      · cases h₂
    · cases hr
  · cases hr

/-- The value of a type without bits has `P`: it is made of integers and `void`. -/
theorem unitVal_ok (f : Func) : ∀ n t v, unitVal? f n t = some v → P v := by
  intro n
  induction n with
  | zero => intro t v hv; cases hv
  | succ n ih =>
    intro t v hv
    have hitems : ∀ (len : Nat) (c : TyId),
        (if len == 0 then some Value.aggNil
          else (unitVal? f n c).map fun v => .ofList (List.replicate len v)) = some v → P v := by
      intro len c hv
      split at hv
      · cases hv; exact h.nil
      · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hv
        refine (h.ofList _).2 fun x hx => ?_
        rw [List.eq_of_mem_replicate hx]; exact ih _ _ hw
    have hfields : ∀ {α : Type} (l : List α) (g : α → TyId),
        (l.mapM fun a => unitVal? f n (g a)).map Value.ofList = some v → P v := by
      intro α l g hv
      obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.1 hv
      refine (h.ofList _).2 fun x hx => ?_
      obtain ⟨_, _, ha⟩ := Option.mapM_mem _ _ _ hvs x hx
      exact ih _ _ ha
    simp only [unitVal?] at hv
    split at hv
    · cases hv; exact h.void
    · cases hv; exact h.int _ _ _
    · split at hv
      · split at hv <;> cases hv; exact h.int _ _ _
      · cases hv
    · exact hitems _ _ hv
    · exact hitems _ _ hv
    · split at hv
      · cases hv
      · exact hfields _ _ hv
    · exact hfields _ id hv
    · cases hv

/-- The result of a `ret_load` whose pointee has no bits has `P`. -/
theorem retUnit_ok {f : Func} {o : Option TyId} {v : Value} (hv : o.bind (retUnit? f) = some v) :
    P v := by
  obtain ⟨t, _, hv⟩ := Option.bind_eq_some_iff.1 hv
  unfold retUnit? at hv
  repeat' split at hv
  all_goals first | exact h.unitVal_ok _ _ _ _ hv | cases hv

/-- `struct_field_val` of an `extern` or `packed` union value read of bytes with `BytesIn R` has `P`: the
field's dictionary decodes the bytes (`decodes_encOf`), or its bits make a packable value. -/
theorem rawFieldVal_ok {R : Zig.Ptr → Prop} (h0 : R Zig.Ptr.null)
    (hp : ∀ p, R p → P (.ptr p))
    (hs : ∀ s : Zig.Slice, R s.ptr → P (.slice s))
    (hb : ∀ n bs, BytesIn R bs → P (.bytes (Zig.Raw.ofArray n bs).toArray))
    (f : Func) (t : TyId) (idx : Nat) (bs : Array Zig.Byte) (hbs : BytesIn R bs) :
    ∀ r, (rawFieldVal f t idx (.bytes bs)).run = some (.ok r) → P r := by
  intro r hr
  cases hf : rawField? f t idx with
  | none => simp only [rawFieldVal, hf] at hr; cases hr
  | some p =>
    obtain ⟨size, rf⟩ := p
    cases rf with
    | ext e ft =>
      simp only [rawFieldVal, hf] at hr
      have he := (rawField?_ext hf).1
      unfold itemEnc? at he
      split at he
      · cases he
      · exact h.decodes_encOf h0 hp hs hb _ _ _ _ he _ _ ((hbs.ofArray _).extract _ _) hr
    | pkd o w d =>
      simp only [rawFieldVal, hf] at hr
      obtain ⟨ft, hd⟩ := rawField?_pkd hf
      unfold Zig.PackedU.getOf Zig.PackedU.get at hr
      obtain ⟨b, _, hr⟩ := Result.bind_ok hr
      unfold Zig.Packed.ofBits? at hr
      split at hr
      · cases hr; exact h.ofBits_packedOf _ _ _ _ hd _
      · cases hr

/-! ### Values carried as bytes

A carried value (§Values carried as bytes in `Air2Lean/Sem.lean`) has `P` when its parts have, and its reads, makes
and loads keep that. -/

end PartWise

/-- `P` holds of a value exactly when it holds of its parts, of a pointer or slice whose pointer has `R`, and of
bytes exactly when their pointer bytes are of pointers with `R`. -/
structure InBytes (P : Value → Prop) (R : Zig.Ptr → Prop) : Prop extends PartWise P where
  null : R Zig.Ptr.null
  ptr : ∀ p, R p → P (.ptr p)
  slice : ∀ s : Zig.Slice, R s.ptr → P (.slice s)
  raw : ∀ n bs, BytesIn R bs → P (.bytes (Zig.Raw.ofArray n bs).toArray)
  held : ∀ bs, P (.bytes bs) → BytesIn R bs
  some_inv : ∀ v, P (.optSome v) → P v
  ok_inv : ∀ v, P (.errOk v) → P v

/-- `Zig.decodeLoad` of bytes whose pointer bytes have `R` gives a value that the dictionary decodes. -/
theorem decodeLoad_decodes {α : Type} [Zig.Enc α] {R : Zig.Ptr → Prop} {P : α → Prop}
    (hd : ∀ bs a, BytesIn R bs → (Zig.Enc.decode bs : Zig.Result α).run = some (.ok a) → P a)
    (blocks : Array Zig.Block) {bs : Array Zig.Byte} (hbs : BytesIn R bs) :
    ∀ a, (Zig.decodeLoad blocks bs : Zig.Result α).run = some (.ok a) → P a := by
  intro a ha
  unfold Zig.decodeLoad at ha
  cases h : (Zig.Enc.decode bs : Zig.Result α).run with
  | none => rw [h] at ha; cases ha
  | some x =>
    rw [h] at ha
    cases x with
    | ok v => cases ha; exact hd _ _ hbs h
    | error err =>
      by_cases hu : err = .unspecified
      · subst hu
        by_cases hb : bs.any Zig.Byte.isPtrFrag = true
        · have hx : (Zig.Enc.decode (Zig.exposeBytes blocks bs) : Zig.Result α).run = some (.ok a) := by
            simpa [hb] using ha
          exact hd _ _ (hbs.expose _) hx
        · simp [hb] at ha
      · cases err <;> first | exact absurd rfl hu | cases ha

/-- `orUndef` gives the value or undefined bytes. -/
theorem orUndef_ok {e : Zig.Enc Value} {r : Zig.Result Value} {v : Value}
    (h : (orUndef e r).run = some (.ok v)) : r.run = some (.ok v) ∨ v = undefOf e := by
  change (ExceptT.tryCatch r _).run = _ at h
  unfold ExceptT.tryCatch at h
  change (r.run >>= _) = _ at h
  cases hr : r.run with
  | none => rw [hr] at h; cases h
  | some x =>
    rw [hr] at h
    cases x with
    | ok w => cases h; exact .inl rfl
    | error err => cases err <;> first | (cases h; done) | (cases h; exact .inr rfl)

namespace InBytes

variable {P : Value → Prop} {R : Zig.Ptr → Prop} (h : InBytes P R)
include h

theorem undefined (e : Zig.Enc Value) : P (undefOf e) := h.raw _ _ (BytesIn.of_noFrag (by simp [noFrag]))

theorem decodes_itemEnc {f : Func} {t : TyId} {e : Zig.Enc Value} (he : itemEnc? f t = some e) :
    ∀ bs v, BytesIn R bs → (e.decode bs).run = some (.ok v) → P v := by
  unfold itemEnc? at he
  split at he
  · cases he
  · exact h.decodes_encOf h.null h.ptr h.slice h.raw _ _ _ _ he

/-- A type's dictionary with held parts (`shell?`) decodes values with `P`. -/
theorem decodes_shell {f : Func} {t : TyId} {e : Zig.Enc Value} (he : shell? f t = some e) :
    ∀ bs v, BytesIn R bs → (e.decode bs).run = some (.ok v) → P v := by
  have hpart : ∀ {c e'}, (itemEnc? f c).map heldEnc = some e' →
      ∀ bs v, BytesIn R bs → (e'.decode bs).run = some (.ok v) → P v := by
    intro c e' he' bs v hbs hv
    obtain ⟨e0, _, rfl⟩ := Option.map_eq_some_iff.1 he'
    cases hv
    exact h.raw _ _ hbs
  unfold shell? at he
  dsimp only at he
  split at he
  · split at he
    · cases he
    · exact h.decodes_structEncOf he fun es hes e' he' => by
        obtain ⟨_, _, hft⟩ := Option.mapM_mem _ _ es hes e' he'
        exact hpart hft
  · exact h.decodes_structEncOf he fun es hes e' he' => by
      obtain ⟨_, _, hft⟩ := Option.mapM_mem _ _ es hes e' he'
      exact hpart hft
  · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he
    exact decodes_encVia (decodes_vectorWith (hpart he') _) _ _ fun v hv => (h.ofList _).2 hv
  · obtain he | he := ite_eq_or he
    · cases he
    · exact h.decodes_optEncOf h.ptr h.slice he fun e' he' => hpart he'
  · exact h.decodes_errUnionEncOf he fun e' he' => hpart he'
  · split at he
    · exact h.decodes_unionEncOf he (fun _ hte => h.decodes_itemEnc hte) fun ps hps part hp => by
        obtain ⟨_, _, hft⟩ := Option.mapM_mem _ _ ps hps part hp
        obtain ⟨tv, _, he'⟩ := Option.bind_eq_some_iff.1 hft
        obtain ⟨e', he'', rfl⟩ := Option.map_eq_some_iff.1 he'
        exact hpart he''
    · cases he
  · cases he

theorem eachPart (f : Func) {g : TyId → Value → Zig.Result Value}
    (hg : ∀ t w, P w → ∀ r, (g t w).run = some (.ok r) → P r) (t : TyId) {v : Value} (hv : P v) :
    ∀ r, (Sem.eachPart f g t v).run = some (.ok r) → P r := by
  intro r hr
  unfold Sem.eachPart at hr
  split at hr
  · cases hr; exact h.optNone
  · obtain ⟨a, ha, rfl⟩ := Result.map_ok_inv hr
    exact h.optSome _ (hg _ _ (h.some_inv _ hv) _ ha)
  · cases hr; exact h.errErr _
  · obtain ⟨a, ha, rfl⟩ := Result.map_ok_inv hr
    exact h.errOk _ (hg _ _ (h.ok_inv _ hv) _ ha)
  · split at hr
    · rename_i hvs
      split at hr
      · obtain ⟨rs, hrs, rfl⟩ := Result.map_ok_inv hr
        refine (h.ofList _).2 (Result.mapM_ok _ _ _ hrs fun p hpm x hx => ?_)
        exact hg _ _ ((h.items hvs).1 hv _ (List.of_mem_zip (a := p.1) (b := p.2) hpm).2) _ hx
      · cases hr
    · cases hr

/-- The copy of a value (`loaded`) has `P`. -/
theorem loaded (f : Func) (blocks : Array Zig.Block) :
    ∀ n t bs, BytesIn R bs → ∀ r, (Sem.loaded f blocks n t bs).run = some (.ok r) → P r := by
  intro n
  induction n with
  | zero => intro t bs _ r hr; cases hr
  | succ n ih =>
    intro t bs hbs r hr
    unfold Sem.loaded at hr
    split at hr
    · cases hr
    · rename_i e he
      split at hr
      · rcases orUndef_ok hr with hr | rfl
        · exact @decodeLoad_decodes _ e _ _ (h.decodes_itemEnc he) blocks _ hbs _ hr
        · exact h.undefined _
      · rename_i s hs
        obtain ⟨v, hv, hr⟩ := Result.bind_ok hr
        have hv : P v := by
          rcases orUndef_ok hv with hv | rfl
          · exact h.decodes_shell hs _ _ hbs hv
          · exact h.undefined _
        split at hr
        · cases hr; exact hv
        · refine h.eachPart f (fun t w hw r hr => ?_) t hv r hr
          split at hr
          · exact ih _ _ (h.held _ hw) _ hr
          · cases hr; exact hw

/-- The value that a carried value is (`settled`) has `P`. -/
theorem settled (f : Func) :
    ∀ n t v, P v → ∀ r, (Sem.settled f n t v).run = some (.ok r) → P r := by
  intro n
  induction n with
  | zero => intro t v _ r hr; cases hr
  | succ n ih =>
    intro t v hv r hr
    unfold Sem.settled at hr
    split at hr
    · split at hr
      · rename_i he
        split at hr
        · exact h.decodes_itemEnc he _ _ (h.held _ hv) hr
        · cases hr
      · cases hr
    · split at hr
      · exact h.eachPart f ih t hv r hr
      · cases hr; exact hv

theorem opened {f : Func} {t : TyId} {v : Value} (hv : P v) :
    ∀ r, (Sem.opened f t v).run = some (.ok r) → P r := by
  intro r hr
  unfold Sem.opened at hr
  split at hr
  · split at hr
    · exact h.decodes_shell ‹_› _ _ (h.held _ hv) hr
    · cases hr; exact hv
  · cases hr; exact hv

theorem partVal {f : Func} {rt : TyId} {v : Value} (hv : P v) :
    ∀ r, (Sem.partVal f rt v).run = some (.ok r) → P r := by
  intro r hr
  unfold Sem.partVal at hr
  split at hr
  · cases hr; exact hv
  · exact h.settled _ _ _ _ hv r hr

theorem rawFieldVal {f : Func} {t : TyId} {idx : Nat} {v : Value} (hv : P v) :
    ∀ r, (Sem.rawFieldVal f t idx v).run = some (.ok r) → P r := by
  intro r hr
  cases v
  case bytes bs => exact h.rawFieldVal_ok h.null h.ptr h.slice h.raw _ _ _ _ (h.held _ hv) r hr
  all_goals (unfold Sem.rawFieldVal at hr; split at hr <;> first | (cases hr; done) | contradiction)

/-- The part of a carried value with `P` has `P`. -/
theorem carriedPart {f : Func} {rt : TyId} {ot : Option TyId} {a : Zig.Result Value} {p : CarriedPart}
    (ha : ∀ v, a.run = some (.ok v) → P v) :
    ∀ r, (Sem.carriedPart f rt ot a p).run = some (.ok r) → P r := by
  intro r hr
  unfold Sem.carriedPart at hr
  split at hr
  · cases hr
  obtain ⟨w, hw, hr⟩ := Result.bind_ok hr
  obtain ⟨v, hv, hr⟩ := Result.bind_ok hr
  have hv : P v := h.opened (ha _ hw) _ hv
  split at hr
  · obtain ⟨_, _, hr⟩ := Result.bind_ok hr; cases hr; exact h.bool _
  · obtain ⟨x, hx, hr⟩ := Result.bind_ok hr
    refine h.partVal ?_ r hr
    cases v <;> cases hx; exact h.some_inv _ hv
  · obtain ⟨_, _, hr⟩ := Result.bind_ok hr; cases hr; exact h.bool _
  · obtain ⟨x, hx, hr⟩ := Result.bind_ok hr
    refine h.partVal ?_ r hr
    cases v <;> cases hx; exact h.ok_inv _ hv
  · cases v <;> cases hr; exact h.errName _
  · split at hr
    · exact h.field _ _ hv r hr
    · cases hr
  · split at hr
    · obtain ⟨x, hx, hr⟩ := Result.bind_ok hr
      exact h.partVal (h.unionField _ _ _ _ hv _ hx) r hr
    · split at hr
      · split at hr
        · cases hr; exact h.raw _ _ (h.held _ hv)
        · exact h.rawFieldVal hv r hr
      · obtain ⟨x, hx, hr⟩ := Result.bind_ok hr
        exact h.partVal (h.field _ _ hv _ hx) r hr
  · obtain ⟨k, _, hr⟩ := Result.bind_ok hr
    obtain ⟨x, hx, hr⟩ := Result.bind_ok hr
    exact h.partVal (h.item _ _ hv _ hx) r hr

theorem loadCarried (f : Func) (t : TyId) (p : Zig.Ptr) (align : Nat) (m : Zig.Mem) (hb : BlockBytesIn R m p) :
    ∀ r, ((Sem.loadCarried f t p align).run m).run = some (.ok r) → P r.1 := by
  intro r hr
  unfold Sem.loadCarried at hr
  split at hr
  · rw [StateT.run_bind] at hr
    obtain ⟨⟨bs, m'⟩, hbs, hr⟩ := Result.bind_ok hr
    have hin := (loadBytes_in hb hbs).1
    rw [StateT.run_bind] at hr
    obtain ⟨⟨s, m''⟩, hs, hr⟩ := Result.bind_ok hr
    cases hs
    rw [StateT.run_lift] at hr
    obtain ⟨a, ha, hk⟩ := Result.bind_ok hr
    cases hk
    exact h.loaded _ _ _ _ _ hin _ ha
  · rw [StateT.run_lift] at hr
    obtain ⟨a, ha, _⟩ := Result.bind_ok hr
    cases ha

end InBytes

namespace PartWise

variable {P : Value → Prop} (h : PartWise P)
include h

/-- An operand of a carried value: a value with `P`, undefined bytes, or a NaN's bytes. -/
theorem carriedOperand {f : Func} {env : Env} {exact : Bool} {v : Val}
    (hv : ∀ r, (operand f env v).run = some (.ok r) → P r) :
    ∀ r, (Sem.carriedOperand f env exact v).run = some (.ok r) → P r := by
  intro r hr
  unfold Sem.carriedOperand at hr
  split at hr
  · cases hr; exact h.bytes _ (noFrag_replicate_undef _)
  · split at hr
    · split at hr
      · cases hr; exact h.bytes _ (noFrag_padTo (noFrag_arrangeWords _ _ (noFrag_intBytes _)) _)
      · exact hv r hr
    · exact hv r hr
  · exact hv r hr

/-- A carried value made of operands with `P` has `P`. -/
theorem carriedMade {f : Func} {rt : TyId} {m : CarriedMade} {vs : Zig.Result (List Value)}
    (hvs : ∀ l, vs.run = some (.ok l) → ∀ v ∈ l, P v) :
    ∀ r, (Sem.carriedMade f rt m vs).run = some (.ok r) → P r := by
  intro r hr
  unfold Sem.carriedMade at hr
  split at hr
  · cases hr
  obtain ⟨l, hl, hr⟩ := Result.bind_ok hr
  have hl := hvs l hl
  split at hr
  · split at hr <;> cases hr; exact h.optSome _ (hl _ (by simp))
  · split at hr <;> cases hr; exact h.errOk _ (hl _ (by simp))
  · split at hr
    · split at hr <;> cases hr; exact h.pair (h.unionTagVal ‹_›) (hl _ (by simp))
    · split at hr
      · split at hr
        · exact h.init _ _ _ _ _ (hl _ (by simp)) hr
        · obtain ⟨bs, _, hr⟩ := Result.bind_ok hr
          split at hr
          · cases hr
          · rename_i hn
            cases hr
            refine h.bytes _ (noFrag_ofArray ((noFrag_iff _).2 fun b hb => ?_) _)
            simp only [Array.any_eq_true, not_exists, Bool.not_eq_true] at hn
            obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hb
            exact hn i hi
      · cases hr
    · cases hr
  · split at hr <;> cases hr; exact h.ofList_sentinel _ _ _ hl
  · cases hr

end PartWise

/-- A value loaded through `loadEnc` has `P`, when pointers and slices whose pointers have `R`
have it (`InBytes`) and the pointer bytes of `p`'s block are of pointers with `R`. -/
theorem InBytes.loadEnc_ok {P : Value → Prop} {R : Zig.Ptr → Prop} (h : InBytes P R) (f : Func) (t : TyId)
    (p : Zig.Ptr) (align : Nat) (m : Zig.Mem) (hb : BlockBytesIn R m p) :
    ∀ r, ((loadEnc f t p align).run m).run = some (.ok r) → P r.1 := by
  intro r hr
  have he := fun {n t e} => h.decodes_encOf h.null h.ptr h.slice h.raw f.noBody n t e
  unfold loadEnc at hr
  split at hr
  · rename_i e hf
    unfold encFor at hf
    repeat' split at hf
    all_goals first
      | (cases hf; done)
      | exact load_decodes (he hf) _ _ _ hb r hr
  · exact h.loadCarried f t p align m hb r hr


/-! ## A type without bits has one value -/

theorem Value.eq_ofList {w : Value} : ∀ {vs : List Value}, w.items? = some vs → w = .ofList vs := by
  induction w with
  | aggNil => intro vs hv; cases hv; rfl
  | aggCons a t _ iht =>
    intro vs hv
    simp only [Value.items?, Option.map_eq_map, Option.map_eq_some_iff] at hv
    obtain ⟨ts, hts, rfl⟩ := hv
    rw [Value.ofList, ← iht hts]
  | _ => intro vs hv; simp [Value.items?] at hv

theorem Value.hasCount_items {w : Value} {n : Nat} (h : w.hasCount n = true) :
    ∃ vs, w.items? = some vs ∧ vs.length = n := by
  simp only [Value.hasCount, beq_iff_eq, Option.map_eq_some_iff] at h
  exact h

/-- The items that each step of a `mapM` in `Option` determines are its results. -/
theorem Option.mapM_unique {α β : Type} (g : α → Option β) (p : α → β → Bool)
    (hg : ∀ a b, g a = some b → ∀ x, p a x = true → x = b) :
    ∀ (l : List α) (rs xs : List β), l.mapM g = some rs → xs.length = l.length →
      ((l.zip xs).all fun (a, x) => p a x) = true → xs = rs
  | [], rs, xs, hr, hl, _ => by
    simp only [List.mapM_nil] at hr; cases hr
    exact List.length_eq_zero_iff.1 hl
  | a :: l, rs, [], _, hl, _ => by cases hl
  | a :: l, rs, x :: xs, hr, hl, hp => by
    simp only [List.mapM_cons] at hr
    obtain ⟨b, hb, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨bs, hbs, hr⟩ := Option.bind_eq_some_iff.1 hr
    cases hr
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hp
    rw [hg a b hb x hp.1, Option.mapM_unique g p hg l bs xs hbs (by simpa using hl) hp.2]

/-- **`unitVal?` is the value of a type without bits**: a value of the type (`valOkIn`, at any
nesting) is that one. A `ret_load` that returns it (`retUnit?`) loses nothing. -/
theorem unitVal?_unique (f : Func) : ∀ n t v, unitVal? f n t = some v →
    ∀ m w, valOkIn f m t w = true → w = v := by
  intro n
  induction n with
  | zero => intro t v hv; cases hv
  | succ n ih =>
    intro t v hv m w hw
    cases m with
    | zero => cases hw
    | succ m =>
      have hitems : ∀ (len : Nat) (c : TyId),
          (if len == 0 then some Value.aggNil
            else (unitVal? f n c).map fun v => .ofList (List.replicate len v)) = some v →
          w.hasCount len = true → ((w.items?.getD []).all fun x => valOkIn f m c x) = true →
          w = v := by
        intro len c hv hc ha
        obtain ⟨vs, hvs, hlen⟩ := Value.hasCount_items hc
        rw [Value.eq_ofList hvs]
        rw [hvs, Option.getD_some, List.all_eq_true] at ha
        split at hv
        · next h0 =>
          cases hv
          rw [List.length_eq_zero_iff.1 (hlen.trans (beq_iff_eq.1 h0))]; rfl
        · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hv
          rw [List.eq_replicate_iff.2 ⟨hlen, fun y hy => ih _ _ hx _ _ (ha y hy)⟩]
      have hfields : ∀ {α : Type} (l : List α) (g : α → TyId),
          (l.mapM fun a => unitVal? f n (g a)).map Value.ofList = some v →
          w.hasCount l.length = true →
          ((l.zip (w.items?.getD [])).all fun (a, x) => valOkIn f m (g a) x) = true → w = v := by
        intro α l g hv hc ha
        obtain ⟨vs, hvs, hlen⟩ := Value.hasCount_items hc
        obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.1 hv
        rw [hvs, Option.getD_some] at ha
        rw [Value.eq_ofList hvs, Option.mapM_unique _ (fun a x => valOkIn f m (g a) x)
          (fun a b hb x hx => ih _ _ hb _ _ hx) l rs vs hrs hlen ha]
      have hint : ∀ s, valOk (.int s 0) w = true → w = .int s 0 0 := by
        intro s hs
        cases w <;> simp only [valOk, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at hs
        obtain ⟨rfl, rfl⟩ := hs
        congr 1
        exact BitVec.eq_of_toNat_eq (by omega)
      simp only [unitVal?] at hv
      split at hv
      · next ht =>
        cases hv
        simp only [valOkIn, ht] at hw
        cases w <;> simp_all [valOk]
      · next ht =>
        cases hv
        simp only [valOkIn, ht] at hw
        exact hint _ hw
      · next ht =>
        simp only [valOkIn, ht, Bool.and_eq_true] at hw
        split at hv
        · next ht' =>
          split at hv <;> cases hv
          rw [ht', Option.any_some] at hw
          exact hint _ hw.1
        · cases hv
      · next ht =>
        simp only [valOkIn, ht, Bool.and_eq_true] at hw
        exact hitems _ _ hv hw.1 hw.2
      · next ht =>
        simp only [valOkIn, ht, Bool.and_eq_true] at hw
        exact hitems _ _ hv hw.1.2 hw.2
      · next fields ht =>
        split at hv
        · cases hv
        · next hl =>
          simp only [valOkIn, ht, hl, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hw
          exact hfields fields.toList (fun ft => ft.2) hv
            (by rw [Array.length_toList]; exact hw.1) hw.2
      · next fields ht =>
        simp only [valOkIn, ht, Bool.and_eq_true] at hw
        exact hfields fields.toList id hv (by rw [Array.length_toList]; exact hw.1) hw.2
      · cases hv

/-! ## Pointer types -/

/-- A pointer type of the semantics is no type of a pointer to a lane. -/
theorem laneTy_of_ptrTy {f : Func} {t : TyId} (h : f.ptrTy t = true) : f.laneTy t = false := by
  unfold Func.ptrTy Func.plainPtr plainPtrOf Func.nullPtr at h
  unfold Func.laneTy
  cases hl : f.layouts[t]? with
  | none => rfl
  | some l =>
    rw [hl] at h
    cases hk : l.isLanePtr
    · simp only [Option.any_some, hk]
    · cases ht : f.types[t]? with
      | none => simp [ht] at h
      | some u => cases u <;> simp [ht, hk] at h

end Air2Lean.Sem
