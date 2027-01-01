import Air2Lean.SemParts
import Air2Lean.SemRewrite
import Air2Lean.SemTargets
import ZigLean.Mem.Lemmas

/-!
# Pure-function slices: the view of a slice parameter

The translator passes a `[]const T` parameter of a function without memory as an `Array`: the
caller reads the items (`Zig.readSlice`) and the callee indexes the array (`Zig.index`). In AIR
the callee reads each item from memory itself (`slice_elem_val`). This file proves, once for every
function, that the two agree at the call boundary (`docs/air-semantics.md` §Pure-function slices):

* `execFuncV` runs a function with a *view* (`Ctx.view`): `slice_elem_val` of a viewed parameter
  takes the item from an array instead of memory, and the run does not touch memory. A certificate
  proves by normalization that this run is the generated definition.
* `execFunc_view`: for a function that reads memory only through viewed slices and the read-only
  blocks of its globals (`roBody`, `GlobalsRo`), from a memory in which every viewed slice holds
  the view's items (`ArgsView`), `execFunc` gives the
  view's values and errors, and its memory is the starting memory up to read entries of the running
  thread in the footprint (`UpToReads`): the same blocks, threads and every other field.
* `holds_of_readSlice`: the items that `Zig.readSlice` reads are such a view. Its read covers every
  item, under the running thread, before the call, so a concurrent writer is still a race; the
  callee's own reads would only be a subset of it.

Nothing here is trusted: `Ctx.view` is `none` in `execFunc`, the meaning of AIR (SEM-06).
-/

namespace Air2Lean.Sem

open Zig

/-! ## Results related by a relation -/

/-- Two results agree: both have no behaviour, both throw the same error, or both return values
related by `R`. -/
def RelR {α β : Type} (R : α → β → Prop) (x : Result α) (y : Result β) : Prop :=
  match x.run, y.run with
  | none, none => True
  | some (.error e), some (.error e') => e = e'
  | some (.ok a), some (.ok b) => R a b
  | _, _ => False

theorem Result.run_bind' {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f).run = match x.run with
      | none => none
      | some (.error e) => some (.error e)
      | some (.ok a) => (f a).run := by
  rw [ExceptT.run_bind]
  rcases x.run with _ | (e | a) <;> rfl

theorem relR_pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    RelR R (pure a) (pure b) := h

theorem relR_stuck {α β : Type} {R : α → β → Prop} : RelR R (stuck : Result α) (stuck : Result β) :=
  trivial

theorem relR_bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {x : Result α}
    {y : Result β} {f : α → Result γ} {g : β → Result δ} (h : RelR R x y)
    (hf : ∀ a b, R a b → RelR S (f a) (g b)) : RelR S (x >>= f) (y >>= g) := by
  unfold RelR at h ⊢
  rw [Result.run_bind', Result.run_bind']
  rcases hx : x.run with _ | (e | a) <;> rcases hy : y.run with _ | (e' | b) <;>
    simp only [hx, hy] at h ⊢
  · exact h
  · exact hf a b h

theorem relR_mono {α β : Type} {R S : α → β → Prop} {x : Result α} {y : Result β}
    (h : RelR R x y) (hRS : ∀ a b, R a b → S a b) : RelR S x y := by
  unfold RelR at h ⊢
  rcases hx : x.run with _ | (e | a) <;> rcases hy : y.run with _ | (e' | b) <;>
    simp only [hx, hy] at h ⊢
  · exact h
  · exact hRS a b h

/-- The two results agree, or (only with `le`) the first has no behaviour. A statement in both
modes gives the equality of a function whose calls are answered exactly (`le := false`) and one step
of a fixpoint induction, whose calls are answered by an approximation (`le := true`). -/
def RelLe (le : Bool) {α β : Type} (R : α → β → Prop) (x : Result α) (y : Result β) : Prop :=
  (le = true ∧ x.run = none) ∨ RelR R x y

theorem relLe_pure {le : Bool} {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    RelLe le R (pure a) (pure b) := .inr h

theorem relLe_false {α β : Type} {R : α → β → Prop} {x : Result α} {y : Result β} :
    RelLe false R x y ↔ RelR R x y := by simp [RelLe]

theorem RelLe.weaken {le : Bool} {α β : Type} {R : α → β → Prop} {x : Result α} {y : Result β}
    (h : RelLe le R x y) : RelLe true R x y := h.imp (fun h => ⟨rfl, h.2⟩) id

theorem relLe_bind {le : Bool} {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {x : Result α}
    {y : Result β} {f : α → Result γ} {g : β → Result δ} (h : RelLe le R x y)
    (hf : ∀ a b, R a b → RelLe le S (f a) (g b)) : RelLe le S (x >>= f) (y >>= g) := by
  rcases h with ⟨hle, hx⟩ | h
  · exact .inl ⟨hle, by rw [Result.run_bind', hx]⟩
  · unfold RelLe RelR at *
    rw [Result.run_bind', Result.run_bind']
    rcases hx : x.run with _ | (e | a) <;> rcases hy : y.run with _ | (e' | b) <;>
      simp only [hx, hy] at h ⊢
    · exact .inr trivial
    · exact .inr h
    · exact hf a b h

/-- What every value of the second result has, the related values of the first have too. -/
theorem RelLe.right {le : Bool} {α β : Type} {R S : α → β → Prop} {P : β → Prop} {x : Result α}
    {y : Result β} (h : RelLe le R x y) (hy : ∀ b, y.run = some (.ok b) → P b)
    (hS : ∀ a b, R a b → P b → S a b) : RelLe le S x y := by
  refine h.imp id fun h => ?_
  unfold RelR at h ⊢
  rcases hx : x.run with _ | (e | a) <;> rcases hyr : y.run with _ | (e' | b) <;>
    simp only [hx, hyr] at h ⊢
  · exact h
  · exact hS a b h (hy b hyr)

/-! ## Memories up to reads -/

/-- `m` is `m₀` after reads by its running thread: every field is `m₀`'s except the footprint,
which has more read entries of that thread, and that thread's own clock, which is larger in that
thread's component (the number of its accesses) and in no other. -/
structure UpToReads (m₀ m : Mem) : Prop where
  rest : { m with footprint := m₀.footprint, clocks := m₀.clocks } = m₀
  reads : ∃ rs : Array FootprintEntry, m.footprint = m₀.footprint ++ rs ∧
    ∀ e ∈ rs, e.tid = m₀.current ∧ e.kind = .read
  clocks : m.clocks = m₀.clocks.set! m₀.current (m.clocks[m₀.current]!)
  own : VClock.le (m₀.clocks[m₀.current]!) (m.clocks[m₀.current]!) = true
  observed : ∀ i, i ≠ m₀.current → (m.clocks[m₀.current]!).get i = (m₀.clocks[m₀.current]!).get i

theorem Array.set!_getElem!_self {α : Type} [Inhabited α] (xs : Array α) (i : Nat) :
    xs.set! i xs[i]! = xs := by
  rw [Array.set!_eq_setIfInBounds]
  unfold Array.setIfInBounds
  split
  · rename_i h; rw [getElem!_pos xs i h]; exact Array.set_getElem_self h
  · rfl

theorem UpToReads.refl (m : Mem) : UpToReads m m where
  rest := rfl
  reads := ⟨#[], by simp, by simp⟩
  clocks := (Array.set!_getElem!_self _ _).symm
  own := VClock.le_refl _
  observed := fun _ _ => rfl

theorem UpToReads.blocks {m₀ m : Mem} (h : UpToReads m₀ m) : m.blocks = m₀.blocks :=
  (congrArg Mem.blocks h.rest :)

theorem UpToReads.current {m₀ m : Mem} (h : UpToReads m₀ m) : m.current = m₀.current :=
  (congrArg Mem.current h.rest :)

/-! ## Simulation of a run by its view -/

/-- No pointer in a value (an argument of a run with a view). -/
def Value.noPtr : Value → Bool
  | .ptr _ => false
  | .optSome v | .errOk v | .ref _ v => v.noPtr
  | .aggCons v t => v.noPtr && t.noPtr
  | .bytes bs => noFrag bs
  | _ => true

/-- Every pointer in the value has `R` (a slice's item pointer is not asked: a run with a view
reads a slice only through its view). -/
def Value.PtrsIn (R : Zig.Ptr → Prop) : Value → Prop
  | .ptr p => R p
  | .optSome v | .errOk v | .ref _ v => v.PtrsIn R
  | .aggCons v t => v.PtrsIn R ∧ t.PtrsIn R
  | .bytes bs => BytesIn R bs
  | _ => True

theorem Value.PtrsIn.of_noPtr {R : Zig.Ptr → Prop} : ∀ {v : Value}, v.noPtr = true → v.PtrsIn R
  | .ptr _, h => by simp [Value.noPtr] at h
  | .bytes _, h => BytesIn.of_noFrag h
  | .optSome v, h | .errOk v, h | .ref _ v, h => Value.PtrsIn.of_noPtr (v := v) h
  | .aggCons v t, h => by
    simp only [Value.noPtr, Bool.and_eq_true] at h
    exact ⟨Value.PtrsIn.of_noPtr h.1, Value.PtrsIn.of_noPtr h.2⟩
  | .int .., _ | .float .., _ | .bool _, _ | .void, _ | .optNone, _ | .aggNil, _ | .slice _, _ | .handle _, _ | .expr .., _
  | .cell .., _ | .undef, _ | .refNew, _ | .errName _, _ | .errErr _, _ => trivial

/-! ### Pointer fragments in raw unions

A raw union can store a global pointer. Each encoded fragment must still belong to an allowed
pointer, including after extraction, padding and repeated copies. Slice fields are excluded by
`sliceFree`: the view invariant does not constrain a slice's item pointer. -/

theorem noFrag_single {b : Zig.Byte} (hb : b.isPtrFrag = false) : noFrag #[b] = true := by
  simp [noFrag, hb]

theorem noFrag_nil : noFrag #[] = true := by simp [noFrag]

theorem noFrag_handleBytes (m : Zig.ModelHandle) (n : Nat) : noFrag (Zig.handleBytes m n) = true := by
  rw [noFrag_iff]
  intro b hb
  obtain ⟨i, _, rfl⟩ := Array.mem_map.1 hb
  rfl

theorem noFrag_replicate_int (n : Nat) (x : BitVec 8) :
    noFrag (Array.replicate n (Zig.Byte.int x)) = true := by
  rw [noFrag_iff]
  intro b hb
  rw [(Array.mem_replicate.1 hb).2]; rfl

theorem optionWith_encode {α : Type} (e : Zig.Enc α) (o : Option α) :
    (Zig.Enc.optionWith e).encode o = Zig.padTo (Zig.alignUp (e.size + 1) e.align)
      (match o with
        | none => Array.replicate e.size .undef ++ #[.int 0]
        | some x => e.encode x ++ #[.int 1]) := by
  cases o <;> rfl

theorem sliceFree_plainSlice {f : Func} {n : Nat} {c : TyId} (h : sliceFree f n c = true) :
    f.plainSlice c = false := by
  cases n with
  | zero => cases h
  | succ n =>
    cases hp : f.plainSlice c
    · rfl
    · have hp' := hp
      unfold Func.plainSlice at hp
      split at hp
      · next ht _ =>
        rw [sliceFree] at h
        simp only [ht, Func.sliceTy, hp', Bool.true_or, Bool.not_true] at h
        cases h
      · cases hp

theorem noFrag_intEnc {f : Func} {s : Bool} {w : Nat} {e : Zig.Enc (BitVec w)}
    (he : intEnc f s w = some e) (x : BitVec w) : noFrag (e.encode x) = true := by
  have at_ : ∀ e', intEncAt f w (intCap f w) = e' → noFrag (e'.encode x) = true := by
    intro e' h
    unfold intEncAt at h
    split at h <;> subst h
    · exact noFrag_padTo (noFrag_intBytes x) _
    · exact noFrag_padTo (noFrag_intBytesOf _ x) _
    · exact noFrag_padTo (noFrag_intBytesOf _ x) _
  unfold intEnc at he
  rw [withIntCap_eq] at he
  split at he
  · cases he; exact at_ _ rfl
  · split at he
    · cases he; exact noFrag_padTo (noFrag_intBytesOf _ _) _
    · cases he; exact at_ _ rfl
    · cases he

section
variable {R : Zig.Ptr → Prop}

theorem BytesIn.ptr (w : Zig.PtrWidth) {p : Zig.Ptr} (hp : R p) : BytesIn R ((Zig.ptrEnc w).encode p) := by
  intro q i hm
  change _ ∈ ((Array.finRange 8).extract 0 w.bytes).map (Zig.Byte.ptrFrag p) at hm
  obtain ⟨_, _, he⟩ := Array.mem_map.1 hm
  cases he
  exact hp

theorem BytesIn.nullPtr (w : Zig.PtrWidth) {p : Zig.Ptr} (hp : R p) :
    BytesIn R ((Zig.nullablePtrEncOf w).encode p) := by
  change BytesIn R (if p = Zig.Ptr.null then Array.replicate w.bytes (.int 0) else (Zig.ptrEnc w).encode p)
  split
  · exact BytesIn.of_noFrag (noFrag_replicate_int _ 0)
  · exact BytesIn.ptr w hp

theorem BytesIn.append {a b : Array Zig.Byte} (ha : BytesIn R a) (hb : BytesIn R b) :
    BytesIn R (a ++ b) := fun q i hm => (Array.mem_append.1 hm).elim (ha q i) (hb q i)

theorem BytesIn.padTo {a : Array Zig.Byte} (ha : BytesIn R a) (n : Nat) :
    BytesIn R (Zig.padTo n a) :=
  ha.append (BytesIn.of_noFrag (noFrag_replicate_undef _))

theorem BytesIn.writeBytes {a b : Array Zig.Byte} (ha : BytesIn R a) (hb : BytesIn R b)
    (o : Nat) : BytesIn R (Zig.writeBytes a o b) := by
  rw [Zig.writeBytes_eq]
  exact ((ha.extract _ _).append hb).append (ha.extract _ _)

theorem BytesIn.flatten {as : Array (Array Zig.Byte)} (h : ∀ a ∈ as, BytesIn R a) :
    BytesIn R as.flatten := by
  intro q i hm
  obtain ⟨a, ha, hx⟩ := Array.mem_flatten.1 hm
  exact h a ha q i hx

theorem BytesIn.fields (size : Nat) :
    ∀ (parts : List (Nat × Array Zig.Byte)), (∀ p ∈ parts, BytesIn R p.2) →
      BytesIn R (Zig.Enc.fields size parts) := by
  intro parts hp
  unfold Zig.Enc.fields
  generalize hacc : Array.replicate size Zig.Byte.undef = acc
  have ha : BytesIn R acc := hacc ▸ BytesIn.of_noFrag (noFrag_replicate_undef _)
  clear hacc
  induction parts generalizing acc with
  | nil => exact ha
  | cons p ps ih =>
    exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) _
      (BytesIn.writeBytes ha (hp p List.mem_cons_self) _)

theorem items_ptrsIn : ∀ {w : Value} {vs : List Value}, w.PtrsIn R → w.items? = some vs →
    ∀ v ∈ vs, v.PtrsIn R
  | .aggNil, vs, _, h => by cases h; simp
  | .aggCons a b, vs, hw, h => by
    simp only [Value.PtrsIn] at hw
    simp only [Value.items?, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨bs, hb, rfl⟩ := h
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hw.1
    · exact items_ptrsIn hw.2 hb v hv
  | .int .., _, _, h | .float .., _, _, h | .bool _, _, _, h | .void, _, _, h | .ptr _, _, _, h
  | .slice _, _, _, h | .optNone, _, _, h | .optSome _, _, _, h | .errOk _, _, _, h
  | .errErr _, _, _, h | .errName _, _, _, h | .bytes _, _, _, h | .cell .., _, _, h | .undef, _, _, h
  | .handle _, _, _, h | .expr .., _, _, h => by cases h

/-- Encoding preserves membership of pointers, including individual pointer fragments. -/
def EncIn (R : Zig.Ptr → Prop) (e : Zig.Enc Value) : Prop := ∀ v, v.PtrsIn R → BytesIn R (e.encode v)

theorem encIn_via {α : Type} (e : Zig.Enc α) (inj : α → Value) (proj : Value → Option α)
    (h : ∀ v a, v.PtrsIn R → proj v = some a → BytesIn R (e.encode a)) :
    EncIn R (encVia e inj proj) := by
  intro v hv
  change BytesIn R (match proj v with
    | some a => e.encode a
    | none => Array.replicate e.size .undef)
  split
  · exact h v _ hv ‹_›
  · exact BytesIn.of_noFrag (noFrag_replicate_undef _)

theorem encIn_struct (size align : Nat) (parts : List (Nat × Zig.Enc Value))
    (hp : ∀ p ∈ parts, EncIn R p.2) : EncIn R (structEnc size align parts) := by
  intro v hv
  change BytesIn R (match v.items? with
    | some vs => Zig.Enc.fields size ((parts.zip vs).map fun (part, w) => (part.1, part.2.encode w))
    | none => Array.replicate size .undef)
  split
  · rename_i vs hvs
    refine BytesIn.fields _ _ fun q hq => ?_
    obtain ⟨⟨part, w⟩, hm, rfl⟩ := List.mem_map.1 hq
    exact hp part (List.of_mem_zip hm).1 w (items_ptrsIn hv hvs w (List.of_mem_zip hm).2)
  · exact BytesIn.of_noFrag (noFrag_replicate_undef _)

theorem encIn_structEncOf {l : Option Layout} {n : Nat} {encs : Option (List (Zig.Enc Value))}
    {e : Zig.Enc Value} (he : structEncOf l n encs = some e)
    (hs : ∀ es, encs = some es → ∀ e' ∈ es, EncIn R e') : EncIn R e := by
  unfold structEncOf at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (cases he
       exact encIn_struct _ _ _ fun p hp =>
         hs _ rfl _ (List.of_mem_zip hp).2)

theorem encIn_optPtr {f : Func} {e : Zig.Enc Value} (he : optPtrEnc f = some e) : EncIn R e := by
  obtain ⟨pw, rfl⟩ := optPtrEnc_some he
  refine encIn_via _ _ _ fun v a hv ha => ?_
  cases v
  all_goals first
    | (cases ha; done)
    | skip
  case optNone => cases ha; exact BytesIn.of_noFrag (noFrag_replicate_int _ 0)
  case optSome w =>
    cases w
    all_goals first
      | (cases ha; done)
      | (cases ha; exact BytesIn.ptr pw hv)

theorem encIn_opt {e : Zig.Enc Value} (hn : EncIn R e) : EncIn R (optEnc e) := by
  unfold optEnc
  refine encIn_via _ _ _ fun v a hv ha => ?_
  rw [optionWith_encode]
  refine BytesIn.padTo ?_ _
  cases v
  all_goals first
    | (cases ha; done)
    | skip
  case optNone =>
    cases ha
    exact BytesIn.append (BytesIn.of_noFrag (noFrag_replicate_undef _)) (BytesIn.of_noFrag (noFrag_single rfl))
  case optSome w =>
    cases ha
    exact BytesIn.append (hn _ hv) (BytesIn.of_noFrag (noFrag_single rfl))

theorem encIn_never : EncIn R neverEnc := encIn_via _ _ _ fun _ a _ _ => a.elim

theorem encIn_optNever : EncIn R optNeverEnc :=
  encIn_via _ _ _ fun _ _ _ _ => BytesIn.of_noFrag (noFrag_replicate_undef 0)

theorem encIn_optEncOf {f : Func} {t c : TyId}
    {e0 : Option (Zig.Enc Value)} {e : Zig.Enc Value} (he : optEncOf f t c e0 = some e)
    (hsf : f.plainSlice c = false)
    (he0 : ∀ e', e0 = some e' → EncIn R e') : EncIn R e := by
  unfold optEncOf at he
  split at he
  · exact encIn_optPtr he
  · split at he
    · next hps => rw [hsf] at hps; cases hps
    · repeat' split at he
      all_goals first
        | (cases he; done)
        | (cases he; exact encIn_opt (he0 _ rfl))
        | (cases he; exact encIn_optNever)
        | (obtain ⟨⟨b, d⟩, _, rfl⟩ := Option.map_eq_some_iff.1 he
           exact encIn_via _ _ _ fun _ a _ _ => BytesIn.of_noFrag (noFrag_optionalErrorEncW b d a))

theorem encIn_errUnionEncOf {f : Func} {t s : TyId} {e0 : Option (Zig.Enc Value)} {e : Zig.Enc Value}
    (he : errUnionEncOf f t s e0 = some e) (he0 : ∀ e', e0 = some e' → EncIn R e') : EncIn R e := by
  unfold errUnionEncOf at he
  split at he
  · next b d e' _ hpe =>
    have he0 : EncIn R e' := (payloadOrNever_some hpe).elim (he0 _) fun h => h ▸ encIn_never
    split at he
    · cases he
      have hcode : ∀ n, BytesIn R (Zig.errBytesW b n) := fun n =>
        BytesIn.of_noFrag (noFrag_errBytesW b n)
      have hundef : ∀ n, BytesIn R (Array.replicate n .undef) := fun n =>
        BytesIn.of_noFrag (noFrag_replicate_undef n)
      -- The code's bytes hold no pointer; the payload's are its dictionary's.
      have hbase : ∀ r : Except Zig.ErrName Value, (∀ v, r = .ok v → v.PtrsIn R) →
          BytesIn R ((Zig.Enc.errorUnionWithW b e').encode r) := by
        intro r hr
        cases r with
        | ok v =>
          exact BytesIn.writeBytes (BytesIn.writeBytes (hundef _) (hcode none) _)
            (he0 v (hr v rfl)) _
        | error n => exact BytesIn.writeBytes (hundef _) (hcode (some n)) _
      unfold errUnionEnc
      refine encIn_via _ _ _ fun v a hv ha => ?_
      have hok : ∀ w, a = .ok w → w.PtrsIn R := by
        rintro w rfl
        cases v <;> cases ha
        exact hv
      cases d with
      | none => exact hbase a hok
      | some d =>
        cases a with
        | ok w => exact hbase _ hok
        | error n =>
          change BytesIn R (if d.names.contains n then (Zig.Enc.errorUnionWithW b e').encode (.error n)
            else Array.replicate _ .undef)
          split
          · exact hbase _ hok
          · exact hundef _
    · cases he
  · cases he

theorem encIn_array (n : Nat) {e : Zig.Enc Value} (he : EncIn R e) : EncIn R (arrayEnc n e) := by
  unfold arrayEnc
  refine encIn_via _ _ _ fun v a hv ha => ?_
  split at ha
  · next vs hvs =>
    split at ha
    · cases ha
      refine BytesIn.flatten fun b hb => ?_
      obtain ⟨x, hx, rfl⟩ := Array.mem_map.1 hb
      exact he x (items_ptrsIn hv hvs x (by simpa using hx))
    · cases ha
  · cases ha

/-- A packed value's bytes hold no pointer (`packedImage`). -/
theorem noFrag_packedImage (s : PackedStore) (d : PackedDict) (v : Value) :
    noFrag (packedImage s d v) = true := by
  unfold packedImage
  split
  · exact noFrag_arrange _ (noFrag_maskedBytes _ _)
  · exact noFrag_padTo (noFrag_arrange _ (noFrag_maskedBytes _ _)) _

theorem noFrag_backingEnc (s : PackedStore) {w : Nat} (x : BitVec w) :
    noFrag ((backingEnc s w).encode x) = true := by
  generalize h : backingEnc s w = e
  unfold backingEnc at h
  split at h <;> subst h
  · exact noFrag_arrange _ (noFrag_maskedBytes _ _)
  · exact noFrag_padTo (noFrag_intBytesOf _ _) _

theorem encIn_packedEncOf {f : Func} {t : TyId} {d : Option PackedDict}
    {e : Zig.Enc Value} (he : packedEncOf f t d = some e) : EncIn R e := by
  unfold packedEncOf at he
  split at he
  · next d' size align _ =>
    dsimp only at he
    split at he
    · cases he
      intro v _
      change BytesIn R (if d'.det then _ else _)
      split
      · exact BytesIn.of_noFrag (noFrag_backingEnc _ _)
      · exact BytesIn.of_noFrag (noFrag_packedImage _ _ _)
    · cases he
  · cases he

theorem encIn_enum {f : Func} {s : Bool} {w : Nat} {e : Zig.Enc (BitVec w)}
    (he : intEnc f s w = some e) (exhaustive : Bool) (fields : Array (String × Int)) :
    EncIn R (enumEnc s w e exhaustive fields) := by
  intro v hv
  cases v
  all_goals first
    | exact BytesIn.of_noFrag (noFrag_replicate_undef _)
    | skip
  case int s' w' x =>
    change BytesIn R (if h : w' = w then e.encode (x.cast h) else Array.replicate e.size .undef)
    split
    · exact BytesIn.of_noFrag (noFrag_intEnc he _)
    · exact BytesIn.of_noFrag (noFrag_replicate_undef _)

theorem encIn_unionEnc {te : Zig.Enc Value} {ps : List (Value × Zig.Enc Value)} (size align to po : Nat)
    (hte : EncIn R te) (hps : ∀ p ∈ ps, EncIn R p.2) : EncIn R (unionEnc size align to po te ps) := by
  intro v hv
  change BytesIn R (match v.items? with
    | some [tag, _] => match ps.find? (·.1 == tag) with
      | some (_, e) => (structEnc size align [(to, te), (po, e)]).encode v
      | none => Array.replicate size .undef
    | _ => Array.replicate size .undef)
  split
  · split
    · next hf =>
      refine encIn_struct _ _ _ (fun p hp => ?_) v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hte
      · exact hps _ (List.mem_of_find?_eq_some hf)
    · exact BytesIn.of_noFrag (noFrag_replicate_undef _)
  · exact BytesIn.of_noFrag (noFrag_replicate_undef _)

theorem encIn_unionEncOf {te : Option (Zig.Enc Value)} {offs l : Option (Nat × Nat)}
    {parts : Option (List (Value × Zig.Enc Value))} {e : Zig.Enc Value}
    (he : unionEncOf te offs l parts = some e) (hte : ∀ e', te = some e' → EncIn R e')
    (hps : ∀ ps, parts = some ps → ∀ p ∈ ps, EncIn R p.2) : EncIn R e := by
  unfold unionEncOf at he
  split at he
  · cases he; exact encIn_unionEnc _ _ _ _ (hte _ rfl) (hps _ rfl)
  · split at he
    · cases he
      exact encIn_unionEnc _ _ _ _ (encIn_via _ _ _ fun _ _ _ _ => BytesIn.of_noFrag (noFrag_replicate_undef 0)) (hps _ rfl)
    · cases he
  · cases he

theorem encIn_vecEnc {α : Type} (n : Nat) (e : Zig.Enc (Zig.Vec α n)) (inj : α → Value)
    (proj : Value → Option α) (h : ∀ a, BytesIn R (e.encode a)) :
    EncIn R (vecEnc n e inj proj) :=
  encIn_via _ _ _ fun _ a _ _ => h a

theorem noFrag_floatEncAt (f : Func) (t : TyId) (fmt : Zig.FloatFmt) (x : Zig.Float fmt) :
    noFrag ((floatEncAt f t fmt).encode x) = true :=
  noFrag_padTo (noFrag_arrangeWords _ _ (noFrag_maskedBytes _ _)) _

/-- The lanes at their stride, each by a dictionary without pointer bytes. -/
theorem encIn_strided {α : Type} (n a : Nat) (e : Zig.Enc α) (inj : α → Value) (proj : Value → Option α)
    (h : ∀ x, noFrag (e.encode x) = true) : EncIn R (vecEnc n (@Zig.Vec.stridedEnc α e n a) inj proj) := by
  refine encIn_vecEnc _ _ _ _ fun v => BytesIn.padTo (BytesIn.flatten fun b hb => ?_) _
  obtain ⟨x, _, rfl⟩ := Array.mem_map.1 hb
  exact BytesIn.of_noFrag (h x)

/-- A vector of integer, float or `bool` lanes (`vecEncOf`) encodes into integer and undefined bytes. -/
theorem encIn_vecEncOf {f : Func} {t : TyId} {n : Nat} {c : TyId} {e : Zig.Enc Value}
    (he : vecEncOf f t n c = some e) : EncIn R e := by
  unfold vecEncOf at he
  have he' := Option.eq_some_of_filter_eq_some he
  unfold vecLaneEnc at he'
  dsimp only at he'
  split at he'
  · split at he'
    · obtain ⟨le, hle, rfl⟩ := Option.map_eq_some_iff.1 he'
      exact encIn_strided _ _ _ _ _ (noFrag_intEnc hle)
    · cases he'
  · split at he' <;> cases he'
    exact encIn_vecEnc _ _ _ _ fun _ => BytesIn.padTo (BytesIn.of_noFrag (noFrag_intBytesOf _ _)) _
  · obtain ⟨fmt, _, he'⟩ := Option.bind_eq_some_iff.1 he'
    split at he' <;> split at he' <;> cases he'
    · exact encIn_strided _ _ _ _ _ (noFrag_floatEncAt f c fmt)
    · exact encIn_vecEnc _ _ _ _ fun _ =>
        BytesIn.padTo (BytesIn.of_noFrag (noFrag_arrange _ (noFrag_maskedBytes _ _))) _
  · split at he'
    · cases he'
    · split at he' <;> cases he'
      · exact encIn_vecEnc _ _ _ _ fun _ => BytesIn.padTo (BytesIn.of_noFrag (noFrag_intBytes _)) _
      · exact encIn_strided _ _ _ _ _ fun x => by cases x <;> exact noFrag_single rfl
      · exact encIn_vecEnc _ _ _ _ fun _ => BytesIn.padTo (BytesIn.of_noFrag (noFrag_intBytesOf _ _)) _
  · cases he'

theorem encIn_raw (size align : Nat) : EncIn R (rawEnc size align) := by
  intro v hv
  cases v
  all_goals first
    | exact BytesIn.of_noFrag (noFrag_replicate_undef _)
    | exact BytesIn.ofArray hv _

theorem encIn_untagged {f : Func} {t : TyId} {size align : Nat} {e : Zig.Enc Value}
    (h : untaggedEnc? f t size align = some e) : EncIn R e := by
  unfold untaggedEnc? at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact encIn_raw _ _)
    | (cases h; exact fun v _ => BytesIn.of_noFrag (noFrag_packedImage _ _ v))

/-- Every memory dictionary of `encOf` of a type without a slice is `EncIn R`. The two fuels need not agree. -/
theorem encIn_encOf (f : Func) :
    ∀ n t e, encOf f n t = some e → ∀ {m}, sliceFree f m t = true → EncIn R e := by
  intro n
  induction n with
  | zero => intro t e he; cases he
  | succ n ih =>
    intro t e he m hsf
    cases m with
    | zero => cases hsf
    | succ m =>
    rw [encOf] at he
    rw [sliceFree] at hsf
    split at he
    · obtain ⟨e0, he0, rfl⟩ := Option.map_eq_some_iff.1 he
      exact encIn_via _ _ _ fun _ a _ _ => BytesIn.of_noFrag (noFrag_intEnc he0 a)
    · obtain ⟨fmt, _, he⟩ := Option.bind_eq_some_iff.1 he
      unfold floatEnc at he
      dsimp only at he
      split at he
      · cases he
        exact encIn_via _ _ _ fun _ a _ _ => BytesIn.of_noFrag (noFrag_floatEncAt f t fmt a)
      · cases he
    · cases he
      have hb : ∀ a, noFrag ((boolEnc f).encode a) = true := by
        intro a
        unfold boolEnc withBoolEnc
        cases f.dialect.intPadding <;> cases a <;> exact noFrag_single rfl
      exact encIn_via _ _ _ fun _ a _ _ => BytesIn.of_noFrag (hb a)
    · cases he
      exact encIn_via _ _ _ fun _ a _ _ => BytesIn.of_noFrag (noFrag_nil)
    · obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.1 he
      exact encIn_via _ _ _ fun _ a _ _ => BytesIn.of_noFrag (noFrag_handleBytes _ _)
    · split at he <;> cases he
      exact encIn_via _ _ _ fun _ a _ _ => BytesIn.of_noFrag (noFrag_handleBytes _ _)
    · split at he <;> cases he
      exact encIn_via _ _ _ fun _ a _ _ => BytesIn.of_noFrag (noFrag_handleBytes _ _)
    · split at he
      · obtain ⟨pw, rfl⟩ := ptrValEnc_some he
        refine encIn_via _ _ _ fun v a hv ha => ?_
        cases v
        all_goals first
          | (cases ha; done)
          | (cases ha; exact BytesIn.ptr pw hv)
      · split at he
        · next ht _ hps =>
          simp only [ht, Func.sliceTy, hps, Bool.true_or] at hsf
          cases hsf
        · split at he
          · obtain ⟨pw, rfl⟩ := nullPtrEnc_some he
            refine encIn_via _ _ _ fun v a hv ha => ?_
            cases v
            all_goals first
              | (cases ha; done)
              | (cases ha; exact BytesIn.nullPtr pw hv)
          · split at he
            · next ht _ _ _ hns =>
              simp only [ht, Func.sliceTy, hns, Bool.or_true] at hsf
              cases hsf
            · split at he
              · obtain ⟨pw, rfl⟩ := ptrValEnc_some he
                refine encIn_via _ _ _ fun v a hv ha => ?_
                cases v
                all_goals first
                  | (cases ha; done)
                  | (cases ha; exact BytesIn.ptr pw hv)
              · cases he
    · next c ht =>
      simp only [ht] at hsf
      exact encIn_optEncOf he (sliceFree_plainSlice hsf) fun e' he' => ih _ _ he' hsf
    · next c _ ht =>
      simp only [ht] at hsf
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he
      exact encIn_array _ (ih _ _ he' hsf)
    · exact encIn_vecEncOf he
    · next fields ht =>
      simp only [ht, Array.all_eq_true'] at hsf
      split at he
      · exact encIn_packedEncOf he
      · exact encIn_structEncOf he fun es hes e' he' => by
          obtain ⟨ft, hft, hft'⟩ := Option.mapM_mem _ _ es hes e' he'
          exact ih _ _ hft' (hsf ft (Array.mem_toList_iff.1 hft))
    · next fields ht =>
      simp only [ht, Array.all_eq_true'] at hsf
      exact encIn_structEncOf he fun es hes e' he' => by
        obtain ⟨ft, hft, hft'⟩ := Option.mapM_mem _ _ es hes e' he'
        exact ih _ _ hft' (hsf ft (Array.mem_toList_iff.1 hft))
    · split at he
      · obtain ⟨e0, he0, rfl⟩ := Option.map_eq_some_iff.1 he
        exact encIn_enum he0 _ _
      · cases he
    · next tag fields ht =>
      simp only [ht, Option.all_some, Bool.and_eq_true, Array.all_eq_true'] at hsf
      split at he
      · exact encIn_unionEncOf he (fun _ hte => ih _ _ hte hsf.1) fun ps hps part hp => by
          obtain ⟨⟨⟨nm, ft⟩, k⟩, hm, hft⟩ := Option.mapM_mem _ _ ps hps part hp
          dsimp only at hft
          obtain ⟨tv, _, he'⟩ := Option.bind_eq_some_iff.1 hft
          obtain ⟨e', he'', rfl⟩ := Option.map_eq_some_iff.1 he'
          exact ih _ _ he'' (hsf.2 (nm, ft) (mem_of_unionParts hm))
      · cases he
    · split at he
      · obtain ⟨⟨size, align⟩, _, he⟩ := Option.bind_eq_some_iff.1 he
        exact encIn_untagged he
      · cases he
    · unfold errSetEncOf at he
      split at he
      · next b d _ =>
        split at he <;> cases he
        exact encIn_via _ _ _ fun _ a _ _ => BytesIn.of_noFrag (noFrag_errorEncW b d a)
      · cases he
    · next ht =>
      simp only [ht] at hsf
      exact encIn_errUnionEncOf he fun e' he' => ih _ _ he' hsf
    · next ht =>
      simp only [ht] at hsf
      unfold futureEncOf at he
      split at he
      · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 (Option.eq_some_of_filter_eq_some he)
        refine encIn_via _ _ _ fun v a hv ha => ?_
        have hbase : BytesIn R (Zig.writeBytes (Array.replicate (@Zig.Future.size Value e') .undef) 0
            (Zig.Future.taskBytes a.task)) :=
          BytesIn.writeBytes (BytesIn.of_noFrag (noFrag_replicate_undef _))
            (BytesIn.of_noFrag (noFrag_handleBytes _ _)) _
        have some {r : Value} (h : (Value.optSome r).PtrsIn R) : r.PtrsIn R := h
        unfold futureOf? at ha
        split at ha <;> cases ha
        · exact hbase
        · exact BytesIn.writeBytes hbase (ih _ _ he' hsf _ (some hv.2.1)) _
      · cases he
    · cases he

/-- An error's code in a representation cast holds no pointer. -/
theorem noFrag_codeBytes (b : Nat) (names : Array String) (d : Option Zig.ErrorDomain) (o : Zig.ByteOrder)
    (n : Option Zig.ErrName) : noFrag (Zig.codeBytes b names d o n) = true := by
  have hi : ∀ x, noFrag ((Zig.intEncOf o b).encode x) = true := fun x => noFrag_padTo (noFrag_intBytesOf o x) _
  unfold Zig.codeBytes
  repeat' split
  all_goals first | exact hi _ | exact noFrag_replicate_undef _

/-- Every dictionary of a representation cast is `EncIn R`: a type with a pointer has none. -/
theorem encIn_reprEncOf (f : Func) : ∀ n t e, reprEncOf f n t = some e → EncIn R e := by
  intro n
  induction n with
  | zero => intro t e he; cases he
  | succ n ih =>
    intro t e he
    rw [reprEncOf] at he
    split at he
    · cases he
    · obtain ⟨⟨b, names, d⟩, _, rfl⟩ := Option.map_eq_some_iff.1 he
      exact encIn_via _ _ _ fun _ a _ _ => BytesIn.of_noFrag (noFrag_codeBytes b names d _ (some a))
    · split at he
      · cases he
      · split at he
        · obtain ⟨⟨b, names, d⟩, _, rfl⟩ := Option.map_eq_some_iff.1 he
          exact encIn_via _ _ _ fun _ a _ _ => BytesIn.of_noFrag (noFrag_codeBytes b names d _ a)
        · cases he
      · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he
        -- The encoder is the storage dictionary's (`Zig.Enc.optionRepr`).
        exact encIn_opt (ih _ _ he')
    · split at he
      · next b names d e' _ he' =>
        split at he
        · cases he
          refine encIn_via _ _ _ fun v a hv ha => ?_
          have hcode : ∀ n, BytesIn R (Zig.codeBytes b names d (byteOrder f) n) := fun n =>
            BytesIn.of_noFrag (noFrag_codeBytes b names d _ n)
          have hundef : ∀ n, BytesIn R (Array.replicate n .undef) := fun n =>
            BytesIn.of_noFrag (noFrag_replicate_undef n)
          cases a with
          | ok w =>
            have hw : w.PtrsIn R := by
              cases v <;> cases ha
              exact hv
            exact BytesIn.writeBytes (BytesIn.writeBytes (hundef _) (hcode none) _) (ih _ _ he' w hw) _
          | error n => exact BytesIn.writeBytes (hundef _) (hcode (some n)) _
        · cases he
      · cases he
    · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he
      exact encIn_array _ (ih _ _ he')
    · split at he
      · exact encIn_structEncOf he fun es hes e' he' => by
          obtain ⟨ft, _, hft⟩ := Option.mapM_mem _ _ es hes e' he'
          exact ih _ _ hft
      · split at he
        · exact encIn_encOf _ _ _ _ he ‹_›
        · cases he
    · exact encIn_structEncOf he fun es hes e' he' => by
        obtain ⟨ft, _, hft⟩ := Option.mapM_mem _ _ es hes e' he'
        exact ih _ _ hft
    · split at he
      · exact encIn_unionEncOf he (fun _ hte => ih _ _ hte) fun ps hps part hp => by
          obtain ⟨⟨⟨_, ft⟩, k⟩, _, hft⟩ := Option.mapM_mem _ _ ps hps part hp
          dsimp only at hft
          obtain ⟨tv, _, he'⟩ := Option.bind_eq_some_iff.1 hft
          obtain ⟨e', he'', rfl⟩ := Option.map_eq_some_iff.1 he'
          exact ih _ _ he''
      · cases he
    · split at he
      · exact encIn_encOf _ _ _ _ he ‹_›
      · cases he

theorem encIn_itemEnc {f : Func} {t : TyId} {e : Zig.Enc Value} (he : itemEnc? f t = some e) {m : Nat}
    (hsf : sliceFree f.noBody m t = true) : EncIn R e := by
  unfold itemEnc? at he
  split at he
  · cases he
  · exact encIn_encOf _ _ _ _ he hsf

/-- A part held as its bytes keeps them; one with a slice in it has no other bytes. -/
theorem encIn_held {b : Bool} {e : Zig.Enc Value} (he : b = true → EncIn R e) : EncIn R (heldEnc b e) := by
  intro v hv
  have hv' : BytesIn R (if b then e.encode v else #[]) := by
    split
    · exact he ‹_› v hv
    · exact BytesIn.of_noFrag noFrag_nil
  cases v
  case bytes bs => exact hv
  all_goals exact hv'

/-- A type's dictionary with held parts (`shell?`) is `EncIn R`. -/
theorem encIn_shell {f : Func} {t : TyId} {e : Zig.Enc Value} (he : shell? f t = some e) : EncIn R e := by
  have hpart : ∀ {c e'}, (itemEnc? f c).map (heldEnc (sliceFree f.noBody (f.types.size + 1) c)) = some e' →
      EncIn R e' := by
    intro c e' he'
    obtain ⟨e0, he0, rfl⟩ := Option.map_eq_some_iff.1 he'
    exact encIn_held (encIn_itemEnc he0)
  unfold shell? at he
  dsimp only at he
  split at he
  · split at he
    · cases he
    · exact encIn_structEncOf he fun es hes e' he' => by
        obtain ⟨_, _, hft⟩ := Option.mapM_mem _ _ es hes e' he'
        exact hpart hft
  · exact encIn_structEncOf he fun es hes e' he' => by
      obtain ⟨_, _, hft⟩ := Option.mapM_mem _ _ es hes e' he'
      exact hpart hft
  · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 he
    exact encIn_array _ (hpart he')
  · next ht =>
    by_cases hp : ptrOpt f t = true
    · rw [hp, Bool.true_or, if_pos rfl] at he; cases he
    · obtain he | he := ite_eq_or he
      · cases he
      · simp only [ptrOpt, ht, Bool.or_eq_true, not_or, Bool.not_eq_true] at hp
        obtain ⟨_, hpe, he⟩ := Option.bind_eq_some_iff.1 he
        exact encIn_optEncOf he hp.2 fun e' he' => hpart (hpe.trans he')
  · exact encIn_errUnionEncOf he fun e' he' => hpart he'
  · split at he
    · next hu =>
      exact encIn_unionEncOf he (fun _ hte => encIn_itemEnc hte (Bool.and_eq_true_iff.1 hu).2) fun ps hps part hp => by
        obtain ⟨_, _, hft⟩ := Option.mapM_mem _ _ ps hps part hp
        obtain ⟨tv, _, he'⟩ := Option.bind_eq_some_iff.1 hft
        obtain ⟨e', he'', rfl⟩ := Option.map_eq_some_iff.1 he'
        exact hpart he''
    · cases he
  · cases he

/-! ### Copies (`copyOf`) -/

/-- A copy whose pointer bytes are of pointers with `R`, as the bytes it reads. -/
def CopyIn (R : Zig.Ptr → Prop) (c : Zig.Bytes.Copy) : Prop :=
  ∀ blocks bs r, BytesIn R bs → (c blocks bs).run = some (.ok r) → BytesIn R r

/-- A result whose `.unspecified` is `b` instead (`Zig.Bytes.Copy`) is the first one's value or `b`. -/
theorem Result.tryUnspecified {α : Type} {x : Result α} {b r : α} {h : Zig.Error → Result α}
    (hr : (tryCatch x h).run = some (.ok r)) (hu : h .unspecified = pure b)
    (hh : ∀ e, e ≠ .unspecified → h e = throw e) : x.run = some (.ok r) ∨ r = b := by
  change (ExceptT.tryCatch x _).run = _ at hr
  unfold ExceptT.tryCatch at hr
  change (x.run >>= _) = _ at hr
  cases hx : x.run with
  | none => rw [hx] at hr; cases hr
  | some y =>
    rw [hx] at hr
    cases y with
    | ok w => cases hr; exact .inl rfl
    | error err =>
      change (h err).run = _ at hr
      by_cases he : err = .unspecified
      · subst he; rw [hu] at hr; cases hr; exact .inr rfl
      · rw [hh _ he] at hr; cases hr

theorem copyIn_stuck : CopyIn R fun _ _ => stuck := fun _ _ _ _ h => by cases h

theorem copyIn_const {b : Array Zig.Byte} (hb : noFrag b = true) : CopyIn R fun _ _ => pure b :=
  fun _ _ _ _ h => by cases h; exact BytesIn.of_noFrag hb

theorem copyIn_leaf {e : Zig.Enc Value} (he : EncIn R e)
    (hd : ∀ bs v, BytesIn R bs → (e.decode bs).run = some (.ok v) → v.PtrsIn R) :
    CopyIn R (@Zig.Bytes.Copy.leaf Value e) := by
  intro blocks bs r hbs hr
  rcases Result.tryUnspecified hr rfl (fun e he => by cases e <;> first | rfl | exact absurd rfl he) with hr | rfl
  · obtain ⟨v, hv, rfl⟩ := Result.map_ok_inv hr
    exact he v (@decodeLoad_decodes _ e _ _ hd blocks _ hbs v hv)
  · exact BytesIn.of_noFrag (noFrag_replicate_undef _)

theorem copyIn_items {c : Zig.Bytes.Copy} (hc : CopyIn R c) (len n : Nat) :
    CopyIn R (Zig.Bytes.Copy.items len n c) := by
  intro blocks bs r hbs hr
  obtain ⟨xs, hxs, hr⟩ := Result.bind_ok hr
  cases hr
  rw [Array.mapM_eq_mapM_toList] at hxs
  obtain ⟨l, hl, rfl⟩ := Result.map_ok_inv hxs
  refine BytesIn.flatten fun a ha => ?_
  exact Result.mapM_ok (P := BytesIn R) _ _ _ hl
    (fun i _ r hr => hc _ _ _ (hbs.extract _ _) hr) a (by simpa using ha)

theorem copyIn_fields {parts : List (Nat × Nat × Zig.Bytes.Copy)} (size : Nat)
    (hp : ∀ p ∈ parts, CopyIn R p.2.2) : CopyIn R (Zig.Bytes.Copy.fields size parts) := by
  intro blocks bs r hbs
  unfold Zig.Bytes.Copy.fields
  generalize hi : Array.replicate size Zig.Byte.undef = acc
  have hacc : BytesIn R acc := hi ▸ BytesIn.of_noFrag (noFrag_replicate_undef _)
  clear hi
  induction parts generalizing acc with
  | nil => intro hr; cases hr; exact hacc
  | cons p ps ih =>
    intro hr
    rw [List.foldlM_cons] at hr
    obtain ⟨a, ha, hr⟩ := Result.bind_ok hr
    obtain ⟨b, hb, ha⟩ := Result.bind_ok ha
    cases ha
    exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) _
      (hacc.writeBytes (hp p List.mem_cons_self _ _ _ (hbs.extract _ _) hb) _) hr

theorem copyIn_option {c : Zig.Bytes.Copy} (hc : CopyIn R c) (size n : Nat) :
    CopyIn R (Zig.Bytes.Copy.option size n c) := by
  intro blocks bs r hbs hr
  unfold Zig.Bytes.Copy.option at hr
  split at hr
  · split at hr
    · cases hr
      exact BytesIn.of_noFrag (noFrag_writeBytes (noFrag_replicate_undef _) (noFrag_single rfl) _)
    · split at hr
      · refine copyIn_fields size (fun p hp => ?_) _ _ _ hbs hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hc
        · exact copyIn_const (noFrag_single rfl)
      · cases hr
  · cases hr; exact BytesIn.of_noFrag (noFrag_replicate_undef _)

theorem copyIn_errUnion {c : Zig.Bytes.Copy} (hc : CopyIn R c) (bits : Nat) (dom : Option Zig.ErrorDomain)
    (size n align : Nat) : CopyIn R (Zig.Bytes.Copy.errUnion bits dom size n align c) := by
  intro blocks bs r hbs hr
  obtain ⟨parts, hp, hr⟩ := Result.bind_ok hr
  refine copyIn_fields size (fun p hm => ?_) _ _ _ hbs hr
  rcases Result.tryUnspecified hp rfl (fun e he => by cases e <;> first | rfl | exact absurd rfl he) with hp | rfl
  · obtain ⟨e, _, hp⟩ := Result.bind_ok hp
    split at hp
    · cases hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact copyIn_const (noFrag_errBytesW _ _)
      · exact hc
    · split at hp <;> cases hp
      cases List.mem_singleton.1 hm
      exact copyIn_const (noFrag_errBytesW _ _)
  · cases hm

theorem copyIn_tagged {te : Zig.Enc Value} {variant : Value → Nat × Zig.Bytes.Copy} (size to po : Nat)
    (hte : EncIn R te) (hd : ∀ bs v, BytesIn R bs → (te.decode bs).run = some (.ok v) → v.PtrsIn R)
    (hv : ∀ v, CopyIn R (variant v).2) : CopyIn R (@Zig.Bytes.Copy.tagged Value te size to po variant) := by
  intro blocks bs r hbs hr
  obtain ⟨parts, hp, hr⟩ := Result.bind_ok hr
  refine copyIn_fields size (fun p hm => ?_) _ _ _ hbs hr
  rcases Result.tryUnspecified hp rfl (fun e he => by cases e <;> first | rfl | exact absurd rfl he) with hp | rfl
  · obtain ⟨tag, ht, hp⟩ := Result.bind_ok hp
    cases hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · intro _ _ _ _ h; cases h; exact hte _ (hd _ _ (hbs.extract _ _) ht)
    · exact hv tag
  · cases hm

/-- The copy of a value of a type without a slice keeps the pointers of the bytes it reads. `hd`: so do the
dictionaries' decoders. -/
theorem copyIn_copyOf {f : Func} (hd : ∀ t e, itemEnc? f.noBody t = some e →
      ∀ bs v, BytesIn R bs → (e.decode bs).run = some (.ok v) → v.PtrsIn R) :
    ∀ n {m} t, sliceFree f.noBody m t = true → CopyIn R (copyOf f.noBody n t) := by
  intro n
  induction n with
  | zero => intro _ _ _; exact copyIn_stuck
  | succ n ih =>
    intro m t hsf
    have hleaf : ∀ {m t e}, itemEnc? f.noBody t = some e → sliceFree f.noBody m t = true →
        EncIn R e ∧ ∀ bs v, BytesIn R bs → (e.decode bs).run = some (.ok v) → v.PtrsIn R :=
      fun he hsf => ⟨encIn_itemEnc he hsf, hd _ _ he⟩
    have hfields : ∀ {size : Nat} {offs : List Nat} {ts : List TyId},
        (∀ c ∈ ts, ∃ m, sliceFree f.noBody m c = true) →
        CopyIn R (Zig.Bytes.Copy.fields size ((offs.zip ts).map fun (off, c) =>
          (off, byteSize f.noBody c, copyOf f.noBody n c))) := by
      intro size offs ts hts
      refine copyIn_fields _ fun p hp => ?_
      obtain ⟨⟨o, c⟩, hm, rfl⟩ := List.mem_map.1 hp
      obtain ⟨m, hm⟩ := hts c (List.of_mem_zip hm).2
      exact ih _ hm
    unfold copyOf
    split
    · exact copyIn_stuck
    · next e he =>
      have hl := hleaf he hsf
      cases m with
      | zero => cases hsf
      | succ m =>
      rw [sliceFree] at hsf
      dsimp only
      split
      · next ht =>
        simp only [ht, Array.all_eq_true'] at hsf
        split
        · exact copyIn_leaf hl.1 hl.2
        · exact hfields fun c hc => by
            obtain ⟨ft, hft, rfl⟩ := List.mem_map.1 hc
            exact ⟨m, hsf ft (Array.mem_toList_iff.1 hft)⟩
      · next ht =>
        simp only [ht, Array.all_eq_true'] at hsf
        exact hfields fun c hc => ⟨m, hsf c (Array.mem_toList_iff.1 hc)⟩
      · next ht => simp only [ht] at hsf; exact copyIn_items (ih _ hsf) _ _
      · next ht =>
        simp only [ht] at hsf
        split <;> split <;> first
          | exact copyIn_leaf hl.1 hl.2
          | exact copyIn_option (ih _ hsf) _ _
      · next ht =>
        simp only [ht] at hsf
        split
        · exact copyIn_errUnion (ih _ hsf) _ _ _ _ _
        · exact copyIn_stuck
      · next tag fs ht =>
        simp only [ht, Option.all_some, Bool.and_eq_true, Array.all_eq_true'] at hsf
        split
        · next hte _ =>
          have ht := hleaf hte hsf.1
          refine copyIn_tagged _ _ _ ht.1 ht.2 fun v => ?_
          split
          · next k hk =>
            have hk : k < fs.size := List.mem_range.1 (List.mem_of_find?_eq_some hk)
            simp only [Array.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
            exact ih _ (hsf.2 _ (Array.getElem_mem hk))
          · exact copyIn_fields 0 (by simp)
        · split
          · next hs =>
            refine copyIn_fields _ fun p hp => ?_
            cases List.mem_singleton.1 hp
            obtain ⟨ft, hft, rfl⟩ := soleUnion?_field hs ht
            exact ih _ (hsf.2 ft hft)
          · exact copyIn_stuck
      · exact copyIn_leaf hl.1 hl.2

/-- A raw union stores fragments only from pointers allowed in the field value. -/
theorem rawInit_ptrsIn (f : Func) (t : TyId) (idx : Nat) (v r : Value) (hv : v.PtrsIn R)
    (hr : (rawInit f t idx v).run = some (.ok r)) : r.PtrsIn R := by
  unfold rawInit at hr
  split at hr
  · next size e ft hf =>
    split at hr
    · cases hr
      obtain ⟨he, hsf⟩ := rawField?_ext hf
      unfold itemEnc? at he
      split at he
      · cases he
      · exact BytesIn.ofArray (encIn_encOf _ _ _ _ he hsf v hv) _
    · cases hr
  · split at hr
    · cases hr
      exact BytesIn.of_noFrag
        (noFrag_ofArray (noFrag_leBytes _ _ (noFrag_padTo (noFrag_maskedBytes _ _) _)) _)
    · cases hr
  · cases hr

end

theorem rawInit_noPtr (f : Func) (t : TyId) (idx : Nat) (v r : Value) (hv : v.noPtr = true)
    (hr : (rawInit f t idx v).run = some (.ok r)) : r.noPtr = true := by
  obtain ⟨bs, rfl⟩ := rawInit_bytes hr
  have h : BytesIn (fun _ => False) bs :=
    rawInit_ptrsIn f t idx v _ (Value.PtrsIn.of_noPtr hv) hr
  rw [Value.noPtr, noFrag_iff]
  intro b hb
  cases b with
  | ptrFrag p i => exact (h p i hb).elim
  | _ => rfl

/-- `Value.noCell` of an aggregate is `noCell` of its parts. -/
theorem noCell_partWise : PartWise (·.noCell = true) where
  handle _ := rfl
  int _ _ _ := rfl
  float _ _ := rfl
  bool _ := rfl
  void := rfl
  optNone := rfl
  optSome _ h := h
  errName _ := rfl
  errErr _ := rfl
  errOk _ h := h
  nil := rfl
  cons a b := by simp only [Value.noCell, Bool.and_eq_true]
  bytes _ _ := rfl
  init _ _ _ _ _ _ hr := by obtain ⟨_, rfl⟩ := rawInit_bytes hr; rfl

/-- `noPtr` of an aggregate is `noPtr` of its parts (`Sem.PartWise`). -/
theorem noPtr_partWise : PartWise (·.noPtr = true) where
  handle _ := rfl
  int _ _ _ := rfl
  float _ _ := rfl
  bool _ := rfl
  void := rfl
  optNone := rfl
  optSome _ h := h
  errName _ := rfl
  errErr _ := rfl
  errOk _ h := h
  nil := rfl
  cons a b := by simp only [Value.noPtr, Bool.and_eq_true]
  bytes _ h := h
  init := rawInit_noPtr

/-- `PtrsIn` of an aggregate is `PtrsIn` of its parts (`Sem.PartWise`). -/
theorem ptrsIn_partWise (R : Zig.Ptr → Prop) : PartWise (·.PtrsIn R) where
  handle _ := trivial
  int _ _ _ := trivial
  float _ _ := trivial
  bool _ := trivial
  void := trivial
  optNone := trivial
  optSome _ h := h
  errName _ := trivial
  errErr _ := trivial
  errOk _ h := h
  nil := trivial
  cons _ _ := Iff.rfl
  bytes _ h := BytesIn.of_noFrag h
  init := rawInit_ptrsIn

/-- `noCell` asks nothing of a pointer or of bytes. -/
theorem noCell_inBytes : InBytes (·.noCell = true) fun _ => True where
  toPartWise := noCell_partWise
  null := trivial
  ptr _ _ := rfl
  slice _ _ := rfl
  raw _ _ := rfl
  held _ _ := BytesIn.true _
  some_inv _ h := h
  ok_inv _ h := h
  copy _ _ _ _ _ _ _ _ := rfl

/-- The bytes of a carried value hold only its operands' pointers. -/
theorem carriedMade_in {R : Zig.Ptr → Prop} {f : Func} {rt : TyId} {m : CarriedMade} {vs : Result (List Value)}
    (hvs : ∀ l, vs.run = some (.ok l) → ∀ v ∈ l, v.PtrsIn R) :
    ∀ r, (carriedMade f rt m vs).run = some (.ok r) → r.PtrsIn R := by
  intro r hr
  unfold carriedMade at hr
  split at hr
  · cases hr
  next t _ =>
  obtain ⟨l, hvl, hr⟩ := Result.bind_ok hr
  have hl := hvs l hvl
  clear hvl
  have hmade : ∀ v, v.PtrsIn R → (match shell? f.noBody t with
      | some s => pure (.bytes (s.encode v))
      | none => stuck : Result Value).run = some (.ok r) → r.PtrsIn R := by
    intro v hv hr
    split at hr
    · next hs => cases hr; exact encIn_shell hs v hv
    · cases hr
  dsimp only at hr
  split at hr
  · next _ c ht _ =>
    have h1 := hl _ (List.mem_singleton.2 rfl)
    split at hr
    · cases hr
    · next hok =>
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hok
      split at hr
      · split at hr
        · cases hr; exact h1
        · next e hnb he =>
          cases hr
          have hs : sliceFree f.noBody (f.types.size + 1) c = true := by
            have h := hok.2
            unfold partOk at h
            split at h
            · exact absurd rfl (hnb _)
            · exact (Bool.and_eq_true_iff.1 h).1
          exact encIn_itemEnc (m := f.types.size + 2) he (by rw [sliceFree]; simpa [Func.noBody, ht] using hs)
            (.optSome _) h1
        · cases hr
      · exact hmade (.optSome _) h1 hr
  · have h1 := hl _ (List.mem_singleton.2 rfl)
    split at hr
    · exact hmade (.errOk _) h1 hr
    · cases hr
  · have h1 := hl _ (List.mem_singleton.2 rfl)
    split at hr
    · split at hr
      · exact hmade _ ((ptrsIn_partWise R).pair ((ptrsIn_partWise R).unionTagVal ‹_›) h1) hr
      · cases hr
    · split at hr
      · split at hr
        · cases hr
        · split at hr
          · exact rawInit_ptrsIn _ _ _ _ _ h1 hr
          · split at hr
            · cases hr
            · cases hr; exact BytesIn.ofArray h1 _
      · split at hr
        · exact rawInit_ptrsIn _ _ _ _ _ h1 hr
        · cases hr
    · cases hr
  · split at hr
    · exact hmade _ ((ptrsIn_partWise R).ofList_sentinel _ _ _ hl) hr
    · cases hr
  · cases hr

theorem decodes_itemEnc_ptrsIn {R : Zig.Ptr → Prop} (h0 : R Zig.Ptr.null) {f : Func} {t : TyId} {e : Zig.Enc Value}
    (he : itemEnc? f t = some e) : ∀ bs v, BytesIn R bs → (e.decode bs).run = some (.ok v) → v.PtrsIn R := by
  unfold itemEnc? at he
  split at he
  · cases he
  · exact (ptrsIn_partWise R).decodes_encOf h0 (fun _ h => h) (fun _ _ => trivial)
      (fun _ _ h => h.ofArray _) _ _ _ _ he

theorem ptrsIn_inBytes {R : Zig.Ptr → Prop} (h0 : R Zig.Ptr.null) : InBytes (·.PtrsIn R) R where
  toPartWise := ptrsIn_partWise R
  null := h0
  ptr _ h := h
  slice _ _ := trivial
  raw _ h := h
  held _ h := h
  some_inv _ h := h
  ok_inv _ h := h
  copy f t blocks bs r hsf hbs hr := copyIn_copyOf (f := f) (fun _ _ he => decodes_itemEnc_ptrsIn h0 he) _ t hsf
    blocks bs r hbs hr

/-- A frame of a run with a view: every pointer in its registers has `R`. -/
def FrOk (R : Zig.Ptr → Prop) (fr : Frame) : Prop :=
  ∀ k v, fr.cells k = some v → v.PtrsIn R

/-- The run `x` from a memory up to reads of `m₀` agrees with the run `y` from `m₀`: the same
values (which satisfy `P`) and frames (`FrOk`), `x`'s memory up to reads of `m₀`, `y`'s `m₀`. -/
def Sim (le : Bool) {α : Type} (m₀ : Mem) (R : Zig.Ptr → Prop) (P : α → Prop) (x y : SM α) : Prop :=
  ∀ fr m, FrOk R fr → UpToReads m₀ m →
    RelLe le (fun (p q : (α × Frame) × Mem) =>
        p.1 = q.1 ∧ P p.1.1 ∧ FrOk R p.1.2 ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
      ((x.run fr).run m) ((y.run fr).run m₀)

theorem sim_pure {le : Bool} {α : Type} {m₀ : Mem} {R : Zig.Ptr → Prop} {P : α → Prop} {a : α} (h : P a) :
    Sim le m₀ R P (pure a) (pure a) := by
  intro fr m hfr hm
  exact relLe_pure ⟨rfl, h, hfr, hm, rfl⟩

theorem sim_bind {le : Bool} {α β : Type} {m₀ : Mem} {R : Zig.Ptr → Prop} {P : α → Prop} {Q : β → Prop}
    {x y : SM α} {f g : α → SM β} (hx : Sim le m₀ R P x y) (hf : ∀ a, P a → Sim le m₀ R Q (f a) (g a)) :
    Sim le m₀ R Q (x >>= f) (y >>= g) := by
  intro fr m hfr hm
  simp only [StateT.run_bind]
  apply relLe_bind (hx fr m hfr hm)
  rintro ⟨⟨a, fr'⟩, m'⟩ ⟨⟨b, fr''⟩, m''⟩ ⟨h1, hP, hfr', hm', rfl⟩
  simp only [Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact hf a hP fr' m' hfr' hm'

/-- A step that does not touch memory or the frame. -/
theorem sim_liftR {le : Bool} {α : Type} {m₀ : Mem} {R : Zig.Ptr → Prop} {P : α → Prop} (x : Result α)
    (h : ∀ a, x.run = some (.ok a) → P a) : Sim le m₀ R P (liftR x) (liftR x) := by
  intro fr m hfr hm
  refine .inr ?_
  simp only [liftR_memM, StateT.run_lift, StateT.run_bind, StateT.run_pure]
  unfold RelR
  rw [Result.run_bind', Result.run_bind']
  rcases hx : x.run with _ | (e | a)
  · simp only [Result.run_bind', hx]
  · simp only [Result.run_bind', hx]
  · simp only [Result.run_bind', hx]
    exact ⟨rfl, h a hx, hfr, hm, rfl⟩

theorem sim_get {le : Bool} {m₀ : Mem} {R : Zig.Ptr → Prop} {P : Frame → Prop} (h : ∀ fr, FrOk R fr → P fr) :
    Sim le m₀ R P get get := by
  intro fr m hfr hm
  exact relLe_pure ⟨rfl, h fr hfr, hfr, hm, rfl⟩

theorem sim_modify {le : Bool} {m₀ : Mem} {R : Zig.Ptr → Prop} (g : Frame → Frame)
    (h : ∀ fr, FrOk R fr → FrOk R (g fr)) :
    Sim le m₀ R (fun _ => True) (modify g) (modify g) := by
  intro fr m hfr hm
  exact relLe_pure ⟨rfl, trivial, h fr hfr, hm, rfl⟩

section SimLoop
open Lean.Order

theorem admissible_imp {α : Type} [CCPO α] (H : Prop) {P : α → Prop} (h : admissible P) :
    admissible (fun x => H → P x) :=
  fun c hc hall hH => h c hc fun x hx => hall x hx hH

theorem relLe_adm {α β : Type} (R : α → β → Prop) (y : Result β) :
    admissible (fun x : Result α => RelLe true R x y) := by
  apply admissible_flatOrder
  exact Or.inl ⟨rfl, rfl⟩

theorem relR_of_relLe {α β : Type} {R : α → β → Prop} {x : Result α} {y : Result β}
    (h₁ : RelLe true R x y) (h₂ : RelLe true (fun b a => R a b) y x) : RelR R x y := by
  unfold RelLe RelR at *
  rcases hx : x.run with _ | (e | a) <;> rcases hy : y.run with _ | (e' | b) <;>
    simp only [hx, hy, reduceCtorEq, and_false, and_true, false_or, or_false, true_or] at h₁ h₂ ⊢
  all_goals first | trivial | exact h₁ | exact h₂.symm | exact h₂

/-- One loop simulates the other when each iteration does (`Zig.loop`, by fixpoint induction on
either side; on the first only where the first may have no behaviour, `le`). -/
theorem sim_loop {le : Bool} {ε : Type} {m₀ : Mem} {R : Zig.Ptr → Prop} {P : ε → Prop} {b₁ b₂ : SM ε}
    (again : ε → Bool) (h : Sim le m₀ R P b₁ b₂) :
    Sim le m₀ R P (Zig.loop b₁ again) (Zig.loop b₂ again) := by
  let Q := fun (p q : (ε × Frame) × Mem) =>
    p.1 = q.1 ∧ P p.1.1 ∧ FrOk R p.1.2 ∧ UpToReads m₀ p.2 ∧ q.2 = m₀
  have hA : ∀ fr m, FrOk R fr → UpToReads m₀ m →
      RelLe true Q (((Zig.loop b₁ again).run fr).run m) (((Zig.loop b₂ again).run fr).run m₀) := by
    apply Zig.loop.fixpoint_induct b₁ again (motive := fun l => ∀ fr m, FrOk R fr → UpToReads m₀ m →
      RelLe true Q ((l.run fr).run m) (((Zig.loop b₂ again).run fr).run m₀))
    · apply admissible_pi; intro fr; apply admissible_pi; intro m
      apply admissible_imp; apply admissible_imp
      exact admissible_apply (fun _ (v : MemM (ε × Frame)) => RelLe true Q (v m) _) fr
        (admissible_apply (fun _ (r : Result ((ε × Frame) × Zig.Mem)) => RelLe true Q r _) m
          (relLe_adm Q _))
    · intro l hl fr m hfr hm
      rw [Zig.loop.eq_1 b₂ again]
      show RelLe true Q (((b₁ >>= fun e => if again e then l else pure e).run fr).run m) _
      simp only [StateT.run_bind]
      apply relLe_bind (h fr m hfr hm).weaken
      rintro ⟨⟨e, fr'⟩, m'⟩ ⟨⟨e', fr''⟩, m''⟩ ⟨h1, hP, hfr', hm', rfl⟩
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      dsimp only
      split
      · exact hl fr' m' hfr' hm'
      · exact Or.inr ⟨rfl, hP, hfr', hm', rfl⟩
  cases le with
  | true => exact hA
  | false =>
  have hB : ∀ fr m, FrOk R fr → UpToReads m₀ m →
      RelLe true (fun q p => Q p q) (((Zig.loop b₂ again).run fr).run m₀)
        (((Zig.loop b₁ again).run fr).run m) := by
    intro fr m hfr hm
    revert fr m
    apply Zig.loop.fixpoint_induct b₂ again (motive := fun l => ∀ fr m, FrOk R fr → UpToReads m₀ m →
      RelLe true (fun q p => Q p q) ((l.run fr).run m₀) (((Zig.loop b₁ again).run fr).run m))
    · apply admissible_pi; intro fr; apply admissible_pi; intro m
      apply admissible_imp; apply admissible_imp
      exact admissible_apply (fun _ (v : MemM (ε × Frame)) => RelLe true _ (v m₀) _) fr
        (admissible_apply (fun _ (r : Result ((ε × Frame) × Zig.Mem)) => RelLe true _ r _) m₀
          (relLe_adm _ _))
    · intro l hl fr m hfr hm
      rw [Zig.loop.eq_1 b₁ again]
      show RelLe true _ (((b₂ >>= fun e => if again e then l else pure e).run fr).run m₀) _
      simp only [StateT.run_bind]
      have hsym : RelLe true (fun q p => Q p q) (((b₂.run fr).run m₀)) ((b₁.run fr).run m) := by
        have := relLe_false.1 (h fr m hfr hm)
        refine .inr ?_
        unfold RelR at this ⊢
        rcases hx : ((b₁.run fr).run m).run with _ | (e | a) <;>
          rcases hy : ((b₂.run fr).run m₀).run with _ | (e' | b) <;>
          simp only [hx, hy] at this ⊢
        · exact this.symm
        · exact this
      apply relLe_bind hsym
      rintro ⟨⟨e₂, fr₂⟩, m₂⟩ ⟨⟨e₁, fr₁⟩, m₁⟩ ⟨h1, hP, hfr₁, hm₁, h5⟩
      dsimp only at h1 h5 hP hfr₁ hm₁
      subst h5
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      dsimp only
      split
      · exact hl fr₁ m₁ hfr₁ hm₁
      · exact Or.inr ⟨rfl, hP, hfr₁, hm₁, rfl⟩
  intro fr m hfr hm
  exact relLe_false.2 (relR_of_relLe (hA fr m hfr hm) (hB fr m hfr hm))

end SimLoop

/-! ## Results that satisfy a predicate -/

/-- Every value that `x` returns satisfies `P`. -/
def OkR {α : Type} (P : α → Prop) (x : Result α) : Prop := ∀ a, x.run = some (.ok a) → P a

theorem okR_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : OkR P (pure a) := by
  intro b hb; cases hb; exact h

theorem okR_stuck {α : Type} {P : α → Prop} : OkR P (stuck : Result α) := by
  intro b hb; cases hb

theorem okR_throw {α : Type} {P : α → Prop} {e : Zig.Error} : OkR P (throw e : Result α) := by
  intro b hb; cases hb

/-- The length of a slice is an integer. -/
theorem lenAs_cases (f : Func) (c : TyId) (v : Value) :
    v.lenAs f c = stuck ∨ ∃ s w n, v.lenAs f c = pure (.int s w n) := by
  cases v <;> try exact .inl rfl
  simp only [Value.lenAs]
  split
  · exact .inr ⟨_, _, _, rfl⟩
  · split
    · exact .inr ⟨_, _, _, rfl⟩
    · exact .inl rfl

/-- A part of a slice is its item pointer or an integer. -/
theorem slicePart_cases (f : Func) (len : Bool) (c : TyId) (v : Value) :
    v.slicePart f len c = stuck ∨ (∃ p, v.slicePart f len c = pure (.ptr p)) ∨
      ∃ s w n, v.slicePart f len c = pure (.int s w n) := by
  cases len
  · cases v <;> first | exact .inl rfl | exact .inr (.inl ⟨_, rfl⟩)
  · exact (lenAs_cases f c v).imp_right .inr

/-- The field of a copied value is that of the value (`fieldVal`), or stuck. -/
theorem copyPart_cases (f : Func) (t : TyId) (idx : Nat) (v : Value) :
    copyPart f t idx v = stuck ∨ ∃ w, fieldVal f t idx v = pure w ∧ copyPart f t idx v = pure w := by
  unfold copyPart
  split
  · next w h => exact .inr ⟨w, ExceptT.ext h, rfl⟩
  · exact .inl rfl

theorem okR_copyPart {P : Value → Prop} {f : Func} {t : TyId} {idx : Nat} {v : Value}
    (h : OkR P (fieldVal f t idx v)) : OkR P (copyPart f t idx v) := by
  rcases copyPart_cases f t idx v with e | ⟨w, hw, e⟩ <;> rw [e]
  · exact okR_stuck
  · exact okR_pure (h w (by rw [hw]; rfl))

theorem okR_bind {α β : Type} {P : β → Prop} {x : Result α} {f : α → Result β}
    (h : ∀ a, OkR P (f a)) : OkR P (x >>= f) := by
  intro b hb
  obtain ⟨a, _, hf⟩ := Result.bind_ok hb
  exact h a b hf

theorem okR_bind' {α β : Type} {P : β → Prop} {Q : α → Prop} {x : Result α} {f : α → Result β}
    (hx : OkR Q x) (h : ∀ a, Q a → OkR P (f a)) : OkR P (x >>= f) := by
  intro b hb
  obtain ⟨a, ha, hf⟩ := Result.bind_ok hb
  exact h a (hx a ha) b hf

theorem okR_map {α β : Type} {P : β → Prop} {x : Result α} {f : α → β} (h : ∀ a, P (f a)) :
    OkR P (f <$> x) := by
  rw [← bind_pure_comp]; exact okR_bind fun a => okR_pure (h a)

/-! ## Vectors

A property of every part of a value (`PartWise`) holds for the vector arms' values (`evalLanes`)
when it holds for their operands: each lane is a lane of an operand, a constant, or an integer or
`bool` that a reduction makes. -/

/-- A lane-wise operation's operands are among its operands (`opVals`). -/
theorem laneOf?_opVals {op op' : Op} {vs : List Val} (h : laneOf? op = some (vs, op')) :
    ∀ v ∈ vs, v ∈ opVals op := by
  cases op <;> simp [laneOf?] at h <;> obtain ⟨rfl, rfl⟩ := h <;> intro v hv <;>
    simpa [opVals] using hv

/-- A value that a `@shuffle` mask's lane reads is an operand of the instruction. -/
theorem laneVals_mem_opVals {a : Val} {b : Option Val} {mask : Array ShuffleLane} {v : Val}
    (hv : v ∈ mask.toList.flatMap laneVals) : v ∈ opVals (.shuffle a b mask) := by
  simp only [opVals]
  exact List.mem_append_right _ hv

theorem Value.lanes_items {v : Value} {n : Nat} {vs : List Value} (h : (v.lanes n).run = some (.ok vs)) :
    v.items? = some vs := by
  unfold Value.lanes at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

namespace PartWise

variable {P : Value → Prop} (hP : PartWise P)
include hP

theorem lanes_ok {v : Value} {n : Nat} {vs : List Value} (hv : P v)
    (h : (v.lanes n).run = some (.ok vs)) : ∀ x ∈ vs, P x :=
  (hP.items (Value.lanes_items h)).1 hv

theorem vecOperand_ok {f : Func} {env : Env} {v : Val} (h : OkR P (operand f env v)) :
    OkR (fun xs => ∀ x ∈ xs, P x) (vecOperand f env v) := by
  unfold vecOperand
  split
  · exact okR_bind' h fun w hw xs hxs => hP.lanes_ok hw hxs
  · exact okR_stuck

theorem laneCast_ok {f : Func} {s t : TyId} {v : Value} (hv : P v) : OkR P (laneCast f s t v) := by
  unfold laneCast
  split
  · split
    · exact okR_bind' (Q := fun xs : List Value => ∀ x ∈ xs, P x) (fun xs hxs => hP.lanes_ok hv hxs)
        fun xs hxs => okR_pure ((hP.ofList _).2 fun x hx => hxs x (List.mem_of_mem_take hx))
    · exact okR_stuck
  · split
    · exact okR_bind' (Q := fun xs : List Value => ∀ x ∈ xs, P x) (fun xs hxs => hP.lanes_ok hv hxs)
        fun xs hxs => okR_pure ((hP.ofList xs).2 hxs)
    · exact okR_stuck
  · exact okR_stuck

theorem splatOf_ok {f : Func} {t : TyId} {v : Value} (hv : P v) : OkR P (splatOf f t v) := by
  have hrep : ∀ n, ∀ x ∈ List.replicate n v, P x := fun n x hx => by
    rw [List.eq_of_mem_replicate hx]; exact hv
  unfold splatOf
  split
  · split
    · exact okR_pure ((hP.ofList _).2 (hrep _))
    · exact okR_stuck
  · exact okR_pure ((hP.ofList _).2 (hrep _))
  · split
    · rename_i hs
      refine okR_bind' (Q := P) (fun c hc => hP.constSentinel_ok _ f hs c hc) fun c hc =>
        okR_pure ((hP.ofList _).2 fun x hx => ?_)
      rcases List.mem_append.1 hx with hx | hx
      · exact hrep _ x hx
      · rw [List.mem_singleton.1 hx]; exact hc
    · exact okR_stuck
  · exact okR_stuck

theorem selectOf_ok {n : Nat} {p a b : Value} (ha : P a) (hb : P b) : OkR P (selectOf n p a b) := by
  intro r hr
  obtain ⟨_, _, hr⟩ := Result.bind_ok hr
  obtain ⟨xs, hxs, hr⟩ := Result.bind_ok hr
  obtain ⟨ys, hys, hr⟩ := Result.bind_ok hr
  obtain ⟨ls, hls, hr⟩ := Result.bind_ok hr
  cases hr
  refine (hP.ofList ls).2 (Result.mapM_ok _ _ ls hls fun ⟨q, x, y⟩ hm r hr => ?_)
  obtain ⟨c, _, hr⟩ := Result.bind_ok hr
  cases hr
  have hxy := List.of_mem_zip (List.of_mem_zip hm).2
  split
  · exact hP.lanes_ok ha hxs x hxy.1
  · exact hP.lanes_ok hb hys y hxy.2

theorem reduceStep_ok (f : Func) (op : ReduceOp) (x y : Value) : OkR P (reduceStep f op x y) := by
  unfold reduceStep
  split
  · split
    · exact okR_pure (hP.int _ _ _)
    · exact okR_stuck
  · split <;> first | exact okR_pure (hP.bool _) | exact okR_stuck
  · refine okR_bind fun y => ?_
    split <;> first | exact okR_bind fun _ => okR_pure (hP.float _ _) | exact okR_stuck
  · exact okR_stuck

theorem foldlM_reduceStep_ok (f : Func) (op : ReduceOp) :
    ∀ (xs : List Value) (x : Value), P x → OkR P (xs.foldlM (reduceStep f op) x)
  | [], x, hx => by simp only [List.foldlM_nil]; exact okR_pure hx
  | y :: ys, x, _ => by
    simp only [List.foldlM_cons]
    exact okR_bind' (hP.reduceStep_ok f op x y) fun z hz => foldlM_reduceStep_ok f op ys z hz

omit hP in
theorem softF80_ok (f : Func) (vs : List Value) {r : Result Value} (h : OkR P r) : OkR P (softF80 f vs r) := by
  unfold softF80 Zig.Float.softF80Chk
  split
  · split
    · exact okR_throw
    · exact h
  · exact h

theorem reduceLanes_ok (f : Func) (op : ReduceOp) {xs : List Value} (hxs : ∀ x ∈ xs, P x) :
    OkR P (reduceLanes f op xs) := by
  cases xs with
  | nil => exact okR_stuck
  | cons x xs => exact softF80_ok f _ (hP.foldlM_reduceStep_ok f op xs x (hxs x (List.mem_cons_self ..)))

theorem shuffleLane_ok {f : Func} {env : Env} {xs ys : List Value} (l : ShuffleLane)
    (hxs : ∀ x ∈ xs, P x) (hys : ∀ y ∈ ys, P y) (hl : ∀ v ∈ laneVals l, OkR P (operand f env v)) :
    OkR P (shuffleLane f env xs ys l) := by
  cases l with
  | a k =>
    show OkR P (match xs[k]? with | some v => pure v | none => stuck)
    cases h : xs[k]? with
    | some v => exact okR_pure (hxs _ (List.mem_of_getElem? h))
    | none => exact okR_stuck
  | b k =>
    show OkR P (match ys[k]? with | some v => pure v | none => stuck)
    cases h : ys[k]? with
    | some v => exact okR_pure (hys _ (List.mem_of_getElem? h))
    | none => exact okR_stuck
  | undef => exact okR_stuck
  | value v => exact hl v (by simp [laneVals])

theorem overflowVal_ok {op : Option ArithOp} {s : Bool} {w : Nat} {a b : Value} {r : Value × Value}
    (h : (overflowVal op s w a b).run = some (.ok r)) : P r.1 ∧ P r.2 := by
  unfold overflowVal at h
  obtain ⟨_, _, h⟩ := Result.bind_ok h
  obtain ⟨_, _, h⟩ := Result.bind_ok h
  cases h
  exact ⟨hP.int _ _ _, hP.int _ _ _⟩

/-- The value of an overflow builtin is made of integers. -/
theorem overflowOf_ok {f : Func} {env : Env} {t : TyId} {op : Option ArithOp} {a b : Val} :
    OkR P (overflowOf f env t op a b) := by
  unfold overflowOf
  split
  · refine okR_bind fun _ => okR_bind fun _ => okR_bind' (Q := fun r => P r.1 ∧ P r.2)
      (fun _ h => hP.overflowVal_ok h) fun r hr => okR_pure ((hP.ofList _).2 fun x hx => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hr.1
    · exact hr.2
  · refine okR_bind fun _ => okR_bind fun _ => okR_bind fun _ => okR_bind fun _ =>
      okR_bind' (Q := fun rs => ∀ r ∈ rs, P r.1 ∧ P r.2)
        (fun rs h => Result.mapM_ok (P := fun r : Value × Value => P r.1 ∧ P r.2) _ _ rs h
          fun _ _ _ h => hP.overflowVal_ok h)
        fun rs hrs => okR_pure ((hP.ofList _).2 fun x hx => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> refine (hP.ofList _).2 fun y hy => ?_ <;>
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    · exact (hrs r hr).1
    · exact (hrs r hr).2
  · exact okR_stuck

/-- The value of an `evalLanes` arm has `P` when its operands' have it (`hops`), `evalPure` keeps
`P` in every environment whose values have it (`hpure`; a lane's environment, `laneEnv`), and
`evalPure`'s value at `i` itself has `P` (`hself`). -/
theorem evalLanes_ok {f : Func} {E : Env} {i : Inst}
    (hself : OkR P (evalPure f E i)) (hops : ∀ v ∈ opVals i.op, OkR P (operand f E v))
    (hpure : ∀ E' : Env, (∀ j t w, E' j = some (t, w) → P w) → ∀ i' : Inst, OkR P (evalPure f E' i')) :
    OkR P (evalLanes f E i) := by
  obtain ⟨id, ty, op⟩ := i
  unfold evalLanes
  dsimp only
  split
  next vs op' hl =>
    have hvs := laneOf?_opVals hl
    split
    · refine okR_bind' (Q := fun ops => ∀ p ∈ ops, ∀ x ∈ p.2, P x) ?_ fun ops hops' => ?_
      · intro ops hops'
        refine Result.mapM_ok (P := fun p : TyId × List Value => ∀ x ∈ p.2, P x) _ vs ops hops'
          fun v hv p hp => ?_
        unfold laneOperand at hp
        split at hp
        · split at hp
          · obtain ⟨w, hw, hp⟩ := Result.bind_ok hp
            obtain ⟨ls, hls, hp⟩ := Result.bind_ok hp
            cases hp
            exact hP.lanes_ok (hops v (hvs v hv) w hw) hls
          · cases hp
        · cases hp
      · refine okR_bind' (Q := fun ls : List Value => ∀ x ∈ ls, P x) ?_ fun ls hls => okR_pure ((hP.ofList ls).2 hls)
        intro ls hls
        refine Result.mapM_ok _ _ ls hls fun k _ r hr => hpure (laneEnv ops k) ?_ _ r hr
        intro j t w hj
        simp only [laneEnv] at hj
        cases hoj : ops[j]? with
        | none => simp [hoj] at hj
        | some p =>
          obtain ⟨c', xs⟩ := p
          cases hxk : xs[k]? with
          | none => simp [hoj, hxk] at hj
          | some x =>
            simp only [hoj, hxk, Option.bind_some, Option.map_some, Option.some.injEq,
              Prod.mk.injEq] at hj
            obtain ⟨_, rfl⟩ := hj
            exact hops' _ (List.mem_of_getElem? hoj) x (List.mem_of_getElem? hxk)
    · exact hself
  · unfold evalVec
    dsimp only
    split
    · exact hP.overflowOf_ok
    · exact hP.overflowOf_ok
    · exact okR_bind' (hops _ (by simp [opVals])) fun w hw => hP.splatOf_ok hw
    · split
      · exact okR_bind fun _ => okR_bind' (hops _ (by simp [opVals])) fun _ ha =>
          okR_bind' (hops _ (by simp [opVals])) fun _ hb => hP.selectOf_ok ha hb
      · exact okR_stuck
    · exact okR_bind' (hP.vecOperand_ok (hops _ (by simp [opVals]))) fun _ hxs => hP.reduceLanes_ok _ _ hxs
    · split
      · split
        · refine okR_bind' (hP.vecOperand_ok (hops _ (by simp [opVals]))) fun xs hxs => ?_
          -- The lanes of the mask, from the lanes of `a`, of `b` (`ys`) and the mask's values.
          have hfin : ∀ ys : List Value, (∀ y ∈ ys, P y) → ∀ ms : List ShuffleLane,
              (∀ s ∈ ms, ∀ v ∈ laneVals s, OkR P (operand f E v)) →
              OkR P (do pure (Value.ofList (← ms.mapM (shuffleLane f E xs ys)))) := by
            intro ys hys ms hms
            refine okR_bind' (Q := fun ls : List Value => ∀ x ∈ ls, P x) ?_ fun ls hls =>
              okR_pure ((hP.ofList ls).2 hls)
            intro ls hls
            exact Result.mapM_ok _ _ ls hls fun l hl r hr =>
              hP.shuffleLane_ok l hxs hys (hms l hl) r hr
          split
          · exact okR_bind' (hP.vecOperand_ok (hops _ (by simp [opVals]))) fun ys hys =>
              hfin ys hys _ fun s hs v hv => hops v (laneVals_mem_opVals (List.mem_flatMap.2 ⟨s, hs, hv⟩))
          · exact okR_bind' (Q := fun ys : List Value => ∀ y ∈ ys, P y) (okR_pure (by simp))
              fun ys hys => hfin ys hys _ fun s hs v hv =>
                hops v (laneVals_mem_opVals (List.mem_flatMap.2 ⟨s, hs, hv⟩))
        · exact okR_stuck
      · exact okR_stuck
    · exact okR_bind' (hops _ (by simp [opVals])) fun w hw => hP.laneCast_ok hw
    · exact hself

end PartWise

end Air2Lean.Sem

/-! ## A test of every instruction that a body runs -/

namespace Air2Lean.Walk

open Sem

mutual

/-- `P` holds of every instruction of the body, in every body that `execBody` runs. -/
def everyBody (P : Inst → Bool) : List Inst → Bool
  | [] => true
  | i :: rest => everyInst P i && everyBody P rest
termination_by l => (sizeOf l, 0)

def everyInst (P : Inst → Bool) (i : Inst) : Bool :=
  P i && match _h : i.op with
  | .block b | .loop b | .«try» _ b | .tryPtr _ b => everyBody P b.toList
  | .condBr _ t e => everyBody P t.toList && everyBody P e.toList
  | .switchBr _ cs e | .loopSwitchBr _ cs e => everyCases P cs.toList && everyBody P e.toList
  | _ => true
termination_by (sizeOf i, 1)
decreasing_by
  all_goals
    obtain ⟨id, ty, op⟩ := i
    simp only at _h
    subst _h
    simp_wf
    try simp only [sizeOf_toList]
    omega

def everyCases (P : Inst → Bool) : List SwitchCase → Bool
  | [] => true
  | sc :: more => everyBody P sc.body.toList && everyCases P more
termination_by l => (sizeOf l, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

mutual

/-- The `alloc`s of a body (`Sem.allocsBody`) pass a test that every instruction passes. -/
theorem everyBody_allocs {P Q : Inst → Bool} (hQ : ∀ i, P i = true → i.op = .alloc → Q i = true) :
    ∀ l, everyBody P l = true → ∀ i ∈ allocsBody l, Q i = true
  | [] => fun _ i h => by simp only [allocsBody, List.not_mem_nil] at h
  | j :: rest => fun hp i h => by
    simp only [everyBody, Bool.and_eq_true] at hp
    simp only [allocsBody, List.mem_append] at h
    exact h.elim (everyInst_allocs hQ j hp.1 i) (everyBody_allocs hQ rest hp.2 i)
termination_by l => (sizeOf l, 0)

theorem everyInst_allocs {P Q : Inst → Bool} (hQ : ∀ i, P i = true → i.op = .alloc → Q i = true)
    (j : Inst) : everyInst P j = true → ∀ i ∈ allocsInst j, Q i = true := by
  obtain ⟨id, ty, op⟩ := j
  intro hp i h
  unfold everyInst at hp
  unfold allocsInst at h
  cases op <;> simp only [Bool.and_eq_true, Bool.and_true, List.not_mem_nil, List.mem_append,
    List.mem_singleton] at hp h
  case alloc => subst h; exact hQ _ hp rfl
  case block b | loop b | «try» _ b | tryPtr _ b => exact everyBody_allocs hQ b.toList hp.2 i h
  case condBr v t e =>
    exact h.elim (everyBody_allocs hQ t.toList hp.2.1 i) (everyBody_allocs hQ e.toList hp.2.2 i)
  case switchBr v cs e | loopSwitchBr v cs e =>
    exact h.elim (everyCases_allocs hQ cs.toList hp.2.1 i) (everyBody_allocs hQ e.toList hp.2.2 i)
termination_by (sizeOf j, 1)
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals omega

theorem everyCases_allocs {P Q : Inst → Bool} (hQ : ∀ i, P i = true → i.op = .alloc → Q i = true) :
    ∀ cs, everyCases P cs = true → ∀ i ∈ allocsCases cs, Q i = true
  | [] => fun _ i h => by simp only [allocsCases, List.not_mem_nil] at h
  | sc :: more => fun hp i h => by
    simp only [everyCases, Bool.and_eq_true] at hp
    simp only [allocsCases, List.mem_append] at h
    exact h.elim (everyBody_allocs hQ sc.body.toList hp.1 i) (everyCases_allocs hQ more hp.2 i)
termination_by cs => (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

/-- The test holds of the instruction itself. -/
theorem everyInst_self {P : Inst → Bool} {i : Inst} (h : everyInst P i = true) : P i = true := by
  unfold everyInst at h
  exact ((Bool.and_eq_true _ _).mp h).1

end Air2Lean.Walk

namespace Air2Lean.Sem

open Zig

/-! ## Read-only functions -/

/-- The parameter index and type of the top-level `arg` instruction `k`. -/
def argAt (f : Func) (k : InstId) : Option (Nat × TyId) :=
  (f.body.toList.find? (·.id == k)).bind fun i => match i.op with
    | .arg idx => some (idx, i.ty)
    | _ => none

/-- A call that a read-only body may make: the callee's name and its *slots*, for each slice
parameter of the callee (by index) the viewed parameter of the caller (by index) whose slice it
gets. A slice from elsewhere has no items that the caller read, so no call passes one, and neither does a
call that converts its arguments (`Func.abiCalls`). -/
structure ViewCall where
  name : String
  slots : List (Nat × Nat)

/-- The call of `n` with the operands `as` is the call `c`: each slot is the `arg` instruction of the
viewed parameter it names. -/
def ViewCall.fits (f : Func) (V : InstId → Option (Array Value)) (n : String) (as : Array Val)
    (c : ViewCall) : Bool :=
  (c.name == n && (f.abiCall? n none).isNone) && c.slots.all fun p => match as.toList[p.1]? with
    | some (.inst k) => (V k).isSome && (argAt f k).any (·.1 == p.2)
    | _ => false

/-- An instruction of a function that reads memory only through viewed slices (`V`, items of type
`VT k`) and the read-only blocks of its globals (`GlobalsRo`, through pointer constants, field
pointers and pointer arithmetic): an instruction whose id is viewed is its `arg`; every `alloc` is
a register; no item
pointer, slice pointer or `bitcast` to a pointer (`@ptrFromInt` reads the memory's blocks);
no name (its block is no global's); no `@returnAddress` or transcendental function (they move the
oracle); `slice_elem_val` only of a viewed slice without a sentinel (the view has the items before
it); no bulk memory (it writes through a slice); only safety-panic calls and the calls `S`. -/
def roInst (f : Func) (V : InstId → Option (Array Value)) (VT : InstId → TyId) (S : List ViewCall)
    (i : Inst) : Bool :=
  (match V i.id, i.op with
    | some _, .arg idx => argAt f i.id == some (idx, i.ty)
    | some _, _ => false
    | none, _ => true) &&
  match i.op with
  | .alloc => regAlloc f i.id i.ty
  | .bitcast .. => !f.ptrTy i.ty && !f.volatileTy i.ty && !plainOptPtr f i.ty
  | .elemPtr .. | .slicePtr _ | .sliceFieldPtr false _ | .memset .. | .memcpy .. | .tagName _ | .errorName _
  | .runtimeNavPtr _ | .retAddr | .libm .. | .fastBin .. | .fastUn .. | .asm .. => false
  | .sliceElemVal (.inst k) _ =>
    (V k).isSome && i.ty == VT k && !(argAt f k).any (f.sentinelTy ·.2)
  | .sliceElemVal .. => false
  -- A bound call is none of `S`: an OS primitive changes the memory.
  | .call (.func n ..) as => (panicOf? n).isSome || (boundFn? f n).isNone && S.any (·.fits f V n as)
  | .call .. => false
  | _ => true

/-- Every instruction that the body runs is `roInst`. -/
abbrev roBody (f : Func) (V : InstId → Option (Array Value)) (VT : InstId → TyId)
    (S : List ViewCall) : List Inst → Bool :=
  Walk.everyBody (roInst f V VT S)

/-- Such a function has no stack block. -/
theorem slotsOf_ro {f : Func} {V : InstId → Option (Array Value)} {VT : InstId → TyId} {S : List ViewCall}
    (h : roBody f V VT S f.body.toList = true) : slotsOf f = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun i hi => ?_
  have hr : regAlloc f i.id i.ty = true := Walk.everyBody_allocs (Q := fun i => regAlloc f i.id i.ty)
    (fun i hp ho => by simp only [roInst, ho, Bool.and_eq_true] at hp; exact hp.2) _ h i hi
  simp only [slotOf, hr, Bool.true_or, ↓reduceIte]

/-- Reading item `j` of `s` as the AIR type `t` (the memory path of `slice_elem_val`, from a
memory up to reads of `m₀`) gives item `j` of `items`, or the same error, and leaves a memory up
to reads of `m₀`. -/
def Holds (m₀ : Mem) (f : Func) (t : TyId) (s : Zig.Slice) (a : Nat) (items : Array Value) : Prop :=
  ∀ size al j m, itemLayout f t a = some (size, al) → UpToReads m₀ m →
    RelR (fun (p : Value × Mem) (v : Value) => p.1 = v ∧ UpToReads m₀ p.2)
      ((do Zig.checkIndex s.len j; loadAs f t (s.ptr.elem size j) al).run m) (Zig.index items j)

/-- The arguments of a run with the view `V`: no pointers; each viewed `arg` is a slice that
holds the view's items in `m₀`, which are no pointers either. -/
def ArgsView (m₀ : Mem) (f : Func) (V : InstId → Option (Array Value)) (VT : InstId → TyId)
    (args : List Value) : Prop :=
  (∀ v ∈ args, v.noPtr = true) ∧
  ∀ k items idx t, V k = some items → argAt f k = some (idx, t) →
    ∃ s a, args[idx]? = some (.slice s) ∧ ptrAlignOf f t = some a ∧ Holds m₀ f (VT k) s a items ∧
      ∀ v ∈ items, v.noPtr = true

/-! ## The read-only global blocks

A function reads the globals through pointer constants (`operand`), into the blocks that
`withGlobals` gave them (`Global.block`). The memory that the view runs in holds these blocks
read-only (`GlobalsRo`): each is a `const` global block (`.constGlobal`: a load of it records
nothing, a store to it is illegal behaviour, `Zig.recordAccessIn`, `Zig.Mem.accessW`), and the
pointers in its bytes point into such blocks again. A register then holds only pointers into
them (`InGlobals`), and every memory step of a read-only body reads the blocks of `m₀` and keeps
the memory (`MemFree`). A function without global blocks has nothing to hold
(`GlobalsRo.of_noBlocks`). The blocks must be read-only: with a writable block a load records a
read, and the view's memory is no longer `m₀` (`docs/air-semantics.md` §Pure-function slices). -/

/-- No global of `f` has a block (`Global.block`): no pointer constant has a value. -/
abbrev NoBlocks (f : Func) : Prop := f.globals.toList.all (·.block.isNone) = true

theorem NoBlocks.block {f : Func} (h : NoBlocks f) (g : Nat) : (f.globals[g]?).bind Global.block = none := by
  cases hg : f.globals[g]? with
  | none => rfl
  | some x =>
    have hx : x ∈ f.globals.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg)
    simpa using List.all_eq_true.mp h x hx

/-- `b` is the block of a global of `f`. -/
def GlobalBlock (f : Func) (b : Nat) : Prop := ∃ g : Nat, (f.globals[g]?).bind Global.block = some b

/-- A pointer into a block of a global of `f`, or one without a block. -/
def InGlobals (f : Func) (p : Zig.Ptr) : Prop := ∀ b, p.block = some b → GlobalBlock f b

theorem InGlobals.null (f : Func) : InGlobals f Zig.Ptr.null := fun _ hb => nomatch hb

/-- Block `b` of `m₀` is a `const` global block whose pointer bytes have `R`. -/
def RoBlock (m₀ : Mem) (R : Zig.Ptr → Prop) (b : Nat) : Prop :=
  ∃ blk, m₀.blocks[b]? = some blk ∧ blk.kind = .constGlobal ∧ BytesIn R blk.bytes

/-- **The memory holds the blocks of `f`'s globals read-only**: each is a `const` global block of
`m₀` whose pointer bytes point into blocks of `f`'s globals. -/
def GlobalsRo (m₀ : Mem) (f : Func) : Prop :=
  ∀ b, GlobalBlock f b → RoBlock m₀ (InGlobals f) b

/-- A function without global blocks: every memory holds them. -/
theorem GlobalsRo.of_noBlocks {f : Func} (h : NoBlocks f) (m₀ : Mem) : GlobalsRo m₀ f := by
  rintro b ⟨g, hg⟩
  rw [h.block g] at hg
  cases hg

/-- `p` points into a `const` global block of `m₀` whose pointer bytes have `R`, or has no block. -/
def RoPtr (m₀ : Mem) (R : Zig.Ptr → Prop) (p : Zig.Ptr) : Prop :=
  ∀ b, p.block = some b → RoBlock m₀ R b

theorem GlobalsRo.roPtr {m₀ : Mem} {f : Func} (hg : GlobalsRo m₀ f) {p : Zig.Ptr}
    (hp : InGlobals f p) : RoPtr m₀ (InGlobals f) p :=
  fun b hb => hg b (hp b hb)

theorem RoPtr.add {m₀ : Mem} {R : Zig.Ptr → Prop} {p : Zig.Ptr} (h : RoPtr m₀ R p) (n : Int) :
    RoPtr m₀ R (p.add n) := h

theorem InGlobals.add {f : Func} {p : Zig.Ptr} (h : InGlobals f p) (n : Int) :
    InGlobals f (p.add n) := h

/-- The environment of a run with the view `V`: every pointer points into a block of `f`'s
globals, and each viewed instruction holds its argument. -/
structure EnvOk (f : Func) (V : InstId → Option (Array Value)) (args : List Value) (env : Env) : Prop where
  vals : ∀ k t v, env k = some (t, v) → v.PtrsIn (InGlobals f)
  views : ∀ k items t v, V k = some items → env k = some (t, v) →
    ∃ idx, argAt f k = some (idx, t) ∧ args[idx]? = some v

def ExitOk (R : Zig.Ptr → Prop) : Exit → Prop
  | .br _ v | .ret v => v.PtrsIn R
  | .rep _ => True

theorem EnvOk.set' {f : Func} {V : InstId → Option (Array Value)} {args : List Value} {env : Env}
    (h : EnvOk f V args env) (id : InstId) (t : TyId) (v : Value) (hv : v.PtrsIn (InGlobals f))
    (hV : ∀ items, V id = some items → ∃ idx, argAt f id = some (idx, t) ∧ args[idx]? = some v) :
    EnvOk f V args (env.set id t v) := by
  refine ⟨fun k t' w hk => ?_, fun k items t' w hk he => ?_⟩
  · simp only [Env.set] at hk; split at hk
    · cases hk; exact hv
    · exact h.1 k t' w hk
  · simp only [Env.set] at he; split at he
    · subst_vars; cases he; exact hV items hk
    · exact h.2 k items t' w hk he

theorem EnvOk.set {f : Func} {V : InstId → Option (Array Value)} {args : List Value} {env : Env}
    (h : EnvOk f V args env) (id : InstId) (t : TyId) (v : Value) (hv : v.PtrsIn (InGlobals f))
    (hV : V id = none) : EnvOk f V args (env.set id t v) :=
  h.set' id t v hv fun _ he => by rw [hV] at he; cases he

theorem constVal_noPtr (f : Func) (v : Val) : OkR (·.noPtr = true) (constVal f v) := by
  intro w hw
  cases v <;> simp only [constVal] at hw <;> (repeat' split at hw) <;>
    first | (cases hw; rfl) | cases hw | exact noPtr_partWise.packedConst_ok _ _ _ _ hw

/-- A pointer constant points into a block of a global of `f`, or has no block. -/
theorem ptrInit_inGlobals {f : Func} {v : Val} {p : Zig.Ptr} (h : ptrInit f (globalBlock f) v = some p) :
    InGlobals f p := by
  unfold ptrInit at h
  split at h <;> try split at h
  all_goals first
    | (cases h; done)
    | (obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h; rintro _ ⟨⟩; exact ⟨_, hb⟩)
    | (cases h; exact fun _ hb => nomatch hb)

theorem constAgg_ptrsIn (f : Func) (v : Val) : OkR (·.PtrsIn (InGlobals f)) (constAgg f.noBody v) := fun w hw =>
  (ptrsIn_partWise (InGlobals f)).constAgg_ok (f := f.noBody)
    (fun _ _ h => ⟨ptrInit_inGlobals (f := f.noBody) h, fun _ => trivial⟩) v w hw

/-- An operand's pointers point into blocks of `f`'s globals: a pointer constant is one
(`Global.block`), an instruction's value has them by `EnvOk`. -/
theorem operand_ptrsIn {f : Func} {V : InstId → Option (Array Value)} {args : List Value} {env : Env}
    (h : EnvOk f V args env) (v : Val) : OkR (·.PtrsIn (InGlobals f)) (operand f env v) := by
  intro w hw
  cases v with
  | ptrConst t g off =>
    simp only [operand] at hw
    split at hw
    · rename_i b hb
      cases hw
      intro b' hb'
      cases hb'
      exact ⟨g, hb⟩
    · cases hw
  | inst k =>
    simp only [operand] at hw
    cases hk : env k with
    | none => rw [hk] at hw; cases hw
    | some p => obtain ⟨t', u⟩ := p; rw [hk] at hw; cases hw; exact h.1 k t' w hk
  | optSome t v =>
    simp only [operand] at hw
    split at hw
    · obtain ⟨a, ha, hw⟩ := Result.bind_ok hw
      cases hw; exact constAgg_ptrsIn f v a ha
    · cases hw
  | errUnionOk t v =>
    simp only [operand] at hw
    split at hw
    · obtain ⟨a, ha, hw⟩ := Result.bind_ok hw
      cases hw; exact constAgg_ptrsIn f v a ha
    · cases hw
  | int t n => exact Value.PtrsIn.of_noPtr (constVal_noPtr f (.int t n) w hw)
  | enumTag t n => exact Value.PtrsIn.of_noPtr (constVal_noPtr f (.enumTag t n) w hw)
  | float t bits => exact Value.PtrsIn.of_noPtr (constVal_noPtr f (.float t bits) w hw)
  | bool b => exact Value.PtrsIn.of_noPtr (constVal_noPtr f (.bool b) w hw)
  | void => exact Value.PtrsIn.of_noPtr (constVal_noPtr f .void w hw)
  | agg t elems => exact constAgg_ptrsIn f _ w hw
  | unionVal t k u => exact constAgg_ptrsIn f _ w hw
  | sliceConst t p n => exact constAgg_ptrsIn f _ w hw
  | _ =>
    simp only [operand] at hw
    repeat' split at hw
    all_goals first
      | (cases hw; trivial) | (cases hw; done)
      -- Address zero is in no block.
      | (cases hw; exact .null _)

theorem errUnionOperand_ptrsIn {f : Func} {V : InstId → Option (Array Value)} {args : List Value}
    {env : Env} (h : EnvOk f V args env) (v : Val) :
    OkR (·.PtrsIn (InGlobals f)) (errUnionOperand f env v) := by
  unfold errUnionOperand; split
  · exact operand_ptrsIn h v
  · exact okR_stuck

theorem optGet_ok {R : Zig.Ptr → Prop} {w : Value} (h : w.PtrsIn R) : OkR (·.PtrsIn R) w.optGet := by
  intro v hv; cases w <;> simp only [Value.optGet] at hv <;> (try cases hv) <;> exact h

theorem errGet_ok {R : Zig.Ptr → Prop} {w : Value} (h : w.PtrsIn R) : OkR (·.PtrsIn R) w.errGet := by
  intro v hv; cases w <;> simp only [Value.errGet] at hv <;> (try cases hv) <;> exact h

theorem errGetErr_ok {R : Zig.Ptr → Prop} {w : Value} : OkR (·.PtrsIn R) w.errGetErr := by
  intro v hv; cases w <;> simp only [Value.errGetErr] at hv <;> cases hv <;> trivial

theorem errWrap_ok {R : Zig.Ptr → Prop} {w : Value} : OkR (·.PtrsIn R) w.errWrap := by
  intro v hv; cases w <;> simp only [Value.errWrap] at hv <;> cases hv <;> trivial

/-- Under `EnvOk` an operand's pointer points into a block of `f`'s globals. -/
theorem ptrOperand_in {f : Func} {V : InstId → Option (Array Value)} {args : List Value} {env : Env}
    (h : EnvOk f V args env) (v : Val) :
    OkR (fun qa : Zig.Ptr × Nat => InGlobals f qa.1) (ptrOperand f env v) := by
  intro p hp
  unfold ptrOperand at hp
  split at hp
  · obtain ⟨w, hw, hm⟩ := Result.bind_ok hp
    have := operand_ptrsIn h v w hw
    revert hm; split <;> intro hm
    · cases hm; exact this
    · cases hm
  · cases hp

theorem castOperand_in {f : Func} {V : InstId → Option (Array Value)} {args : List Value} {env : Env}
    (h : EnvOk f V args env) (v : Val) :
    OkR (fun qa : Zig.Ptr × Nat => InGlobals f qa.1) (castOperand f env v) := by
  intro p hp
  unfold castOperand at hp
  split at hp
  · obtain ⟨w, hw, hm⟩ := Result.bind_ok hp
    have := operand_ptrsIn h v w hw
    revert hm; split <;> intro hm
    · cases hm; exact this
    · cases hm
  · cases hp

theorem fieldBaseOperand_in {f : Func} {V : InstId → Option (Array Value)} {args : List Value}
    {env : Env} (h : EnvOk f V args env) (v : Val) :
    OkR (fun qa : Zig.Ptr × Nat => InGlobals f qa.1) (fieldBaseOperand f env v) := by
  intro p hp
  unfold fieldBaseOperand at hp
  split at hp
  · obtain ⟨w, hw, hm⟩ := Result.bind_ok hp
    have := operand_ptrsIn h v w hw
    revert hm; split <;> intro hm
    · cases hm; exact this
    · cases hm
  · cases hp

theorem relR_self {α : Type} {P : α → Prop} {r : Result α} (h : OkR P r) :
    RelR (fun a b => a = b ∧ P a) r r := by
  unfold RelR
  rcases hr : r.run with _ | (e | a)
  · trivial
  · rfl
  · exact ⟨rfl, h a hr⟩

/-! ### Memory steps that read only read-only blocks -/

/-- A computation in memory that does not touch it and reads only what `m₀`'s blocks and thread fix:
from every memory that is `m₀` up to reads it has `r`'s outcome (whose values have `P`) and leaves
that memory as it is. -/
def MemFree {α : Type} (m₀ : Mem) (P : α → Prop) (x : MemM α) : Prop :=
  ∃ r : Result α, OkR P r ∧ ∀ m, UpToReads m₀ m → x.run m = (fun a => (a, m)) <$> r

/-- A call: its answer from a memory up to reads of `m₀` against the view's from `m₀`. -/
theorem sim_call {le : Bool} {m₀ : Mem} {R : Zig.Ptr → Prop} {x y : MemM Value}
    (h : ∀ m, UpToReads m₀ m → RelLe le (fun (p q : Value × Mem) =>
      p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀) (x.run m) (y.run m₀)) :
    Sim le m₀ R (·.PtrsIn R) (liftMem x) (liftMem y) := by
  intro fr m hfr hm
  simp only [liftMem_memM, StateT.run_lift]
  refine relLe_bind (h m hm) ?_
  rintro ⟨v, m'⟩ ⟨w, m''⟩ ⟨rfl, hv, hm', rfl⟩
  exact relLe_pure ⟨rfl, .of_noPtr hv, hfr, hm', rfl⟩

theorem sim_liftMem {le : Bool} {α : Type} {m₀ : Mem} {R : Zig.Ptr → Prop} {P : α → Prop} {x : MemM α}
    (h : MemFree m₀ P x) : Sim le m₀ R P (liftMem x) (liftMem x) := by
  obtain ⟨r, hr, hx⟩ := h
  intro fr m hfr hm
  refine .inr ?_
  simp only [liftMem_memM, StateT.run_lift, StateT.run_bind, StateT.run_pure, hx m hm,
    hx m₀ (.refl m₀), bind_map_left]
  exact relR_bind (relR_self hr) fun a b ⟨hab, hP⟩ => by subst hab; exact relR_pure ⟨rfl, hP, hfr, hm, rfl⟩

theorem memFree_pure {α : Type} {m₀ : Mem} {P : α → Prop} {a : α} (h : P a) :
    MemFree m₀ P (pure a) :=
  ⟨pure a, fun b hb => by cases hb; exact h, fun _ _ => rfl⟩

theorem memFree_lift {α : Type} {m₀ : Mem} {P : α → Prop} {r : Result α} (h : OkR P r) :
    MemFree m₀ P (StateT.lift r) :=
  ⟨r, h, fun m _ => by simp only [StateT.run_lift]; rfl⟩

theorem memFree_throw {α : Type} {m₀ : Mem} {P : α → Prop} (e : Zig.Error) :
    MemFree m₀ P (throw e : MemM α) :=
  ⟨throw e, fun _ h => (by cases h), fun _ _ => rfl⟩

theorem memFree_mono {α : Type} {m₀ : Mem} {P Q : α → Prop} {x : MemM α} (h : MemFree m₀ P x)
    (hPQ : ∀ a, P a → Q a) : MemFree m₀ Q x := by
  obtain ⟨r, hr, hx⟩ := h
  exact ⟨r, fun a ha => hPQ a (hr a ha), hx⟩

theorem memFree_bind {α β : Type} {m₀ : Mem} {P : α → Prop} {Q : β → Prop} {x : MemM α}
    {g : α → MemM β} (hx : MemFree m₀ P x) (hg : ∀ a, P a → MemFree m₀ Q (g a)) :
    MemFree m₀ Q (x >>= g) := by
  obtain ⟨r, hr, hx⟩ := hx
  refine ⟨r >>= fun a => Prod.fst <$> (g a).run m₀, fun b hb => ?_, fun m hm => ?_⟩
  · obtain ⟨a, ha, hb⟩ := Result.bind_ok hb
    obtain ⟨ra, hra, hga⟩ := hg a (hr a ha)
    rw [hga m₀ (.refl m₀), Functor.map_map] at hb
    exact hra b (by simpa using hb)
  · rw [StateT.run_bind, hx m hm, bind_map_left, map_bind]
    apply bind_congr_ok r P hr
    intro a ha
    obtain ⟨ra, _, hga⟩ := hg a ha
    rw [hga m hm, hga m₀ (.refl m₀), Functor.map_map, Functor.map_map]

/-- A step of `Result` and then a memory step. -/
theorem memFree_liftBind {α β : Type} {m₀ : Mem} {P : α → Prop} {Q : β → Prop} {r : Result α}
    {g : α → MemM β} (hr : OkR P r) (hg : ∀ a, P a → MemFree m₀ Q (g a)) :
    MemFree m₀ Q (StateT.lift r >>= g) :=
  memFree_bind (memFree_lift hr) hg

theorem access_congr {m₀ m : Mem} (h : UpToReads m₀ m) (p : Zig.Ptr) (n al : Nat) :
    m.access p n al = m₀.access p n al := by
  unfold Mem.access; rw [h.blocks, h.current]

theorem loadBytes_illegal {m : Mem} {p : Zig.Ptr} {n al : Nat} {kind : AccessKind}
    (h : m.access p n al = throw .illegal) :
    (Zig.loadBytes p n al kind).run m = throw .illegal := by
  simp [Zig.loadBytes, StateT.run_bind, h]

/-- A read through a pointer into a `const` global block: the block's bytes, nothing recorded. -/
theorem memFree_loadBytes {m₀ : Mem} {R : Zig.Ptr → Prop} {p : Zig.Ptr} (hp : RoPtr m₀ R p)
    (n al : Nat) : MemFree m₀ (BytesIn R) (Zig.loadBytes p n al) := by
  refine ⟨(m₀.access p n al) >>= fun (_, blk, o) => pure (blk.bytes.extract o (o + n)), ?_, ?_⟩
  · intro bs hbs
    obtain ⟨⟨b, blk, o⟩, hacc, hbs⟩ := Result.bind_ok hbs
    cases hbs
    obtain ⟨hpb, hblk, -⟩ := Zig.access_eq (ExceptT.ext hacc)
    obtain ⟨blk', hblk', -, hin⟩ := hp b hpb
    rw [hblk] at hblk'; cases hblk'
    exact hin.extract _ _
  · intro m hm
    rcases Zig.access_cases m₀ p n al with h | ⟨b, blk, o, h⟩
    · rw [loadBytes_illegal ((access_congr hm p n al).trans h), h]; rfl
    · obtain ⟨hpb, hblk, -⟩ := Zig.access_eq h
      obtain ⟨blk', hblk', hK, -⟩ := hp b hpb
      rw [hblk] at hblk'; cases hblk'
      rw [Zig.loadBytes_const ((access_congr hm p n al).trans h) hK, h]; rfl

/-- A write through a pointer into a `const` global block is illegal behaviour
(`Zig.Mem.accessW`), before it changes anything. -/
theorem memFree_storeBytes {m₀ : Mem} {R : Zig.Ptr → Prop} {p : Zig.Ptr} (hp : RoPtr m₀ R p)
    (al : Nat) (bs : Array Zig.Byte) (kind : AccessKind) {P : Unit → Prop} :
    MemFree m₀ P (Zig.storeBytes p al bs kind) := by
  refine ⟨(m₀.access p bs.size al) >>= fun _ => throw .illegal, fun a ha => ?_, fun m hm => ?_⟩
  · obtain ⟨_, _, h⟩ := Result.bind_ok ha; cases h
  · have h' := access_congr hm p bs.size al
    rcases Zig.access_cases m₀ p bs.size al with h | ⟨b, blk, o, h⟩
    · simp [Zig.storeBytes, StateT.run_bind, Mem.accessW, h', h]
    · obtain ⟨hpb, hblk, -⟩ := Zig.access_eq h
      obtain ⟨blk', hblk', hK, -⟩ := hp b hpb
      rw [hblk] at hblk'; cases hblk'
      simp [Zig.storeBytes, StateT.run_bind, Mem.accessW, h', h, hK]

/-- `Zig.decodeLoad` of bytes whose pointer bytes have `R`. -/
theorem decodeLoad_in {α : Type} [Zig.Enc α] {R : Zig.Ptr → Prop} {P : α → Prop}
    (hd : ∀ bs a, BytesIn R bs → (Zig.Enc.decode bs : Result α).run = some (.ok a) → P a)
    (blocks : Array Zig.Block) {bs : Array Zig.Byte} (hbs : BytesIn R bs) :
    OkR P (Zig.decodeLoad blocks bs) := decodeLoad_decodes hd blocks hbs

theorem memFree_load {α : Type} [Zig.Enc α] {m₀ : Mem} {R : Zig.Ptr → Prop} {P : α → Prop}
    {p : Zig.Ptr} (hp : RoPtr m₀ R p) (al : Nat)
    (hd : ∀ bs a, BytesIn R bs → (Zig.Enc.decode bs : Result α).run = some (.ok a) → P a) :
    MemFree m₀ P (Zig.load α al p) := by
  unfold Zig.load
  refine memFree_bind (memFree_loadBytes hp _ _) fun bs hbs => ?_
  refine ⟨Zig.decodeLoad m₀.blocks bs, decodeLoad_in hd _ hbs, fun m hm => ?_⟩
  simp [StateT.run_bind, hm.blocks]

theorem memFree_loadBits {α : Type} {n : Nat} [Zig.Packed α n] {m₀ : Mem} {R : Zig.Ptr → Prop}
    {P : α → Prop} {p : Zig.Ptr} (hp : RoPtr m₀ R p) (r : BitRule) (o : Zig.ByteOrder) (host al off : Nat)
    (hP : ∀ b, P (Zig.Packed.ofBits b)) : MemFree m₀ P (r.load o α host al off p) := by
  obtain ⟨get, h⟩ := r.load_eq o α host al off p
  rw [h]
  unfold readPart
  refine memFree_bind (memFree_loadBytes hp _ _) fun bs _ => ?_
  split
  · refine memFree_lift fun a ha => ?_
    unfold Zig.Packed.ofBits? at ha
    split at ha
    · cases ha; exact hP _
    · cases ha
  · exact memFree_throw _

theorem memFree_optIsSome {α : Type} [Zig.Enc α] {m₀ : Mem} {R : Zig.Ptr → Prop} {p : Zig.Ptr}
    (hp : RoPtr m₀ R p) : MemFree m₀ (fun _ => True) (Zig.optIsSome α p) := by
  unfold Zig.optIsSome
  refine memFree_bind (memFree_loadBytes (hp.add _) _ _) fun bs _ => ?_
  split
  · split
    · exact memFree_pure trivial
    · split
      · exact memFree_pure trivial
      · exact memFree_throw _
  · exact memFree_throw _

theorem memFree_ptrAddr {m₀ : Mem} (p : Zig.Ptr) : MemFree m₀ (fun _ => True) (Zig.ptrAddr p) := by
  refine ⟨match Zig.addrIn m₀.blocks p with | some v => pure v | none => throw p.addrError,
    fun _ _ => trivial, fun m hm => ?_⟩
  rw [Zig.ptrAddr_run_addrIn, hm.blocks]; cases Zig.addrIn m₀.blocks p <;> rfl

/-- Pointer formation reads the blocks' bounds only (`Zig.Mem.inBounds`). -/
theorem memFree_ptrProject {m₀ : Mem} (p : Zig.Ptr) (proj : Zig.Ptr → Zig.Ptr) :
    MemFree m₀ (fun q => q = proj p ∨ q = p) (Zig.ptrProject p proj) := by
  refine ⟨if proj p = p ∨ ((proj p).block = p.block ∧ m₀.inBounds p = true ∧
      m₀.inBounds (proj p) = true) then pure (proj p) else if p.isUndef then pure p
      else throw .illegal, fun q hq => ?_, fun m hm => ?_⟩
  · split at hq
    · cases hq; exact .inl rfl
    · split at hq
      · cases hq; exact .inr rfl
      · cases hq
  · have hb : ∀ q, m.inBounds q = m₀.inBounds q := fun q => by unfold Mem.inBounds; rw [hm.blocks]
    simp only [Zig.ptrProject, StateT.run, hb]
    split
    · rfl
    · split <;> rfl

/-- A pointer that formation gives from one into a block of `f`'s globals is one too. -/
theorem memFree_ptrProject_in {m₀ : Mem} {f : Func} {p : Zig.Ptr} (hp : InGlobals f p)
    (proj : Zig.Ptr → Zig.Ptr) (hb : ∀ q, (proj q).block = q.block) :
    MemFree m₀ (fun q => Value.PtrsIn (InGlobals f) (.ptr q)) (Zig.ptrProject p proj) :=
  memFree_mono (memFree_ptrProject p proj) fun q hq b hqb => by
    rcases hq with rfl | rfl
    · rw [hb] at hqb; exact hp b hqb
    · exact hp b hqb

theorem memFree_ptrIsNull {m₀ : Mem} (p : Zig.Ptr) : MemFree m₀ (fun _ => True) (Zig.ptrIsNull p) :=
  memFree_bind (memFree_ptrAddr p) fun _ _ => memFree_pure trivial

theorem memFree_ptrRequireNonNull {m₀ : Mem} {P : Zig.Ptr → Prop} {p : Zig.Ptr} (hp : P p) :
    MemFree m₀ P (Zig.ptrRequireNonNull p) := by
  unfold Zig.ptrRequireNonNull
  split
  · exact memFree_pure hp
  refine memFree_bind (memFree_ptrIsNull p) fun _ _ => ?_
  split
  · exact memFree_throw _
  · exact memFree_pure hp

theorem memFree_ptrToOptional {m₀ : Mem} {P : Zig.Ptr → Prop} {p : Zig.Ptr} (hp : P p) :
    MemFree m₀ (fun o => ∀ r, o = some r → P r) (Zig.ptrToOptional p) := by
  have hs : ∀ r, some p = some r → P r := fun r h => by cases h; exact hp
  unfold Zig.ptrToOptional
  split
  · exact memFree_pure hs
  refine memFree_bind (memFree_ptrIsNull p) fun _ _ => ?_
  split
  · exact memFree_pure fun _ h => nomatch h
  · exact memFree_pure hs

/-- A pointer with its address unchanged (`sameAddr`) is the pointer. -/
theorem memFree_sameAddr {m₀ : Mem} {P : Zig.Ptr → Prop} {p : Zig.Ptr} (hp : P p) (f : Func)
    (t rt : TyId) : MemFree m₀ P (sameAddr f t rt p) := by
  unfold sameAddr
  split
  · exact memFree_ptrRequireNonNull hp
  · exact memFree_pure hp

theorem memFree_projectTo {m₀ : Mem} {f : Func} {p : Zig.Ptr} (hp : InGlobals f p) (t rt : TyId)
    (proj : Zig.Ptr → Zig.Ptr) (hb : ∀ q, (proj q).block = q.block) :
    MemFree m₀ (fun q => Value.PtrsIn (InGlobals f) (.ptr q)) (projectTo f t rt p proj) := by
  unfold projectTo
  split
  · unfold Zig.ptrProjectNonnull
    split
    · exact memFree_pure hp
    refine memFree_bind (memFree_ptrIsNull p) fun _ _ => ?_
    split
    · exact memFree_throw _
    · exact memFree_ptrProject_in hp proj hb
  · exact memFree_ptrProject_in hp proj hb

/-- An item of a pointer is in its block (`itemPtr`). -/
theorem itemPtr_block (f : Func) (t : TyId) (sub : Bool) (size : Nat) (k : BitVec 64) (p : Zig.Ptr) :
    (itemPtr f t sub size k p).block = p.block := by
  unfold itemPtr; repeat' split
  all_goals rfl

theorem memFree_checkParent {m₀ : Mem} (size al : Nat) (q : Zig.Ptr) :
    MemFree m₀ (fun _ => True) (Zig.checkParent size al q) := by
  refine ⟨(m₀.access q size al) >>= fun _ => pure (), fun _ _ => trivial, fun m hm => ?_⟩
  have h' := access_congr hm q size al
  rcases Zig.access_cases m₀ q size al with h | ⟨b, blk, o, h⟩ <;>
    simp [Zig.checkParent, StateT.run_bind, h', h]

theorem memFree_checkBound {m₀ : Mem} (f : Func) (t : TyId) (k : BitVec 64) :
    MemFree m₀ (fun _ => True) (checkBound f t k) := by
  unfold checkBound
  split
  · split
    · unfold Zig.checkSentinelIndex; split
      · exact memFree_pure trivial
      · exact memFree_throw _
    · unfold Zig.checkIndex; split
      · exact memFree_pure trivial
      · exact memFree_throw _
  · exact memFree_pure trivial

theorem memFree_checkCount {m₀ : Mem} (f : Func) (t : TyId) (k : BitVec 64) :
    MemFree m₀ (fun _ => True) (checkCount f t k) := by
  unfold checkCount
  split
  · exact memFree_checkBound f t k
  · exact memFree_bind (memFree_checkBound f t k) fun _ _ => memFree_lift okR_stuck

/-- `aggregate_init`: an aggregate of operands and of its type's sentinel has their pointers. -/
theorem ofList_mapM_ptrsIn {f : Func} {V : InstId → Option (Array Value)} {args : List Value}
    {env : Env} (h : EnvOk f V args env) (l : List Val) (t : TyId) :
    OkR (·.PtrsIn (InGlobals f))
      (do pure (.ofList ((← l.mapM (operand f env)) ++ (sentinelValue? f t).toList)) :
        Result Value) := by
  intro r hr
  obtain ⟨vs, hvs, hr⟩ := Result.bind_ok hr
  cases hr
  exact (ptrsIn_partWise _).ofList_sentinel f t vs
    (Result.mapM_ok _ _ vs hvs fun a _ => operand_ptrsIn h a)

/-- A cast to an enum gives its tag, an integer. -/
theorem enumCast_ptrsIn {R : Zig.Ptr → Prop} (f : Func) (t : TyId) (safe : Bool) (v : Int) :
    OkR (·.PtrsIn R) (enumCast f t safe v) := by
  intro w hw
  unfold enumCast at hw
  repeat' split at hw
  all_goals try simp only [Zig.enumOf] at hw
  all_goals first | (cases hw; trivial) | cases hw

/-- A cast to an optional pointer or slice wraps the operand: its pointers stay. -/
theorem optCast_ptrsIn {R : Zig.Ptr → Prop} (f : Func) (t s : TyId) {v : Value} (hv : v.PtrsIn R) :
    OkR (·.PtrsIn R) (optCast f t s v) := by
  intro w hw
  unfold optCast at hw
  repeat' split at hw
  all_goals (cases hw <;> simp_all [Value.PtrsIn])

/-- A cast of errors keeps the value or makes an integer or an error: no new pointer. -/
theorem errCast_ptrsIn {R : Zig.Ptr → Prop} (f : Func) (c : ErrCast) (s t : TyId) {v : Value}
    (hv : v.PtrsIn R) : OkR (·.PtrsIn R) (errCast f c s t v) := by
  unfold errCast
  split
  · split
    · exact okR_pure hv
    · exact okR_throw
  · exact okR_bind fun _ => okR_pure trivial
  · refine okR_bind fun _ => okR_bind fun _ => ?_
    split
    · exact okR_pure trivial
    · exact okR_throw
  · exact okR_stuck

theorem rawFieldVal_ptrsIn {R : Zig.Ptr → Prop} (h0 : R Zig.Ptr.null) (f : Func) (t : TyId) (idx : Nat)
    {w : Value} (hw : w.PtrsIn R) : OkR (·.PtrsIn R) (rawFieldVal f t idx w) := by
  cases w
  case bytes bs =>
    exact (ptrsIn_partWise R).rawFieldVal_ok (R := R) h0 (fun _ hp => hp) (fun _ _ => trivial)
      (fun _ _ h => h.ofArray _) f t idx bs hw
  all_goals (unfold rawFieldVal; split <;> first | exact okR_stuck | contradiction)

theorem fieldVal_ptrsIn {R : Zig.Ptr → Prop} (h0 : R Zig.Ptr.null) (f : Func) (t : TyId) (idx : Nat)
    {w : Value} (hw : w.PtrsIn R) : OkR (·.PtrsIn R) (fieldVal f t idx w) := by
  unfold fieldVal
  split
  · exact fun r hr => (ptrsIn_partWise R).field _ _ hw r hr
  · split
    · exact (ptrsIn_partWise R).unionField _ _ _ _ hw
    · exact rawFieldVal_ptrsIn h0 _ _ _ hw

/-- A representation cast decodes the bytes of its operand: its pointers are the operand's. -/
theorem reprCast_ptrsIn {R : Zig.Ptr → Prop} (h0 : R Zig.Ptr.null) (f : Func) (s t : TyId) {v : Value}
    (hv : v.PtrsIn R) : OkR (·.PtrsIn R) (reprCast f s t v) :=
  (ptrsIn_partWise R).reprCast_ok (R := R) h0 (fun _ hp => hp) (fun _ _ => trivial)
    (fun _ _ h => h.ofArray _) f s t fun e he n => by
      unfold reprEnc? at he
      split at he
      · exact (encIn_reprEncOf _ _ _ _ he v hv).padTo n
      · cases he

theorem rawInit_okR {R : Zig.Ptr → Prop} (f : Func) (t : TyId) (idx : Nat)
    {v : Value} (hv : v.PtrsIn R) : OkR (·.PtrsIn R) (rawInit f t idx v) :=
  fun r hr => rawInit_ptrsIn f t idx v r hv hr

theorem carriedPart_ptrsIn {f : Func} {V : InstId → Option (Array Value)} {args : List Value} {env : Env}
    (h : EnvOk f V args env) (rt : TyId) (ot : Option TyId) (a : Val) (p : CarriedPart) :
    OkR (·.PtrsIn (InGlobals f)) (carriedPart f rt ot (operand f env a) p) :=
  (ptrsIn_inBytes (.null _)).carriedPart (operand_ptrsIn h a)

theorem carriedMade_ptrsIn {f : Func} {V : InstId → Option (Array Value)} {args : List Value} {env : Env}
    (h : EnvOk f V args env) (rt : TyId) (m : CarriedMade) (exact : Bool) (l : List Val) :
    OkR (·.PtrsIn (InGlobals f)) (carriedMade f rt m (l.mapM (carriedOperand f env exact))) :=
  carriedMade_in fun _ hl => Result.mapM_ok _ _ _ hl fun v _ =>
    (ptrsIn_partWise _).carriedOperand (operand_ptrsIn h v)

set_option maxHeartbeats 400000 in
theorem evalPure_ptrsIn {f : Func} {V : InstId → Option (Array Value)} {args : List Value} {env : Env}
    (h : EnvOk f V args env) (i : Inst) : OkR (·.PtrsIn (InGlobals f)) (evalPure f env i) := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [evalPure] <;> (try unfold intBin) <;>
  repeat' (first
    | exact okR_stuck
    | exact okR_throw
    | exact enumCast_ptrsIn _ _ _ _
    | exact (ptrsIn_partWise _).packedBitCast_ok (by assumption) _
    | exact optCast_ptrsIn _ _ _ (by assumption)
    | exact errCast_ptrsIn _ _ _ _ (by assumption)
    | (with_reducible exact operand_ptrsIn h _)
    | (with_reducible exact reprCast_ptrsIn (.null _) _ _ _ ‹_›)
    | (with_reducible exact rawFieldVal_ptrsIn (.null _) _ _ _ ‹_›)
    | (with_reducible exact rawInit_okR _ _ _ ‹_›)
    | (with_reducible exact carriedPart_ptrsIn h _ _ _ _)
    | (with_reducible exact carriedMade_ptrsIn h _ _ _ _)
    | ((with_reducible apply okR_pure); first | trivial | (simp only [Value.PtrsIn]; assumption))
    | (refine okR_bind' (operand_ptrsIn h _) fun _ _ => ?_)
    | exact ofList_mapM_ptrsIn h _ _
    | ((with_reducible apply okR_bind); intro _)
    | (exact optGet_ok ‹_›)
    | (exact errGet_ok ‹_›)
    | exact errGetErr_ok
    | exact errWrap_ok
    | (exact (ptrsIn_partWise _).field _ _ ‹_›)
    | (exact (ptrsIn_partWise _).item _ _ ‹_›)
    | (exact (ptrsIn_partWise _).laneCast_ok ‹_›)
    -- Tagged unions last: their unifications are the costly ones on the other arms' goals.
    | ((with_reducible apply okR_pure); exact (ptrsIn_partWise _).pair ((ptrsIn_partWise _).unionTagVal ‹_›) ‹_›)
    | (exact (ptrsIn_partWise _).unionField _ _ _ _ ‹_›)
    | split)

/-- `evalLanes`' value keeps pointers in global blocks (`PartWise.evalLanes_ok`): a lane's environment holds
only lanes of the operands. -/
theorem evalLanes_ptrsIn {f : Func} {V : InstId → Option (Array Value)} {args : List Value} {env : Env}
    (h : EnvOk f V args env) (i : Inst) : OkR (·.PtrsIn (InGlobals f)) (evalLanes f env i) :=
  (ptrsIn_partWise _).evalLanes_ok (evalPure_ptrsIn h i) (fun v _ => operand_ptrsIn h v)
    fun E' hE' i' => evalPure_ptrsIn (V := fun _ => none) (args := []) ⟨hE', fun _ _ _ _ hV => (by cases hV)⟩ i'

/-! ### The memory steps of a read-only body

Through a pointer into a read-only global block (`GlobalsRo`): loads give the block's values,
whose pointers point into such blocks again (`decodes_encOf`, `decode_ptr_in`); stores are
illegal behaviour; addresses and bounds read only the blocks. -/

section RoSteps
variable {m₀ : Mem} {f : Func} (hg : GlobalsRo m₀ f) {q : Zig.Ptr} (hq : InGlobals f q)
include hg hq

theorem memFree_loadEnc (t : TyId) (al : Nat) :
    MemFree m₀ (·.PtrsIn (InGlobals f)) (loadEnc f t q al) := by
  unfold loadEnc
  split
  · rename_i e he
    unfold encFor at he
    repeat' split at he
    all_goals first
      | exact @memFree_load Value e _ _ _ _ (hg.roPtr hq) al
          ((ptrsIn_partWise _).decodes_encOf (InGlobals.null _) (fun _ hp => hp) (fun _ _ => trivial)
            (fun _ _ h => h.ofArray _) _ _ _ _ he)
      | cases he
  · unfold loadCarried
    split
    · rename_i u hu
      have hfree := (Bool.and_eq_true_iff.1 (Option.filter_eq_some_iff.1 hu).2).2
      refine memFree_bind (P := BytesIn (InGlobals f)) ?_ fun _ hr => memFree_pure hr
      refine memFree_bind (memFree_loadBytes (hg.roPtr hq) _ _) fun bs hbs => ?_
      refine ⟨copyOf f.noBody (f.types.size + 1) u m₀.blocks bs,
        fun r hr => (ptrsIn_inBytes (.null _)).copy _ _ _ _ r hfree hbs hr, fun m hm => ?_⟩
      simp [StateT.run_bind, hm.blocks]
    · exact memFree_lift okR_stuck

theorem memFree_loadAs (t : TyId) (al : Nat) :
    MemFree m₀ (·.PtrsIn (InGlobals f)) (loadAs f t q al) := by
  unfold loadAs
  split
  · unfold loadInt
    split
    · rename_i e _
      exact memFree_bind (@memFree_load _ e _ _ (fun _ => True) _ (hg.roPtr hq) al
        fun _ _ _ _ => trivial) fun _ _ => memFree_pure trivial
    · exact memFree_lift okR_stuck
  · have hb := fun e : Zig.Enc Bool => @memFree_load _ e _ _ (fun _ => True) _ (hg.roPtr hq) al
      fun _ _ _ _ => trivial
    unfold withBoolEnc
    split <;> exact memFree_bind (hb _) fun _ _ => memFree_pure trivial
  · split
    · exact withPtrEnc_ind (motive := MemFree m₀ _) (memFree_lift okR_stuck) fun w =>
        memFree_bind (@memFree_load Zig.Ptr (Zig.ptrEnc w) _ _ (InGlobals f) _ (hg.roPtr hq) al
          fun _ _ hbs hd => decode_ptr_in w hbs hd) fun _ hp => memFree_pure hp
    · exact memFree_loadEnc hg hq _ _
  · exact memFree_loadEnc hg hq _ _

theorem memFree_storeAs (env : Env) (al : Nat) (v : Val) (exact : Bool) :
    MemFree m₀ (fun _ => True) (storeAs f env q al v exact) := by
  have hs := fun (al : Nat) (bs : Array Zig.Byte) =>
    memFree_storeBytes (P := fun _ => True) (hg.roPtr hq) al bs .write
  have henc : ∀ t w, MemFree m₀ (fun _ => True) (storeEnc f t q al w) := by
    intro t w
    unfold storeEnc; split
    · split
      · split
        · exact hs _ _
        · exact memFree_lift okR_stuck
      · unfold storeCarried; split
        · exact hs _ _
        · exact memFree_lift okR_stuck
    · exact memFree_lift okR_stuck
  unfold storeAs
  split
  · split
    · unfold storeUndefInt; split
      · exact hs _ _
      · exact memFree_lift okR_stuck
    · unfold withBoolEnc; split <;> exact hs _ _
    · split
      · exact withPtrEnc_ind (motive := MemFree m₀ _) (memFree_lift okR_stuck) fun _ => hs _ _
      · unfold storeUndefEnc; split
        · exact hs _ _
        · exact memFree_lift okR_stuck
    · unfold storeUndefEnc; split
      · exact hs _ _
      · exact memFree_lift okR_stuck
  · split
    · unfold storeConst; split
      · exact hs _ _
      · exact memFree_lift okR_stuck
    refine memFree_liftBind (P := fun _ => True) (fun _ _ => trivial) fun w _ => ?_
    split
    · unfold storeInt; split
      · exact hs _ _
      · exact memFree_lift okR_stuck
    · unfold withBoolEnc; split <;> exact hs _ _
    · split
      · exact henc _ _
      · exact withPtrEnc_ind (motive := MemFree m₀ _) (memFree_lift okR_stuck) fun _ => hs _ _
    · exact henc _ _

theorem memFree_loadPlace {t : TyId} {pl : Place} (hpl : place? f t = some pl) (al : Nat) :
    MemFree m₀ (·.PtrsIn (InGlobals f)) (loadPlace f pl al q) := by
  cases pl with
  | bits r host off d =>
    exact @memFree_loadBits Value d.bits d.inst _ _ _ _ (hg.roPtr hq) _ _ _ _ _
      ((ptrsIn_partWise _).place_ofBits hpl)
  | cell t off => exact memFree_loadAs hg (hq.add _) _ _

theorem memFree_storePlace (env : Env) (pl : Place) (al : Nat) (v : Val) (exact : Bool) :
    MemFree m₀ (fun _ => True) (storePlace f env pl al q v exact) := by
  have hw : ∀ put size al, MemFree m₀ (fun _ => True) (writePart put size al q) := fun _ _ al =>
    memFree_bind (memFree_loadBytes (hg.roPtr hq) _ _) fun _ _ =>
      memFree_storeBytes (P := fun _ => True) (hg.roPtr hq) al _ .write
  unfold storePlace
  split
  · rename_i r host off d
    split
    · obtain ⟨put, h⟩ := r.storeUndef_eq (byteOrder f) d.bits host al off q
      rw [h]; exact hw _ _ _
    · refine memFree_liftBind (P := fun _ => True) (fun _ _ => trivial) fun x _ => ?_
      split
      · obtain ⟨put, h⟩ := @BitRule.store_eq r (byteOrder f) Value d.bits d.inst host al off q x
        rw [h]; exact hw _ _ _
      · exact memFree_lift okR_stuck
  · exact memFree_storeAs hg (hq.add _) _ _ _ _

theorem memFree_optIsSomeAt (o : TyId) (a : Nat) :
    MemFree m₀ (fun _ => True) (optIsSomeAt f o q a) := by
  unfold optIsSomeAt
  split
  · unfold Zig.optionalErrorIsSomeW
    exact memFree_bind (memFree_loadBytes (hg.roPtr hq) _ _) fun _ _ =>
      memFree_liftBind (P := fun _ => True) (fun _ _ => trivial) fun _ _ => memFree_pure trivial
  · split
    · split
      · exact memFree_optIsSome (hg.roPtr hq)
      · split
        · exact memFree_bind (memFree_loadEnc hg hq _ _) fun w _ => memFree_lift fun _ _ => trivial
        · exact memFree_lift okR_stuck
    · split
      · refine memFree_bind (memFree_loadEnc hg hq _ _) fun w _ => ?_
        exact memFree_lift fun _ _ => trivial
      · exact memFree_lift okR_stuck

theorem memFree_optSetSomeAt (o : TyId) {same : MemM Zig.Ptr} (hs : MemFree m₀ (InGlobals f) same) :
    MemFree m₀ (InGlobals f) (optSetSomeAt f o q same) := by
  unfold optSetSomeAt
  split
  · exact hs
  · split
    · split
      · unfold Zig.optSetSome
        exact memFree_bind (memFree_storeBytes ((hg.roPtr hq).add _) _ _ _ (P := fun _ => False))
          fun _ h => h.elim
      · split
        · exact hs
        · exact memFree_lift okR_stuck
    · split
      · exact hs
      · exact memFree_lift okR_stuck

/-- Reading an error union's code: the common first step of `is_err_ptr`, the error unwrap and
`try_ptr`. -/
theorem memFree_errCodeBytes (b : Nat) (e : Zig.Enc Value) (a : Nat) :
    MemFree m₀ (fun _ => True) (do
      let (eo, _) := Zig.errUnionOffsetsW b e.size e.align
      Zig.errOfBytesW b (← Zig.loadBytes (q.add eo) (Zig.errCodeSize b)
        (Nat.min a (Zig.errCodeAlign b)))) :=
  memFree_bind (memFree_loadBytes ((hg.roPtr hq).add _) _ _) fun _ _ =>
    memFree_lift fun _ _ => trivial

theorem memFree_errIsErrAt (u : TyId) (a : Nat) :
    MemFree m₀ (fun _ => True) (errIsErrAt f u q a) := by
  unfold errIsErrAt
  split
  · unfold Zig.finiteErrIsErrAtW
    refine memFree_bind (memFree_errCodeBytes hg hq _ _ a) fun o _ => ?_
    split
    · exact memFree_liftBind (P := fun _ => True) (fun _ _ => trivial) fun _ _ => memFree_pure trivial
    · exact memFree_pure trivial
  · unfold Zig.errIsErrAtW
    exact memFree_bind (memFree_errCodeBytes hg hq _ _ a) fun _ _ => memFree_pure trivial
  · exact memFree_lift okR_stuck

theorem memFree_errCodeAt (u : TyId) (a : Nat) :
    MemFree m₀ (·.PtrsIn (InGlobals f)) (errCodeAt f u q a) := by
  have hcode : ∀ b (e : Zig.Enc Value),
      MemFree m₀ (fun _ => True) (@Zig.errCodeAtW b Value e a q) := by
    intro b e
    unfold Zig.errCodeAtW
    refine memFree_bind (memFree_errCodeBytes hg hq _ _ a) fun o _ => ?_
    split
    · exact memFree_pure trivial
    · exact memFree_throw _
  unfold errCodeAt
  split
  · unfold Zig.finiteErrCodeAtW
    exact memFree_bind (memFree_bind (hcode _ _) fun _ _ =>
      memFree_lift (P := fun _ => True) fun _ _ => trivial) fun _ _ => memFree_pure trivial
  · exact memFree_bind (hcode _ _) fun _ _ => memFree_pure trivial
  · exact memFree_lift okR_stuck

theorem memFree_errPayloadAt (t rt u : TyId) (set : Bool) (a : Nat) :
    MemFree m₀ (InGlobals f) (errPayloadAt f t rt u set q a) := by
  unfold errPayloadAt
  split
  · split
    · unfold Zig.errSetOkW
      exact memFree_bind (memFree_storeBytes ((hg.roPtr hq).add _) _ _ _ (P := fun _ => False))
        fun _ h => h.elim
    · exact memFree_projectTo hq _ _ _ fun _ => rfl
  · exact memFree_lift okR_stuck

theorem memFree_tryPayloadAt (u : TyId) (a : Nat) :
    MemFree m₀ (·.PtrsIn (InGlobals f)) (tryPayloadAt f u q a) := by
  have htry : ∀ b (e : Zig.Enc Value), MemFree m₀ (fun r => ∀ p, r = .ok p → InGlobals f p)
      (@Zig.tryPayloadPtrW b Value e a q) := by
    intro b e
    unfold Zig.tryPayloadPtrW
    refine memFree_bind (memFree_errCodeBytes hg hq _ _ a) fun o _ => ?_
    split
    · exact memFree_pure fun _ h => by cases h
    · rw [← bind_pure_comp]
      exact memFree_bind (memFree_ptrProject_in hq _ fun _ => rfl) fun r hr =>
        memFree_pure fun _ h => by cases h; exact hr
  have hrun : ∀ x : MemM (Except Zig.ErrName Zig.Ptr),
      MemFree m₀ (fun r => ∀ p, r = .ok p → InGlobals f p) x →
      MemFree m₀ (·.PtrsIn (InGlobals f)) (do
        match ← x with
        | .ok r => pure (Value.errOk (.ptr r))
        | .error n => pure (.errErr n)) := by
    intro x hx
    refine memFree_bind hx fun r hr => ?_
    cases r with
    | ok p => exact memFree_pure (hr p rfl)
    | error n => exact memFree_pure trivial
  unfold tryPayloadAt
  split
  · refine hrun _ ?_
    unfold Zig.finiteTryPayloadPtrW
    refine memFree_bind (htry _ _) fun r hr => memFree_lift fun r' hr' => ?_
    unfold Zig.requireErrorUnion at hr'
    split at hr'
    · cases hr'; exact hr
    · split at hr' <;> cases hr'; exact hr
  · exact hrun _ (htry _ _)
  · exact memFree_lift okR_stuck

end RoSteps

theorem memFree_addrOf {m₀ : Mem} (p : Zig.Ptr) (w : PtrWidth) {R : Zig.Ptr → Prop} :
    MemFree m₀ (·.PtrsIn R) (addrOf p w) := by
  cases w
  · unfold addrOf Zig.ptrAddrOf
    refine memFree_bind (P := fun _ => True)
      (memFree_bind (Q := fun _ => True) (memFree_ptrAddr p) fun a _ => ?_) fun _ _ => memFree_pure trivial
    split
    · exact memFree_pure trivial
    · exact memFree_throw _
  · exact memFree_bind (memFree_ptrAddr p) fun _ _ => memFree_pure trivial

theorem memFree_checkParentOf {m₀ : Mem} (f : Func) (c : TyId) (r : Zig.Ptr) :
    MemFree m₀ (fun _ => True) (checkParentOf f c r) := by
  unfold checkParentOf
  split
  · exact memFree_pure trivial
  · exact memFree_checkParent _ _ _
  · exact memFree_lift okR_stuck

/-- A selector is the operand itself, and the address of no register. -/
theorem Value.selector_ok {v x : Value} (h : v.selector.run = some (.ok x)) : x = v ∧ x.noCell = true := by
  cases v
  case aggCons a t =>
    by_cases hc : (a.noCell && t.noCell) = true
    · simp only [Value.selector, hc, if_true] at h
      cases h
      exact ⟨rfl, by simpa only [Value.noCell] using hc⟩
    · simp only [Value.selector, hc, if_false] at h
      cases h
  all_goals first
    | (cases h; exact ⟨rfl, rfl⟩)
    | (cases h; done)

theorem selectorOf_ptrsIn {f : Func} {V : InstId → Option (Array Value)} {args : List Value} {env : Env}
    (h : EnvOk f V args env) (v : Val) : OkR (·.PtrsIn (InGlobals f)) (selectorOf f env v) := by
  intro x hx
  obtain ⟨w, hw, hx⟩ := Result.bind_ok hx
  rw [(Value.selector_ok hx).1]
  exact operand_ptrsIn h v w hw

/-- A pointer or optional pointer operand is null or a pointer into a read-only global block. -/
theorem optPtrOperand_in {f : Func} {V : InstId → Option (Array Value)} {args : List Value} {env : Env}
    (h : EnvOk f V args env) (v : Val) :
    OkR (fun qa : Option Zig.Ptr × Nat => ∀ p, qa.1 = some p → InGlobals f p)
      (optPtrOperand f env v) := by
  unfold optPtrOperand
  split
  · split
    · refine okR_bind' (castOperand_in h v) fun qa hqa => okR_pure ?_
      intro p hp; cases hp; exact hqa
    · split
      · intro r hr
        obtain ⟨w, hw, hm⟩ := Result.bind_ok hr
        have := operand_ptrsIn h v w hw
        revert hm; split <;> intro hm
        · cases hm; intro p hp; cases hp; exact this
        · cases hm; intro p hp; cases hp
        · cases hm
      · exact okR_stuck
  · exact okR_stuck

theorem memFree_ptrEqAddr {m₀ : Mem} (x y : Zig.Ptr) :
    MemFree m₀ (fun _ => True) (Zig.ptrEqAddr x y) :=
  memFree_bind (memFree_ptrAddr x) fun _ _ => memFree_bind (memFree_ptrAddr y) fun _ _ =>
    memFree_pure trivial

theorem memFree_mapM {α β : Type} {m₀ : Mem} {g : α → MemM β} (h : ∀ a, MemFree m₀ (fun _ => True) (g a)) :
    ∀ l : List α, MemFree m₀ (fun _ => True) (l.mapM g)
  | [] => by rw [List.mapM_nil]; exact memFree_pure trivial
  | a :: l => by
    rw [List.mapM_cons]
    exact memFree_bind (h a) fun _ _ => memFree_bind (memFree_mapM h l) fun _ _ => memFree_pure trivial

theorem memFree_caseHit {m₀ : Mem} (f : Func) (env : Env) (x : Value) (sc : SwitchCase) :
    MemFree m₀ (fun _ => True) (caseHit f env x sc) := by
  unfold caseHit
  split
  · exact memFree_lift fun _ _ => trivial
  · split
    · refine memFree_bind (P := fun _ => True) (memFree_mapM (fun _ => ?_) _) fun _ _ => memFree_pure trivial
      exact memFree_liftBind (P := fun _ => True) (fun _ _ => trivial) fun _ _ => memFree_ptrEqAddr _ _
    · exact memFree_lift okR_stuck
  · split
    · exact memFree_lift fun _ _ => trivial
    · exact memFree_lift okR_stuck

theorem memFree_optPtrEqAddr {m₀ : Mem} (x y : Option Zig.Ptr) :
    MemFree m₀ (fun _ => True) (Zig.optPtrEqAddr x y) := by
  cases x <;> cases y <;> first
    | exact memFree_pure trivial
    | exact memFree_ptrEqAddr _ _
    | exact memFree_liftBind (P := fun _ => True) (fun _ _ => trivial) fun _ _ => memFree_pure trivial

theorem memFree_checkAlign {m₀ : Mem} (b : Nat) (p : Zig.Ptr) :
    MemFree m₀ (fun _ => True) (Zig.checkAlign b p) := by
  unfold Zig.checkAlign
  split
  · exact memFree_pure trivial
  refine memFree_bind (memFree_ptrAddr p) fun _ _ => ?_
  split
  · exact memFree_throw _
  · exact memFree_pure trivial

/-- A cast to a slice of a stricter alignment keeps the slice. -/
theorem memFree_sliceCast {m₀ : Mem} {R : Zig.Ptr → Prop} (f : Func) (t : TyId) (b : Nat) {v : Value}
    (hv : v.PtrsIn R) : MemFree m₀ (·.PtrsIn R) (sliceCast f t b v) := by
  unfold sliceCast
  split
  · refine memFree_bind (memFree_checkAlign _ _) fun _ _ => memFree_pure ?_
    split <;> exact hv
  · exact memFree_bind (memFree_checkAlign _ _) fun _ _ => memFree_pure hv
  · exact memFree_pure trivial
  · exact memFree_lift okR_stuck

/-- A cast with a nullable or optional pointer on one side keeps the pointer, or makes it address zero. -/
theorem memFree_nullConv {m₀ : Mem} {f : Func} {q : Option Zig.Ptr}
    (hq : ∀ p, q = some p → InGlobals f p) (c : NullCast) :
    MemFree m₀ (·.PtrsIn (InGlobals f)) (nullConv c q) := by
  cases c <;> cases q <;> simp only [nullConv]
  · exact memFree_pure (InGlobals.null f)
  · exact memFree_pure (hq _ rfl)
  · exact memFree_lift okR_stuck
  · exact memFree_bind (memFree_ptrRequireNonNull (hq _ rfl)) fun _ hr => memFree_pure hr
  · exact memFree_lift okR_stuck
  · refine memFree_bind (memFree_ptrToOptional (hq _ rfl)) fun o ho => ?_
    cases o with
    | none => exact memFree_pure trivial
    | some r => exact memFree_pure (ho r rfl)
  · exact memFree_liftBind (P := fun _ => False) (fun _ h => by cases h) fun _ h => h.elim
  · exact memFree_pure (hq _ rfl)
  · exact memFree_pure trivial
  · exact memFree_pure (hq _ rfl)
  · rename_i w
    cases w <;> exact memFree_bind (P := fun _ => True) (memFree_pure trivial) fun _ _ => memFree_pure trivial
  · rename_i w p
    cases w
    · exact memFree_addrOf p .w32
    · exact memFree_addrOf p .w64

theorem memFree_nullCast {m₀ : Mem} {f : Func} {q : Option Zig.Ptr}
    (hq : ∀ p, q = some p → InGlobals f p) (c : NullCast) (a b : Nat) :
    MemFree m₀ (·.PtrsIn (InGlobals f)) (nullCast c a b q) := by
  unfold nullCast
  split
  · refine memFree_bind (P := fun _ => True) ?_ fun _ _ => memFree_nullConv hq c
    cases q with
    | none => exact memFree_pure trivial
    | some p => exact memFree_checkAlign b p
  · exact memFree_nullConv hq c

/-- A pointer to a lane is the pointer to the vector. -/
theorem memFree_lanePtrAt {m₀ : Mem} {f : Func} {V : InstId → Option (Array Value)} {args : List Value}
    {env : Env} (h : EnvOk f V args env) (p : Val) (rt : TyId) (idx : Val) :
    MemFree m₀ (·.PtrsIn (InGlobals f)) (lanePtrAt f env p rt idx) := by
  unfold lanePtrAt
  split
  · split
    · exact memFree_liftBind (ptrOperand_in h _) fun _ hq => memFree_pure hq
    · exact memFree_lift okR_stuck
  · refine memFree_liftBind (P := fun _ => True) (fun _ _ => trivial) fun _ _ =>
      memFree_liftBind (ptrOperand_in h _) fun _ hq =>
        memFree_bind (memFree_checkBound _ _ _) fun _ _ => memFree_pure hq
  · exact memFree_lift okR_stuck

/-- The slice operand `.inst k`: the slice that `k` holds, at its type's alignment. -/
theorem sliceOperand_ok (f : Func) (env : Env) (k : InstId) :
    OkR (fun p : Zig.Slice × Nat => ∃ t, env k = some (t, .slice p.1) ∧ ptrAlignOf f t = some p.2)
      (sliceOperand f env (.inst k)) := by
  intro p hp
  unfold sliceOperand at hp
  cases hk : env k with
  | none => simp only [operandTy, hk, Option.map_none] at hp; cases hp
  | some q =>
    obtain ⟨t, u⟩ := q
    simp only [operandTy, hk, Option.map_some, operand, pure_bind] at hp
    revert hp
    cases f.sliceTy t <;> cases hpa : ptrAlignOf f t <;> cases u <;> intro hp <;>
      (try cases hp)
    exact ⟨t, rfl, hpa⟩

/-- `evalMem` of an operation other than an item pointer, slice pointer, item read, bulk memory
or `bitcast` to a pointer reads only the blocks of `m₀` and keeps the memory, when every operand
pointer points into a read-only global block (`EnvOk`, `GlobalsRo`). -/
theorem evalMem_memFree {m₀ : Mem} {f : Func} {V : InstId → Option (Array Value)} {args : List Value}
    {env : Env} (hg : GlobalsRo m₀ f) (h : EnvOk f V args env) (i : Inst)
    (hop : match i.op with
      | .elemPtr .. | .slicePtr _ | .sliceFieldPtr false _ | .sliceElemVal .. | .memset .. | .memcpy .. | .tagName _ | .errorName _
        | .runtimeNavPtr _ | .retAddr | .libm .. | .fastBin .. | .fastUn .. | .asm .. => False
      | .bitcast .. => f.ptrTy i.ty = false ∧ f.volatileTy i.ty = false ∧ plainOptPtr f i.ty = false
      | _ => True) :
    MemFree m₀ (·.PtrsIn (InGlobals f)) (evalMem f env i) := by
  obtain ⟨id, ty, op⟩ := i
  have hpure := evalPure_ptrsIn h ⟨id, ty, op⟩
  have hlanes := evalLanes_ptrsIn h ⟨id, ty, op⟩
  have hidx : ∀ v, OkR (fun _ : BitVec 64 => True) (indexOperand f env v) := fun _ _ _ => trivial
  cases op <;> simp only at hop <;> simp only [evalMem]
  case load p =>
    split
    · rename_i pl hb
      obtain ⟨t, _, hpl⟩ := Option.bind_eq_some_iff.1 hb
      exact memFree_liftBind (fieldBaseOperand_in h _) fun ⟨q, a⟩ hq => memFree_loadPlace hg hq hpl _
    · exact memFree_liftBind (ptrOperand_in h _) fun ⟨q, a⟩ hq => memFree_loadAs hg hq _ _
  case store p v =>
    split
    · exact memFree_liftBind (fieldBaseOperand_in h _) fun ⟨q, a⟩ hq =>
        memFree_bind (memFree_storePlace hg hq _ _ _ _ _) fun _ _ => memFree_pure trivial
    · exact memFree_liftBind (ptrOperand_in h _) fun ⟨q, a⟩ hq =>
        memFree_bind (memFree_storeAs hg hq _ _ _ _) fun _ _ => memFree_pure trivial
  case vectorStoreElem p idx v =>
    refine memFree_liftBind (hidx _) fun k _ => memFree_liftBind (ptrOperand_in h _) fun ⟨q, a⟩ hq =>
      memFree_bind (memFree_checkBound _ _ _) fun _ _ => ?_
    split
    · exact memFree_bind (memFree_storePlace hg hq _ _ _ _ _) fun _ _ => memFree_pure trivial
    · exact memFree_lift okR_stuck
  case setUnionTag p tag =>
    refine memFree_liftBind (ptrOperand_in h _) fun ⟨q, a⟩ hq => ?_
    repeat' split
    all_goals first
      | exact memFree_lift okR_stuck
      | exact memFree_pure trivial
      | exact memFree_bind (memFree_storeAs hg (hq.add _) _ _ _ _) fun _ _ => memFree_pure trivial
  case isNullPtr isNull p =>
    refine memFree_liftBind (ptrOperand_in h _) fun ⟨q, a⟩ hq => ?_
    split
    · exact memFree_bind (memFree_optIsSomeAt hg hq _ _) fun _ _ => memFree_pure trivial
    · exact memFree_lift okR_stuck
  case optPayloadPtr set p =>
    refine memFree_liftBind (ptrOperand_in h _) fun ⟨q, a⟩ hq => ?_
    split
    · split
      · exact memFree_bind (memFree_optSetSomeAt hg hq _ (memFree_sameAddr hq _ _ _)) fun _ hr =>
          memFree_pure hr
      · split
        · exact memFree_bind (memFree_sameAddr hq _ _ _) fun _ hr => memFree_pure hr
        · exact memFree_lift okR_stuck
    · exact memFree_lift okR_stuck
  case isErrPtr isErr p =>
    refine memFree_liftBind (ptrOperand_in h _) fun ⟨q, a⟩ hq => ?_
    split
    · exact memFree_bind (memFree_errIsErrAt hg hq _ _) fun _ _ => memFree_pure trivial
    · exact memFree_lift okR_stuck
  case errCodePtr p =>
    refine memFree_liftBind (ptrOperand_in h _) fun ⟨q, a⟩ hq => ?_
    split
    · exact memFree_errCodeAt hg hq _ _
    · exact memFree_lift okR_stuck
  case errPayloadPtr set p =>
    refine memFree_liftBind (ptrOperand_in h _) fun ⟨q, a⟩ hq => ?_
    split
    · exact memFree_bind (memFree_errPayloadAt hg hq _ _ _ _ _) fun _ hr => memFree_pure hr
    · exact memFree_lift okR_stuck
  case tryPtr p _ =>
    refine memFree_liftBind (ptrOperand_in h _) fun ⟨q, a⟩ hq => ?_
    split
    · exact memFree_tryPayloadAt hg hq _ _
    · exact memFree_lift okR_stuck
  case fieldPtr base idx =>
    refine memFree_liftBind (operand_ptrsIn h _) fun w hw => ?_
    split
    · split
      · exact memFree_pure trivial
      · exact memFree_lift okR_stuck
    · split
      · simp only [Value.PtrsIn] at hw
        exact memFree_liftBind (okR_copyPart (fieldVal_ptrsIn (.null _) _ _ _ hw)) fun _ hv => memFree_pure hv
      · exact memFree_lift okR_stuck
    · refine memFree_liftBind (fieldBaseOperand_in h _) fun ⟨q, a⟩ hq => ?_
      split
      · exact memFree_bind (memFree_projectTo hq _ _ _ fun _ => rfl) fun _ hr => memFree_pure hr
      · unfold undefField
        split
        · exact memFree_lift (okR_pure hq)
        · exact memFree_lift okR_stuck
  case bitcast s a =>
    split
    · exact memFree_lanePtrAt h _ _ _
    split
    · next c b hc =>
      refine memFree_liftBind (optPtrOperand_in h _) fun ⟨q, a⟩ hq => ?_
      exact memFree_nullCast hq _ _ _
    · rw [if_neg (by simp [hop.1, hop.2.1])]
      split
      · split
        · split
          · exact memFree_liftBind (castOperand_in h _) fun _ _ => memFree_addrOf _ _
          · exact memFree_lift hpure
        · split
          · exact memFree_liftBind (operand_ptrsIn h _) fun _ hv => memFree_sliceCast _ _ _ hv
          · rw [if_neg (by simp [hop.2.2])]
            exact memFree_lift hpure
      · exact memFree_lift hpure
  case ptrAdd sub p n =>
    refine memFree_liftBind (ptrOperand_in h _) fun ⟨q, a⟩ hq => ?_
    refine memFree_liftBind (hidx _) fun k _ => ?_
    split
    · exact memFree_bind (memFree_projectTo hq _ _ _ (itemPtr_block _ _ _ _ _)) fun _ hr =>
        memFree_pure hr
    · exact memFree_lift okR_stuck
  case ptrElemVal p idx =>
    refine memFree_liftBind (ptrOperand_in h _) fun ⟨q, a⟩ hq => ?_
    refine memFree_liftBind (hidx _) fun k _ => ?_
    split
    · exact memFree_bind (memFree_checkCount _ _ _) fun _ _ =>
        memFree_loadAs hg (fun b hb => hq b (itemPtr_block _ _ _ _ _ q ▸ hb)) _ _
    · exact memFree_lift okR_stuck
  case sliceLen sv =>
    split
    · exact memFree_liftBind (P := fun _ => True) (fun _ _ => trivial) fun _ _ => memFree_pure trivial
    · split
      · exact memFree_liftBind (P := fun _ => True) (fun _ _ => trivial) fun _ _ => memFree_pure trivial
      · exact memFree_lift okR_stuck
  case fieldParentPtr fp idx =>
    refine memFree_liftBind (ptrOperand_in h _) fun ⟨q, a⟩ hq => ?_
    split
    · exact memFree_bind (memFree_projectTo hq _ _ _ fun _ => rfl) fun _ hr =>
        memFree_bind (memFree_checkParentOf _ _ _) fun _ _ => memFree_pure hr
    · exact memFree_lift okR_stuck
  case sliceFieldPtr len p =>
    cases len
    · exact hop.elim
    refine memFree_liftBind (operand_ptrsIn h _) fun w hw => ?_
    split
    · split
      · refine memFree_liftBind (P := Value.PtrsIn _) ?_ fun _ hv => memFree_pure hv
        show OkR _ (Value.lenAs f _ _)
        rcases lenAs_cases f _ _ with e | ⟨_, _, _, e⟩ <;> rw [e]
        · exact okR_stuck
        · exact okR_pure trivial
      · exact memFree_lift okR_stuck
    · refine memFree_liftBind (ptrOperand_in h _) fun ⟨q, a⟩ hq => ?_
      split
      · split
        · exact memFree_bind (memFree_projectTo hq _ _ _ fun _ => rfl) fun _ hr => memFree_pure hr
        · exact memFree_lift okR_stuck
      · exact memFree_lift okR_stuck
  case slice p len =>
    split
    · refine memFree_liftBind (optPtrOperand_in h _) fun ⟨o, _⟩ _ => ?_
      refine memFree_liftBind (hidx _) fun _ _ => ?_
      split
      · cases o <;> exact memFree_pure trivial
      · exact memFree_lift okR_stuck
    refine memFree_liftBind (ptrOperand_in h _) fun _ _ => ?_
    refine memFree_liftBind (hidx _) fun _ _ => ?_
    split
    · split
      · exact memFree_bind (memFree_ptrRequireNonNull (P := fun _ => True) trivial) fun _ _ =>
          memFree_pure trivial
      · exact memFree_pure trivial
    · exact memFree_lift okR_stuck
  case arrayToSlice p =>
    refine memFree_liftBind (ptrOperand_in h _) fun _ _ => ?_
    split
    · exact memFree_bind (memFree_sameAddr (P := fun _ => True) trivial _ _ _) fun _ _ =>
        memFree_pure trivial
    · exact memFree_lift okR_stuck
  case isNull a | isNonNull a =>
    split
    · exact memFree_liftBind (ptrOperand_in h _) fun _ _ =>
        memFree_bind (memFree_ptrIsNull _) fun _ _ => memFree_pure trivial
    · exact memFree_lift hlanes
  case optPayload a =>
    split
    · exact memFree_liftBind (ptrOperand_in h _) fun _ hq =>
        memFree_bind (memFree_ptrRequireNonNull hq) fun _ hr => memFree_pure hr
    · exact memFree_lift hlanes
  -- A comparison of pointers compares their addresses, which read only the blocks.
  case cmp op a b =>
    split
    · refine memFree_liftBind (P := fun _ => True) (fun _ _ => trivial) fun _ _ => ?_
      refine memFree_liftBind (P := fun _ => True) (fun _ _ => trivial) fun _ _ => ?_
      split
      · exact memFree_bind (memFree_optPtrEqAddr _ _) fun _ _ => memFree_pure trivial
      · exact memFree_bind (memFree_optPtrEqAddr _ _) fun _ _ => memFree_pure trivial
      · exact memFree_lift okR_stuck
    refine memFree_liftBind (operand_ptrsIn h a) fun w _ => ?_
    split
    · refine memFree_liftBind (P := fun _ => True) (fun _ _ => trivial) fun p _ => ?_
      refine memFree_liftBind (P := fun _ => True) (fun _ _ => trivial) fun q _ => ?_
      have hle : ∀ x y, MemFree m₀ (fun _ => True) (Zig.ptrLe x y) := fun x y =>
        memFree_bind (memFree_ptrAddr x) fun _ _ => memFree_bind (memFree_ptrAddr y) fun _ _ =>
          memFree_pure trivial
      have hlt : ∀ x y, MemFree m₀ (fun _ => True) (Zig.ptrLt x y) := fun x y =>
        memFree_bind (memFree_ptrAddr x) fun _ _ => memFree_bind (memFree_ptrAddr y) fun _ _ =>
          memFree_pure trivial
      split <;> first
        | exact memFree_bind (memFree_ptrEqAddr _ _) fun _ _ => memFree_pure trivial
        | exact memFree_bind (hlt _ _) fun _ _ => memFree_pure trivial
        | exact memFree_bind (hle _ _) fun _ _ => memFree_pure trivial
    · exact memFree_lift hlanes
  all_goals exact memFree_lift hlanes

theorem sim_stuck {le : Bool} {α : Type} {m₀ : Mem} {R : Zig.Ptr → Prop} {P : α → Prop} {x y : SM α}
    (hx : ∀ fr m, ((x.run fr).run m).run = none) (hy : ∀ fr, ((y.run fr).run m₀).run = none) :
    Sim le m₀ R P x y := by
  intro fr m _ _
  refine .inr ?_
  unfold RelR; rw [hx, hy]; trivial

theorem liftMem_lift_bind {α β : Type} (x : Result α) (g : α → MemM β) :
    (liftMem (StateT.lift x >>= g) : SM β) = liftR x >>= fun a => liftMem (g a) := by
  simp only [liftMem_memM, liftR_memM]
  apply StateT.ext; intro fr
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]

/-- The memory read of a viewed item against the view's item (`Holds`). -/
theorem sim_read {le : Bool} {m₀ : Mem} {R : Zig.Ptr → Prop} {x : MemM Value} {y : Result Value}
    (h : ∀ m, UpToReads m₀ m → RelR (fun (p : Value × Mem) v => p.1 = v ∧ UpToReads m₀ p.2) (x.run m) y)
    (hy : OkR (·.PtrsIn R) y) : Sim le m₀ R (·.PtrsIn R) (liftMem x) (liftR y) := by
  intro fr m hfr hm
  refine .inr ?_
  simp only [liftMem_memM, liftR_memM, StateT.run_lift, StateT.run_bind, StateT.run_pure]
  have hxy := h m hm
  unfold RelR at hxy ⊢
  rw [Result.run_bind', Result.run_bind', Result.run_bind']
  rcases hx : (x.run m).run with _ | (e | ⟨v, m'⟩) <;> rcases hyr : y.run with _ | (e' | w) <;>
    simp only [hx, hyr] at hxy ⊢
  · exact hxy
  · obtain ⟨rfl, hm'⟩ := hxy
    exact ⟨rfl, hy _ hyr, hfr, hm', rfl⟩

theorem FrOk.setCell {R : Zig.Ptr → Prop} {fr : Frame} (h : FrOk R fr) (k : InstId)
    (v : Option Value) (hv : ∀ w, v = some w → w.PtrsIn R) : FrOk R (fr.setCell k v) := by
  intro j w hj
  simp only [Frame.setCell_cells] at hj
  split at hj
  · exact hv w hj
  · exact h j w hj

/-- The instruction `id` is not viewed unless it is an `arg`. -/
theorem roInst_view {f : Func} {V : InstId → Option (Array Value)} {VT : InstId → TyId}
    {S : List ViewCall} {id : InstId}
    {ty : TyId} {op : Op} (h : roInst f V VT S ⟨id, ty, op⟩ = true) (hop : ∀ idx, op ≠ .arg idx) :
    V id = none := by
  unfold roInst at h
  cases hv : V id with
  | none => rfl
  | some items =>
    rw [hv] at h
    cases op <;> simp_all

/-- `roInst` of an instruction other than `alloc`, `elemPtr`, `slicePtr`, `slice_elem_val` and a
call, in `evalMem`'s terms. -/
theorem roInst_evalMem {f : Func} {V : InstId → Option (Array Value)} {VT : InstId → TyId}
    {S : List ViewCall} {i : Inst} (h : roInst f V VT S i = true) (hs : ∀ k idx, i.op ≠ .sliceElemVal (.inst k) idx) :
    match i.op with
    | .elemPtr .. | .slicePtr _ | .sliceFieldPtr false _ | .sliceElemVal .. | .memset .. | .memcpy ..
        | .tagName _ | .errorName _ | .runtimeNavPtr _ | .retAddr | .libm .. | .fastBin .. | .fastUn .. | .asm .. => False
    | .bitcast .. => f.ptrTy i.ty = false ∧ f.volatileTy i.ty = false ∧ plainOptPtr f i.ty = false
    | _ => True := by
  obtain ⟨id, ty, op⟩ := i
  unfold roInst at h
  cases op
  case sliceFieldPtr len p => cases len <;> simp_all
  all_goals simp_all

theorem part_ptrsIn {R : Zig.Ptr → Prop} : ∀ (path : List Nat) {v w : Value}, v.PtrsIn R →
    v.part path = some w → w.PtrsIn R
  | [], v, w, hv, h => by
    simp only [Value.part, Option.some.injEq] at h
    exact h ▸ hv
  | k :: path, v, w, hv, h => by
    unfold Value.part at h
    split at h
    · cases h; trivial
    · obtain ⟨u, hu, hw⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨vs, hvs, hk⟩ := Option.bind_eq_some_iff.1 hu
      exact part_ptrsIn path (items_ptrsIn hv hvs u (List.mem_of_getElem? hk)) hw

theorem setPart_ptrsIn {R : Zig.Ptr → Prop} {f : Func} {w : Value} (hw : w.PtrsIn R) :
    ∀ (path : List Nat) (t : TyId) {v r : Value}, v.PtrsIn R → Value.setPart f w path t v = some r →
      r.PtrsIn R
  | [], t, v, r, _, h => by
    simp only [Value.setPart, Option.some.injEq] at h
    exact h ▸ hw
  | k :: path, t, v, r, hv, h => by
    unfold Value.setPart at h
    obtain ⟨cs, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨vs, hvs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 h
    have hall : ∀ x ∈ vs, x.PtrsIn R := by
      split at hvs
      · cases hvs
        intro x hx
        rw [(List.mem_replicate.1 hx).2]
        trivial
      · exact items_ptrsIn hv hvs
    refine ((ptrsIn_partWise R).ofList _).2 fun x hx => ?_
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact hall x hx
    · exact setPart_ptrsIn hw path c (hall u (List.mem_of_getElem? hu)) hu'

theorem withUnits_ptrsIn {R : Zig.Ptr → Prop} (f : Func) : ∀ (n : Nat) (t : TyId) {v : Value}, v.PtrsIn R →
    (v.withUnits f n t).PtrsIn R
  | 0, _, _, hv => hv
  | n + 1, t, v, hv => by
    unfold Value.withUnits
    split
    · cases h : unitVal? f (n + 1) t with
      | none => trivial
      | some u => exact (ptrsIn_partWise R).unitVal_ok f _ _ _ h
    · split
      · rename_i cs vs _ hvs
        refine ((ptrsIn_partWise R).ofList _).2 fun x hx => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
        rw [List.getElem_zipWith]
        exact withUnits_ptrsIn f n _ (items_ptrsIn hv hvs _ (List.getElem_mem _))
      · exact hv

theorem cellRead_ok {R : Zig.Ptr → Prop} {fr : Frame} (h : FrOk R fr) (f : Func) (t : TyId) (k : InstId)
    (path : List Nat) : OkR (·.PtrsIn R) (cellRead f t (fr.cells k) path) := by
  have hc : ((fr.cells k).getD .undef).PtrsIn R := by
    cases hk : fr.cells k with
    | none => trivial
    | some w => exact h k w hk
  intro v hv
  unfold cellRead at hv
  split at hv
  · rename_i w hw
    have hw := part_ptrsIn path hc hw
    split at hv
    · cases hv; exact hw
    · split at hv
      · cases hv; exact withUnits_ptrsIn _ _ t hw
      · split at hv <;> cases hv
  · cases hv

theorem cellWrite_ok {R : Zig.Ptr → Prop} {fr : Frame} (h : FrOk R fr) (f : Func) (pt : TyId)
    (k : InstId) {x : Option Value} (hx : ∀ w, x = some w → w.PtrsIn R) (path : List Nat) :
    OkR (fun c : Option Value => ∀ w, c = some w → w.PtrsIn R) (cellWrite f pt (fr.cells k) x path) := by
  have undef : ∀ {o : Option Value}, (∀ w, o = some w → w.PtrsIn R) → (o.getD .undef).PtrsIn R := by
    intro o ho
    cases o with
    | none => trivial
    | some w => exact ho w rfl
  intro c hc w hw
  subst hw
  unfold cellWrite at hc
  split at hc
  · cases hc; exact hx w rfl
  · split at hc
    · rename_i v hv
      cases hc
      obtain ⟨t, _, hv⟩ := Option.bind_eq_some_iff.1 hv
      exact setPart_ptrsIn (undef hx) _ t (undef (h k)) hv
    · cases hc

theorem cellVal_ok {f : Func} {V : InstId → Option (Array Value)} {args : List Value} {env : Env}
    (h : EnvOk f V args env) (v : Val) :
    OkR (fun cv : Option Value => ∀ w, cv = some w → w.PtrsIn (InGlobals f)) (cellVal f env v) := by
  intro cv hcv w hw
  subst hw
  unfold cellVal at hcv
  split at hcv
  · cases hcv
  · have hb : (operand f env v >>= fun a => pure (some a)).run = some (.ok (some w)) := by
      rw [bind_pure_comp]; exact hcv
    obtain ⟨a, ha, hm⟩ := Result.bind_ok hb
    cases hm
    exact operand_ptrsIn h v _ ha

theorem refStore_ok {f : Func} {V : InstId → Option (Array Value)} {args : List Value} {env : Env}
    (h : EnvOk f V args env) (p v : Val) :
    OkR (·.PtrsIn (InGlobals f)) (refStore f env p v) := by
  intro w hw
  unfold refStore at hw
  split at hw
  · obtain ⟨a, ha, hw⟩ := Result.bind_ok hw
    split at hw
    · cases hw; exact (operand_ptrsIn h v _ ha :)
    · cases hw
  · cases hw

/-- A read-only copy's address that gets its value: it is no viewed slice. -/
theorem EnvOk.hold {m₀ : Mem} {f : Func} {V : InstId → Option (Array Value)} {VT : InstId → TyId}
    {args : List Value} {env : Env} (h : EnvOk f V args env) (hargs : ArgsView m₀ f V VT args)
    {p : Val} (hp : (operand f env p).run = some (.ok .refNew)) {w : Value}
    (hw : w.PtrsIn (InGlobals f)) : EnvOk f V args (env.hold p (some w)) := by
  cases p with
  | inst a =>
    simp only [operand] at hp
    cases ha : env a with
    | none => rw [ha] at hp; cases hp
    | some q =>
      obtain ⟨t, u⟩ := q
      rw [ha] at hp; cases hp
      refine ⟨fun k t' u hk => ?_, fun k items t' u hV hk => ?_⟩
      · simp only [Env.hold] at hk
        split at hk
        · rw [ha] at hk; cases hk; exact hw
        · exact h.1 k t' u hk
      · simp only [Env.hold] at hk
        split at hk
        · subst_vars
          obtain ⟨idx, harg, hidx⟩ := h.2 _ items _ _ hV ha
          obtain ⟨s, _, hs, _⟩ := hargs.2 _ items idx _ hV harg
          rw [hidx] at hs; cases hs
        · exact h.2 k items t' u hV hk
  | _ => exact h

/-- The slots of a call that fits (`ViewCall.fits`) get the caller's arguments that they name. -/
theorem ViewCall.fits_args {f : Func} {V : InstId → Option (Array Value)} {args : List Value}
    {env : Env} (henv : EnvOk f V args env) {n : String} {as : Array Val} {c : ViewCall}
    (h : c.fits f V n as = true) {vs : List Value}
    (hvs : (as.toList.mapM (operand f env)).run = some (.ok vs)) :
    ∀ p ∈ c.slots, vs[p.1]? = args[p.2]? := by
  intro p hp
  simp only [ViewCall.fits, Bool.and_eq_true, List.all_eq_true] at h
  have hs := h.2 p hp
  cases ha : as.toList[p.1]? with
  | none => simp [ha] at hs
  | some a =>
    obtain ⟨v, hv, hav⟩ := Result.mapM_getElem? _ _ _ hvs _ _ ha
    cases a with
    | inst k =>
      simp only [ha, Bool.and_eq_true, Option.isSome_iff_exists, Option.any_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨items, hV⟩, ⟨i, t⟩, harg, rfl⟩ := hs
      simp only [operand] at hav
      cases hk : env k with
      | none => rw [hk] at hav; cases hav
      | some q =>
        obtain ⟨t', u⟩ := q
        rw [hk] at hav; cases hav
        obtain ⟨idx, harg', hidx⟩ := henv.2 k items t' _ hV hk
        rw [harg] at harg'; cases harg'
        rw [hv, hidx]
    | _ => simp [ha] at hs

/-- The simulation: a body of a canonically pure read-only function runs, from a memory up
to reads of `m₀`, as its view from `m₀` (`Sim`), when `call` answers the calls it makes (`S`) as
`callV` does from `m₀` (`hcall`). The mode is derived from the original
program; a view never overrides tick instrumentation. -/
theorem execBody_view (le : Bool) (prog : Prog) (m₀ : Mem) (f : Func) (args : List Value)
    (call callV : Oracle)
    (V : InstId → Option (Array Value)) (VT : InstId → TyId) (S : List ViewCall)
    (hargs : ArgsView m₀ f V VT args)
    (hpure : prog.ticked f.name = false) (hg : GlobalsRo m₀ f)
    (hcall : ∀ c ∈ S, ∀ vs m, (∀ p ∈ c.slots, vs[p.1]? = args[p.2]?) → UpToReads m₀ m →
      RelLe le (fun (p q : Value × Mem) => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((call c.name vs).run m) ((callV c.name vs).run m₀))
    (hdev : prog.device = none) :
    ∀ l env, roBody f V VT S l = true → EnvOk f V args env →
      Sim le m₀ (InGlobals f) (ExitOk (InGlobals f)) (execBody ⟨prog, f, args, call, fun _ => none, []⟩ l env)
        (execBody ⟨prog, f, args, callV, V, []⟩ l env) := by
  apply execBody.induct ⟨prog, f, args, call, fun _ => none, []⟩
    (motive2 := fun i rest env => Walk.everyInst (roInst f V VT S) i = true → roBody f V VT S rest = true →
      EnvOk f V args env →
      Sim le m₀ (InGlobals f) (ExitOk (InGlobals f))
        (execInst ⟨prog, f, args, call, fun _ => none, []⟩ i rest env)
        (execInst ⟨prog, f, args, callV, V, []⟩ i rest env))
    (motive4 := fun x cs el env => Walk.everyCases (roInst f V VT S) cs = true →
      roBody f V VT S el.toList = true → EnvOk f V args env →
      Sim le m₀ (InGlobals f) (ExitOk (InGlobals f))
        (execSwitch ⟨prog, f, args, call, fun _ => none, []⟩ x cs el env)
        (execSwitch ⟨prog, f, args, callV, V, []⟩ x cs el env))
    (motive5 := fun id body env => roBody f V VT S body.toList = true → EnvOk f V args env →
      Sim le m₀ (InGlobals f) (ExitOk (InGlobals f))
        (execLoop ⟨prog, f, args, call, fun _ => none, []⟩ id body env)
        (execLoop ⟨prog, f, args, callV, V, []⟩ id body env))
    (motive3 := fun id cs el env => Walk.everyCases (roInst f V VT S) cs.toList = true →
      roBody f V VT S el.toList = true → EnvOk f V args env →
      Sim le m₀ (InGlobals f) (ExitOk (InGlobals f))
        (execDispatch ⟨prog, f, args, call, fun _ => none, []⟩ id cs el env)
        (execDispatch ⟨prog, f, args, callV, V, []⟩ id cs el env))
  case case1 =>
    intro env _ _
    simp only [execBody]
    exact sim_liftR _ fun _ h => by cases h
  case case2 =>
    intro i rest env ih hro henv
    simp only [roBody, Walk.everyBody, Bool.and_eq_true] at hro
    simp only [execBody]
    exact ih hro.1 hro.2 henv
  case case33 =>
    intro x el env ih _ hel henv
    simp only [execSwitch]
    exact ih hel henv
  case case34 =>
    intro x sc more el env ihb ihm hc hel henv
    simp only [Walk.everyCases, Bool.and_eq_true] at hc
    unfold execSwitch
    exact sim_bind (sim_liftMem (memFree_caseHit ..)) fun b _ => by
      split
      · exact ihb hc.1 henv
      · exact ihm hc.2 hel henv
  case case35 =>
    intro id body env ih hb henv
    simp only [execLoop, iteration, hpure, Bool.false_eq_true, ite_false, pure_bind]
    exact sim_loop _ (ih hb henv)
  case case32 =>
    intro id cs el env ih hc hel henv
    simp only [execDispatch, iteration, hpure, Bool.false_eq_true, ite_false, pure_bind]
    refine sim_loop _ (sim_bind (sim_get (P := fun _ => True) fun _ _ => trivial) fun fr _ => ?_)
    split
    · exact ih _ hc hel henv
    · exact sim_liftR _ fun _ h => by cases h
  case case28 =>
    intro i rest env v cs el hop ih hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [Walk.everyInst, Bool.and_eq_true] at hro
    simp only [execInst]
    exact sim_bind (sim_liftR _ (selectorOf_ptrsIn henv v)) fun x hx =>
      sim_bind (sim_modify _ fun _ h => h.setCell _ _ fun _ e => by cases e; exact hx) fun _ _ =>
        ih hro.2.1 hro.2.2 henv
  case case29 =>
    intro i rest env t v hop hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    exact sim_bind (sim_liftR _ (selectorOf_ptrsIn henv v)) fun x hx =>
      sim_bind (sim_modify _ fun _ h => h.setCell _ _ fun _ e => by cases e; exact hx) fun _ _ =>
        sim_pure trivial
  case case3 =>
    intro i rest env index hop v hv ih hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hri := Walk.everyInst_self hro
    simp only at hv
    simp only [execInst, hv]
    refine ih hrest (henv.set' _ _ _ (.of_noPtr (hargs.1 v (List.mem_of_getElem? hv)))
      fun items hV => ?_)
    unfold roInst at hri
    simp only [hV, beq_iff_eq, Bool.and_true] at hri
    exact ⟨index, hri, hv⟩
  case case4 =>
    intro i rest env index hop hv hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hv
    simp only [execInst, hv]
    exact sim_liftR _ fun _ h => by cases h
  case case5 =>
    intro i rest env body hop ihb ihr hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hri := Walk.everyInst_self hro
    simp only [Walk.everyInst, Bool.and_eq_true] at hro
    simp only [execInst]
    refine sim_bind (ihb hro.2 henv) fun e he => ?_
    split
    · rename_i t v
      split
      · subst_vars
        exact ihr _ v rfl hrest (henv.set _ _ _ he (roInst_view hri (by simp)))
      · exact sim_pure he
    · exact sim_pure he
  case case6 =>
    intro i rest env body hop ih hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [Walk.everyInst, Bool.and_eq_true] at hro
    simp only [execInst]
    exact ih hro.2 henv
  case case7 =>
    intro i rest env t v hop hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    exact sim_bind (sim_liftR _ (operand_ptrsIn henv v)) fun w hw => sim_pure hw
  case case8 =>
    intro i rest env t hop hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    exact sim_pure trivial
  case case9 =>
    intro i rest env v hop hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    exact sim_bind (sim_liftR _ (operand_ptrsIn henv v)) fun w hw => sim_pure hw
  case case10 =>
    intro i rest env hop hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    exact sim_liftR _ fun _ h => by cases h
  case case11 =>
    intro i rest env hop hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    exact sim_liftR _ fun _ h => by cases h
  case case12 =>
    intro i rest env cv th el hop iht ihe hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [Walk.everyInst, Bool.and_eq_true] at hro
    simp only [execInst]
    refine sim_bind (sim_liftR _ fun _ _ => trivial) fun w _ =>
      sim_bind (sim_liftR _ fun _ _ => trivial) fun b _ => ?_
    split
    · exact iht hro.2.1 henv
    · exact ihe hro.2.2 henv
  case case13 =>
    intro i rest env v cs el hop ih hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [Walk.everyInst, Bool.and_eq_true] at hro
    simp only [execInst]
    exact sim_bind (sim_liftR _ fun _ _ => trivial) fun x _ => ih x hro.2.1 hro.2.2 henv
  case case14 =>
    intro i rest env hop hreg ih hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hri := Walk.everyInst_self hro
    simp only at hreg
    simp only [execInst, hreg, ite_true]
    exact sim_bind (sim_modify _ fun fr h => h.setCell _ _ (by simp)) fun _ _ =>
      ih hrest (henv.set _ _ _ trivial (roInst_view hri (by simp)))
  case case15 =>
    intro i rest env hop hreg _ _ _ hro
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hri := Walk.everyInst_self hro
    simp only at hreg
    simp [roInst, hreg] at hri
  case case16 =>
    intro i rest env hop hreg _ hro
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hri := Walk.everyInst_self hro
    simp only at hreg
    simp [roInst, hreg] at hri
  case case17 =>
    intro i rest env p hop ih hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hri := Walk.everyInst_self hro
    simp only [execInst]
    refine sim_bind (P := fun v => v.PtrsIn (InGlobals f)) ?_ fun v hv =>
      ih v hrest (henv.set _ _ _ hv (roInst_view hri (by simp)))
    refine sim_bind (sim_liftR _ (operand_ptrsIn henv p)) fun w hw => ?_
    cases w with
    | cell k pt path =>
      exact sim_bind (sim_get (P := FrOk (InGlobals f)) fun _ h => h) fun fr hfr =>
        sim_liftR _ (cellRead_ok hfr _ _ k path)
    | ref t u =>
      refine sim_liftR _ fun u' hu => ?_
      split at hu
      · cases hu; exact hw
      · cases hu
    | _ =>
      simp only [onEnv_closed hdev]
      exact sim_liftMem (evalMem_memFree hg henv _ trivial)
  case case18 =>
    intro i rest env p v hop ih hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hri := Walk.everyInst_self hro
    simp only [execInst]
    refine sim_bind (P := fun held => EnvOk f V args (env.hold p held)) ?_ fun _ he =>
      ih _ hrest (he.set _ _ _ trivial (roInst_view hri (by simp)))
    refine sim_bind (sim_liftR (P := fun w => (operand f env p).run = some (.ok w)) _
      fun w hw => hw) fun w hw => ?_
    cases w with
    | cell k pt path =>
      exact sim_bind (sim_liftR _ (cellVal_ok henv v)) fun cv hcv =>
        sim_bind (sim_get (P := FrOk (InGlobals f)) fun _ h => h) fun fr hfr =>
          sim_bind (sim_liftR _ (cellWrite_ok hfr _ pt k hcv path)) fun w hw =>
            sim_bind (sim_modify _ fun _ h => h.setCell k w hw) fun _ _ => sim_pure henv
    | refNew =>
      rw [← bind_pure_comp]
      exact sim_bind (sim_liftR _ (refStore_ok henv p v)) fun r hr =>
        sim_pure (henv.hold hargs hw hr)
    | _ =>
      simp only [onEnv_closed hdev]
      exact sim_bind (sim_liftMem (evalMem_memFree hg henv _ trivial)) fun _ _ => sim_pure henv
  case case19 =>
    intro i rest env name nr sp as hop e he hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, he]
    exact sim_liftR _ fun _ h => by cases h
  case case20 =>
    intro i rest env name nr sp as hop he ih hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hri := Walk.everyInst_self hro
    have hid := roInst_view hri (by simp)
    simp only [roInst, he, Option.isSome_none, Bool.false_or, Bool.and_eq_true, List.any_eq_true,
      Option.isNone_iff_eq_none] at hri
    obtain ⟨-, hb, c, hc, hfit⟩ := hri
    obtain rfl : c.name = name := by
      simp only [ViewCall.fits, Bool.and_eq_true, beq_iff_eq] at hfit; exact hfit.1.1
    have ha : f.abiCall? c.name none = none := by
      simp only [ViewCall.fits, Bool.and_eq_true, Option.isNone_iff_eq_none] at hfit; exact hfit.1.2
    simp only [execInst, he, callValue_memM, hb, callFn, ha, bind_assoc]
    refine sim_bind (sim_liftR _ fun vs hvs => ViewCall.fits_args henv hfit hvs) fun vs hvs => ?_
    exact sim_bind (sim_call fun m hm => hcall c hc vs m hvs hm) fun v hv =>
      ih v hrest (henv.set _ _ _ hv hid)
  case case30 =>
    intro i rest env callee args hnf hop ih hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hri := Walk.everyInst_self hro
    cases callee <;> first | exact (hnf _ _ _ rfl).elim | simp [roInst] at hri
  case case21 =>
    intro i rest env n hop ih hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    exact ih hrest henv
  case case22 =>
    intro i rest env n v hop ih hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    exact ih hrest henv
  case case23 =>
    intro i rest env v errBody hop ihok iherr hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hri := Walk.everyInst_self hro
    simp only [Walk.everyInst, Bool.and_eq_true] at hro
    simp only [execInst]
    refine sim_bind (sim_liftR _ (errUnionOperand_ptrsIn henv v)) fun w hw => ?_
    cases w with
    | errOk x => exact ihok x hrest (henv.set _ _ _ hw (roInst_view hri (by simp)))
    | errErr n => exact iherr hro.2 henv
    | _ => exact sim_liftR _ fun _ h => by cases h
  case case24 =>
    intro i rest env k idx hop items hv
    simp at hv
  case case25 =>
    intro i rest env k idx hop _ ih hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hri := Walk.everyInst_self hro
    have hid := roInst_view hri (by simp)
    unfold roInst at hri
    simp only [hid, Bool.true_and, Bool.and_eq_true, Option.isSome_iff_exists, beq_iff_eq] at hri
    obtain ⟨⟨⟨items, hVk⟩, hty⟩, hsent⟩ := hri
    subst hty
    simp only [execInst, hVk, evalMem, liftMem_lift_bind, bind_assoc]
    refine sim_bind (sim_liftR _ (sliceOperand_ok f env k)) ?_
    rintro ⟨s, a⟩ ⟨t, hk, ha⟩
    have ⟨idx', harg, hidx⟩ := henv.2 k items t _ hVk hk
    obtain ⟨s', a', hs', ha', hholds, hitems⟩ := hargs.2 k items idx' t hVk harg
    rw [hidx] at hs'; cases hs'
    rw [ha] at ha'; cases ha'
    have hidx : ∀ len j, checkSliceIndex f ((operandTy env (.inst k)).getD 0) len j = Zig.checkIndex len j := by
      intro len j
      simp only [harg, Option.any_some, Bool.not_eq_true'] at hsent
      simp only [checkSliceIndex, operandTy, hk, Option.map_some, Option.getD_some, hsent,
        Bool.false_eq_true, ite_false]
    simp only [hidx]
    refine sim_bind (sim_liftR _ fun _ _ => trivial) fun j _ => ?_
    cases hil : itemLayout f (VT k) a with
    | none =>
      dsimp only
      exact sim_stuck (fun _ _ => rfl) (fun _ => rfl)
    | some p =>
      obtain ⟨size, al⟩ := p
      dsimp only
      refine sim_bind (sim_read (fun m hm => hholds size al j m hil hm) ?_) fun v hv =>
        ih v hrest (henv.set _ _ _ hv hid)
      intro v hv
      unfold Zig.index at hv
      split at hv
      · cases hv; exact .of_noPtr (hitems _ (Array.getElem_mem _))
      · cases hv
  case case26 =>
    intro i rest env p hop hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, retLoadVal]
    refine sim_bind (P := fun v : Value => v.PtrsIn (InGlobals f)) ?_ fun v hv => sim_pure hv
    cases (operandTy env p).bind (retLoadTy? f) with
    | none =>
      cases hu : (operandTy env p).bind (retUnit? f) with
      | none => exact sim_liftR _ fun _ h => by cases h
      | some v => exact sim_pure ((ptrsIn_partWise _).retUnit_ok hu)
    | some t =>
      refine sim_bind (sim_liftR _ (operand_ptrsIn henv p)) fun w _ => ?_
      cases w with
      | cell k pt path =>
        exact sim_bind (sim_get (P := FrOk (InGlobals f)) fun _ h => h) fun fr hfr =>
          sim_liftR _ (cellRead_ok hfr _ _ k path)
      | _ => exact sim_liftMem (evalMem_memFree hg henv _ trivial)
  case case27 =>
    intro i rest env p errBody hop ihok iherr hro hrest henv
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hri := Walk.everyInst_self hro
    simp only [Walk.everyInst, Bool.and_eq_true] at hro
    simp only [execInst]
    refine sim_bind (sim_liftMem (evalMem_memFree hg henv _ trivial)) fun w hw => ?_
    cases w with
    | errOk x => exact ihok x hrest (henv.set _ _ _ hw (roInst_view hri (by simp)))
    | errErr n => exact iherr hro.2 henv
    | _ => exact sim_liftR _ fun _ h => by cases h
  case case31 =>
    intro i rest env h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h18 h17 h19 h20 h21 h22 h23 ih hro
      hrest henv
    obtain ⟨id, ty, op⟩ := i
    have hri := Walk.everyInst_self hro
    have hop := roInst_evalMem hri fun k idx h => h17 k idx h
    have hid := roInst_view hri fun idx h => h1 idx h
    cases op
    all_goals first
      | exact (hop : False).elim
      | (exfalso; apply h1; rfl)
      | (exfalso; apply h2; rfl)
      | (exfalso; apply h3; rfl)
      | (exfalso; apply h4; rfl)
      | (exfalso; apply h5; rfl)
      | (exfalso; apply h6; rfl)
      | (exfalso; apply h7; rfl)
      | (exfalso; apply h8; rfl)
      | (exfalso; apply h9; rfl)
      | (exfalso; apply h10; rfl)
      | (exfalso; apply h11; rfl)
      | (exfalso; apply h12; rfl)
      | (exfalso; apply h13; rfl)
      | (exfalso; apply h14; rfl)
      | (exfalso; apply h15; rfl)
      | (exfalso; apply h16; rfl)
      | (exfalso; apply h17; rfl)
      | (exfalso; apply h18; rfl)
      | (exfalso; apply h19; rfl)
      | (exfalso; apply h20; rfl)
      | (exfalso; apply h21; rfl)
      | (exfalso; apply h22; rfl)
      | (exfalso; apply h23; rfl)
      | (simp only [execInst, evalStep_memM, onEnv_closed hdev, asmOp, Bool.false_eq_true, ↓reduceIte]
         exact sim_bind (sim_liftMem (evalMem_memFree hg henv _ hop)) fun v hv =>
           ih v hrest (henv.set _ _ _ hv hid))

/-! ## Functions -/

/-- A sequential body has no owner check that passes: it has no atomic operation either. -/
theorem ownerCheck_memM (name : String) (args : List Value) :
    (ownerCheck name args : MemM Unit) = pure () ∨ (ownerCheck name args : MemM Unit) = StateT.lift stuck := by
  unfold ownerCheck
  split
  · split <;> exact .inr rfl
  · exact .inl rfl

/-- `execFunc` with the view `view` (`Ctx.view`) of a function without stack blocks (`slotsOf_ro`). Not the meaning of AIR: a certificate normalizes
it against the generated definition, and `execFunc_view` relates it to `execFunc`. -/
def execFuncV (prog : Prog) (call : Oracle) (view : InstId → Option (Array Value))
    (f : Func) (args : List Value) :
    MemM Value :=
  if argsOk f f.params.toList args then do
    ownerCheck f.name args
    if prog.entryTicked f.name then Zig.tick
    if prog.framed f.name then Zig.enterFrame
    let (e, _) ← (execBody ⟨prog, f, args, call, view, []⟩ f.body.toList (fun _ => none)).run {}
    if prog.framed f.name then Zig.leaveFrame
    match e with
    | .ret v => pure v
    | _ => StateT.lift stuck
  else StateT.lift stuck

/-- **Composition at a call.** A canonically pure function that reads memory only through the viewed
slices and calls only functions whose answers are known: when `call` answers each call that the
body makes (`S`) from every memory up to reads of `m₀` as `callV` answers it from `m₀` (`hcall`, which
a callee's own certificate gives), then `execFunc` under `call`, from every such memory, gives the
values and errors of the function's view under `callV`, and a memory up to reads of `m₀`; the view
leaves every other field, including ticks, exactly as in `m₀`. The conclusion has the form of
`hcall`, so it is again the hypothesis at the function's callers. With `le` the calls, and so the
function, may have no behaviour where the view has one (a step of a fixpoint induction, for
recursion). The memory holds
the blocks of the function's globals read-only (`GlobalsRo`; every memory does for a function
without global blocks, `GlobalsRo.of_noBlocks`). The program has no device: an event of one is no read. -/
theorem execFunc_viewCalls (le : Bool) (prog : Prog) {m₀ m : Mem} (f : Func) (args : List Value)
    (call callV : Oracle) (V : InstId → Option (Array Value)) (VT : InstId → TyId)
    (S : List ViewCall)
    (hro : roBody f V VT S f.body.toList = true) (hargs : ArgsView m₀ f V VT args)
    (hpure : prog.ticked f.name = false) (hglob : GlobalsRo m₀ f)
    (hcall : ∀ c ∈ S, ∀ vs m, (∀ p ∈ c.slots, vs[p.1]? = args[p.2]?) → UpToReads m₀ m →
      RelLe le (fun (p q : Value × Mem) => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((call c.name vs).run m) ((callV c.name vs).run m₀))
    (hm : UpToReads m₀ m) (hdev : prog.device = none := by rfl) :
    RelLe le (fun (p q : Value × Mem) => p.1 = q.1 ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
      ((execFunc prog call f args).run m) ((execFuncV prog callV V f args).run m₀) := by
  unfold execFunc execFuncV
  simp only [slotsOf_ro hro, allocSlots, List.reverse_nil, Program.entryTicked, hpure, Program.framed_of_ticked hpure, Bool.and_false,
    Bool.false_eq_true, ite_false, pure_bind]
  split
  · obtain hown | hown := ownerCheck_memM f.name args <;> rw [hown]
    case inr => exact .inr relR_stuck
    simp only [pure_bind, StateT.run_bind]
    have hsim := execBody_view le prog m₀ f args call callV V VT S hargs hpure hglob hcall hdev f.body.toList
      (fun _ => none) hro ⟨fun _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩ {} m
      (fun _ _ h => (by cases h)) hm
    refine relLe_bind hsim ?_
    rintro ⟨⟨e, fr⟩, m⟩ ⟨⟨e', fr'⟩, m'⟩ ⟨h1, _, hfr, hm, rfl⟩
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    dsimp only
    cases e with
    | ret v => exact relLe_pure ⟨rfl, hm, rfl⟩
    | _ => exact .inr relR_stuck
  · exact .inr relR_stuck

/-- `execFunc_viewCalls` for a function that makes no call but to panic handlers, from `m₀`, under
any oracle. -/
theorem execFunc_view (prog : Prog) (m₀ : Mem) (f : Func) (args : List Value) (call : Oracle)
    (V : InstId → Option (Array Value)) (VT : InstId → TyId)
    (hro : roBody f V VT [] f.body.toList = true) (hargs : ArgsView m₀ f V VT args)
    (hpure : prog.ticked f.name = false) (hglob : GlobalsRo m₀ f) (hdev : prog.device = none := by rfl) :
    RelR (fun (p q : Value × Mem) => p.1 = q.1 ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
      ((execFunc prog call f args).run m₀) ((execFuncV prog call V f args).run m₀) :=
  relLe_false.1 (execFunc_viewCalls false prog f args call call V VT [] hro hargs hpure hglob
    (fun _ h => by cases h) (UpToReads.refl m₀) hdev)

/-! ## The program's own answers

A certificate states a function without memory for the program restricted to its names (`runOn`).
The composition needs the answers of the program itself (`run`), which are the same when the
names are closed under calls. -/

/-- The instruction calls no function outside `names` (a panic handler is no call: it throws; an OS row asks no
oracle: `evalOs` answers it). A call through
a pointer can run every function of `targets`, the `Program.fnTargets` of the instruction's function. -/
def callsIn (targets names : List String) (i : Inst) : Bool :=
  match i.op with
  | .call (.func n ..) _ => (panicOf? n).isSome || names.contains n || (osFn? n).isSome
  | .call .. => targets.all names.contains
  | _ => true

/-- A step after a scalar computation needs to be known at that computation's result only. -/
theorem liftR_bind_congr {α β : Type} (x : Result α) {k₁ k₂ : α → SM β}
    (h : ∀ a, x.run = some (.ok a) → k₁ a = k₂ a) : (liftR x : SM α) >>= k₁ = liftR x >>= k₂ := by
  cases hx : x.run with
  | none => obtain rfl : x = ExceptT.mk none := hx; rfl
  | some r => cases r with
    | error e => obtain rfl : x = throw e := hx; rfl
    | ok a => obtain rfl : x = pure a := hx; funext s m; exact congrFun (congrFun (h a rfl) s) m

/-- A call through a pointer in `f` reads its oracle only at `Program.fnTargets`. -/
theorem callPtr_calls (prog : Prog) (f : Func) (args : List Value) (view : InstId → Option (Array Value))
    (slots : List (InstId × Zig.Ptr)) {o₁ o₂ : Oracle} (h : ∀ n ∈ prog.fnTargets f, o₁ n = o₂ n) (env : Env)
    (callee : Val) (vals : Array Val) :
    (callPtr ⟨prog, f, args, o₁, view, slots⟩ env callee vals : SM Value) =
      callPtr ⟨prog, f, args, o₂, view, slots⟩ env callee vals := by
  simp only [callPtr]
  refine bind_congr fun q => bind_congr fun vs => liftR_bind_congr _ fun c hc => ?_
  have hn := h _ (Program.fnAt_mem hc)
  cases c with
  | fn name => simp only [callFn, show o₁ name = o₂ name from hn]
  | env tn => simp only [show o₁ tn = o₂ tn from hn]

/-- A body reads its oracle only at the functions that it calls. -/
theorem execBody_calls (prog : Prog) (f : Func) (args : List Value)
    (view : InstId → Option (Array Value)) (slots : List (InstId × Zig.Ptr)) {names : List String}
    {o₁ o₂ : Oracle}
    (h : ∀ n ∈ names, o₁ n = o₂ n) :
    ∀ l env, Walk.everyBody (callsIn (prog.fnTargets f) names) l = true →
      execBody ⟨prog, f, args, o₁, view, slots⟩ l env = execBody ⟨prog, f, args, o₂, view, slots⟩ l env := by
  apply execBody.induct ⟨prog, f, args, o₁, view, slots⟩
    (motive2 := fun i rest env => Walk.everyInst (callsIn (prog.fnTargets f) names) i = true →
      Walk.everyBody (callsIn (prog.fnTargets f) names) rest = true →
      execInst ⟨prog, f, args, o₁, view, slots⟩ i rest env = execInst ⟨prog, f, args, o₂, view, slots⟩ i rest env)
    (motive4 := fun x cs el env => Walk.everyCases (callsIn (prog.fnTargets f) names) cs = true →
      Walk.everyBody (callsIn (prog.fnTargets f) names) el.toList = true →
      execSwitch ⟨prog, f, args, o₁, view, slots⟩ x cs el env = execSwitch ⟨prog, f, args, o₂, view, slots⟩ x cs el env)
    (motive5 := fun id body env => Walk.everyBody (callsIn (prog.fnTargets f) names) body.toList = true →
      execLoop ⟨prog, f, args, o₁, view, slots⟩ id body env = execLoop ⟨prog, f, args, o₂, view, slots⟩ id body env)
    (motive3 := fun id cs el env => Walk.everyCases (callsIn (prog.fnTargets f) names) cs.toList = true →
      Walk.everyBody (callsIn (prog.fnTargets f) names) el.toList = true →
      execDispatch ⟨prog, f, args, o₁, view, slots⟩ id cs el env =
        execDispatch ⟨prog, f, args, o₂, view, slots⟩ id cs el env)
  case case1 => intros; simp only [execBody]
  case case2 =>
    intro i rest env ih hc
    simp only [Walk.everyBody, Bool.and_eq_true] at hc
    simp only [execBody]
    exact ih hc.1 hc.2
  case case33 =>
    intro x el env ih _ hel
    simp only [execSwitch]
    exact ih hel
  case case34 =>
    intro x sc more el env ihb ihm hc hel
    simp only [Walk.everyCases, Bool.and_eq_true] at hc
    unfold execSwitch
    refine bind_congr fun b => ?_
    split
    · exact ihb hc.1
    · exact ihm hc.2 hel
  case case35 =>
    intro id body env ih hc
    simp only [execLoop, iteration, ih hc]
  case case32 =>
    intro id cs el env ih hc hel
    simp only [execDispatch, iteration, ih _ hc hel]
  case case20 =>
    intro i rest env name nr sp as hop he ih hc hrest
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hi := Walk.everyInst_self hc
    simp only [callsIn, he, Option.isSome_none, Bool.false_or, Bool.or_eq_true, List.contains_iff_mem,
      Option.isSome_iff_exists] at hi
    rcases hi with hi | ⟨fn, hfn⟩
    · simp only [execInst, he, callValue_memM, callFn, h name hi]
      exact bind_congr fun v => ih v hrest
    · simp only [execInst, he, callValue_memM, boundFn?, boundStdFn?_osFn hfn]
      exact bind_congr fun v => ih v hrest
  case case30 =>
    intro i rest env callee vals hnf hop ih hc hrest
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hi := Walk.everyInst_self hc
    have ht : (prog.fnTargets f).all names.contains = true := by
      cases callee <;> first | exact (hnf _ _ _ rfl).elim | exact hi
    rw [execInst_call hnf, execInst_call hnf, callPtr_calls prog f args view slots fun n hn =>
      h n (List.contains_iff_mem.1 (List.all_eq_true.1 ht n hn))]
    exact bind_congr fun v => ih v hrest
  all_goals
    intro i; obtain ⟨id, ty, op⟩ := i; intro rest env; intros
    simp only at *
    subst_vars
    simp only [Walk.everyInst, Bool.and_eq_true] at *
    simp only [execInst]
    try simp only [*, ↓reduceIte, Bool.false_eq_true]
    repeat' (first
      | rfl
      | assumption
      | (apply_assumption <;> first | rfl | assumption | simp_all; done)
      | (refine bind_congr fun _ => ?_)
      | split)

open Lean.Order in
/-- The program restricted to names that are closed under calls answers them as the program. Their
functions may also call registry models (`hcs`), directly or through a pointer, which both answer with the same oracle. -/
theorem runOn_eq_run {p : Prog} [Models p] {names cs : List String}
    (hc : (names.all fun n => (p.lookup n).all fun f =>
      Walk.everyBody (callsIn (p.fnTargets f) cs) f.body.toList) = true)
    {n : String} (hn : n ∈ names) (args : List Value)
    (hcs : ∀ c ∈ cs, c ∈ names ∨ p.isModel c = true := by exact fun _ h => .inl h) :
    runOn p names n args = run p n args := by
  replace hc : ∀ n ∈ names, ∀ f, p.lookup n = some f →
      Walk.everyBody (callsIn (p.fnTargets f) cs) f.body.toList = true := fun n hn f hf => by
    simpa only [hf, Option.all_some] using List.all_eq_true.1 hc n hn
  have hle : runOn p names ⊑ run p := by
    apply runOn.fixpoint_induct p names (motive := fun r => r ⊑ run p)
    · exact fun c hc h => csup_le hc h
    · intro r hr name args
      show (match p.lookup name with
        | some f => if names.contains name then execFunc p r f args else StateT.lift stuck
        | none => modelCall p name args) ⊑ run p name args
      split
      · rename_i f hf
        split
        · rw [run_of_lookup hf]
          exact execFunc_le hr p f args
        · intro m; exact FlatOrder.rel.bot
      · exact modelCall_le fun h => rel_of_eq (run_of_model h args).symm
  have hge : ∀ n, n ∈ names ∨ p.isModel n = true → ∀ args, run p n args ⊑ runOn p names n args := by
    apply run.fixpoint_induct p
      (motive := fun r => ∀ n, n ∈ names ∨ p.isModel n = true → ∀ args, r n args ⊑ runOn p names n args)
    · apply admissible_pi; intro n; apply admissible_imp; apply admissible_pi; intro args
      exact admissible_apply (fun _ (o : List Value → MemM Value) => o args ⊑ _) n
        (admissible_apply (fun _ (x : MemM Value) => x ⊑ _) args fun c hc h => csup_le hc h)
    · intro r hr name hn args
      show (match p.lookup name with | some f => execFunc p r f args | none => modelCall p name args) ⊑ _
      split
      · rename_i f hf
        replace hn := hn.resolve_right (by rw [isModel_of_lookup hf]; exact Bool.false_ne_true)
        rw [runOn_of_lookup hn hf]
        -- The approximation, cut to the names: below `runOn`, and the same on the body's calls.
        let r' : Oracle := fun n args => if n ∈ names ∨ p.isModel n = true then r n args else StateT.lift stuck
        have hr' : r' ⊑ runOn p names := by
          intro n args
          show (if n ∈ names ∨ p.isModel n = true then r n args else StateT.lift stuck) ⊑ _
          split
          · exact hr n ‹_› args
          · intro m; exact FlatOrder.rel.bot
        have he : execFunc p r f args = execFunc p r' f args := by
          unfold execFunc
          simp only [execBody_calls p f args (fun _ => none) _ (o₁ := r) (o₂ := r')
            (fun n hn => by funext args; simp only [r', hcs n hn, ite_true]) _ _ (hc name hn f hf)]
        rw [he]
        exact execFunc_le hr' p f args
      · exact modelCall_le fun h => rel_of_eq (runOn_of_model h args).symm
  exact PartialOrder.rel_antisymm (hle n args) (hge n (.inl hn) args)

/-! ## The items that `Zig.readSlice` reads are a view -/

/-- No recorded access has observed an access of the running thread that it has not made yet: every
entry's component of the running thread is at most that thread's own clock. Every memory that a run
from `Mem.ofGlobals` reaches has this property (a thread's own component only grows, and another
thread learns it only through a fork, join or release edge). -/
def _root_.Zig.Mem.ClockWf (m : Mem) : Prop :=
  ∀ e ∈ m.footprint, e.clock.get m.current ≤ (m.clocks[m.current]!).get m.current

theorem VClock.get_bump (c : VClock) (t i : Nat) :
    (VClock.bump c t).get i = if i = t then c.get t + 1 else c.get i := by
  split
  · subst_vars; exact VClock.get_bump_self c _
  · exact VClock.get_bump_ne c t i ‹_›

theorem VClock.le_bump_mono {a b : VClock} (t : Nat) (h : VClock.le a b = true) :
    VClock.le (VClock.bump a t) (VClock.bump b t) = true := by
  rw [VClock.le_iff] at h ⊢
  intro i
  rw [VClock.get_bump, VClock.get_bump]
  split
  · have := h t; omega
  · exact h i

/-- `mapM` of a lifted pure function over `Array.range n` in memory: the memory is unchanged and
each item is the function's value. -/
theorem mapM_range_ok {β : Type} (g : Nat → Result β) (n : Nat) (m m' : Mem) (arr : Array β)
    (h : (((Array.range n).mapM (fun i => (liftM (g i) : MemM β))).run m).run = some (.ok (arr, m'))) :
    m' = m ∧ arr.size = n ∧ ∀ j (hj : j < arr.size), (g j).run = some (.ok arr[j]) := by
  rw [Array.mapM_eq_mapM_toList, Array.toList_range, StateT.run_map] at h
  have hl : ∀ (l : List Nat) (r : List β) (m' : Mem),
      ((l.mapM (fun i => (liftM (g i) : MemM β))).run m).run = some (.ok (r, m')) →
      m' = m ∧ r.length = l.length ∧
        ∀ j (hj : j < l.length) (hj' : j < r.length), (g l[j]).run = some (.ok r[j]) := by
    intro l
    induction l with
    | nil =>
      intro r m' hr
      simp only [List.mapM_nil, StateT.run_pure] at hr
      cases hr
      exact ⟨rfl, rfl, fun j hj => absurd hj (by simp)⟩
    | cons x l ih =>
      intro r m' hr
      rw [List.mapM_cons] at hr
      simp only [StateT.run_bind, liftM, monadLift, MonadLift.monadLift, StateT.run_lift] at hr
      obtain ⟨⟨b, m₂⟩, hb, hr⟩ := Result.bind_ok hr
      obtain ⟨b', hb', hb2⟩ := Result.bind_ok hb
      cases hb2
      obtain ⟨⟨bs, m₃⟩, hbs, hr⟩ := Result.bind_ok hr
      cases hr
      obtain ⟨rfl, hlen, hall⟩ := ih bs m₃ hbs
      refine ⟨rfl, by simp [hlen], fun j hj hj' => ?_⟩
      cases j with
      | zero => simpa using hb'
      | succ j => simpa using hall j (by simp at hj; omega) (by simp at hj'; omega)
  obtain ⟨⟨r, m''⟩, hr, hm⟩ := Result.map_ok_inv h
  cases hm
  obtain ⟨rfl, hlen, hall⟩ := hl _ r _ hr
  simp only [List.length_range] at hlen
  refine ⟨rfl, by simp [hlen], fun j hj => ?_⟩
  simp only [List.size_toArray] at hj
  have := hall j (by simp only [List.length_range]; omega) hj
  simpa using this

theorem Array.getElem!_set!_ite {α : Type} [Inhabited α] (xs : Array α) (t : Nat) (v : α) :
    (xs.set! t v)[t]! = if t < xs.size then v else xs[t]! := by
  rw [Array.set!_eq_setIfInBounds]
  split
  · rename_i h; rw [getElem!_pos _ t (by simpa using h)]; simp
  · rw [Array.setIfInBounds_eq_of_size_le (by omega)]

theorem UpToReads.solo {m₀ m : Mem} (h : UpToReads m₀ m) : m.solo = m₀.solo := by
  have h1 := congrArg Mem.current h.rest
  have h2 := congrArg Mem.threads h.rest
  simp only at h1 h2
  simp only [Mem.solo, h1, h2]

/-- A successful `loadBytes`: the access, the race check (none for a `const` global, which records
nothing), the bytes and the new memory. -/
theorem loadBytes_ok {p : Ptr} {n al : Nat} {m m' : Mem} {bs : Array Byte}
    (h : ((loadBytes p n al).run m).run = some (.ok (bs, m'))) :
    ∃ b blk o, m.access p n al = pure (b, blk, o) ∧
      (blk.kind ≠ .constGlobal →
        raceCheck m (VClock.bump (m.clocks[m.current]!) m.current) b o n .read = none) ∧
      bs = blk.bytes.extract o (o + n) ∧ m' = m.readAt blk b o n .read :=
  loadBytes_inv h

/-- An access of an item inside an accessed range. -/
theorem access_item {m : Mem} {p : Ptr} {L sz A al j : Nat} {b : BlockId} {blk : Block} {o : Nat}
    (hacc : m.access p (L * sz) A = pure (b, blk, o)) (hj : j < L) (hA : al ∣ A) (hal : al ∣ sz) :
    m.access (p.add (sz * j)) sz al = pure (b, blk, o + sz * j) := by
  have hlo := Zig.access_lo hacc
  obtain ⟨hb, hblk, hlive, h0, hend, hmod, rfl⟩ := Zig.access_eq hacc
  have hjL : sz * j + sz ≤ L * sz := by
    have : sz * (j + 1) ≤ sz * L := Nat.mul_le_mul_left sz hj
    rw [Nat.mul_comm L sz]; rw [Nat.mul_add, Nat.mul_one] at this; exact this
  have hoff : (p.off + (sz : Int) * (j : Int)).toNat = p.off.toNat + sz * j := by
    have : ((sz * j : Nat) : Int) = (sz : Int) * (j : Int) := by push_cast; rfl
    omega
  have h := Zig.access_of_live (m := m) (n := sz) (a := al) (p := p.add (sz * j)) (by simpa using hb) hblk
    hlive ?_ ?_ ?_ (by simp only [Ptr.add]; rw [hoff]; omega)
  · rw [h]; simp only [Ptr.add]; rw [hoff]
  · simp only [Ptr.add]; omega
  · simp only [Ptr.add]; push_cast at hend ⊢; omega
  · simp only [Ptr.add]
    rw [hoff, ← Nat.add_assoc]
    apply Nat.mod_eq_zero_of_dvd
    exact Nat.dvd_add (Nat.dvd_trans hA (Nat.dvd_of_mod_eq_zero hmod)) (Nat.dvd_mul_right_of_dvd hal j)

theorem Result.eq_pure_of_run {α : Type} {x : Result α} {a : α} (h : x.run = some (.ok a)) : x = pure a :=
  ExceptT.ext h

theorem Array.set!_set! {α : Type} (xs : Array α) (t : Nat) (a b : α) :
    (xs.set! t a).set! t b = xs.set! t b := by
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds]

theorem Array.set!_eq_set!_getElem! {α : Type} [Inhabited α] (xs : Array α) (t : Nat) (b : α) :
    xs.set! t b = xs.set! t ((xs.set! t b)[t]!) := by
  rw [Array.getElem!_set!_ite]
  split
  · rfl
  · rename_i h
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.setIfInBounds_eq_of_size_le (by omega), Array.setIfInBounds_eq_of_size_le (by omega)]

theorem UpToReads.clocks_size {m₀ m : Mem} (h : UpToReads m₀ m) : m.clocks.size = m₀.clocks.size := by
  rw [h.clocks]; simp

theorem UpToReads.recordAt {m₀ m : Mem} (h : UpToReads m₀ m) (b : BlockId) (o n : Nat) :
    UpToReads m₀ (m.recordAt b o n .read) := by
  have hcur := h.current
  have hsize := h.clocks_size
  obtain ⟨rs, hfp, hrs⟩ := h.reads
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact h.rest
  · refine ⟨rs.push ⟨m.current, VClock.bump (m.clocks[m.current]!) m.current, b, o, n, .read⟩, ?_, ?_⟩
    · simp only [Mem.recordAt, hfp, Array.push_append]
    · intro e he
      simp only [Array.mem_push] at he
      rcases he with he | he
      · exact hrs e he
      · subst he; exact ⟨hcur, rfl⟩
  · simp only [Mem.recordAt, hcur]
    rw [h.clocks, Array.set!_set!]
    exact Array.set!_eq_set!_getElem! _ _ _
  · simp only [Mem.recordAt, hcur]
    rw [Array.getElem!_set!_ite]
    split
    · exact VClock.le_trans (hcur ▸ h.own) (VClock.le_bump _ _)
    · exact hcur ▸ h.own
  · intro i hi
    simp only [Mem.recordAt, hcur]
    rw [Array.getElem!_set!_ite]
    split
    · rw [VClock.get_bump_ne _ _ _ hi]; exact h.observed i hi
    · exact h.observed i hi

theorem UpToReads.readAt {m₀ m : Mem} (h : UpToReads m₀ m) (blk : Block) (b : BlockId)
    (o n : Nat) : UpToReads m₀ (m.readAt blk b o n .read) :=
  Mem.readAt_cases (P := UpToReads m₀) h (h.recordAt b o n)

/-- A read of a sub-range of a range that `m₀`'s race check accepted is accepted in a memory up to
reads of `m₀` (`Mem.ClockWf`: no entry has seen an access of the running thread after `m₀`). -/
theorem raceCheck_sub {m₀ m : Mem} (hm : UpToReads m₀ m) (hwf : m₀.ClockWf) {b : BlockId} {o n o' n' : Nat}
    (h0 : raceCheck m₀ (VClock.bump (m₀.clocks[m₀.current]!) m₀.current) b o n .read = none)
    (hsub : o ≤ o' ∧ o' + n' ≤ o + n) :
    raceCheck m (VClock.bump (m.clocks[m.current]!) m.current) b o' n' .read = none := by
  have hE : m.isErrno b = m₀.isErrno b := by
    unfold Mem.isErrno; rw [show m.blocks = m₀.blocks from (congrArg Mem.blocks hm.rest :)]
  unfold raceCheck at h0 ⊢
  rw [hm.solo, hE]
  split
  · rfl
  · rename_i hsolo
    rw [if_neg hsolo] at h0
    obtain ⟨rs, hfp, hrs⟩ := hm.reads
    unfold raceAt at h0 ⊢
    rw [hfp, Array.findSome?_append, Option.or_eq_none_iff]
    simp only [Array.findSome?_eq_none_iff] at h0 ⊢
    have hcur := hm.current
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · have := h0 e he
      by_cases hr : racePair e.kind .read = none
      · split <;> simp_all
      · split
        · rename_i hc
          exfalso
          rw [if_pos] at this
          · exact hr this
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc ⊢
          obtain ⟨⟨⟨⟨⟨hb, hn⟩, hel⟩, h1⟩, h2⟩, hconc⟩ := hc
          refine ⟨⟨⟨⟨⟨hb, by omega⟩, hel⟩, by omega⟩, by omega⟩, ?_⟩
          -- not concurrent with the earlier clock either
          unfold VClock.concurrent at hconc ⊢
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hconc ⊢
          have hwfe := hwf e he
          constructor
          · -- ¬ e ≤ bump c₀: else e ≤ c' (monotone)
            cases hle : VClock.le e.clock (VClock.bump (m₀.clocks[m₀.current]!) m₀.current)
            · rfl
            · exfalso
              have h1 : VClock.le (VClock.bump (m₀.clocks[m₀.current]!) m₀.current)
                  (VClock.bump (m.clocks[m.current]!) m.current) = true := by
                rw [hcur]; exact VClock.le_bump_mono _ hm.own
              rw [VClock.le_trans hle h1] at hconc; exact absurd hconc.1 (by simp)
          · -- ¬ bump c₀ ≤ e: its own component is past e's (`Mem.ClockWf`)
            cases hle : VClock.le (VClock.bump (m₀.clocks[m₀.current]!) m₀.current) e.clock
            · rfl
            · exfalso
              have := VClock.le_iff.1 hle m₀.current
              rw [VClock.get_bump, if_pos rfl] at this
              omega
        · rfl
    · obtain ⟨_, hk⟩ := hrs e he
      have : racePair e.kind .read = none := by rw [hk] <;> rfl
      split <;> simp_all

/-- The items that `Zig.readSlice` reads from `m₀` (a call's materialization of a `[]const T`
argument) are a view of the slice: every later item read of a memory up to reads of `m₀` gives
the same item (`Holds`). The read's memory is up to reads of `m₀` too. `hload` and `hlay`
connect the AIR item type with the `Enc` instance; a certificate proves them by evaluation. -/
theorem holds_of_readSlice {α : Type} [Enc α] {m₀ m₁ : Mem} {f : Func} {t : TyId} {s : Zig.Slice}
    {a A : Nat} {arr : Array α} (enc : α → Value)
    (hread : ((Zig.readSlice α A s).run m₀).run = some (.ok (arr, m₁)))
    (hwf : m₀.ClockWf)
    (hload : ∀ q al, loadAs f t q al = enc <$> Zig.load α al q)
    (hlay : ∀ size al, itemLayout f t a = some (size, al) →
      size = Enc.size α ∧ 0 < size ∧ al ∣ A ∧ al ∣ size) :
    Holds m₀ f t s a (arr.map enc) ∧ arr.size = s.len.toNat ∧ UpToReads m₀ m₁ := by
  -- An index at or past the length: `.illegal` on both sides.
  have hout : ∀ size al j m, ¬ j.toNat < s.len.toNat → arr.size = s.len.toNat →
      RelR (fun (p : Value × Mem) (v : Value) => p.1 = v ∧ UpToReads m₀ p.2)
        ((do Zig.checkIndex s.len j; loadAs f t (s.ptr.elem size j) al).run m) (Zig.index (arr.map enc) j) := by
    intro size al j m hj hsize
    have hidx : Zig.index (arr.map enc) j = throw .illegal := by
      unfold Zig.index; rw [dif_neg (by simp [hsize, hj])]
    rw [hidx]
    simp only [Zig.checkIndex, hj, ↓reduceIte, StateT.run_bind]
    rfl
  unfold Zig.readSlice at hread
  by_cases hL : s.len.toNat = 0
  · rw [if_pos hL] at hread
    simp only [StateT.run_pure] at hread
    cases hread
    have hsize : (#[] : Array α).size = s.len.toNat := by simp [hL]
    exact ⟨fun size al j m _ _ => hout size al j m (by omega) hsize, hsize, UpToReads.refl _⟩
  rw [if_neg hL] at hread
  by_cases hz : Enc.size α = 0
  · rw [if_pos hz] at hread
    simp only [StateT.run_bind, StateT.run_pure, pure_bind] at hread
    obtain ⟨rfl, hsize, _⟩ := mapM_range_ok _ _ _ _ _ hread
    refine ⟨fun size al j m hil _ => ?_, hsize, UpToReads.refl _⟩
    obtain ⟨rfl, hpos, _⟩ := hlay size al hil
    omega
  rw [if_neg hz] at hread
  simp only [StateT.run_bind] at hread
  obtain ⟨⟨bs, m'⟩, hlb, hmap⟩ := Result.bind_ok hread
  obtain ⟨b, blk, o, hacc, hrc, rfl, rfl⟩ := loadBytes_ok hlb
  obtain ⟨rfl, hsize, hdec⟩ := mapM_range_ok _ _ _ _ _ hmap
  refine ⟨?_, hsize, (UpToReads.refl m₀).readAt blk b o _⟩
  intro size al j m hil hm
  obtain ⟨rfl, hpos, hA, hal⟩ := hlay size al hil
  by_cases hj : j.toNat < s.len.toNat
  · have hj' : j.toNat < arr.size := by omega
    have hacc' : m.access (s.ptr.elem (Enc.size α) j) (Enc.size α) al = pure (b, blk, o + Enc.size α * j.toNat) := by
      rw [access_congr hm]
      exact access_item hacc hj hA hal
    have hjn : (j.toNat + 1) * Enc.size α ≤ s.len.toNat * Enc.size α := Nat.mul_le_mul_right _ hj
    have hd := hdec j.toNat hj'
    rw [Array.extract_extract] at hd
    have hmin : Min.min (o + (j.toNat + 1) * Enc.size α) (o + s.len.toNat * Enc.size α) =
        o + Enc.size α * j.toNat + Enc.size α := by
      rw [Nat.add_mul, Nat.one_mul] at hjn ⊢
      rw [Nat.mul_comm (Enc.size α)]
      generalize j.toNat * Enc.size α = P at hjn ⊢
      generalize s.len.toNat * Enc.size α = Q at hjn ⊢
      omega
    rw [hmin, Nat.mul_comm j.toNat] at hd
    have hidx : Zig.index (arr.map enc) j = pure (enc arr[j.toNat]) := by
      unfold Zig.index; rw [dif_pos (by simpa using hj')]; simp
    rw [hidx]
    by_cases hK : blk.kind = .constGlobal
    · simp only [Zig.checkIndex, hj, ↓reduceIte, StateT.run_bind, StateT.run_pure, pure_bind,
        hload, StateT.run_map, Zig.load_const hacc' (Result.eq_pure_of_run hd) hK]
      exact ⟨rfl, hm⟩
    have hrc' := raceCheck_sub hm hwf (hrc hK)
      (o' := o + Enc.size α * j.toNat) (n' := Enc.size α)
      ⟨Nat.le_add_right _ _, by rw [Nat.add_assoc, Nat.mul_comm (Enc.size α) j.toNat]; rw [Nat.add_mul, Nat.one_mul] at hjn; omega⟩
    simp only [Zig.checkIndex, hj, ↓reduceIte, StateT.run_bind, StateT.run_pure, pure_bind, hload,
      StateT.run_map, Zig.load_run hacc' (Result.eq_pure_of_run hd) hK hrc']
    exact ⟨rfl, hm.recordAt _ _ _⟩
  · exact hout _ _ j m hj hsize

/-! ## The answers of certified functions

A view answers a call of a certified function by its generated definition, on the items that
`Zig.readSlice` reads from the memory `m₀` of the outermost call (`readAt`): the generated caller
passes its own items on, and the callee's items of the same slice are the same. The answer touches
no memory, so the view's run stays at `m₀`. -/

/-- The value that `x` returns from `m₀`; its memory is dropped. -/
def readAt {α : Type} (m₀ : Mem) (x : MemM α) : Result α := Prod.fst <$> x.run m₀

theorem readAt_of_run {α : Type} {m₀ m₁ : Mem} {x : MemM α} {a : α}
    (h : (x.run m₀).run = some (.ok (a, m₁))) : readAt m₀ x = pure a := by
  unfold readAt; rw [Result.eq_pure_of_run h]; rfl

theorem readAt_ok {α : Type} {m₀ : Mem} {x : MemM α} {a : α} (h : readAt m₀ x = pure a) :
    ∃ m₁, (x.run m₀).run = some (.ok (a, m₁)) := by
  obtain ⟨⟨b, m₁⟩, hx, rfl⟩ := Result.map_ok_inv (congrArg ExceptT.run h)
  exact ⟨m₁, hx⟩

/-- A function without memory whose answer is its generated definition (`r`, encoded by `enc`):
from a memory up to reads of `m₀` it has the values that the view's answer has from `m₀`. -/
theorem relLe_answer {le : Bool} {α : Type} {m₀ m : Mem} {x : Result (Value × Mem)} {r : Result α}
    (enc : α → Value) (hx : RelLe le Eq x ((fun v => (enc v, m)) <$> r))
    (henc : ∀ v, (enc v).noPtr = true) (hm : UpToReads m₀ m) :
    RelLe le (fun (p q : Value × Mem) => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
      x ((fun v => (enc v, m₀)) <$> r) := by
  refine hx.imp id fun h => ?_
  unfold RelR at h ⊢
  simp only [ExceptT.run_map] at h ⊢
  rcases hr : r.run with _ | (e | v) <;> rcases hxr : x.run with _ | (e' | p) <;>
    simp only [hr, hxr] at h ⊢ <;>
    first
      | exact h
      | (subst h; exact ⟨rfl, henc v, hm, rfl⟩)

/-- A run that agrees with a view (`execFunc_viewCalls`) whose value is the generated definition
(`r`, encoded by `enc`) is an answer at the function's callers. -/
theorem RelLe.answer {le : Bool} {α : Type} {m₀ : Mem} {x : Result (Value × Mem)} {r : Result α}
    {enc : α → Value}
    (h : RelLe le (fun (p q : Value × Mem) => p.1 = q.1 ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
      x ((fun v => (enc v, m₀)) <$> r))
    (henc : ∀ v, (enc v).noPtr = true) :
    RelLe le (fun (p q : Value × Mem) => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
      x ((fun v => (enc v, m₀)) <$> r) :=
  h.right (P := fun q => q.1.noPtr = true) (okR_map henc) fun _ _ ⟨h1, h2, h3⟩ hq =>
    ⟨h1, h1 ▸ hq, h2, h3⟩

theorem RelLe.of_eq {α : Type} {x y : Result α} (h : x = y) : RelLe false Eq x y := by
  subst h
  refine .inr ?_
  unfold RelR
  rcases x.run with _ | (e | v) <;> first | trivial | rfl

section Below
open Lean.Order

theorem RelLe.of_rel {α : Type} {x y : Result α} (h : x ⊑ y) : RelLe true Eq x y := by
  cases h with
  | bot => exact .inl ⟨rfl, rfl⟩
  | refl => exact (RelLe.of_eq rfl).weaken

/-- An approximation of a run that agrees with `y` is below `y`. -/
theorem RelLe.of_below {le : Bool} {α β : Type} {R : α → β → Prop} {x x' : Result α} {y : Result β}
    (hx : x' ⊑ x) (h : RelLe le R x y) : RelLe true R x' y := by
  cases hx with
  | bot => exact .inl ⟨rfl, rfl⟩
  | refl => exact h.weaken

theorem relR_symm {α β : Type} {R : α → β → Prop} {x : Result α} {y : Result β} (h : RelR R x y) :
    RelR (fun b a => R a b) y x := by
  unfold RelR at h ⊢
  rcases hx : x.run with _ | (e | a) <;> rcases hy : y.run with _ | (e' | b) <;> simp only [hx, hy] at h ⊢
  · exact h.symm
  · exact h

open Classical in
/-- **Completeness.** `execFunc_viewCalls` for callees whose answers are known where the view's oracle
has a behaviour: the step of an induction on the generated definition, whose approximation answers
the view's calls. -/
theorem execFunc_viewCalls_ge (prog : Prog) {m₀ m : Mem} (f : Func) (args : List Value)
    (call callV : Oracle) (V : InstId → Option (Array Value)) (VT : InstId → TyId)
    (S : List ViewCall)
    (hro : roBody f V VT S f.body.toList = true) (hargs : ArgsView m₀ f V VT args)
    (hpure : prog.ticked f.name = false) (hglob : GlobalsRo m₀ f)
    (hcall : ∀ c ∈ S, ∀ vs m, (∀ p ∈ c.slots, vs[p.1]? = args[p.2]?) → UpToReads m₀ m →
      RelLe true (fun (q p : Value × Mem) => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((callV c.name vs).run m₀) ((call c.name vs).run m))
    (hm : UpToReads m₀ m) (hdev : prog.device = none := by rfl) :
    RelLe true (fun (q p : Value × Mem) => p.1 = q.1 ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
      ((execFuncV prog callV V f args).run m₀) ((execFunc prog call f args).run m) := by
  -- `call`, without a behaviour where `callV` has none.
  let cut : Oracle := fun c vs => fun m => if ((callV c vs).run m₀).run = none then none else (call c vs).run m
  have hle : cut ⊑ call := fun c vs m => by
    show (if _ then _ else _ : Result (Value × Mem)) ⊑ _
    split
    · exact FlatOrder.rel.bot
    · exact FlatOrder.rel.refl
  have h := execFunc_viewCalls false prog f args cut callV V VT S hro hargs hpure hglob (fun c hc vs m hs hm => ?_) hm hdev
  · have hx : (execFunc prog cut f args).run m ⊑ (execFunc prog call f args).run m := execFunc_le hle prog f args m
    have h := relLe_false.1 h
    generalize (execFuncV prog callV V f args).run m₀ = y at h
    generalize (execFunc prog cut f args).run m = x at h hx
    cases hx with
    | bot =>
      refine .inl ⟨rfl, ?_⟩
      unfold RelR at h
      rcases hy : y.run with _ | (e | a)
      · rfl
      · rw [hy] at h; exact h.elim
      · rw [hy] at h; exact h.elim
    | refl => exact .inr (relR_symm h)
  · refine .inr ?_
    have hcall := hcall c hc vs m hs hm
    show RelR _ (if _ then _ else _ : Result (Value × Mem)) _
    split
    · unfold RelR; rename_i hn; rw [hn]; trivial
    · exact relR_symm (hcall.resolve_left fun h => ‹¬_› h.2)

/-- The result `z` of that step is the generated body `x` over the approximation. -/
theorem RelLe.view_step {α : Type} {m₀ : Mem} {x : Result α} {enc : α → Value} {y z : Result (Value × Mem)}
    (hz : z = (fun v => (enc v, m₀)) <$> x)
    (h : RelLe true (fun (q p : Value × Mem) => p.1 = q.1 ∧ UpToReads m₀ p.2 ∧ q.2 = m₀) z y)
    (henc : ∀ v, (enc v).noPtr = true) :
    RelLe true (fun (q p : Value × Mem) => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
      ((fun v => (enc v, m₀)) <$> x) y := by
  subst hz
  refine h.imp id fun h => ?_
  unfold RelR at h ⊢
  rcases hx : x.run with _ | (e | v) <;> rcases hy : y.run with _ | (e' | p) <;>
    simp only [ExceptT.run_map, hx, hy] at h ⊢ <;>
    first
    | exact h
    | exact ⟨h.1, h.1 ▸ henc _, h.2⟩

theorem execFuncV_le {o₁ o₂ : Oracle} (h : o₁ ⊑ o₂) (prog : Prog) (view : InstId → Option (Array Value))
    (f : Func) (args : List Value) : execFuncV prog o₁ view f args ⊑ execFuncV prog o₂ view f args := by
  have hrun : monotone (fun o : Oracle =>
      (execBody ⟨prog, f, args, o, view, []⟩ f.body.toList (fun _ => none)).run {}) :=
    monotone_stateTRun _ (execBody_mono prog f args view _ _) _
  have hmono : monotone (fun o : Oracle => execFuncV prog o view f args) := by
    unfold execFuncV
    apply monotone_ite _ _ _ _ (monotone_const _)
    repeat' (first
      | exact monotone_bind _ _ _ hrun (monotone_const _)
      | apply monotone_ite
      | (apply monotone_bind
         exact monotone_const _
         apply monotone_of_monotone_apply; intro))
  exact hmono _ _ h

open Classical in
/-- `G`, where an answer for a function of `ns` at `m₀` agrees with the program from every memory up to
reads. Elsewhere it has no behaviour. -/
noncomputable def viewAgreeing (p : Prog) [Models p] (ns : List String) (G : Oracle) (m₀ : Mem) : Oracle :=
  fun n args m => if n ∈ ns → ∀ m', UpToReads m₀ m' →
      RelLe true (fun (q p : Value × Mem) => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((G n args).run m₀) ((run p n args).run m')
    then (G n args).run m else stuck

theorem viewAgreeing_outer {p : Prog} [Models p] {ns : List String} {G : Oracle} {m₀ : Mem} {n : String} (hn : n ∉ ns)
    (args : List Value) : viewAgreeing p ns G m₀ n args = G n args := by
  funext m; simp only [viewAgreeing, hn, false_implies, ite_true]; rfl

theorem viewAgreeing_inner {p : Prog} [Models p] {ns : List String} {G : Oracle} {m₀ m : Mem} {n : String} (hn : n ∈ ns)
    (args : List Value) (hm : UpToReads m₀ m) :
    RelLe true (fun (q p : Value × Mem) => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
      ((viewAgreeing p ns G m₀ n args).run m₀) ((run p n args).run m) := by
  show RelLe true _ (viewAgreeing p ns G m₀ n args m₀) _
  unfold viewAgreeing
  split
  · rename_i h; exact h hn m hm
  · exact .inl ⟨rfl, rfl⟩

theorem viewAgreeing_le {p : Prog} [Models p] {ns : List String} {G : Oracle} {m₀ : Mem} : viewAgreeing p ns G m₀ ⊑ G :=
  fun n args m => by
    show viewAgreeing p ns G m₀ n args m ⊑ _
    unfold viewAgreeing
    split
    · exact PartialOrder.rel_refl
    · exact FlatOrder.rel.bot

/-- **Recursive views, exactly.** The body of a function `f` of `ns`, run with its view, does not leave
`viewAgreeing` when `G` is the body's value (`hview`, `hG`). The generated definitions are the least
answers with this property, which a certificate proves by their fixpoint induction for every oracle, so
they are below `viewAgreeing` and answer as the program (`viewAgreeing_ge`). -/
theorem viewAgreeing_closed {p : Prog} [Models p] {ns : List String} {G : Oracle} {m₀ : Mem} {f : Func} {n : String}
    {args : List Value} {α : Type} {enc : α → Value} {r : Result α}
    (hf : p.lookup n = some f)
    {V : InstId → Option (Array Value)} (VT : InstId → TyId) (S : List ViewCall)
    (hro : roBody f V VT S f.body.toList = true) (hargs : ArgsView m₀ f V VT args)
    (hpure : p.ticked f.name = false) (hglob : GlobalsRo m₀ f)
    (hview : (execFuncV p G V f args).run m₀ = (fun v => (enc v, m₀)) <$> r)
    (hG : (G n args).run m₀ = (fun v => (enc v, m₀)) <$> r)
    (henc : ∀ v, (enc v).noPtr = true)
    (houter : ∀ c ∈ S, c.name ∉ ns → ∀ vs m, (∀ p ∈ c.slots, vs[p.1]? = args[p.2]?) → UpToReads m₀ m →
      RelLe false (fun (p q : Value × Mem) => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((run p c.name vs).run m) ((G c.name vs).run m₀)) (hdev : p.device = none := by rfl) :
    (execFuncV p (viewAgreeing p ns G m₀) V f args).run m₀ ⊑ (viewAgreeing p ns G m₀ n args).run m₀ := by
  have hle : viewAgreeing p ns G m₀ ⊑ G := viewAgreeing_le
  rcases Result.stuck_or_eq (execFuncV_le hle p V f args m₀) with h | h
  · rw [show (execFuncV p (viewAgreeing p ns G m₀) V f args).run m₀ = stuck from h]
    exact FlatOrder.rel.bot
  · change (execFuncV p (viewAgreeing p ns G m₀) V f args).run m₀ = (execFuncV p G V f args).run m₀ at h
    rw [h]
    refine rel_of_eq ((hview.trans hG.symm).trans (ite_eq_left fun _ m hm => ?_).symm)
    have := execFunc_viewCalls_ge p f args (run p) (viewAgreeing p ns G m₀) V VT S hro hargs hpure hglob
      (fun c hc vs m hs hm => ?_) hm hdev
    · rw [h, hview, ← run_of_lookup hf] at this
      rw [hG]
      exact this.view_step rfl henc
    · by_cases hcn : c.name ∈ ns
      · exact viewAgreeing_inner hcn vs hm
      · rw [viewAgreeing_outer hcn]
        exact .inr (relR_symm (relLe_false.1 (houter c hc hcn vs m hs hm)))

/-- The generated definition below `viewAgreeing` answers as the program. -/
theorem viewAgreeing_ge {p : Prog} [Models p] {ns : List String} {G : Oracle} {m₀ m : Mem} {n : String} {args : List Value}
    {y : Result (Value × Mem)} (hn : n ∈ ns) (h : y ⊑ (viewAgreeing p ns G m₀ n args).run m₀) (hm : UpToReads m₀ m) :
    RelLe true (fun (q p : Value × Mem) => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
      y ((run p n args).run m) := (viewAgreeing_inner hn args hm).of_below h

/-- **Recursion.** Each function of `names` answers as `G`, where it has a behaviour, when it does so
under every approximation of the program that answers `names` that way (`hstep`: the function's own
composition step, `execFunc_viewCalls` with `le`). `ready` is what a caller has read: `Zig.readSlice`
of each slice argument succeeds from `m₀`. -/
theorem run_view_le {p : Prog} [Models p] {names : List String} {G : Mem → Oracle}
    {ready : Mem → String → List Value → Prop}
    (hstep : ∀ call : Oracle, call ⊑ run p →
      (∀ n ∈ names, ∀ m₀ args m, m₀.ClockWf → ready m₀ n args → UpToReads m₀ m →
        RelLe true (fun (p q : Value × Mem) =>
            p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
          ((call n args).run m) ((G m₀ n args).run m₀)) →
      ∀ n ∈ names, ∀ f, p.lookup n = some f →
      ∀ m₀ args m, m₀.ClockWf → ready m₀ n args → UpToReads m₀ m →
        RelLe true (fun (p q : Value × Mem) =>
            p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
          ((execFunc p call f args).run m) ((G m₀ n args).run m₀))
    (hb : NoModel p names := by first | exact NoModel.of_empty rfl | decide) :
    ∀ n ∈ names, ∀ m₀ args m, m₀.ClockWf → ready m₀ n args → UpToReads m₀ m →
      RelLe true (fun (p q : Value × Mem) =>
          p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((run p n args).run m) ((G m₀ n args).run m₀) := by
  refine (run.fixpoint_induct p (motive := fun r => r ⊑ run p ∧
    ∀ n ∈ names, ∀ m₀ args m, m₀.ClockWf → ready m₀ n args → UpToReads m₀ m →
      RelLe true (fun (p q : Value × Mem) =>
          p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((r n args).run m) ((G m₀ n args).run m₀)) ?_ ?_).2
  · apply admissible_and
    · exact fun c hc h => csup_le hc h
    · apply admissible_pi; intro n; apply admissible_imp
      apply admissible_pi; intro m₀; apply admissible_pi; intro args; apply admissible_pi; intro m
      apply admissible_imp; apply admissible_imp; apply admissible_imp
      exact admissible_apply (fun _ (o : List Value → MemM Value) => RelLe true _ ((o args).run m) _) n
        (admissible_apply (fun _ (x : MemM Value) => RelLe true _ (x.run m) _) args
          (admissible_apply (fun _ (r : Result (Value × Mem)) => RelLe true _ r _) m (relLe_adm _ _)))
  · rintro r ⟨hle, ih⟩
    refine ⟨fun name args => ?_, fun n hn m₀ args m hwf hr hm => ?_⟩
    · show (match p.lookup name with | some f => execFunc p r f args | none => modelCall p name args) ⊑ run p name args
      split
      · rename_i f hf
        rw [run_of_lookup hf]
        exact execFunc_le hle p f args
      · exact modelCall_le fun h => rel_of_eq (run_of_model h args).symm
    · show RelLe true _ ((match p.lookup n with
        | some f => execFunc p r f args | none => modelCall p n args : MemM Value).run m) _
      split
      · exact hstep r hle ih n hn _ ‹_› m₀ args m hwf hr hm
      · rw [modelCall_of_noModel hb hn]; exact .inl ⟨rfl, rfl⟩

end Below

end Air2Lean.Sem
