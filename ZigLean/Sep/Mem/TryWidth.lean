import ZigLean.Mem.ErrWidthLemmas
import ZigLean.Sep.Mem.TryPayload
import ZigLean.Sep.Fsym.AutoArith

/-!
# Pointer-form `try` under any `--error-limit` (L04, L10)

`Mem/Try.lean` and `Mem/TryPayload.lean` state the rules of an error union in memory for the
default 16-bit error integer. Here they are for a union whose error integer has `bits` bits, for
every admitted width (1 to 32, `ValidErrBits`) and every payload type: the operations of
`ZigLean/Mem/ErrWidth.lean`, which the translator emits for a compilation under another
`--error-limit`. The union's encoding is `Enc.errorUnionWithW bits` (no instance, since each width
is another layout of the same Lean type), written `errU bits α`.

* `errPayloadW_split`/`errPayloadW_join` (`@[fsym_view]`): the payload of an owned union as a cell
  of its own, at which any typed rule applies (another element type, `Mem/EncViews.lean`);
* `tryPayloadPtrW`, `errCodeAtW`, `errIsErrAtW`, their `finite…W` forms and the payload load, on
  an owned union (`pts`) and on a read share (`…_spts`), local in a thread;
* the payload store, `errSetOkW` with the payload write after it, and the whole-union load and
  store over a finite domain (`errorUnionEncW`), on an owned union.

Proof-only: not reachable from `ZigLean.lean`.
-/

namespace Zig

open Assn

section

open FAssn

/-- The encoding of `E!α` with a `bits`-bit error integer. -/
abbrev errU (bits : Nat) (α : Type) [Enc α] : Enc (Except ErrName α) :=
  Enc.errorUnionWithW bits (inferInstance : Enc α)

/-- `up (pts⟨bits⟩ q a u)`: an owned union `u` at `q` (alignment `a`) whose error integer has `bits`
bits. A notation, so that `fsym` meets the cell `pts` itself. -/
scoped notation "pts⟨" bits "⟩" => @Zig.pts _ (Zig.Enc.errorUnionWithW bits inferInstance)

/-- `spts⟨bits⟩ q a φ u`: a read share `φ` of such a union. -/
scoped notation "spts⟨" bits "⟩" => @Zig.spts _ (Zig.Enc.errorUnionWithW bits inferInstance)

/-- Byte offsets of the error code and of the payload. -/
abbrev codeOff (bits : Nat) (α : Type) [Enc α] : Nat :=
  (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1
abbrev payOff (bits : Nat) (α : Type) [Enc α] : Nat :=
  (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).2

/-! ## The bytes of a union -/

section Bytes

variable {bits : Nat} {α : Type} [Enc α] {bs : Array Byte} {u : Except ErrName α}

theorem errU_bounds (bits : Nat) (α : Type) [Enc α] :
    codeOff bits α + errCodeSize bits ≤ (errU bits α).size ∧
      payOff bits α + Enc.size α ≤ (errU bits α).size ∧
      (codeOff bits α + errCodeSize bits ≤ payOff bits α ∨
        payOff bits α + Enc.size α ≤ codeOff bits α) :=
  errUnionW_bounds bits (Enc.size α) (Enc.align α)

theorem errU_size_pos (h0 : 0 < bits) (h1 : bits ≤ 32) : 0 < (errU bits α).size := by
  have := (errU_bounds bits α).1
  have := errCodeSize_pos ⟨h0, h1⟩
  omega

/-- The bytes of a union `u`: the error code reads `u`'s tag, and on success the payload bytes
decode to the payload. -/
theorem errU_decode_tag (h : (errU bits α).decode bs = pure u) :
    errOfBytesW bits (bs.extract (codeOff bits α) (codeOff bits α + errCodeSize bits)) =
        pure (errTagOf u) ∧
      ∀ x, u = .ok x →
        Enc.decode (bs.extract (payOff bits α) (payOff bits α + Enc.size α)) = pure x := by
  replace h : (do
      match ← errOfBytesW bits (bs.extract (codeOff bits α) (codeOff bits α + errCodeSize bits)) with
      | none => .ok <$> (Enc.decode (bs.extract (payOff bits α) (payOff bits α + Enc.size α)) :
          Result α)
      | some e => pure (.error e) : Result (Except ErrName α)) = pure u := h
  generalize errOfBytesW bits (bs.extract (codeOff bits α) (codeOff bits α + errCodeSize bits)) = r
    at h ⊢
  generalize (Enc.decode (bs.extract (payOff bits α) (payOff bits α + Enc.size α)) : Result α) = q
    at h ⊢
  match r, q, h with
  | (none : Option _), _, h => simp [bind, ExceptT.bind, ExceptT.mk, pure, ExceptT.pure] at h
  | some (.error _), _, h =>
    simp [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure] at h
    cases h
  | some (.ok none), none, h => simp [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure,
      ExceptT.pure, Functor.map, ExceptT.map] at h
  | some (.ok none), some (.error _), h =>
    simp [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure, Functor.map,
      ExceptT.map] at h
    cases h
  | some (.ok none), some (.ok x), h =>
    simp [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure, Functor.map,
      ExceptT.map] at h
    cases h
    exact ⟨rfl, fun y hy => by cases hy; rfl⟩
  | some (.ok (some e)), _, h =>
    simp [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure] at h
    cases h
    exact ⟨rfl, fun y hy => by cases hy⟩

/-- Bytes whose error code is "no error" and whose payload bytes decode to `y` are `.ok y`. -/
theorem errU_decode_of_parts {y : α}
    (hc : errOfBytesW bits (bs.extract (codeOff bits α) (codeOff bits α + errCodeSize bits)) =
      pure none)
    (hp : Enc.decode (bs.extract (payOff bits α) (payOff bits α + Enc.size α)) = pure y) :
    (errU bits α).decode bs = pure (.ok y) := by
  show (do
      match ← errOfBytesW bits (bs.extract (codeOff bits α) (codeOff bits α + errCodeSize bits)) with
      | none => .ok <$> (Enc.decode (bs.extract (payOff bits α) (payOff bits α + Enc.size α)) :
          Result α)
      | some e => pure (.error e) : Result (Except ErrName α)) = _
  rw [hc, hp]
  rfl

/-- Payload bytes `cs` of a `y` written into a union whose code is "no error" make `.ok y`. -/
theorem errU_decode_write {cs : Array Byte} {y : α} (hs : bs.size = (errU bits α).size)
    (hc : errOfBytesW bits (bs.extract (codeOff bits α) (codeOff bits α + errCodeSize bits)) =
      pure none)
    (hcs : cs.size = Enc.size α) (hy : Enc.decode cs = pure y) :
    (errU bits α).decode (writeBytes bs (payOff bits α) cs) = pure (.ok y) := by
  obtain ⟨h1, h2, hd⟩ := errU_bounds bits α
  refine errU_decode_of_parts ?_ ?_
  · rw [extract_writeBytes_disjoint bs (payOff bits α) cs (codeOff bits α) (errCodeSize bits)
      (by omega) (by omega) (by omega)]
    exact hc
  · have t := extract_writeBytes bs (payOff bits α) cs (by omega)
    rw [hcs] at t
    rw [t]; exact hy

/-- The payload of a union `.ok _` is a part of it (`PartOf`). -/
theorem errPayloadW_part (h0 : 0 < bits) (h1 : bits ≤ 32) :
    @PartOf (Except ErrName α) α (errU bits α) _ (payOff bits α) Except.ok := by
  obtain ⟨hB1, hB2, hBd⟩ := errU_bounds bits α
  have hn := errCodeSize_pos ⟨h0, h1⟩
  exact @PartOf.mk _ _ (errU bits α) _ _ _ hB2 (show Enc.size α < (errU bits α).size by omega)
    (fun _ hd => (errU_decode_tag hd).2 _ rfl)
    (fun hs hd hc hv => errU_decode_write hs (errU_decode_tag hd).1 hc hv)

/-- The encoding over a finite domain writes a union whose error is in the domain as the plain
encoding does, … -/
theorem errorUnionEncW_encode {d : ErrorDomain} (hdom : (errTagOf u).all d.names.contains = true) :
    (errorUnionEncW bits d inferInstance).encode u = (errU bits α).encode u := by
  cases u with
  | ok => rfl
  | error e =>
    simp only [errTagOf, Option.all_some] at hdom
    show (if d.names.contains e then _ else _) = _
    simp only [hdom, ↓reduceIte]

/-- … and reads it as the plain encoding does. -/
theorem errorUnionEncW_decode {d : ErrorDomain} (h : (errU bits α).decode bs = pure u)
    (hdom : (errTagOf u).all d.names.contains = true) :
    (errorUnionEncW bits d inferInstance).decode bs = pure u := by
  unfold errorUnionEncW
  show (do let v ← (errU bits α).decode bs; _) = _
  rw [h]
  cases u with
  | ok => rfl
  | error e =>
    simp only [errTagOf, Option.all_some] at hdom
    show (if d.names.contains e then _ else _) = _
    simp only [hdom, ↓reduceIte]

end Bytes

/-! ## The payload as a cell of its own -/

section Views

variable {bits : Nat} {α : Type} [Enc α] {q : Ptr} {a : Nat}

/-- **The rest of a union `.ok _`** beside its payload, at width `bits` (`errOkRest`). -/
abbrev errOkRestW (bits : Nat) (α : Type) [Enc α] (q : Ptr) (a : Nat) : Assn :=
  @partRest (Except ErrName α) α (errU bits α) _ Except.ok (payOff bits α) q a

/-- **The payload of an owned union `.ok x` as a cell of its own** (`errPayload_split` at every
admitted width). -/
@[fsym_view] theorem errPayloadW_split {x : α} {a' : Nat} (h0 : 0 < bits) (h1 : bits ≤ 32)
    (ha : a' ∣ a) (hpo : a' ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).2) :
    EUpd (up (pts⟨bits⟩ q a (Except.ok x)))
      (up (pts (errPayloadPtrW bits α q) a' x) ⋆ up (errOkRestW bits α q a)) :=
  @part_split _ _ (errU bits α) _ _ _ _ _ (errPayloadW_part h0 h1) _ _ ha hpo

/-- **A payload cell and the rest of its union are the union**, holding the cell's value `y`. -/
@[fsym_view] theorem errPayloadW_join {y : α} {a' : Nat} (h0 : 0 < bits) (h1 : bits ≤ 32) :
    EUpd (up (pts (errPayloadPtrW bits α q) a' y) ⋆ up (errOkRestW bits α q a))
      (up (pts⟨bits⟩ q a (Except.ok y))) :=
  @part_join _ _ (errU bits α) _ _ _ _ _ (errPayloadW_part h0 h1) _ _

end Views

/-! ## The payload pointer in the arithmetic solver -/

/-- The payload pointer of a union is the payload's offset past it (`errPayloadPtr_off`). -/
@[fsym_arith] theorem errPayloadPtrW_off (bits : Nat) (α : Type) [Enc α] (p : Ptr) :
    (errPayloadPtrW bits α p).off =
      p.off + ((errUnionOffsetsW bits (Enc.size α) (Enc.align α)).2 : Nat) := rfl

open Lean Meta Simp in
/-- The payload's offset at a known width in a union of a closed type, as a literal
(`reduceErrPayloadOffset`). -/
dsimproc [fsym_arith] reduceErrPayloadOffsetW (Prod.snd (errUnionOffsetsW _ _ _)) := fun e => do
  unless !e.hasFVar && !e.hasMVar do return .continue
  let v ← whnfD e
  let some n := v.nat? <|> v.rawNatLit? | return .continue
  return .done (mkNatLit n)

/-! ## Reads of the error code, from readable bytes

`UnionAt … u P`: `P` reads the bytes of a union `u` at `q`, owned or shared. The reads of the
error code are stated once from it, and `P` stays as it was. -/

section Code

variable {bits : Nat} {α : Type} [Enc α] {q : Ptr} {a al : Nat} {P : FAssn}
  {u : Except ErrName α} {e : ErrName} {d : ErrorDomain}

/-- `P` reads the bytes of the union `u` at `q` (alignment `a`). -/
def UnionAt (bits : Nat) {α : Type} [Enc α] (q : Ptr) (a : Nat) (u : Except ErrName α)
    (P : FAssn) : Prop :=
  0 < bits ∧ bits ≤ 32 ∧ ∃ bs : Array Byte, bs.size = (errU bits α).size ∧
    (errU bits α).decode bs = pure u ∧ ReadAt q a bs P

/-- The payload pointer or the error of a union at `q`. -/
def tryViewW (bits : Nat) (α : Type) [Enc α] (q : Ptr) : Except ErrName α → Except ErrName Ptr
  | .ok _ => .ok (errPayloadPtrW bits α q)
  | .error e => .error e

attribute [fsym_norm, fsym_arith] tryViewW

/-- The read of the error code that every operation starts with. -/
def codeReadW (bits : Nat) (α : Type) [Enc α] (al : Nat) (q : Ptr) : MemM (Option ErrName) := do
  liftM (errOfBytesW bits (← Zig.loadBytes (q.add (codeOff bits α)) (errCodeSize bits)
    (Nat.min al (errCodeAlign bits))))

/-- The code read, then `k` of its tag. -/
theorem UnionAt.code_bind {β : Type} {k : Option ErrName → MemM β} {Q : β → FAssn}
    (h : UnionAt bits q a u P) (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1)
    (hk : FTotalTriple P (k (errTagOf u)) Q) :
    FTotalTriple P (codeReadW bits α al q >>= k) Q := by
  obtain ⟨h0, h1, bs, hs, hd, hr⟩ := h
  have hb := (errU_bounds bits α).1
  have hc : codeOff bits α + errCodeSize bits ≤ bs.size := by rw [hs]; exact hb
  unfold codeReadW
  rw [bind_assoc]
  refine FTotalTriple.bind (FTotalTriple.loadBytes_of (hr.shift hal heo hc)
    (errCodeSize_pos ⟨h0, h1⟩) (by simp only [Array.size_extract]; omega)) fun x =>
    FTotalTriple.lift fun hx => ?_
  subst hx
  rw [(errU_decode_tag hd).1, liftM_pure, pure_bind]
  exact hk

/-- A pointer into the union's bytes, or one past them, is formed. -/
theorem UnionAt.formed (h : UnionAt bits q a u P) :
    FTotalTriple P (ptrProject q (errPayloadPtrW bits α))
      (fun r => ⟪r = errPayloadPtrW bits α q⟫ ⋆ P) := by
  obtain ⟨h0, h1, bs, hs, -, hr⟩ := h
  have hb := (errU_bounds bits α).2.1
  have hpos := errU_size_pos (α := α) h0 h1
  refine FTotalTriple.of_read fun m r rF hh hp _ => ?_
  obtain ⟨b, blk, hpb, hblk, -, hoff, -, -, hx⟩ := hr m r rF hh hp
  obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.mp (hx (bs.size - 1) (by omega))
  exact ptrProject_add_run (inBounds_of hpb hblk hoff (by omega))
    (inBounds_of (p := q.add (payOff bits α)) hpb hblk (by simp only [Ptr.add]; omega)
      (by simp only [Ptr.add]; omega))

namespace FTotalTriple

theorem tryPayloadPtrW_of (h : UnionAt bits q a u P) (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1) :
    FTotalTriple P (Zig.tryPayloadPtrW bits α al q) (fun r => ⟪r = tryViewW bits α q u⟫ ⋆ P) := by
  show FTotalTriple P (do
    let t ← codeReadW bits α al q
    match t with
    | some e => pure (Except.error e : Except ErrName Ptr)
    | none => (Except.ok <$> ptrProject q (errPayloadPtrW bits α) : MemM (Except ErrName Ptr))) _
  refine h.code_bind (k := fun t => match t with
    | some e => pure (Except.error e : Except ErrName Ptr)
    | none => (Except.ok <$> ptrProject q (errPayloadPtrW bits α) : MemM (Except ErrName Ptr)))
    hal heo ?_
  cases u with
  | error e => exact pure_read rfl
  | ok x =>
    show FTotalTriple P (Except.ok <$> ptrProject q (errPayloadPtrW bits α)) _
    rw [map_eq_pure_bind]
    exact bind h.formed fun y => lift fun hy => pure_read (by subst hy; rfl)

theorem errCodeAtW_of (h : UnionAt bits q a (Except.error e : Except ErrName α) P)
    (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1) :
    FTotalTriple P (Zig.errCodeAtW bits α al q) (fun r => ⟪r = e⟫ ⋆ P) := by
  show FTotalTriple P (do
    let t ← codeReadW bits α al q
    match t with
    | some e => pure e
    | none => throw .unspecified) _
  exact h.code_bind (k := fun t => match t with
    | some e => pure e
    | none => throw .unspecified) hal heo (pure_read rfl)

theorem errIsErrAtW_of (h : UnionAt bits q a u P) (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1) :
    FTotalTriple P (Zig.errIsErrAtW bits α al q) (fun r => ⟪r = (errTagOf u).isSome⟫ ⋆ P) := by
  show FTotalTriple P (do
    let t ← codeReadW bits α al q
    pure t.isSome) _
  exact h.code_bind (k := fun t => pure t.isSome) hal heo (pure_read rfl)

theorem finiteTryPayloadPtrW_of (h : UnionAt bits q a u P)
    (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1)
    (hdom : (errTagOf u).all d.names.contains = true) :
    FTotalTriple P (Zig.finiteTryPayloadPtrW bits d α al q)
      (fun r => ⟪r = tryViewW bits α q u⟫ ⋆ P) := by
  unfold Zig.finiteTryPayloadPtrW
  refine bind (tryPayloadPtrW_of h hal heo) fun x => lift fun hx => ?_
  subst hx
  have e : requireErrorUnion d (tryViewW bits α q u) = pure (tryViewW bits α q u) := by
    cases u with
    | ok => rfl
    | error e =>
      simp only [errTagOf, Option.all_some] at hdom
      show (if d.names.contains e then _ else _) = _
      simp only [hdom, ↓reduceIte]
  rw [e]
  exact pure_read rfl

theorem finiteErrCodeAtW_of (h : UnionAt bits q a (Except.error e : Except ErrName α) P)
    (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1)
    (hdom : d.names.contains e = true) :
    FTotalTriple P (Zig.finiteErrCodeAtW bits d α al q) (fun r => ⟪r = e⟫ ⋆ P) := by
  unfold Zig.finiteErrCodeAtW
  refine bind (errCodeAtW_of h hal heo) fun x => lift fun hx => ?_
  subst hx
  have e' : requireError d x = pure x := by unfold requireError; simp only [hdom, ↓reduceIte]
  rw [e']
  exact pure_read rfl

theorem finiteErrIsErrAtW_of (h : UnionAt bits q a u P)
    (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1)
    (hdom : (errTagOf u).all d.names.contains = true) :
    FTotalTriple P (Zig.finiteErrIsErrAtW bits d α al q)
      (fun r => ⟪r = (errTagOf u).isSome⟫ ⋆ P) := by
  show FTotalTriple P (do
    let t ← codeReadW bits α al q
    match t with
    | some e => do let _ ← liftM (requireError d e); pure true
    | none => pure false) _
  refine h.code_bind (k := fun t => match t with
    | some e => do let _ ← liftM (requireError d e); pure true
    | none => pure false) hal heo ?_
  cases u with
  | ok => exact pure_read rfl
  | error e =>
    simp only [errTagOf, Option.all_some] at hdom
    have e' : requireError d e = pure e := by unfold requireError; simp only [hdom, ↓reduceIte]
    show FTotalTriple P (do let _ ← liftM (requireError d e); pure true) _
    rw [e', liftM_pure, pure_bind]
    exact pure_read rfl

end FTotalTriple

end Code

/-! ## Owned unions and read shares -/

section Values

variable {bits : Nat} {α : Type} [Enc α] {q : Ptr} {a al b : Nat} {φ : Frac}
  {u : Except ErrName α} {x : α} {e : ErrName} {d : ErrorDomain}

namespace FTotalTriple

/-- A read of an owned union from the read of its bytes. -/
theorem ptsW_read {β : Type} {c : MemM β} {v : β} (h0 : 0 < bits) (h1 : bits ≤ 32)
    (h : ∀ P, UnionAt bits q a u P → FTotalTriple P c (fun r => ⟪r = v⟫ ⋆ P)) :
    FTotalTriple (up (pts⟨bits⟩ q a u)) c (fun r => ⟪r = v⟫ ⋆ up (pts⟨bits⟩ q a u)) :=
  @pts_read _ _ (errU bits α) _ _ _ _ _ fun bs hs hd =>
    h _ ⟨h0, h1, bs, hs, hd, ReadAt.region (by rw [hs]; exact errU_size_pos h0 h1)⟩

/-- A read of a shared union from the read of its bytes. -/
theorem sptsW_read {β : Type} {c : MemM β} {v : β} (h0 : 0 < bits) (h1 : bits ≤ 32)
    (h : ∀ P, UnionAt bits q a u P → FTotalTriple P c (fun r => ⟪r = v⟫ ⋆ P)) :
    FTotalTriple (spts⟨bits⟩ q a φ u) c (fun r => ⟪r = v⟫ ⋆ spts⟨bits⟩ q a φ u) :=
  @spts_read _ _ _ _ (errU bits α) _ _ _ _ fun _ _ _ bs P ha hs hd hr =>
    h P ⟨h0, h1, bs, hs, hd, ReadAt.of_bytesRead hr ha (by rw [hs]; exact errU_size_pos h0 h1)⟩

/-- **Pointer-form `try`**, an owned union of width `bits`. -/
@[fsym] theorem tryPayloadPtrW (h0 : 0 < bits) (h1 : bits ≤ 32)
    (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1) :
    FTotalTriple (up (pts⟨bits⟩ q a u))
      (Zig.tryPayloadPtrW bits α al q) (fun r => ⟪r = tryViewW bits α q u⟫ ⋆
        up (pts⟨bits⟩ q a u)) :=
  ptsW_read h0 h1 fun _ h => tryPayloadPtrW_of h hal heo

/-- **The error** of a union that holds one, an owned union of width `bits`. -/
@[fsym] theorem errCodeAtW (h0 : 0 < bits) (h1 : bits ≤ 32)
    (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1) :
    FTotalTriple (up (pts⟨bits⟩ q a (Except.error e : Except ErrName α)))
      (Zig.errCodeAtW bits α al q) (fun r => ⟪r = e⟫ ⋆
        up (pts⟨bits⟩ q a (Except.error e : Except ErrName α))) :=
  ptsW_read h0 h1 fun _ h => errCodeAtW_of h hal heo

/-- **Is it an error**, an owned union of width `bits`. -/
@[fsym] theorem errIsErrAtW (h0 : 0 < bits) (h1 : bits ≤ 32)
    (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1) :
    FTotalTriple (up (pts⟨bits⟩ q a u))
      (Zig.errIsErrAtW bits α al q) (fun r => ⟪r = (errTagOf u).isSome⟫ ⋆
        up (pts⟨bits⟩ q a u)) :=
  ptsW_read h0 h1 fun _ h => errIsErrAtW_of h hal heo

/-- **Pointer-form `try`** with a finite error domain, an owned union of width `bits`. -/
@[fsym] theorem finiteTryPayloadPtrW (h0 : 0 < bits) (h1 : bits ≤ 32)
    (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1)
    (hdom : (errTagOf u).all d.names.contains = true) :
    FTotalTriple (up (pts⟨bits⟩ q a u))
      (Zig.finiteTryPayloadPtrW bits d α al q) (fun r => ⟪r = tryViewW bits α q u⟫ ⋆
        up (pts⟨bits⟩ q a u)) :=
  ptsW_read h0 h1 fun _ h => finiteTryPayloadPtrW_of h hal heo hdom

/-- **The error** with a finite error domain, an owned union of width `bits`. -/
@[fsym] theorem finiteErrCodeAtW (h0 : 0 < bits) (h1 : bits ≤ 32)
    (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1)
    (hdom : d.names.contains e = true) :
    FTotalTriple (up (pts⟨bits⟩ q a (Except.error e : Except ErrName α)))
      (Zig.finiteErrCodeAtW bits d α al q) (fun r => ⟪r = e⟫ ⋆
        up (pts⟨bits⟩ q a (Except.error e : Except ErrName α))) :=
  ptsW_read h0 h1 fun _ h => finiteErrCodeAtW_of h hal heo hdom

/-- **Is it an error** with a finite error domain, an owned union of width `bits`. -/
@[fsym] theorem finiteErrIsErrAtW (h0 : 0 < bits) (h1 : bits ≤ 32)
    (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1)
    (hdom : (errTagOf u).all d.names.contains = true) :
    FTotalTriple (up (pts⟨bits⟩ q a u))
      (Zig.finiteErrIsErrAtW bits d α al q) (fun r => ⟪r = (errTagOf u).isSome⟫ ⋆
        up (pts⟨bits⟩ q a u)) :=
  ptsW_read h0 h1 fun _ h => finiteErrIsErrAtW_of h hal heo hdom

/-- **Pointer-form `try`**, a shared union of width `bits`. -/
@[fsym] theorem tryPayloadPtrW_spts (h0 : 0 < bits) (h1 : bits ≤ 32)
    (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1) :
    FTotalTriple (spts⟨bits⟩ q a φ u)
      (Zig.tryPayloadPtrW bits α al q) (fun r => ⟪r = tryViewW bits α q u⟫ ⋆
        spts⟨bits⟩ q a φ u) :=
  sptsW_read h0 h1 fun _ h => tryPayloadPtrW_of h hal heo

/-- **The error** of a union that holds one, a shared union of width `bits`. -/
@[fsym] theorem errCodeAtW_spts (h0 : 0 < bits) (h1 : bits ≤ 32)
    (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1) :
    FTotalTriple (spts⟨bits⟩ q a φ (Except.error e : Except ErrName α))
      (Zig.errCodeAtW bits α al q) (fun r => ⟪r = e⟫ ⋆
        spts⟨bits⟩ q a φ (Except.error e : Except ErrName α)) :=
  sptsW_read h0 h1 fun _ h => errCodeAtW_of h hal heo

/-- **Is it an error**, a shared union of width `bits`. -/
@[fsym] theorem errIsErrAtW_spts (h0 : 0 < bits) (h1 : bits ≤ 32)
    (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1) :
    FTotalTriple (spts⟨bits⟩ q a φ u)
      (Zig.errIsErrAtW bits α al q) (fun r => ⟪r = (errTagOf u).isSome⟫ ⋆
        spts⟨bits⟩ q a φ u) :=
  sptsW_read h0 h1 fun _ h => errIsErrAtW_of h hal heo

/-- **Pointer-form `try`** with a finite error domain, a shared union of width `bits`. -/
@[fsym] theorem finiteTryPayloadPtrW_spts (h0 : 0 < bits) (h1 : bits ≤ 32)
    (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1)
    (hdom : (errTagOf u).all d.names.contains = true) :
    FTotalTriple (spts⟨bits⟩ q a φ u)
      (Zig.finiteTryPayloadPtrW bits d α al q) (fun r => ⟪r = tryViewW bits α q u⟫ ⋆
        spts⟨bits⟩ q a φ u) :=
  sptsW_read h0 h1 fun _ h => finiteTryPayloadPtrW_of h hal heo hdom

/-- **The error** with a finite error domain, a shared union of width `bits`. -/
@[fsym] theorem finiteErrCodeAtW_spts (h0 : 0 < bits) (h1 : bits ≤ 32)
    (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1)
    (hdom : d.names.contains e = true) :
    FTotalTriple (spts⟨bits⟩ q a φ (Except.error e : Except ErrName α))
      (Zig.finiteErrCodeAtW bits d α al q) (fun r => ⟪r = e⟫ ⋆
        spts⟨bits⟩ q a φ (Except.error e : Except ErrName α)) :=
  sptsW_read h0 h1 fun _ h => finiteErrCodeAtW_of h hal heo hdom

/-- **Is it an error** with a finite error domain, a shared union of width `bits`. -/
@[fsym] theorem finiteErrIsErrAtW_spts (h0 : 0 < bits) (h1 : bits ≤ 32)
    (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1)
    (hdom : (errTagOf u).all d.names.contains = true) :
    FTotalTriple (spts⟨bits⟩ q a φ u)
      (Zig.finiteErrIsErrAtW bits d α al q) (fun r => ⟪r = (errTagOf u).isSome⟫ ⋆
        spts⟨bits⟩ q a φ u) :=
  sptsW_read h0 h1 fun _ h => finiteErrIsErrAtW_of h hal heo hdom

/-- **Load of the payload** of a union that holds `.ok x`, through its payload pointer. -/
@[fsym] theorem errPayloadW_load (hn : 0 < Enc.size α) (hb : b ∣ a)
    (hpo : b ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).2) :
    FTotalTriple (up (pts⟨bits⟩ q a (Except.ok x)))
      (Zig.load α b (errPayloadPtrW bits α q)) (fun r => ⟪r = x⟫ ⋆
        up (pts⟨bits⟩ q a (Except.ok x))) :=
  @field_loadAt _ _ (errU bits α) _ _ _ _ _ _ _ hn hb hpo (errU_bounds bits α).2.1
    fun _ _ h => (errU_decode_tag h).2 _ rfl

/-- **Load of the payload** of a shared union that holds `.ok x`, through its payload pointer. -/
@[fsym] theorem errPayloadW_sload (hn : 0 < Enc.size α) (hb : b ∣ a)
    (hpo : b ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).2) :
    FTotalTriple (spts⟨bits⟩ q a φ (Except.ok x))
      (Zig.load α b (errPayloadPtrW bits α q)) (fun r => ⟪r = x⟫ ⋆
        spts⟨bits⟩ q a φ (Except.ok x)) :=
  @spts_read _ _ _ _ (errU bits α) _ _ _ _ fun _ _ _ _ _ ha hs hd hr =>
    load_of_read (k := payOff bits α) hr hn (by rw [hs]; exact (errU_bounds bits α).2.1)
      (mod_add_dvd ha hb hpo) ((errU_decode_tag hd).2 _ rfl)

/-- **Store of the payload** of a union that holds `.ok x`: it then holds `.ok y`. -/
@[fsym] theorem errPayloadW_store [LawfulEnc α] (y : α) (hn : 0 < Enc.size α) (hb : b ∣ a)
    (hpo : b ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).2) :
    FTotalTriple (up (pts⟨bits⟩ q a (Except.ok x)))
      (Zig.store b (errPayloadPtrW bits α q) y)
      (fun _ => up (pts⟨bits⟩ q a (Except.ok y))) :=
  @field_storeAt _ _ (errU bits α) _ _ _ _ _ _ _ _ y hn hb hpo (errU_bounds bits α).2.1
    fun _ hs h => errU_decode_write hs (errU_decode_tag h).1 (LawfulEnc.size_encode y)
      (LawfulEnc.decode_encode y)

/-- **Load of a whole union** with a finite error domain. -/
@[fsym] theorem load_finiteW (h0 : 0 < bits) (h1 : bits ≤ 32) (hb : b ∣ a)
    (hdom : (errTagOf u).all d.names.contains = true) :
    FTotalTriple (up (pts⟨bits⟩ q a u))
      (@Zig.load (Except ErrName α) (errorUnionEncW bits d inferInstance) b q) (fun r => ⟪r = u⟫ ⋆
        up (pts⟨bits⟩ q a u)) :=
  @field_load0 _ _ (errU bits α) (errorUnionEncW bits d inferInstance) q a b u u
    (errU_size_pos h0 h1) hb (Nat.le_refl _) fun bs hs hd => by
      have e : bs.extract 0 (errU bits α).size = bs := by rw [← hs, Array.extract_size]
      show (errorUnionEncW bits d inferInstance).decode (bs.extract 0 (errU bits α).size) = _
      rw [e]
      exact errorUnionEncW_decode hd hdom

/-- **Store of a whole union** with the plain encoding (an `anyerror` union). -/
@[fsym] theorem store_unionW [LawfulEnc α] (w : Except ErrName α) (h0 : 0 < bits) (h1 : bits ≤ 32)
    (hb : b ∣ a) :
    FTotalTriple (up (pts⟨bits⟩ q a u))
      (@Zig.store (Except ErrName α) (Enc.errorUnionWithW bits inferInstance) b q w)
      (fun _ => up (pts⟨bits⟩ q a w)) := by
  have hl := errorUnionWithW_lawful ⟨h0, h1⟩ (inferInstance : Enc α) inferInstance
  refine @field_store0 _ _ (errU bits α) (errU bits α) q a b hl _ _ w (errU_size_pos h0 h1) hb
    (Nat.le_refl _) fun bs hs _ => ?_
  have hw := @LawfulEnc.size_encode _ (errU bits α) hl w
  have e2 : writeBytes bs 0 ((errU bits α).encode w) = (errU bits α).encode w := by
    simp [writeBytes_eq, hw, hs]
  rw [e2]; exact @LawfulEnc.decode_encode _ (errU bits α) hl w

/-- **Store of a whole union** with a finite error domain. -/
@[fsym] theorem store_finiteW [LawfulEnc α] (w : Except ErrName α) (h0 : 0 < bits) (h1 : bits ≤ 32)
    (hb : b ∣ a) (hdom : (errTagOf w).all d.names.contains = true) :
    FTotalTriple (up (pts⟨bits⟩ q a u))
      (@Zig.store (Except ErrName α) (errorUnionEncW bits d inferInstance) b q w)
      (fun _ => up (pts⟨bits⟩ q a w)) := by
  have e : @Zig.store (Except ErrName α) (errorUnionEncW bits d inferInstance) b q w =
      @Zig.store (Except ErrName α) (errU bits α) b q w := by
    unfold Zig.store; rw [errorUnionEncW_encode hdom]
  rw [e]
  exact store_unionW w h0 h1 hb

end FTotalTriple

/-! ### Setting the error code to "no error" (`errunion_payload_ptr_set`) -/

/-- A union whose error code is "no error", with any payload bytes: the result of `errSetOkW`,
until the payload is written (`errOkSlotW_store`). -/
def errOkSlotW (bits : Nat) (α : Type) [Enc α] (q : Ptr) (a : Nat) : FAssn :=
  FAssn.ex fun bs : Array Byte => ⟪bs.size = (errU bits α).size ∧
    errOfBytesW bits (bs.extract (codeOff bits α) (codeOff bits α + errCodeSize bits)) =
      pure none⟫ ⋆ up (Zig.region q a bs)

/-- **`errSetOkW`** on an owned union. -/
@[fsym] theorem FTotalTriple.errSetOkW (h0 : 0 < bits) (h1 : bits ≤ 32)
    (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1) :
    FTotalTriple (up (pts⟨bits⟩ q a u))
      (Zig.errSetOkW bits α al q)
      (fun r => ⟪r = errPayloadPtrW bits α q⟫ ⋆ errOkSlotW bits α q a) :=
  @FTotalTriple.pts_bytes _ _ (errU bits α) _ _ _ _ _ fun bs hs _ => by
    obtain ⟨hc, hp, -⟩ := errU_bounds bits α
    have hn := errCodeSize_pos ⟨h0, h1⟩
    have hz := errBytesW_size bits none
    have hfit : codeOff bits α + (errBytesW bits none).size ≤ bs.size := by omega
    have hw := writeBytes_size bs (codeOff bits α) (errBytesW bits none) hfit
    show FTotalTriple _ (Zig.storeBytes (q.add (codeOff bits α)) (Nat.min al (errCodeAlign bits))
      (errBytesW bits none) >>= fun _ => ptrProject q (errPayloadPtrW bits α)) _
    refine FTotalTriple.bind (FTotalTriple.region_storeBytes (by omega) hal heo hfit) fun _ => ?_
    refine (FTotalTriple.region_ptrProject (k := (payOff bits α : Int)) (by omega) (by omega)
      (by omega)).post fun _ _ h => ?_
    obtain ⟨e, hr⟩ := sep_lift.mp h
    refine sep_lift.mpr ⟨e, _, sep_lift.mpr ⟨⟨hw.trans hs, ?_⟩, hr⟩⟩
    have t := extract_writeBytes bs (codeOff bits α) (errBytesW bits none) hfit
    rw [hz] at t
    rw [t]
    exact errOfBytesW_errBytesW ⟨h0, h1⟩ none

/-- **The payload write** after `errSetOkW`: the union holds the payload. -/
@[fsym] theorem FTotalTriple.errOkSlotW_store [LawfulEnc α] (y : α) (hn : 0 < Enc.size α)
    (hb : b ∣ a) (hpo : b ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).2) :
    FTotalTriple (errOkSlotW bits α q a) (Zig.store b (errPayloadPtrW bits α q) y)
      (fun _ => up (pts⟨bits⟩ q a (Except.ok y))) :=
  FTotalTriple.ex fun bs => FTotalTriple.lift fun ⟨hs, hc⟩ => by
    have hp := (errU_bounds bits α).2.1
    refine (FTotalTriple.region_storeAt (q := q) y hn hb hpo (by rw [hs]; exact hp)).post
      fun _ _ hr => @up_pts_of_region _ (errU bits α) _ _ _ _ _ ?_
        (errU_decode_write hs hc (LawfulEnc.size_encode y) (LawfulEnc.decode_encode y)) hr
    rw [writeBytes_size _ _ _ (by rw [LawfulEnc.size_encode, hs]; exact hp), hs]

/-! ### Locality in a thread -/

/-- The error code of an owned union is owned. -/
theorem OwnsPtr.errCodeW : OwnsPtr (up (pts⟨bits⟩ q a u)) (q.add (codeOff bits α))
    (errCodeSize bits) :=
  @OwnsPtr.pts_add _ (errU bits α) _ _ _ _ _ (errU_bounds bits α).1

/-- The payload of an owned union is owned. -/
@[fsym_provider] theorem OwnsPtr.errPayloadW :
    OwnsPtr (up (pts⟨bits⟩ q a u))
      (errPayloadPtrW bits α q) (Enc.size α) :=
  @OwnsPtr.pts_add _ (errU bits α) _ _ _ _ _ (errU_bounds bits α).2.1

/-- The error code of a shared union is read. -/
theorem ReadsPtr.errCodeW_spts : ReadsPtr (spts⟨bits⟩ q a φ u) (q.add (codeOff bits α))
    (errCodeSize bits) :=
  @ReadsPtr.spts_add _ _ _ (errU bits α) _ _ _ _ (errU_bounds bits α).1

/-- **A payload load of a shared union** is local. -/
@[fsym_provider] theorem ThreadLocal.errPayloadW_sload :
    ThreadLocal (spts⟨bits⟩ q a φ u)
      (Zig.load α b (errPayloadPtrW bits α q)) :=
  ThreadLocal.loadOwned (@ReadsPtr.spts_add _ _ _ (errU bits α) _ _ _ _ (errU_bounds bits α).2.1)

variable {P : FAssn}

/-- **The read of the error code, then a local step.** -/
theorem ThreadLocal.codeReadW_bind {β : Type} {k : Option ErrName → MemM β}
    (h : ReadsPtr P (q.add (codeOff bits α)) (errCodeSize bits))
    (hk : ∀ t, ThreadLocal P (k t)) : ThreadLocal P (codeReadW bits α al q >>= k) := by
  unfold codeReadW
  rw [bind_assoc]
  exact ThreadLocal.loadBytes_bind h fun _ => ThreadLocal.liftR_bind hk

/-- **Pointer-form `try`, then a local step.** -/
theorem ThreadLocal.tryPayloadPtrW_bind {β : Type} {k : Except ErrName Ptr → MemM β}
    (h : ReadsPtr P (q.add (codeOff bits α)) (errCodeSize bits))
    (hk : ∀ v, ThreadLocal P (k v)) : ThreadLocal P (Zig.tryPayloadPtrW bits α al q >>= k) := by
  show ThreadLocal P ((do
    let t ← codeReadW bits α al q
    match t with
    | some e => Pure.pure (Except.error e : Except ErrName Ptr)
    | none => (Except.ok <$> Zig.ptrProject q (errPayloadPtrW bits α) :
        MemM (Except ErrName Ptr))) >>= k)
  rw [bind_assoc]
  refine ThreadLocal.codeReadW_bind h fun t => ?_
  cases t with
  | some e => simp only [pure_bind]; exact hk _
  | none =>
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    exact ThreadLocal.ptrProject_bind fun _ => hk _

/-- **The error of a union, then a local step.** -/
theorem ThreadLocal.errCodeAtW_bind {β : Type} {k : ErrName → MemM β}
    (h : ReadsPtr P (q.add (codeOff bits α)) (errCodeSize bits))
    (hk : ∀ v, ThreadLocal P (k v)) : ThreadLocal P (Zig.errCodeAtW bits α al q >>= k) := by
  show ThreadLocal P ((do
    let t ← codeReadW bits α al q
    match t with
    | some e => Pure.pure e
    | none => MonadExcept.throw Error.unspecified) >>= k)
  rw [bind_assoc]
  refine ThreadLocal.codeReadW_bind h fun t => ?_
  cases t with
  | some e => simp only [pure_bind]; exact hk _
  | none =>
    exact ThreadLocal.bind_keep (ThreadLocal.throw _)
      (fun m _ _ e => (Conc.Proto.MemM.throw_ok (m := m) e).elim) hk

theorem ThreadLocal.tryPayloadPtrW (h : ReadsPtr P (q.add (codeOff bits α)) (errCodeSize bits)) :
    ThreadLocal P (Zig.tryPayloadPtrW bits α al q) := by
  rw [← bind_pure (Zig.tryPayloadPtrW bits α al q)]
  exact ThreadLocal.tryPayloadPtrW_bind h ThreadLocal.pure

theorem ThreadLocal.finiteTryPayloadPtrW
    (h : ReadsPtr P (q.add (codeOff bits α)) (errCodeSize bits)) :
    ThreadLocal P (Zig.finiteTryPayloadPtrW bits d α al q) :=
  ThreadLocal.tryPayloadPtrW_bind h fun _ => ThreadLocal.liftR _

theorem ThreadLocal.errCodeAtW (h : ReadsPtr P (q.add (codeOff bits α)) (errCodeSize bits)) :
    ThreadLocal P (Zig.errCodeAtW bits α al q) := by
  rw [← bind_pure (Zig.errCodeAtW bits α al q)]
  exact ThreadLocal.errCodeAtW_bind h ThreadLocal.pure

theorem ThreadLocal.finiteErrCodeAtW
    (h : ReadsPtr P (q.add (codeOff bits α)) (errCodeSize bits)) :
    ThreadLocal P (Zig.finiteErrCodeAtW bits d α al q) :=
  ThreadLocal.errCodeAtW_bind h fun _ => ThreadLocal.liftR _

theorem ThreadLocal.errIsErrAtW (h : ReadsPtr P (q.add (codeOff bits α)) (errCodeSize bits)) :
    ThreadLocal P (Zig.errIsErrAtW bits α al q) := by
  show ThreadLocal P (codeReadW bits α al q >>= fun t => Pure.pure t.isSome)
  exact ThreadLocal.codeReadW_bind h fun _ => ThreadLocal.pure _

theorem ThreadLocal.finiteErrIsErrAtW
    (h : ReadsPtr P (q.add (codeOff bits α)) (errCodeSize bits)) :
    ThreadLocal P (Zig.finiteErrIsErrAtW bits d α al q) := by
  show ThreadLocal P (codeReadW bits α al q >>= fun t => match t with
    | some e => do let _ ← liftM (requireError d e); Pure.pure true
    | none => Pure.pure false)
  refine ThreadLocal.codeReadW_bind h fun t => ?_
  cases t with
  | some e => exact ThreadLocal.liftR_bind fun _ => ThreadLocal.pure _
  | none => exact ThreadLocal.pure _

@[fsym_provider] theorem ThreadLocal.tryPayloadPtrW_pts :
    ThreadLocal (up (pts⟨bits⟩ q a u))
      (Zig.tryPayloadPtrW bits α al q) :=
  ThreadLocal.tryPayloadPtrW (.of_owns OwnsPtr.errCodeW)

@[fsym_provider] theorem ThreadLocal.tryPayloadPtrW_spts :
    ThreadLocal (spts⟨bits⟩ q a φ u)
      (Zig.tryPayloadPtrW bits α al q) :=
  ThreadLocal.tryPayloadPtrW ReadsPtr.errCodeW_spts

@[fsym_provider] theorem ThreadLocal.errCodeAtW_pts :
    ThreadLocal (up (pts⟨bits⟩ q a u))
      (Zig.errCodeAtW bits α al q) :=
  ThreadLocal.errCodeAtW (.of_owns OwnsPtr.errCodeW)

@[fsym_provider] theorem ThreadLocal.errCodeAtW_spts :
    ThreadLocal (spts⟨bits⟩ q a φ u)
      (Zig.errCodeAtW bits α al q) :=
  ThreadLocal.errCodeAtW ReadsPtr.errCodeW_spts

@[fsym_provider] theorem ThreadLocal.errIsErrAtW_pts :
    ThreadLocal (up (pts⟨bits⟩ q a u))
      (Zig.errIsErrAtW bits α al q) :=
  ThreadLocal.errIsErrAtW (.of_owns OwnsPtr.errCodeW)

@[fsym_provider] theorem ThreadLocal.errIsErrAtW_spts :
    ThreadLocal (spts⟨bits⟩ q a φ u)
      (Zig.errIsErrAtW bits α al q) :=
  ThreadLocal.errIsErrAtW ReadsPtr.errCodeW_spts

@[fsym_provider] theorem ThreadLocal.finiteTryPayloadPtrW_pts :
    ThreadLocal (up (pts⟨bits⟩ q a u))
      (Zig.finiteTryPayloadPtrW bits d α al q) :=
  ThreadLocal.finiteTryPayloadPtrW (.of_owns OwnsPtr.errCodeW)

@[fsym_provider] theorem ThreadLocal.finiteTryPayloadPtrW_spts :
    ThreadLocal (spts⟨bits⟩ q a φ u)
      (Zig.finiteTryPayloadPtrW bits d α al q) :=
  ThreadLocal.finiteTryPayloadPtrW ReadsPtr.errCodeW_spts

@[fsym_provider] theorem ThreadLocal.finiteErrCodeAtW_pts :
    ThreadLocal (up (pts⟨bits⟩ q a u))
      (Zig.finiteErrCodeAtW bits d α al q) :=
  ThreadLocal.finiteErrCodeAtW (.of_owns OwnsPtr.errCodeW)

@[fsym_provider] theorem ThreadLocal.finiteErrCodeAtW_spts :
    ThreadLocal (spts⟨bits⟩ q a φ u)
      (Zig.finiteErrCodeAtW bits d α al q) :=
  ThreadLocal.finiteErrCodeAtW ReadsPtr.errCodeW_spts

@[fsym_provider] theorem ThreadLocal.finiteErrIsErrAtW_pts :
    ThreadLocal (up (pts⟨bits⟩ q a u))
      (Zig.finiteErrIsErrAtW bits d α al q) :=
  ThreadLocal.finiteErrIsErrAtW (.of_owns OwnsPtr.errCodeW)

@[fsym_provider] theorem ThreadLocal.finiteErrIsErrAtW_spts :
    ThreadLocal (spts⟨bits⟩ q a φ u)
      (Zig.finiteErrIsErrAtW bits d α al q) :=
  ThreadLocal.finiteErrIsErrAtW ReadsPtr.errCodeW_spts

/-- `errSetOkW` on an owned union, under the side conditions of its rule. -/
@[fsym_provider] theorem ThreadLocal.errSetOkW_pts (h0 : 0 < bits) (h1 : bits ≤ 32)
    (hal : Nat.min al (errCodeAlign bits) ∣ a)
    (heo : Nat.min al (errCodeAlign bits) ∣ (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).1) :
    ThreadLocal (up (pts⟨bits⟩ q a u))
      (Zig.errSetOkW bits α al q) := by
  show ThreadLocal _ (Zig.storeBytes (q.add (codeOff bits α)) (Nat.min al (errCodeAlign bits))
    (errBytesW bits none) >>= fun _ => Zig.ptrProject q (errPayloadPtrW bits α))
  have hz := errBytesW_size bits none
  have hn := errCodeSize_pos ⟨h0, h1⟩
  refine ThreadLocal.bind_of (Q := fun _ _ => True)
    (ThreadLocal.storeBytes (by rw [hz]; exact OwnsPtr.errCodeW))
    (@FTotalTriple.pts_bytes _ _ (errU bits α) _ _ _ _ _ fun _ hs _ =>
      (FTotalTriple.region_storeBytes (by omega) hal heo
        (by rw [hz, hs]; exact (errU_bounds bits α).1)).post fun _ _ _ => trivial).toPartial
    fun _ => ThreadLocal.ptrProject _ _

/-- **The payload write after `errSetOkW`** is local: the slot owns the payload's bytes. -/
@[fsym_provider] theorem ThreadLocal.errOkSlotW_store [LawfulEnc α] {y : α} :
    ThreadLocal (errOkSlotW bits α q a) (Zig.store b (errPayloadPtrW bits α q) y) :=
  ThreadLocal.ex fun bs => ThreadLocal.lift fun ⟨hs, _⟩ => by
    have h : (errUnionOffsetsW bits (Enc.size α) (Enc.align α)).2 + Enc.size α ≤
        (errU bits α).size := (errU_bounds bits α).2.1
    rw [← hs] at h
    exact ThreadLocal.store_lawful (OwnsPtr.region_in rfl
      (by simp only [errPayloadPtrW, Ptr.add]; omega)
      (by simp only [errPayloadPtrW, Ptr.add]; omega))

end Values

end
end Zig
