import ZigLean.Sep.Mem.Ops
import ZigLean.Sep.Fsym.AutoAttr
import ZigLean.Sep.Mem.Parts
import ZigLean.Sep.Core.Const
import ZigLean.Mem.AbiLemmas
import ZigLean.Mem.NullLemmas

/-!
# Full-state rules of the C-ABI conversion at a bound extern call (X01)

`Zig.abiPtrCheck` (`ZigLean/Mem/Abi.lean`) checks what an extern definition's pointer type
asserts about a value the declaration passes (non-null, alignment, sentinel byte) and reads
only. Its rules, in a thread and sequentially, as `checkAlign_of` is (`Mem/Ops.lean`):

* `abiPtrCheck_of`: a value that every memory holding the precondition admits
  (`Mem.abiPtrOk`); the general rule, for a sentinel too (the caller shows the byte).
* `abiPtrCheck_null_of`: null into a pointer that admits it.
* `abiPtrCheck_addr_of`: a pointer into a block at a known nonzero address that the target's
  alignment divides, for a target without a sentinel (`AddrOf`, as `checkAlign_of`).
* `abiPtrCheck_sentinel_of`: the same for a target with a sentinel `s` (any byte value): the
  precondition reads bytes `bs` from the pointer (`ReadsAt q n (· = bs)`, provided by a region's
  or a `const` global's bytes, `ReadsAt.regionInBytes`/`.cbytesAtBytes`) and `.int s ∈ bs`.

* `ptrToOptional_of`: a pointer into a block at a known nonzero address becomes `some` (the
  `?*T` coercion, and `abiPtrOpt`'s second step).

All but the first are `@[fsym]`. A value the target does not admit has no rule: the conversion is
`.illegal` there (`abiPtrCheck_null_nonNull`, `abiPtrCheck_misaligned`,
`abiPtrCheck_no_sentinel`).
-/

namespace Zig

open FAssn

namespace FTTotalTriple

variable {P : FAssn} {q : Ptr} {b : BlockId} {A : Nat}

/-- **The C-ABI conversion check** of a value that every memory holding `P` admits. -/
theorem abiPtrCheck_of {req : AbiPtrReq}
    (h : ∀ m r rF, Holds m r rF → P r → m.abiPtrOk req q = true) :
    FTTotalTriple P (abiPtrCheck req q) (fun _ => P) :=
  conseq (of_read fun m r rF hh hp _ => by rw [abiPtrCheck_run, h m r rF hh hp]; rfl)
    (fun _ h => h) (fun _ _ h => (sep_lift.mp h).2)

/-- `abiPtrCheck_of` for null into a pointer that admits it. -/
theorem abiPtrCheck_null_of {req : AbiPtrReq} (h : req.nonNull = false) :
    FTTotalTriple P (abiPtrCheck req Ptr.null) (fun _ => P) :=
  abiPtrCheck_of fun _ _ _ _ _ => by simp [Mem.abiPtrOk, Ptr.isUndef, addrIn, Ptr.null, h]

/-- `abiPtrCheck_of` for a pointer into block `b` at a nonzero address that the target's
alignment divides, for a target without a sentinel. -/
theorem abiPtrCheck_addr_of {req : AbiPtrReq} (hqb : q.block = some b) (h : AddrOf b A P)
    (h0 : (A : Int) + q.off ≠ 0) (hal : ((A : Int) + q.off) % req.align = 0)
    (hs : req.sentinel = none) : FTTotalTriple P (abiPtrCheck req q) (fun _ => P) :=
  abiPtrCheck_of fun m r rF hh hp => by
    obtain ⟨blk, hb, rfl⟩ := h m r rF hh hp
    obtain ⟨qb, qo⟩ := q
    simp only at hqb h0 hal; subst hqb
    simp [Mem.abiPtrOk, addrIn, hb, h0, hal, hs]

/-- `abiPtrCheck_of` for a pointer into block `b` at a nonzero address that the target's
alignment divides, for a target with a sentinel `s`: the precondition reads bytes `bs` from the
pointer (`ReadsAt`) and `s` is one of them. -/
theorem abiPtrCheck_sentinel_of {req : AbiPtrReq} {s : BitVec 8} {n : Nat} {bs : Array Byte}
    (hqb : q.block = some b) (h : AddrOf b A P)
    (h0 : (A : Int) + q.off ≠ 0) (hal : ((A : Int) + q.off) % req.align = 0)
    (hs : req.sentinel = some s) (hr : ReadsAt q n (fun cs => cs = bs) P)
    (hm : Byte.int s ∈ bs) : FTTotalTriple P (abiPtrCheck req q) (fun _ => P) :=
  abiPtrCheck_of fun m r rF hh hp => by
    obtain ⟨blk, hb, rfl⟩ := h m r rF hh hp
    obtain ⟨b', blk', hqb', hb', hl, hq0, hlo, -, rfl⟩ := hr m r rF hh hp
    rw [hqb, Option.some.injEq] at hqb'; subst hqb'
    rw [hb, Option.some.injEq] at hb'; subst hb'
    have hsf := sentinelFrom_of_mem hqb hb hl hq0 hlo hm
    obtain ⟨qb, qo⟩ := q
    simp only at hqb h0 hal; subst hqb
    simp [Mem.abiPtrOk, addrIn, hb, h0, hal, hs, hsf]

/-- **A pointer to an optional pointer** (`ptrToOptional`, `?*T` from `*T`/`[*c]T`; the
C-ABI conversion's `abiPtrOpt` too): a pointer into block `b` at a nonzero address is `some`. -/
theorem ptrToOptional_of (hqb : q.block = some b) (h : AddrOf b A P)
    (h0 : (A : Int) + q.off ≠ 0) :
    FTTotalTriple P (ptrToOptional q) (fun x => ⟪x = some q⟫ ⋆ P) := by
  obtain ⟨qb, qo⟩ := q
  simp only at hqb h0; subst hqb
  refine of_read fun m r rF hh hp _ => ?_
  obtain ⟨blk, hb, rfl⟩ := h m r rF hh hp
  have hn := ptrIsNull_nonzero (ptrAddr_run hb qo) h0
  simp only [ptrToOptional, Ptr.isUndef_some, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, hn]
  rfl

end FTTotalTriple

namespace FTotalTriple

/-- `FTTotalTriple.ptrToOptional_of`, sequentially. -/
theorem ptrToOptional_of {P : FAssn} {q : Ptr} {b : BlockId} {A : Nat}
    (hqb : q.block = some b) (h : AddrOf b A P) (h0 : (A : Int) + q.off ≠ 0) :
    FTotalTriple P (ptrToOptional q) (fun x => ⟪x = some q⟫ ⋆ P) :=
  (FTTotalTriple.ptrToOptional_of hqb h h0).toFTotalTriple

variable {P : FAssn} {q : Ptr} {b : BlockId} {A : Nat}

/-- **The C-ABI conversion check** of a value that every memory holding `P` admits. -/
theorem abiPtrCheck_of {req : AbiPtrReq}
    (h : ∀ m r rF, Holds m r rF → P r → m.abiPtrOk req q = true) :
    FTotalTriple P (abiPtrCheck req q) (fun _ => P) :=
  (FTTotalTriple.abiPtrCheck_of h).toFTotalTriple

/-- `abiPtrCheck_of` for null into a pointer that admits it. -/
theorem abiPtrCheck_null_of {req : AbiPtrReq} (h : req.nonNull = false) :
    FTotalTriple P (abiPtrCheck req Ptr.null) (fun _ => P) :=
  (FTTotalTriple.abiPtrCheck_null_of h).toFTotalTriple

/-- `abiPtrCheck_of` at a nonzero aligned address, for a target without a sentinel. -/
theorem abiPtrCheck_addr_of {req : AbiPtrReq} (hqb : q.block = some b) (h : AddrOf b A P)
    (h0 : (A : Int) + q.off ≠ 0) (hal : ((A : Int) + q.off) % req.align = 0)
    (hs : req.sentinel = none) : FTotalTriple P (abiPtrCheck req q) (fun _ => P) :=
  (FTTotalTriple.abiPtrCheck_addr_of hqb h h0 hal hs).toFTotalTriple

/-- `abiPtrCheck_of` at a nonzero aligned address, for a target with a sentinel that the bytes
the precondition reads from the pointer hold. -/
theorem abiPtrCheck_sentinel_of {req : AbiPtrReq} {s : BitVec 8} {n : Nat} {bs : Array Byte}
    (hqb : q.block = some b) (h : AddrOf b A P)
    (h0 : (A : Int) + q.off ≠ 0) (hal : ((A : Int) + q.off) % req.align = 0)
    (hs : req.sentinel = some s) (hr : ReadsAt q n (fun cs => cs = bs) P)
    (hm : Byte.int s ∈ bs) : FTotalTriple P (abiPtrCheck req q) (fun _ => P) :=
  (FTTotalTriple.abiPtrCheck_sentinel_of hqb h h0 hal hs hr hm).toFTotalTriple

end FTotalTriple

/-! ## The bytes a precondition holds

Providers of `ReadsAt q n (· = bs) X`: an atom's own bytes, from its pointer (the sentinel rule
above reads them; any rule that needs the bytes themselves can). -/

namespace ReadsAt

/-- A nonempty region's bytes. -/
theorem regionInBytes {p : Ptr} {A S a : Nat} {K : BlockKind} {bs : Array Byte}
    (hpos : 0 < bs.size) :
    ReadsAt p bs.size (fun cs => cs = bs) (up (Zig.regionIn p A S K a bs)) :=
  of_up fun _ hr => ⟨A, S, K, bs, ⟨hr.1.2.2, hr.2⟩, hpos, Nat.le_refl _, Array.extract_size⟩

/-- Nonempty bytes of a live `const` global. -/
theorem cbytesAtBytes {p : Ptr} {A : Nat} {bs : Array Byte} (hpos : 0 < bs.size) :
    ReadsAt p bs.size (fun cs => cs = bs) (cbytesAt p A bs) := fun m r rF hh hp => by
  obtain ⟨b, blk, bs', hpb, hblk, hk, hl, h0, -, ⟨-, rfl⟩, hx⟩ :=
    ConstAt.cbytesAt hpos m r rF hh hp
  obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.mp (hx (bs'.size - 1) (by omega))
  refine ⟨b, blk, hpb, hblk, hl, h0, by rw [hk]; simp, by omega, ?_⟩
  apply Array.ext
  · simp only [Array.size_extract]; omega
  · intro i h1 h2
    obtain ⟨_, he⟩ := Array.getElem?_eq_some_iff.mp (hx i h2)
    simp only [Array.getElem_extract, he]

end ReadsAt

attribute [fsym] FTotalTriple.abiPtrCheck_null_of FTotalTriple.abiPtrCheck_addr_of
  FTTotalTriple.abiPtrCheck_null_of FTTotalTriple.abiPtrCheck_addr_of
  FTotalTriple.abiPtrCheck_sentinel_of FTTotalTriple.abiPtrCheck_sentinel_of
  FTotalTriple.ptrToOptional_of FTTotalTriple.ptrToOptional_of
attribute [fsym_provider] ReadsAt.regionInBytes ReadsAt.cbytesAtBytes

-- The null tests of C pointers (`ZigLean/Mem/Null.lean`) are an address read and a test, which the
-- rules above and `ptrAddr_of` execute.
attribute [fsym_norm] Zig.ptrIsNull Zig.ptrRequireNonNull Zig.ptrNonnull Zig.ptrProjectNonnull
-- The conversion is its check and, into a `?*T`, `ptrToOptional`: the rules above execute both, also
-- for the arguments and the result of a call through a converted function pointer.
attribute [fsym_norm] Zig.abiPtr Zig.abiPtrOpt

end Zig
