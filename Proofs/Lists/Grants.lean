import Proofs.Lists.Nodes
import ZigLean.Sep.Alloc.Wrappers
import ZigLean.Sep.Alloc.GrantFields
import ZigLean.Sep.Iface.Dispatch
import ZigLean.Sep.Fsym.Auto
import ZigLean.Sep.Mem.Block
import ZigLean.Sep.Core.Room
import ZigLean.Sep.Fsym.AutoPrim

/-!
# What the list functions do with an allocator, once for every translation

The parts of `Proofs/Lists/AllocNode.lean` and `Proofs/Lists/Alloc.lean` that name no
translation: what `push` returns and what `freeAll` leaves, and the lemmas that turn the walks of a
translation's `destroy`, `push` and `freeAll` into their contracts, each stated once for every
program. The instances are the theorems of the public translation (`Proofs/Lists/Open.lean`) and of
each Open interface case that claims the allocator proofs (`Proofs/Lists/AllocNodeCases.lean`,
`Proofs/Lists/AllocCases.lean`).

The node is any struct `T` that the allocator granted: its fields (`ptsFields`) and the rest of its
grant (`FAllocInv.fieldsRest`). Both are the grant's bytes
(`ZigLean/Sep/Alloc/GrantFields.lean`), so a contract of a grant is one of a node
(`destroy_of_grant`), a program that returns a grant that holds a struct value returns a node
(`push_of_grant`), and a program that leaves what `destroy`'s contract leaves of each node of a list
(`freedNode`, the generated layout of `freeAll`'s loop) leaves every node's fee and what the
allocator told of the nodes (`freed_of_done`), which a client of the contract alone forgets
(`forget_freed`).
-/

namespace Lists.Alloc

open Zig Zig.FAssn

/-! ## Nodes -/

section Node

variable {T : Type} [Enc T] [Enc.IsRecord T] {I : FAllocInv} {φ : Frac} {k : Nat}

/-- A contract of every grant of a `T` at `p` is one of the fields of a `T` at `p` and the rest of
its grant (`EUpd.grantedAs_of_fields`): `destroy` of a node from `destroy` of a grant. -/
theorem destroy_of_grant (hT : Enc.IsRecord.Fits T k) (hG : Enc.IsRecord.Gap T) {Tgt α : Type}
    {c : ConcM Tgt α} {Q : α → FAssn} {p : Ptr} {t : T} {R : FAssn}
    (h : ∀ bs : Array Byte, bs.size = Enc.size T → CTriple (I.own ⋆ (I.granted p k φ bs ⋆ R)) c Q) :
    CTriple (I.own ⋆ ((ptsFields p t ⋆ I.fieldsRest T k φ p) ⋆ R)) c Q := by
  refine CTriple.eupd (EUpd.frameL (EUpd.frame (EUpd.grantedAs_of_fields hT hG)))
    (CTriple.pre (P := FAssn.ex fun bs : Array Byte => ⟪bs.size = Enc.size T⟫ ⋆
      (I.own ⋆ (I.granted p k φ bs ⋆ R)))
      (CTriple.ex fun bs => CTriple.lift fun hbs => h bs hbs) fun _ h => ?_)
  obtain ⟨r₁, r₂, hd, rfl, h1, h2⟩ := h
  obtain ⟨r₃, r₄, hd', rfl, h2, h3⟩ := h2
  obtain ⟨bs, hbs, h2⟩ := FAllocInv.granted_of_grantedAs hT h2
  exact ⟨bs, sep_lift.mpr ⟨hbs, r₁, _, hd, rfl, h1, r₃, r₄, hd', rfl, h2, h3⟩⟩

end Node

/-- `n` fees `φ` of `I`'s allocator. -/
abbrev fees (I : FAllocInv) (φ : Frac) (n : Nat) : FAssn := sepN n fun _ => I.fee φ

theorem fees_succ {I : FAllocInv} {φ : Frac} {n : Nat} : fees I φ (n + 1) = (I.fee φ ⋆ fees I φ n) :=
  rfl

theorem fees_add {I : FAllocInv} {φ : Frac} (m n : Nat) :
    fees I φ (m + n) = (fees I φ m ⋆ fees I φ n) :=
  (sepN_add m).trans (sep_comm_eq _ _)

/-! ## What `push` returns -/

/-- What `push` returns: a new node `N p`, or `error.OutOfMemory` and the fee back. -/
def pushedOr (N : Ptr → FAssn) (I : FAllocInv) (φ : Frac) : Except ErrName Ptr → FAssn
  | .ok p => N p
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ I.fee φ

/-- **The stack need of `push`**: the charge of the one block it pushes, the result slot of
`create` (an error union with a slice or pointer, alignment 8). The slot has 24 bytes up to Zig
0.16.0 and 32 from 0.17.0; the need is one bound for every translation. -/
abbrev pushRoom : Nat := stackCharge 32 8

/-- A program that returns the grant of a struct value returns its fields and the rest of the grant
(`FAllocInv.fields_of_grantedAs`): `push_room` from `push_grant`. -/
theorem push_of_grant {T : Type} [Enc T] [Enc.IsRecord T] {k : Nat} (hT : Enc.IsRecord.Fits T k)
    {Tgt : Type} {c : ConcM Tgt (Except ErrName Ptr)} {P S : FAssn} {I : FAllocInv} {φ : Frac} {t : T}
    {R : FAssn} (h : CTriple P c (fun r => I.own ⋆ (pushedOr (I.grantedAs · k φ t) I φ r ⋆ R) ⋆ S)) :
    CTriple P c (fun r => I.own ⋆
      (pushedOr (fun p => ptsFields p t ⋆ I.fieldsRest T k φ p) I φ r ⋆ R) ⋆ S) :=
  h.post fun r _ hr => by
    cases r with
    | ok p => exact sep_mono_right (fun _ h => sep_mono_left (fun _ h =>
        sep_mono_left (fun _ h => FAllocInv.fields_of_grantedAs hT h) h) h) hr
    | error _ => exact hr

/-- A statement of the shape of `push`'s with room is the plain mode's. -/
theorem plain_of_room {Tgt α : Type} {c : ConcM Tgt α} {I P : FAssn} {Q : α → FAssn} {k : Nat}
    (h : CTriple (I ⋆ P ⋆ room .noBudget k) c (fun r => I ⋆ Q r ⋆ room .noBudget k)) :
    CTriple (I ⋆ P ⋆ plain) c (fun r => I ⋆ Q r ⋆ plain) :=
  (CTriple.of_room_plain (P := I ⋆ P) (Q := fun r => I ⋆ Q r) (h.conseq (fun _ h => sep_assoc h)
    fun _ _ h => sep_assoc' h)).conseq (fun _ h => sep_assoc' h) fun _ _ h => sep_assoc h

/-! ## What `freeAll` leaves -/

/-- What `destroy`'s contract (`destroy_fields`) leaves of the node at `p`: its fee and what the
allocator tells of the freed pointer. The layout of the nodes that `freeAll`'s loop has passed,
which the generator reads off that contract (`freeAll.loop5.done`, `Proofs/Lists/AllocInv.lean`),
is this one. -/
abbrev freedNode (I : FAllocInv) (φ : Frac) (p : Ptr) (_v : BitVec 32) (_q : Option Ptr) : FAssn :=
  I.fee φ ⋆ I.freed p

variable (I : FAllocInv) (φ : Frac)

/-- What the allocator told of `k` freed nodes (`FAllocInv.freed` of each), the first at `hd`,
the next pointer of the last `tl`. -/
def freedSeg : Option Ptr → Option Ptr → Nat → FAssn
  | hd, tl, 0 => ⟪hd = tl⟫
  | hd, tl, k + 1 => FAssn.ex fun p => FAssn.ex fun q =>
      ⟪hd = some p⟫ ⋆ (I.freed p ⋆ freedSeg q tl k)

/-- One more freed node at the end of a segment. -/
theorem freedSeg_snoc {p : Ptr} (q : Option Ptr) :
    ∀ {hd : Option Ptr} (k : Nat) {r : Res},
      (freedSeg I hd (some p) k ⋆ I.freed p) r → freedSeg I hd q (k + 1) r
  | _, 0, _, h => by
    obtain ⟨hp, h⟩ := sep_lift.mp h
    exact ⟨p, q, sep_lift.mpr ⟨hp, sep_comm (Zig.sep_lift.mpr ⟨rfl, h⟩)⟩⟩
  | _, k + 1, _, h => by
    obtain ⟨p', h⟩ := sep_ex.mp h
    obtain ⟨q', h⟩ := sep_ex.mp h
    obtain ⟨hp, h⟩ := sep_lift.mp (sep_assoc h)
    exact ⟨p', q', sep_lift.mpr ⟨hp, sep_mono_right (fun _ h => freedSeg_snoc q k h) (sep_assoc h)⟩⟩

/-- The nodes that `freeAll`'s loop has passed (what `destroy`'s contract leaves of each, the
segment of them told from its end, `listSegRev`) are the fee of every node and what the allocator
told of the nodes. -/
theorem fees_freed_of_done :
    ∀ (vs : List (BitVec 32)) {hd tl : Option Ptr} {r : Res},
      listSegRev (freedNode I φ) hd tl vs r →
        (fees I φ vs.length ⋆ freedSeg I hd tl vs.length) r
  | [], hd, tl, _, h => sep_comm ((Zig.sep_emp (P := freedSeg I hd tl 0)).mpr h)
  | _ :: vs, hd, tl, _, h => by
    obtain ⟨p, h⟩ := h
    have h : ((I.fee φ ⋆ I.freed p) ⋆ listSegRev (freedNode I φ) hd (some p) vs) _ := h
    have h := sep_mono_right (fun _ h => fees_freed_of_done vs h) h
    rw [List.length_cons, fees_succ]
    have h : ((I.fee φ ⋆ fees I φ vs.length) ⋆ (freedSeg I hd (some p) vs.length ⋆ I.freed p)) _ :=
      ac_cast h (by ac_rfl)
    exact sep_mono_right (fun _ h => freedSeg_snoc I tl _ h) h

/-- What the allocator told is knowledge only (`FAllocInv.freed_pers`): a contract client forgets
it (`Persistent.drop`). -/
theorem freedSeg_pers : ∀ (hd tl : Option Ptr) (k : Nat), Persistent (freedSeg I hd tl k)
  | _, _, 0 => Persistent.lift
  | _, tl, k + 1 => Persistent.ex fun _ => Persistent.ex fun q => Persistent.sep Persistent.lift
      (Persistent.sep (fun r h => I.freed_pers _ r h) (freedSeg_pers q tl k))

variable {I φ}

/-- A program that leaves what `destroy`'s contract leaves of each node of the list of `xs` at
`hd` (with `I.own`, `R` and the mode `M`) leaves the fee of every node and what the allocator told
of the nodes (`fees_freed_of_done`): `freeAll_freed` from `freeAll_done`, `freeAll_exact` from
`freeAll_done_exact`. -/
theorem freed_of_done {Tgt α : Type} {c : ConcM Tgt α} {P : FAssn} {hd : Option Ptr}
    {xs : List (BitVec 32)} {R M : FAssn}
    (h : CTriple P c (fun _ => listSegRev (freedNode I φ) hd none xs.reverse ⋆ I.own ⋆ R ⋆ M)) :
    CTriple P c (fun _ => (I.own ⋆ ((fees I φ xs.length ⋆ R) ⋆ freedSeg I hd none xs.length)) ⋆ M) :=
  h.post fun _ _ h' => by
    have h' := sep_mono_left (fun _ h => fees_freed_of_done I φ xs.reverse h) h'
    rw [List.length_reverse] at h'
    exact ac_cast h' (by ac_rfl)

/-- A client of the contract alone forgets what the allocator told of the freed nodes
(`freedSeg_pers`): `freeAll_spec` from `freeAll_freed`. -/
theorem forget_freed {Tgt α : Type} {c : ConcM Tgt α} {P : FAssn} {hd tl : Option Ptr} {n : Nat}
    {R M : FAssn} (h : CTriple P c (fun _ => (I.own ⋆ ((fees I φ n ⋆ R) ⋆ freedSeg I hd tl n)) ⋆ M)) :
    CTriple P c (fun _ => I.own ⋆ (fees I φ n ⋆ R) ⋆ M) :=
  h.eupd_post fun _ =>
    EUpd.trans (EUpd.of_imp fun _ h => ac_cast h (by ac_rfl)) (freedSeg_pers I hd tl n).drop

end Lists.Alloc
