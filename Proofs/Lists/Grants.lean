import Proofs.Lists.Nodes
import ZigLean.Sep.Full.Wrappers
import ZigLean.Sep.Full.Dispatch
import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.Block
import ZigLean.Sep.Full.Room
import ZigLean.Sep.Full.AutoPrim
import ZigLean.Sep.Full.Typed
import ZigLean.Sep.Full.Try
import ZigLean.Sep.Full.Region
import ZigLean.Sep.Full.Fields

/-!
# The nodes that an allocator granted, once for every translation

The parts of `Proofs/Lists/AllocNode.lean` and `Proofs/Lists/Alloc.lean` that name no
translation: the nodes, what `push` returns and what `freeAll` leaves, and the lemmas that turn
the walks of a translation's `destroy`, `push` and `freeAll` into their contracts, each stated once
for every program. The instances are the theorems of the public translation
(`Proofs/Lists/Open.lean`) and of each Open interface case that claims the allocator proofs
(`Proofs/Lists/AllocNodeCases.lean`, `Proofs/Lists/AllocCases.lean`).

A node that `push` allocated for the fee `φ` (`FAllocInv.fee`, `docs/sep-full-state.md` §The fee
of a grant) is `node I φ p v q`: its fields `next` (offset 0) and `val` (offset 8) as typed values
(`Linked.node`), and the rest of its 16-byte grant, `nodeRest I φ p`: the four padding bytes, the
allocator's token (which records `φ`), the grant's extent share and claim. `list I φ hd xs` is the
list of such nodes.

The grant and the node are two views of the same bytes (`node_of_granted`; back:
`EUpd.granted_of_node`, which reads the fields' labels off the memory,
`ZigLean/Sep/Full/Fields.lean`). So a contract of a grant is one of a node (`destroy_of_grant`),
a program that returns a grant as `push` wrote it returns a node (`push_of_grant`), and a program
that leaves what `destroy`'s contract leaves of each node of a list (`freedNode`, the generated
layout of `freeAll`'s loop) leaves every node's fee and what the allocator told of the nodes
(`freed_of_done`), which a client of the contract alone forgets (`forget_freed`).
-/

namespace Lists.Alloc

open Zig Zig.Full Zig.Full.FAssn Lists.Linked

/-! ## Nodes -/

/-- The rest of a node's grant for the fee `φ` besides its fields: the padding bytes, the
allocator's token, and the grant's extent share and claim (`FAllocInv.granted` of 16 bytes at
alignment `2 ^ 3`). -/
def nodeRest (I : FAllocInv) (φ : Frac) (p : Ptr) : FAssn :=
  FAssn.ex fun A => FAssn.ex fun S => FAssn.ex fun K => FAssn.ex fun q => FAssn.ex fun pad : Array Byte =>
    ⟪pad.size = 4⟫ ⋆ (up (regionIn (p.add 12) A S K 4 pad) ⋆ (I.tok p 16 3 A S K q φ ⋆
      (pshare p q (p.off.toNat + 16) I.tag ⋆ pclaim p p.off.toNat (p.off.toNat + 16) I.tag)))

-- the rest of a node's grant is handed on whole (to `destroy_fields`)
attribute [fsym_atom] nodeRest

/-- A node that `I`'s allocator granted for the fee `φ`. -/
abbrev node (I : FAllocInv) (φ : Frac) (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn :=
  Linked.node (nodeRest I φ) p v q

/-- The list at `hd` of nodes that `I`'s allocator granted for the fee `φ` holds `xs`. -/
abbrev list (I : FAllocInv) (φ : Frac) (hd : Option Ptr) (xs : List (BitVec 32)) : FAssn :=
  Linked.list (nodeRest I φ) hd xs

/-- A node is a grant of 16 bytes again: its fields join the padding's region (an update in the
memory, `EUpd.pts_region_join`). -/
theorem EUpd.granted_of_node {I : FAllocInv} {φ : Frac} {p : Ptr} {v : BitVec 32} {q : Option Ptr} :
    EUpd (node I φ p v q) (FAssn.ex fun bs : Array Byte => ⟪bs.size = 16⟫ ⋆ I.granted p 3 φ bs) := by
  -- the grant's labels, token, share and claim out front
  refine EUpd.trans (P' := (FAssn.ex fun A => FAssn.ex fun S => FAssn.ex fun K => FAssn.ex fun q' =>
      FAssn.ex fun pad : Array Byte => ⟪pad.size = 4⟫ ⋆
        ((up (pts (p.add 8) 4 v) ⋆ up (regionIn ((p.add 8).add (Enc.size (BitVec 32))) A S K 4 pad)) ⋆
          (up (pts p 8 q) ⋆ (I.tok p 16 3 A S K q' φ ⋆
            (pshare p q' (p.off.toNat + 16) I.tag ⋆ pclaim p p.off.toNat (p.off.toNat + 16) I.tag))))))
    (EUpd.of_imp fun r h => ?_) ?_
  · obtain ⟨r₁, r₂, hd, rfl, h1, h2⟩ := h
    obtain ⟨r₃, r₄, hd', rfl, h3, ⟨A, S, K, q', pad, h4⟩⟩ := h2
    obtain ⟨hpad, h4⟩ := sep_lift.mp h4
    refine ⟨A, S, K, q', pad, sep_lift.mpr ⟨hpad, ?_⟩⟩
    have e : (p.add 8).add (Enc.size (BitVec 32)) = p.add 12 := by rw [Ptr.add_add]; rfl
    rw [e]
    have hx : (up (pts p 8 q) ⋆ (up (pts (p.add 8) 4 v) ⋆
        (up (regionIn (p.add 12) A S K 4 pad) ⋆ (I.tok p 16 3 A S K q' φ ⋆
          (pshare p q' (p.off.toNat + 16) I.tag ⋆ pclaim p p.off.toNat (p.off.toNat + 16) I.tag))))) _ :=
      ⟨r₁, _, hd, rfl, h1, ⟨r₃, r₄, hd', rfl, h3, h4⟩⟩
    exact ac_cast hx (by ac_rfl)
  refine EUpd.exAll fun A => EUpd.exAll fun S => EUpd.exAll fun K => EUpd.exAll fun q' =>
    EUpd.exAll fun pad => EUpd.lift fun hpad => ?_
  -- `val` joins the padding, then `next` joins both
  refine EUpd.trans (EUpd.frame (EUpd.pts_region_join (by decide) (by omega))) ?_
  refine EUpd.ex fun cs => EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h)
    (EUpd.lift fun ⟨hcs, _, _⟩ => ?_)
  refine EUpd.trans (P' := (up (pts p 8 q) ⋆ up (regionIn (p.add (Enc.size (Option Ptr))) A S K 4 cs)) ⋆
      (I.tok p 16 3 A S K q' φ ⋆ (pshare p q' (p.off.toNat + 16) I.tag ⋆
        pclaim p p.off.toNat (p.off.toNat + 16) I.tag)))
    (EUpd.of_imp fun _ h => ac_cast h (by ac_rfl)) ?_
  have hcs4 : 0 < cs.size := by rw [hcs, hpad]; decide
  refine EUpd.trans (EUpd.frame (EUpd.pts_region_join (T := Option Ptr) (by decide) hcs4)) ?_
  refine EUpd.ex fun ds => EUpd.trans (EUpd.of_imp fun _ h => Full.sep_assoc h)
    (EUpd.lift fun ⟨hds, _, _⟩ => EUpd.of_imp fun r h => ?_)
  have h16 : ds.size = 16 := by rw [hds, hcs, hpad]; rfl
  refine ⟨ds, sep_lift.mpr ⟨h16, A, S, K, q', ?_⟩⟩
  rw [h16]
  exact h

/-- A contract of every 16-byte grant at `p` is one of the node at `p` (`EUpd.granted_of_node`):
`destroy` of a node from `destroy` of a grant. -/
theorem destroy_of_grant {Tgt α : Type} {c : ConcM Tgt α} {Q : α → FAssn} {I : FAllocInv}
    {φ : Frac} {p : Ptr} {v : BitVec 32} {q : Option Ptr} {R : FAssn}
    (h : ∀ bs : Array Byte, bs.size = 16 → CTriple (I.own ⋆ (I.granted p 3 φ bs ⋆ R)) c Q) :
    CTriple (I.own ⋆ (node I φ p v q ⋆ R)) c Q := by
  refine CTriple.eupd (EUpd.frameL (EUpd.frame EUpd.granted_of_node))
    (CTriple.pre (P := FAssn.ex fun bs : Array Byte => ⟪bs.size = 16⟫ ⋆
      (I.own ⋆ (I.granted p 3 φ bs ⋆ R)))
      (CTriple.ex fun bs => CTriple.lift fun hbs => h bs hbs) fun _ h => ?_)
  obtain ⟨r₁, r₂, hd, rfl, h1, h2⟩ := h
  obtain ⟨bs, h2⟩ := sep_ex.mp h2
  obtain ⟨hbs, h2⟩ := sep_lift.mp (Full.sep_assoc h2)
  exact ⟨bs, sep_lift.mpr ⟨hbs, r₁, r₂, hd, rfl, h1, h2⟩⟩

/-- The bytes of a node that `push` wrote: `next` at 0, `val` at 8, the padding undefined. -/
abbrev nodeBytes (v : BitVec 32) (q : Option Ptr) : Array Byte :=
  writeBytes (writeBytes (Array.replicate 16 .undef) 8 (Enc.encode v)) 0 (Enc.encode q)

theorem nodeBytes_eq (v : BitVec 32) (q : Option Ptr) :
    nodeBytes v q = Enc.encode q ++ Enc.encode v ++ Array.replicate 4 .undef := by
  have h8 : (Enc.encode q).size = 8 := LawfulEnc.size_encode q
  have h4 : (Enc.encode v).size = 4 := LawfulEnc.size_encode v
  have e : (Enc.encode v).extract 0 4 = Enc.encode v := by
    rw [show (4 : Nat) = (Enc.encode v).size from h4.symm]; exact Array.extract_size
  simp [nodeBytes, writeBytes_eq, Array.extract_append, h8, h4, e]

theorem nodeBytes_size (v : BitVec 32) (q : Option Ptr) : (nodeBytes v q).size = 16 := by
  rw [nodeBytes_eq]; simp [LawfulEnc.size_encode]; rfl

theorem nodeBytes_next (v : BitVec 32) (q : Option Ptr) :
    Enc.decode ((nodeBytes v q).extract 0 (Enc.size (Option Ptr))) = pure q := by
  rw [nodeBytes_eq, Array.append_assoc, ← LawfulEnc.size_encode q, Region.extract_append_left]
  exact LawfulEnc.decode_encode q

theorem nodeBytes_rest (v : BitVec 32) (q : Option Ptr) :
    (nodeBytes v q).extract (Enc.size (Option Ptr)) (nodeBytes v q).size =
      Enc.encode v ++ Array.replicate 4 .undef := by
  rw [nodeBytes_eq, Array.append_assoc, ← LawfulEnc.size_encode q, Region.extract_append_right]

theorem valPad_val (v : BitVec 32) :
    Enc.decode ((Enc.encode v ++ Array.replicate 4 Byte.undef).extract 0 (Enc.size (BitVec 32))) =
      pure v := by
  rw [← LawfulEnc.size_encode v, Region.extract_append_left]
  exact LawfulEnc.decode_encode v

theorem valPad_pad (v : BitVec 32) :
    (Enc.encode v ++ Array.replicate 4 Byte.undef).extract (Enc.size (BitVec 32))
      (Enc.encode v ++ Array.replicate 4 Byte.undef).size = Array.replicate 4 .undef := by
  rw [← LawfulEnc.size_encode v, Region.extract_append_right]

/-- `n` fees `φ` of `I`'s allocator. -/
abbrev fees (I : FAllocInv) (φ : Frac) (n : Nat) : FAssn := sepN n fun _ => I.fee φ

theorem fees_succ {I : FAllocInv} {φ : Frac} {n : Nat} : fees I φ (n + 1) = (I.fee φ ⋆ fees I φ n) :=
  rfl

theorem fees_add {I : FAllocInv} {φ : Frac} (m n : Nat) :
    fees I φ (m + n) = (fees I φ m ⋆ fees I φ n) :=
  (sepN_add m).trans (sep_comm_eq _ _)

section Views

variable {I : FAllocInv} {φ : Frac} {p : Ptr} {v : BitVec 32} {q : Option Ptr}

/-- The grant of a node that `push` wrote is the node: its fields split off the region. -/
theorem node_of_granted {r : Res} (h : I.granted p 3 φ (nodeBytes v q) r) : node I φ p v q r := by
  obtain ⟨A, S, K, q', h⟩ := h
  obtain ⟨-, h0, hal⟩ := Auto.facts_region.sepL h
  have e8 : ((p.add 8).off.toNat) = p.off.toNat + 8 := by simp [Ptr.add]; omega
  have h1 := sep_mono_left (fun r h => region_pts_split (T := Option Ptr) (v := q) (a' := 4)
    (by rw [nodeBytes_size]; decide) (nodeBytes_next v q)
    (by change (A + p.off.toNat + 8) % 4 = 0; omega) h) h
  rw [nodeBytes_rest] at h1
  have h2 := sep_mono_left (fun r h => sep_mono_right (fun r h =>
    region_pts_split (T := BitVec 32) (v := v) (a' := 4) (by simp [LawfulEnc.size_encode])
      (valPad_val v) (by change (A + (p.add 8).off.toNat + 4) % 4 = 0; omega) h) h) h1
  rw [valPad_pad, Ptr.add_add, nodeBytes_size] at h2
  refine sep_mono (fun _ h => h) (fun r h => sep_mono_right (fun r h => ?_) h)
    (sep_mono_right (fun _ h => Full.sep_assoc h) (Full.sep_assoc h2))
  exact ⟨A, S, K, q', Array.replicate 4 .undef, sep_lift.mpr ⟨rfl, h⟩⟩

end Views

/-! ## What `push` returns -/

/-- What `push` returns: a new node in front of `next`, or `error.OutOfMemory` and the fee back. -/
def pushed (I : FAllocInv) (φ : Frac) (next : Option Ptr) (v : BitVec 32) :
    Except ErrName Ptr → FAssn
  | .ok p => node I φ p v next
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ I.fee φ

/-- `push`'s grant, as it wrote it. -/
def pushResult (I : FAllocInv) (φ : Frac) (next : Option Ptr) (v : BitVec 32) :
    Except ErrName Ptr → FAssn
  | .ok p => I.granted p 3 φ (nodeBytes v next)
  | .error e => ⟪e = "OutOfMemory"⟫ ⋆ I.fee φ

/-- **The stack need of `push`**: the charge of the one block it pushes, the result slot of
`create` (an error union with a slice or pointer, alignment 8). The slot has 24 bytes up to Zig
0.16.0 and 32 from 0.17.0; the need is one bound for every translation. -/
abbrev pushRoom : Nat := stackCharge 32 8

/-- A program that returns `push`'s grant as it wrote it returns a new node in front of `next`
(`node_of_granted`): `push_room` from `push_grant`. -/
theorem push_of_grant {Tgt : Type} {c : ConcM Tgt (Except ErrName Ptr)} {P S : FAssn}
    {I : FAllocInv} {φ : Frac} {next : Option Ptr} {v : BitVec 32} {R : FAssn}
    (h : CTriple P c (fun r => I.own ⋆ (pushResult I φ next v r ⋆ R) ⋆ S)) :
    CTriple P c (fun r => I.own ⋆ (pushed I φ next v r ⋆ R) ⋆ S) :=
  h.post fun r _ hr => by
    cases r with
    | ok p => exact sep_mono_right (fun _ h => sep_mono_left (fun _ h =>
        sep_mono_left (fun _ h => node_of_granted h) h) h) hr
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
    exact ⟨p, q, sep_lift.mpr ⟨hp, sep_comm (Full.sep_lift.mpr ⟨rfl, h⟩)⟩⟩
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
  | [], hd, tl, _, h => sep_comm ((Full.sep_emp (P := freedSeg I hd tl 0)).mpr h)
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
