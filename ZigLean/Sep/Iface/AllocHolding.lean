import ZigLean.Sep.Iface.Dispatch
import ZigLean.Sep.Alloc.ResetLedger

/-!
# An allocator whose state holds what its entries need of the program

An entry may need a fact about the whole program next to the allocator's own resources. The one in use is
the plain mode (`plain`, `docs/sep-full-state.md` §Plain mode): an entry with a loop counts steps
(`Zig.tick`), and a step is provable only from a credit or where no meter runs. The contract's
preconditions (`FAllocSpec`, `CAllocSpec`) name the allocator's state and nothing else, so the state is the
place for it: `I.holding M` is `I` whose `own` also holds `M`.

* `CAllocSpec.holding_of`: entries that take and give back `M` next to the contract's assertions meet
  the contract with `I.holding M`. `CAllocSpec.holding`: an allocator that does not need `M` can hold it.
* `FAllocInv.creationPost_holding`: a creation of `I` next to `M` is a creation of `I.holding M`. So the
  creation triple of `I` stays as it is, and `M` is supplied where the allocator is made. `plain` is there
  at a program's start and is duplicable (`EUpd.plain_dup`): the program keeps its copy.
* `ResetLedger.holding`: a reset ledger stays one.

`I.fitting F` changes the accepted requests: an allocator over a child takes the requests for which the child
takes what the allocator asks of it.

The contract alone shows that some such `M` is needed: `tests/roadmap/alloc-arena`,
`ArenaSpecFixed.Bound.no_spec_under_meter`.

Proof-only: not reachable from `ZigLean.lean`.
-/

namespace Zig

open FAssn

variable {Tgt : Type}

theorem FAssn.sep_right_comm_eq (P Q R : FAssn) : ((P ⋆ Q) ⋆ R) = ((P ⋆ R) ⋆ Q) := by ac_rfl

/-- **`I` whose state also holds `M`** (module doc). -/
def FAllocInv.holding (I : FAllocInv) (M : FAssn) : FAllocInv :=
  { I with
    own := I.own ⋆ M
    act := fun _ h => I.act_within (Within.sepL (Within.refl _)) h }

namespace FAllocInv

variable {I : FAllocInv} {M : FAssn}

theorem holding_allocPost {len k : Nat} {φ : Frac} (r : Option Ptr) :
    (I.holding M).allocPost len k φ r = (I.allocPost len k φ r ⋆ M) := by
  cases r <;> exact sep_right_comm_eq _ _ _

theorem holding_rresizePost {p : Ptr} {k len n A S : Nat} {K : BlockKind} {q q' φ : Frac} {tl : Array Byte}
    (r : Bool) : (I.holding M).rresizePost p k len n A S K q q' φ tl r =
      (I.rresizePost p k len n A S K q q' φ tl r ⋆ M) := by
  cases r <;> exact sep_right_comm_eq _ _ _

theorem holding_remapPost {p : Ptr} {k n : Nat} {φ : Frac} {bs : Array Byte} (r : Option Ptr) :
    (I.holding M).remapPost p k φ bs n r = (I.remapPost p k φ bs n r ⋆ M) := by
  cases r <;> exact sep_right_comm_eq _ _ _

theorem holding_holding (N : FAssn) : (I.holding M).holding N = I.holding (M ⋆ N) := by
  simp only [holding, sep_assoc_eq]

/-- **Creation**: the state of `I` next to `M`. -/
theorem creationPost_holding : EUpd (I.creationPost ⋆ M) (I.holding M).creationPost :=
  EUpd.ex fun φ => EUpd.of_imp fun _ h => by
    obtain ⟨hφ, h⟩ := sep_lift.mp (sep_assoc h)
    exact ⟨φ, sep_lift.mpr ⟨hφ, of_eq (sep_right_comm_eq _ _ _) h⟩⟩

/-- **`I` with the accepted requests `F`**: an allocator that calls another one takes what its child takes. -/
def fitting (I : FAllocInv) (F : Nat → Nat → Prop) : FAllocInv := { I with fits := F }

/-- **Creation** with other accepted requests: one of them has to be positive. -/
theorem creationPost_fitting {F : Nat → Nat → Prop}
    (hF : ∃ len : BitVec 64, ∃ k, 0 < len.toNat ∧ k < 64 ∧ F len.toNat k) {r : Res} (h : I.creationPost r) :
    (I.fitting F).creationPost r := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨⟨hφ, -⟩, h⟩ := sep_lift.mp h
  exact ⟨φ, sep_lift.mpr ⟨⟨hφ, hF⟩, h⟩⟩

end FAllocInv

section Contract

variable {vt : CVTable Tgt} {ctx : Ptr} {I : FAllocInv} {M : FAssn}

/-- **The contract from entries that need `M`**: each takes it next to the contract's precondition and gives
it back next to the postcondition. -/
theorem CAllocSpec.holding_of
    (ha : ∀ len k ra φ, 0 < len.toNat → k < 64 → I.fits len.toNat k →
      CTriple ((I.own ⋆ I.fee φ) ⋆ M) (vt.alloc ctx len k ra) (fun r => I.allocPost len.toNat k φ r ⋆ M))
    (hr : ∀ s k n ra A S K q q' φ tl, k < 64 → 0 < n.toNat → I.fits n.toNat k → 0 < s.len.toNat →
      q'.val ≤ q.val → (n.toNat < s.len.toNat → q' = q) →
      CTriple ((I.own ⋆ (I.held s.ptr s.len.toNat k A S K q q' φ ⋆
          I.relBytes s.ptr A S K n.toNat s.len.toNat tl)) ⋆ M)
        (vt.resize ctx s k n ra) (fun r => I.rresizePost s.ptr k s.len.toNat n.toNat A S K q q' φ tl r ⋆ M))
    (hm : ∀ s k n ra φ bs, k < 64 → 0 < n.toNat → I.fits n.toNat k → s.len.toNat = bs.size →
      0 < bs.size → CTriple ((I.own ⋆ I.granted s.ptr k φ bs) ⋆ M) (vt.remap ctx s k n ra)
        (fun r => I.remapPost s.ptr k φ bs n.toNat r ⋆ M))
    (hf : ∀ s k ra φ bs, k < 64 → s.len.toNat = bs.size → 0 < bs.size →
      CTriple ((I.own ⋆ I.granted s.ptr k φ bs) ⋆ M) (vt.free ctx s k ra)
        (fun _ => ((I.own ⋆ I.fee φ) ⋆ I.freed s.ptr) ⋆ M)) :
    CAllocSpec vt ctx (I.holding M) where
  alloc len k ra φ h1 h2 h3 := (ha len k ra φ h1 h2 h3).conseq (fun _ => of_eq (sep_right_comm_eq _ _ _))
    fun _ _ => of_eq (FAllocInv.holding_allocPost _).symm
  resize s k n ra A S K q q' φ tl h1 h2 h3 h4 h5 h6 :=
    (hr s k n ra A S K q q' φ tl h1 h2 h3 h4 h5 h6).conseq (fun _ => of_eq (sep_right_comm_eq _ _ _))
      fun _ _ => of_eq (FAllocInv.holding_rresizePost _).symm
  remap s k n ra φ bs h1 h2 h3 h4 h5 := (hm s k n ra φ bs h1 h2 h3 h4 h5).conseq
    (fun _ => of_eq (sep_right_comm_eq _ _ _)) fun _ _ => of_eq (FAllocInv.holding_remapPost _).symm
  free s k ra φ bs h1 h2 h3 := (hf s k ra φ bs h1 h2 h3).conseq (fun _ => of_eq (sep_right_comm_eq _ _ _))
    fun _ _ => of_eq (show (((I.own ⋆ I.fee φ) ⋆ I.freed s.ptr) ⋆ M) = (((I.own ⋆ M) ⋆ I.fee φ) ⋆ I.freed s.ptr) by
      ac_rfl)

/-- **An allocator that does not need `M` can hold it.** -/
theorem CAllocSpec.holding (h : CAllocSpec vt ctx I) (M : FAssn) : CAllocSpec vt ctx (I.holding M) :=
  .holding_of (fun len k ra φ h1 h2 h3 => (h.alloc len k ra φ h1 h2 h3).frame)
    (fun s k n ra A S K q q' φ tl h1 h2 h3 h4 h5 h6 =>
      (h.resize s k n ra A S K q q' φ tl h1 h2 h3 h4 h5 h6).frame)
    (fun s k n ra φ bs h1 h2 h3 h4 h5 => (h.remap s k n ra φ bs h1 h2 h3 h4 h5).frame)
    (fun s k ra φ bs h1 h2 h3 => (h.free s k ra φ bs h1 h2 h3).frame)

end Contract

/-- **A reset ledger whose state also holds `M`** is one: `M` is among the allocator's resources besides the
ledger. -/
def ResetLedger.holding {I : FAllocInv} {γ e : Nat} (L : ResetLedger I γ e) (M : FAssn) :
    ResetLedger (I.holding M) γ e where
  W := L.W
  M := L.M
  F := L.F
  B w := L.B w ⋆ M
  t := L.t
  TF := L.TF
  own_eq := by
    show (I.own ⋆ M) = _
    rw [L.own_eq]
    simp only [LedgerOwn, sep_ex_eq, sep_assoc_eq]
  tok_eq := L.tok_eq
  fee_eq := L.fee_eq
  ret s k φ bs h1 h2 := EUpd.trans (EUpd.of_imp fun _ => of_eq (sep_right_comm_eq _ _ _))
    (EUpd.trans (EUpd.frame (R := M) (L.ret s k φ bs h1 h2)) (EUpd.of_imp fun _ => of_eq (sep_right_comm_eq _ _ _)))

/-- The accepted requests are no part of the ledger. -/
def ResetLedger.fitting {I : FAllocInv} {γ e : Nat} (L : ResetLedger I γ e) (F : Nat → Nat → Prop) :
    ResetLedger (I.fitting F) γ e :=
  { L with own_eq := L.own_eq, tok_eq := L.tok_eq, fee_eq := L.fee_eq, ret := L.ret }

end Zig
