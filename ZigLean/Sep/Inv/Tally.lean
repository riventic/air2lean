import ZigLean.Sep.Inv.NodeBump
import ZigLean.Sep.Fsym.AutoClaims

/-!
# An allocator over a child that counts the bytes that are out

A program's own allocator is often a **wrapper**: it passes the calls on to a child allocator and keeps a
policy over them with a word of its own (a budget, a statistic, a leak check). The word holds the sum of
the lengths of the grants that are out, and code such as `used -= memory.len` is safe only because it
does. This module is that count, once for every such allocator and every child:

* `tally γ u`: the count is `u`. It is the ledger of the grants that are out (`gauthP`, one entry per
  grant with its length and its fee) with the fees they paid, and `u` is the sum of the lengths
  (`GMap.Tally`);
* `counted γ p n φ`: one grant of `n` bytes at `p` is in the count, for the fee `φ`. The wrapper's token
  of a grant is the child's token next to it (`tallyInv`), so a grant of another allocator, also of
  another wrapper over the same child, has none.

| | |
|---|---|
| `tally_issue` | a grant of `n` bytes for the fee `φ` raises the count by `n` |
| `tally_return` | a grant that comes back lowers it by its length and refunds its fee |
| `tally_move` | a grant that changes its length, and perhaps its place, moves the count with it |
| `tally_start` | a new count at zero, whose whole fee is the owner's |
| `MemFacts.tally_counted` | a grant in the count is at most the count |
| `MemFacts.tally_whole` | the whole fee shows that the count is zero |

The updates are registered (`@[fsym_upd]`), so a walk of a wrapper's entries names none of them.

`tallyInv hdr limit CI γ` is the allocator invariant of the family: the wrapper's own memory `hdr u` when
its word holds `u`, a count of at most `limit`, and the child's state. The wrapper's fee is the child's next
to a part of the count's, so that a client which holds the whole fee again knows that the word is zero
(`tallyInv_whole`). `tallyInvAt … P` is the same state with a count that `P` says. An entry is proved at each
exact count (`(· = c)`), which states the policy, and `CTriple.tally_any` gives its contract over `tallyInv`.

Proof-only: not reachable from `ZigLean.lean`.
-/

namespace Zig

open FAssn

/-! ## The count -/

/-- **The grants of `M` have `u` bytes in all and paid the fee `ψ`**, each a positive part of it. -/
inductive GMap.Tally : GMap → Nat → Frac → Prop
  | empty : GMap.Tally GMap.empty 0 Frac.zero
  | issue {M : GMap} {u : Nat} {ψ : Frac} {i : Nat} {p : Ptr} {n : Nat} {q : Frac} {A : Nat} {K : BlockKind}
      {φ : Frac} : GMap.Tally M u ψ → M i = none → 0 < φ.val →
      GMap.Tally (M.set i (some (p, n, q, A, K, φ))) (u + n) (ψ.add φ)

namespace GMap.Tally

variable {M : GMap} {u : Nat} {ψ : Frac}

theorem fin (h : M.Tally u ψ) : M.Fin := by
  induction h with
  | empty => exact GMap.empty_fin
  | issue _ _ _ ih => exact ih.set _ _

/-- A grant taken out of the count. -/
theorem take (h : M.Tally u ψ) {i : Nat} {p : Ptr} {n : Nat} {q : Frac} {A : Nat} {K : BlockKind} {φ : Frac}
    (hi : M i = some (p, n, q, A, K, φ)) :
    ∃ v χ, (M.set i none).Tally v χ ∧ u = v + n ∧ ψ = χ.add φ ∧ 0 < φ.val := by
  induction h with
  | empty => cases hi
  | @issue M u ψ j p' n' q' A' K' φ' hM hj hφ ih =>
    by_cases hij : i = j
    · subst hij
      rw [GMap.set_same] at hi
      cases hi
      have e : M.set i none = M := funext fun x => by
        by_cases hx : x = i
        · subst hx; rw [GMap.set_same, hj]
        · rw [GMap.set_ne _ _ hx]
      exact ⟨u, ψ, by rw [GMap.set_set, e]; exact hM, rfl, rfl, hφ⟩
    · rw [GMap.set_ne _ _ hij] at hi
      obtain ⟨v, χ, hv, rfl, rfl, hφ0⟩ := ih hi
      have hj' : (M.set i none) j = none := by rw [GMap.set_ne _ _ (Ne.symm hij), hj]
      have e : (M.set i none).set j (some (p', n', q', A', K', φ')) =
          (M.set j (some (p', n', q', A', K', φ'))).set i none := funext fun x => by
        by_cases hx : x = j
        · subst hx; rw [GMap.set_same, GMap.set_ne _ _ (Ne.symm hij), GMap.set_same]
        · by_cases hx' : x = i
          · subst hx'; rw [GMap.set_ne _ _ hx, GMap.set_same, GMap.set_same]
          · rw [GMap.set_ne _ _ hx, GMap.set_ne _ _ hx', GMap.set_ne _ _ hx', GMap.set_ne _ _ hx]
      refine ⟨v + n', χ.add φ', e ▸ hv.issue hj' hφ, by omega, Frac.eq ?_, hφ0⟩
      simp only [Frac.add]; grind

/-- No fee is kept: no grant is out. -/
theorem zero (h : M.Tally u ψ) (hψ : ψ.val = 0) : u = 0 := by
  cases h with
  | empty => rfl
  | @issue _ _ ψ _ _ _ _ _ _ φ _ _ hφ =>
    have := ψ.nonneg
    simp only [Frac.add] at hψ; grind

end GMap.Tally

/-- **The count is `u`** (module doc). -/
@[fsym_atom] def tally (γ u : Nat) : FAssn :=
  FAssn.ex fun M : GMap => FAssn.ex fun ψ : Frac => ⟪M.Tally u ψ⟫ ⋆ (gauthP γ 0 M none ⋆ epTok γ 0 ψ)

/-- **A grant of `n` bytes at `p` is in the count**, for the fee `φ` (module doc). -/
@[fsym_atom] def counted (γ : Nat) (p : Ptr) (n : Nat) (φ : Frac) : FAssn :=
  FAssn.ex fun i : Nat => gfrag γ 0 i (p, n, Frac.one, 0, .global, φ)

section Upd

variable {γ u v n n' : Nat} {p p' : Ptr} {φ : Frac}

/-- The count next to a grant in it, opened: the grant is an entry of the ledger. -/
private theorem tally_open {P' : FAssn}
    (h : ∀ M ψ i, M.Tally u ψ → M i = some (p, n, Frac.one, 0, .global, φ) →
      EUpd ((gauthP γ 0 M none ⋆ gfrag γ 0 i (p, n, Frac.one, 0, .global, φ)) ⋆ epTok γ 0 ψ) P') :
    EUpd (tally γ u ⋆ counted γ p n φ) P' := by
  refine EUpd.ex fun M => EUpd.ex fun ψ => EUpd.trans (EUpd.of_imp fun _ h => sep_exR h) (EUpd.exAll fun i => ?_)
  refine EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift fun hM => ?_)
  refine EUpd.trans (EUpd.of_imp (P' := gauthP γ 0 M none ⋆ (gfrag γ 0 i (p, n, Frac.one, 0, .global, φ) ⋆
    epTok γ 0 ψ)) fun _ h => of_eq (by ac_rfl) h) (EUpd.withFact ledger_grant_fact fun hi => ?_)
  exact EUpd.trans (EUpd.of_imp fun _ h => sep_assoc' h) (h M ψ i hM hi)

/-- **A grant is counted**: the count rises by its length, and keeps its fee. -/
theorem tally_issue (hv : v = u + n) :
    EUpd (tally γ u ⋆ epFee γ 0 φ) (tally γ v ⋆ counted γ p n φ) := by
  subst hv
  refine EUpd.ex fun M => EUpd.ex fun ψ => EUpd.trans (EUpd.of_imp (P' := ⟪M.Tally u ψ ∧ 0 < φ.val⟫ ⋆
    (gauthP γ 0 M none ⋆ (epTok γ 0 ψ ⋆ epTok γ 0 φ))) fun _ h => ?_) (EUpd.lift fun ⟨hM, hφ⟩ => ?_)
  · obtain ⟨hM, h⟩ := sep_lift.mp (sep_assoc h)
    obtain ⟨hφ, h⟩ := sep_lift.mp (of_eq (Q := ⟪0 < φ.val⟫ ⋆ (gauthP γ 0 M none ⋆ (epTok γ 0 ψ ⋆ epTok γ 0 φ)))
      (by unfold epFee; ac_rfl) h)
    exact sep_lift.mpr ⟨⟨hM, hφ⟩, h⟩
  · obtain ⟨i, hi⟩ := hM.fin.fresh
    refine EUpd.trans (EUpd.frame (EUpd.of_upd (Upd.issue (p, n, Frac.one, 0, .global, φ) hi))) (EUpd.of_imp fun _ h => ?_)
    rw [← epTok_add] at h
    have h := of_eq (Q := (gauthP γ 0 (M.set i (some (p, n, Frac.one, 0, .global, φ))) none ⋆ epTok γ 0 (ψ.add φ)) ⋆
      gfrag γ 0 i (p, n, Frac.one, 0, .global, φ)) (by ac_rfl) h
    exact sep_mono (fun _ x => ⟨_, _, sep_lift.mpr ⟨hM.issue hi hφ, x⟩⟩) (fun _ x => ⟨i, x⟩) h

/-- **A grant comes back**: the count falls by its length, and its fee is refunded. -/
theorem tally_return (hv : v + n = u) :
    EUpd (tally γ u ⋆ counted γ p n φ) (tally γ v ⋆ epFee γ 0 φ) :=
  tally_open fun M ψ i hM hi => by
    obtain ⟨w, χ, hw, hu, rfl, hφ⟩ := hM.take hi
    obtain rfl : w = v := by omega
    refine EUpd.trans (EUpd.frame (EUpd.of_upd Upd.retire)) (EUpd.of_imp fun _ h => ?_)
    rw [epTok_add] at h
    exact sep_mono (fun _ x => ⟨_, _, sep_lift.mpr ⟨hw, x⟩⟩) (fun _ x => sep_comm (sep_lift.mpr ⟨hφ, x⟩)) (sep_assoc' h)

/-- **A grant changes its length** from `n` to `n'`, and perhaps its place: the count moves with it. -/
theorem tally_move (hv : v + n = u + n') :
    EUpd (tally γ u ⋆ counted γ p n φ) (tally γ v ⋆ counted γ p' n' φ) :=
  tally_open fun M ψ i hM hi => by
    obtain ⟨w, χ, hw, hu, rfl, hφ⟩ := hM.take hi
    obtain rfl : v = w + n' := by omega
    refine EUpd.trans (EUpd.frame (EUpd.of_upd (Upd.reassign (p', n', Frac.one, 0, .global, φ)))) (EUpd.of_imp fun _ h => ?_)
    have ht := hw.issue (p := p') (n := n') (q := Frac.one) (A := 0) (K := .global) (GMap.set_same M i none) hφ
    rw [GMap.set_set] at ht
    exact sep_mono (fun _ x => ⟨_, _, sep_lift.mpr ⟨ht, x⟩⟩) (fun _ x => ⟨i, x⟩) (of_eq (by ac_rfl) h)

/-- **A new count**, at zero; its whole fee is the owner's. -/
theorem tally_start {P : FAssn} : EUpd P (FAssn.ex fun γ => (tally γ 0 ⋆ epTok γ 0 Frac.one) ⋆ P) :=
  EUpd.trans (EUpd.trans (EUpd.of_imp fun _ h => sep_comm (sep_emp.mpr h))
    (EUpd.of_upd (Upd.frame (R := P) (Upd.alloc none)))) (EUpd.ex fun γ => EUpd.of_imp fun _ h =>
      ⟨γ, sep_mono_left (fun _ x => sep_mono_left (fun _ y => ⟨GMap.empty, Frac.zero, sep_lift.mpr ⟨.empty, by
        rw [epTok_zero]; exact sep_emp.mpr y⟩⟩) x) h⟩)

attribute [fsym_upd] tally_issue tally_return tally_move

/-- **An abandoned count is dropped**: it owns no bytes. -/
@[fsym_drop] theorem EUpd.tally_drop {R : FAssn} : EUpd (tally γ u ⋆ R) R :=
  EUpd.trans (EUpd.of_imp fun _ => sep_ex.mp) (EUpd.exAll fun _ => EUpd.trans (EUpd.of_imp fun _ => sep_ex.mp)
    (EUpd.exAll fun _ => EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift fun _ =>
      EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.trans EUpd.gauthP_drop EUpd.epTok_drop))))

/-! ## What `fsym` reads from the atoms -/

/-- **A grant in the count is at most the count.** -/
@[fsym_facts] theorem MemFacts.tally_counted : MemFacts (tally γ u ⋆ counted γ p n φ) (n ≤ u) := fun m r rF hh h hs => by
  obtain ⟨i, h⟩ := sep_exR h
  obtain ⟨M, h⟩ := sep_ex.mp h
  obtain ⟨ψ, h⟩ := sep_ex.mp h
  obtain ⟨hM, h⟩ := sep_lift.mp (sep_assoc h)
  have hi := ledger_grant_fact m r rF hh (of_eq (Q := gauthP γ 0 M none ⋆
    (gfrag γ 0 i (p, n, Frac.one, 0, .global, φ) ⋆ epTok γ 0 ψ)) (by ac_rfl) h) hs
  obtain ⟨v, _, _, hu, _⟩ := hM.take hi
  omega

/-- **The whole fee shows that the count is zero**: no grant is out. -/
@[fsym_facts] theorem MemFacts.tally_whole : MemFacts (tally γ u ⋆ epTok γ 0 Frac.one) (u = 0) := fun _ _ _ hh h _ => by
  obtain ⟨M, h⟩ := sep_ex.mp h
  obtain ⟨ψ, h⟩ := sep_ex.mp h
  obtain ⟨hM, h⟩ := sep_lift.mp (sep_assoc h)
  exact hM.zero (gauth_epTok_whole (of_eq (by ac_rfl) h) hh.ghost.1)

end Upd

/-! ## The allocator invariant -/

/-- **The state of a counting wrapper at the count `u`**: its own memory `hdr u` when its word holds `u`,
the count, the child's state and the child's vtable. -/
abbrev tallyAt (hdr : BitVec 64 → FAssn) (CI : ChildAlloc) (γ : Nat) (u : BitVec 64) : FAssn :=
  hdr u ⋆ (tally γ u.toNat ⋆ (CI.own ⋆ vtR CI.vtp CI.fns.toList))

/-- **A wrapper that keeps the bytes that are out within `limit`** (module doc), at a count that `P` says.
A grant is the child's grant with its entry in the count. The wrapper takes every request that the child takes,
and every request above the limit, which it refuses without a call of the child. -/
def tallyInvAt (hdr : BitVec 64 → FAssn) (limit : Nat) (CI : ChildAlloc) (γ : Nat) (P : Nat → Prop) : FAllocInv where
  own := FAssn.ex fun u : BitVec 64 => ⟪P u.toNat ∧ u.toNat ≤ limit⟫ ⋆ tallyAt hdr CI γ u
  tok p n k A S K q φ := CI.tok p n k A S K q φ ⋆ counted γ p n φ
  fee φ := CI.fee φ ⋆ epFee γ 0 φ
  fits n k := n ≤ limit → CI.fits n k
  tag := CI.tag
  act := fun _ ⟨_, h⟩ => CI.act_within
    (Within.sepR (Within.sepR (Within.sepR (Within.sepL (Within.refl _))))) h
  fee_add a b ha hb := by rw [CI.fee_add a b ha hb, epFee_add γ 0 ha hb]; ac_rfl
  freed := CI.freed
  freed_pers := CI.freed_pers

/-- **The allocator invariant of a counting wrapper**: `tallyInvAt` at any count within the limit. -/
abbrev tallyInv (hdr : BitVec 64 → FAssn) (limit : Nat) (CI : ChildAlloc) (γ : Nat) : FAllocInv :=
  tallyInvAt hdr limit CI γ fun _ => True

section Exact

variable {hdr : BitVec 64 → FAssn} {limit : Nat} {CI : ChildAlloc} {γ : Nat}

theorem tallyInvAt.any {P : Nat → Prop} {r : Res} (h : (tallyInvAt hdr limit CI γ P).own r) :
    (tallyInv hdr limit CI γ).own r :=
  have ⟨u, h⟩ := h
  ⟨u, sep_mono_left (fun _ x => ⟨⟨trivial, x.1.2⟩, x.2⟩) h⟩

/-- **An entry's triple at every count is its triple over the invariant**, when each count it leaves is one
(`M` is what the entry needs of the program, `FAllocInv.holding`). -/
theorem CTriple.tally_any {Tgt α : Type} {x : ConcM Tgt α} {R M : FAssn} {Q' : Nat → α → FAssn} {Q : α → FAssn}
    (h : ∀ c, CTriple (((tallyInvAt hdr limit CI γ (· = c)).own ⋆ R) ⋆ M) x (Q' c))
    (hQ : ∀ c a r, Q' c a r → Q a r) : CTriple (((tallyInv hdr limit CI γ).own ⋆ R) ⋆ M) x Q := by
  refine CTriple.pre (P := FAssn.ex fun c => ((tallyInvAt hdr limit CI γ (· = c)).own ⋆ R) ⋆ M)
    (CTriple.ex fun c => (h c).post (hQ c)) fun _ hp => ?_
  obtain ⟨u, hp⟩ := sep_ex.mp (sep_mono_left (fun _ => sep_ex.mp) hp)
  exact ⟨u.toNat, sep_mono_left (fun _ => sep_mono_left
    fun _ x => ⟨u, sep_mono_left (fun _ y => ⟨⟨rfl, y.1.2⟩, y.2⟩) x⟩) hp⟩

/-- **The whole fee back shows that the count is zero**: every grant has come back. -/
theorem tallyInv_whole : EUpd ((tallyInv hdr limit CI γ).own ⋆ epTok γ 0 Frac.one)
    ((tallyInvAt hdr limit CI γ (· = 0)).own ⋆ epTok γ 0 Frac.one) := by
  refine EUpd.trans (EUpd.of_imp fun _ h => sep_ex.mp h) (EUpd.exAll fun u => ?_)
  refine EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift fun ⟨_, hu⟩ => ?_)
  have e : (tallyAt hdr CI γ u ⋆ epTok γ 0 Frac.one) = ((tally γ u.toNat ⋆ epTok γ 0 Frac.one) ⋆
      (hdr u ⋆ (CI.own ⋆ vtR CI.vtp CI.fns.toList))) := by unfold tallyAt; ac_rfl
  exact EUpd.withFact (fun m r rF hh h hs => MemFacts.tally_whole.sepL m r rF hh (of_eq e h) hs) fun h0 =>
    EUpd.of_imp fun _ => sep_mono_left fun _ x => ⟨u, sep_lift.mpr ⟨⟨h0, hu⟩, x⟩⟩

end Exact

/-- **A new wrapper**, exactly: its memory at the count zero over a child with its state and a fee `φ` of it.
The owner gets the whole fee of the count next to the child's. -/
theorem tallyInv_start {hdr : BitVec 64 → FAssn} {limit : Nat} {CI : ChildAlloc} {φ : Frac} :
    EUpd (hdr 0 ⋆ ((CI.own ⋆ CI.fee φ) ⋆ vtR CI.vtp CI.fns.toList))
      (FAssn.ex fun γ => (tallyInv hdr limit CI γ).own ⋆ (CI.fee φ ⋆ epTok γ 0 Frac.one)) :=
  EUpd.trans tally_start (EUpd.exAll fun γ => EUpd.of_imp fun _ h => ⟨γ, sep_mono_left
    (Q := (tallyInv hdr limit CI γ).own) (fun _ x => ⟨0, sep_lift.mpr ⟨⟨trivial, Nat.zero_le _⟩, x⟩⟩)
    (of_eq (Q := (hdr 0 ⋆ (tally γ 0 ⋆ (CI.own ⋆ vtR CI.vtp CI.fns.toList))) ⋆ (CI.fee φ ⋆ epTok γ 0 Frac.one))
      (by ac_rfl) h)⟩)

/-- **Creation** (`FAllocInv.creationPost`) over a child that accepts a request, from a fee `φ ≤ 1` of the
child (a caller with more of it splits it, `FAllocInv.fee_add`). -/
theorem tallyInv_create {hdr : BitVec 64 → FAssn} {limit : Nat} {CI : ChildAlloc} {φ : Frac} (h0 : 0 < φ.val)
    (h1 : φ.val ≤ 1) (hf : ∃ len : BitVec 64, ∃ k, 0 < len.toNat ∧ k < 64 ∧ CI.fits len.toNat k) :
    EUpd (hdr 0 ⋆ ((CI.own ⋆ CI.fee φ) ⋆ vtR CI.vtp CI.fns.toList))
      (FAssn.ex fun γ => (tallyInv hdr limit CI γ).creationPost) := by
  refine EUpd.trans (tallyInv_start (limit := limit)) (EUpd.exAll fun γ => ?_)
  have e : Frac.one = φ.add (Frac.one.diff φ h1) := (Frac.add_diff ..).symm
  rw [e, epTok_add]
  refine EUpd.trans (EUpd.of_imp (P' := epTok γ 0 (Frac.one.diff φ h1) ⋆ ((tallyInv hdr limit CI γ).own ⋆
    (CI.fee φ ⋆ epTok γ 0 φ))) fun _ h => of_eq (by ac_rfl) h) (EUpd.trans EUpd.epTok_drop (EUpd.of_imp fun _ h =>
      ⟨γ, φ, sep_lift.mpr ⟨⟨h0, ?_⟩, sep_mono_right (fun _ x => sep_mono_right (fun _ y =>
        sep_comm (sep_lift.mpr ⟨h0, y⟩)) x) h⟩⟩))
  obtain ⟨len, k, a, b, c⟩ := hf
  exact ⟨len, k, a, b, fun _ => c⟩

end Zig
