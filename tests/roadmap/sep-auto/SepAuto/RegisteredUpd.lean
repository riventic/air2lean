import ZigLean.Sep.Fsym.AutoAll

/-!
# `@[fsym_upd]`: registered ghost updates at returns (`docs/proof-automation.md` §Updates, P09-E5)

A family states the steps its states take once, as `EUpd P Q` lemmas over an opaque atom
(`@[fsym_atom]`), and registers them; a return that the planner alone does not close is then closed
without a hint. Here a small family, a region of which the first `i` bytes are taken (`Free`): its
updates take the next `n` bytes and give the last ones back, and the new index is read off the
return (the word the program stored, or a size fact of the postcondition). The library's instance
is the bump-ledger family (`ZigLean/Sep/Inv/Bump.lean`).
-/

namespace SepAuto.RegisteredUpd

open Zig Zig.FAssn

/-- The bytes from `i` on of the `cap` bytes at `p` are free. -/
@[fsym_atom] def Free (p : Ptr) (cap i : Nat) : FAssn := fun r =>
  (FAssn.ex fun bs : Array Byte => ⟪(∃ b, p.block = some b) ∧ i ≤ cap ∧ 0 ≤ p.off ∧ bs.size = cap - i⟫ ⋆
    up (regionIn (p.add (i : Int)) 0 0 .heap 1 bs)) r

/-- What a walk knows of the atom. -/
@[fsym_facts] theorem facts_free {p : Ptr} {cap i : Nat} : Auto.AtomFacts (Free p cap i)
    ((∃ b, p.block = some b) ∧ i ≤ cap ∧ 0 ≤ p.off) :=
  fun _ ⟨_, h⟩ => have ⟨hb, hi, h0, _⟩ := (sep_lift.mp h).1; ⟨hb, hi, h0⟩

/-- `n` bytes that a client took at `i`. -/
def Got (p : Ptr) (i n : Nat) : FAssn :=
  FAssn.ex fun bs : Array Byte => ⟪bs.size = n⟫ ⋆ up (regionIn (p.add (i : Int)) 0 0 .heap 1 bs)

theorem ptr_add_add (p : Ptr) (i n : Nat) : (p.add (i : Int)).add (n : Int) = p.add ((i + n : Nat) : Int) := by
  simp only [Ptr.add, Int.add_assoc, Int.natCast_add]

/-- **Take** the next `n` bytes: the new index `j` is the return's. -/
@[fsym_upd] theorem take {p : Ptr} {cap i j n : Nat} (hj : j = i + n) (hc : j ≤ cap) :
    EUpd (Free p cap i) (Free p cap j ⋆ Got p i n) := by
  refine EUpd.trans (P' := FAssn.ex fun bs : Array Byte => ⟪(∃ b, p.block = some b) ∧ i ≤ cap ∧ 0 ≤ p.off ∧ bs.size = cap - i⟫ ⋆
    up (regionIn (p.add (i : Int)) 0 0 .heap 1 bs)) (EUpd.of_imp fun _ h => h) (EUpd.exAll fun bs =>
      EUpd.lift fun ⟨hb, hi, h0, hs⟩ => EUpd.of_imp fun r h => ?_)
  have h := up_regionIn_split (k := n) (a' := 1) (by omega) (Nat.mod_one _) h
  rw [ptr_add_add, ← hj] at h
  exact sep_comm (sep_mono_left (fun _ x => ⟨bs.extract 0 n, sep_lift.mpr ⟨by simp; omega, x⟩⟩)
    (sep_mono_right (fun _ x => ⟨bs.extract n bs.size, sep_lift.mpr ⟨⟨hb, hc, h0, by simp; omega⟩, x⟩⟩) h))

/-- **Give back** the last bytes: the index moves back to their start `i`. -/
@[fsym_upd] theorem giveBack {p : Ptr} {cap i j n : Nat} (hj : j = i + n) :
    EUpd (Free p cap j ⋆ Got p i n) (Free p cap i) := by
  refine EUpd.of_imp fun r h => ?_
  obtain ⟨bs, h⟩ := sep_ex.mp (sep_comm h)
  obtain ⟨hn, h⟩ := sep_lift.mp (sep_assoc h)
  obtain ⟨cs, h⟩ := sep_exR (Q := fun cs : Array Byte => ⟪(∃ b, p.block = some b) ∧ j ≤ cap ∧ 0 ≤ p.off ∧ cs.size = cap - j⟫ ⋆
    up (regionIn (p.add (j : Int)) 0 0 .heap 1 cs)) h
  obtain ⟨⟨hb, hc, h0, hs⟩, h⟩ := sep_lift.mp (sep_left_comm_eq _ _ _ ▸ h)
  rw [hj, ← hn, ← ptr_add_add] at h
  exact ⟨bs ++ cs, sep_lift.mpr ⟨⟨hb, by omega, h0, by simp; omega⟩, up_regionIn_join rfl h⟩⟩

/-- The state of a program that keeps the index in the word at `c`. -/
def Pool (c p : Ptr) (cap : Nat) : FAssn :=
  FAssn.ex fun i : BitVec 64 => up (pts c 8 i) ⋆ Free p cap i.toNat

/-- The new index is the word that the program stored (`pts c 8 j`), and `n` is the size that the
postcondition's own bytes state (ledger #65: the return spells `Got` out). -/
theorem ret_take (c p : Ptr) (cap : Nat) (i j n : BitVec 64) (hj : j.toNat = i.toNat + n.toNat)
    (hc : j.toNat ≤ cap) :
    FTotalTriple (up (pts c 8 j) ⋆ Free p cap i.toNat) (pure ()) (fun _ => Pool c p cap ⋆
      FAssn.ex fun bs : Array Byte => ⟪bs.size = n.toNat⟫ ⋆ up (regionIn (p.add i.toNat) 0 0 .heap 1 bs)) := by
  fsym

theorem ret_giveBack (c p : Ptr) (cap : Nat) (i j n : BitVec 64) (hj : j.toNat = i.toNat + n.toNat) :
    FTotalTriple (up (pts c 8 i) ⋆ (Free p cap j.toNat ⋆ Got p i.toNat n.toNat)) (pure ())
      (fun _ => Pool c p cap) := by
  fsym

/-- A token that names the size of the bytes it was handed out with (a ledger's tag). -/
@[fsym_atom] def Tag (n : Nat) : FAssn := fun r => (⟪n = n⟫ ⋆ FAssn.emp) r

/-- `take` with a token for the bytes. -/
@[fsym_upd] theorem take_tag {p : Ptr} {cap i j n : Nat} (hj : j = i + n) (hc : j ≤ cap) :
    EUpd (Free p cap i) (Free p cap j ⋆ (Got p i n ⋆ Tag n)) :=
  EUpd.trans (take hj hc) (EUpd.of_imp fun _ h => sep_mono_right (fun _ h =>
    sep_mono_right (fun _ h => sep_lift.mpr ⟨rfl, h⟩) (sep_emp.mpr h)) h)

/-- The token of the postcondition names the size through the bytes (`Tag bs.size`): `n` is read
from their size fact. -/
theorem ret_tag (c p : Ptr) (cap : Nat) (i j n : BitVec 64) (hj : j.toNat = i.toNat + n.toNat)
    (hc : j.toNat ≤ cap) :
    FTotalTriple (up (pts c 8 j) ⋆ Free p cap i.toNat) (pure ()) (fun _ => Pool c p cap ⋆
      FAssn.ex fun bs : Array Byte => ⟪bs.size = n.toNat⟫ ⋆
        (up (regionIn (p.add i.toNat) 0 0 .heap 1 bs) ⋆ Tag bs.size)) := by
  fsym

/-! ## Rejected -/

set_option linter.unusedVariables false in
/-- The stored index is not the end of the bytes the client gets. -/
example (c p : Ptr) (cap : Nat) (i j n : BitVec 64) (hj : j.toNat = i.toNat + n.toNat + 1)
    (hc : j.toNat ≤ cap) : True := by
  fail_if_success
    have : FTotalTriple (up (pts c 8 j) ⋆ Free p cap i.toNat) (pure ())
        (fun _ => Pool c p cap ⋆ Got p i.toNat n.toNat) := by
      fsym
      done
  trivial

set_option linter.unusedVariables false in
/-- The region is too small: the update's hypothesis fails. -/
example (c p : Ptr) (cap : Nat) (i j n : BitVec 64) (hj : j.toNat = i.toNat + n.toNat)
    (hc : cap < j.toNat) : True := by
  fail_if_success
    have : FTotalTriple (up (pts c 8 j) ⋆ Free p cap i.toNat) (pure ())
        (fun _ => Pool c p cap ⋆ Got p i.toNat n.toNat) := by
      fsym
      done
  trivial

/-- An update names the atoms it is tried for; one without any would be tried at every return. -/
theorem no_atom {p : Ptr} : EUpd (Got p 0 0 ⋆ emp) (Got p 0 0) := EUpd.of_imp fun _ h => sep_emp.mp h
theorem no_update : 1 + 1 = 2 := rfl

example : True := by
  fail_if_success run_tac Lean.Attribute.add ``no_atom `fsym_upd (← `(Lean.Parser.Attr.simple| fsym_upd))
  fail_if_success run_tac Lean.Attribute.add ``no_update `fsym_upd (← `(Lean.Parser.Attr.simple| fsym_upd))
  trivial

/-! ## A caller's update whose head is under another definition of the return (ledger #67) -/

/-- A pool whose word and region have a name of their own. -/
def Body (c p : Ptr) (cap : Nat) (i : BitVec 64) : FAssn := up (pts c 8 i) ⋆ Free p cap i.toNat
def Named (c p : Ptr) (cap : Nat) : FAssn := FAssn.ex fun i => Body c p cap i

theorem body_upd {c p : Ptr} {cap : Nat} {i j n : BitVec 64} (hj : j.toNat = i.toNat + n.toNat)
    (hc : j.toNat ≤ cap) : EUpd (up (pts c 8 j) ⋆ Free p cap i.toNat) (Body c p cap j ⋆ Got p i.toNat n.toNat) :=
  EUpd.trans (EUpd.frameL (take hj hc)) (EUpd.of_imp fun _ h => sep_assoc' h)

/-- `Body` is folded where the update produces it, also below `Named`'s existential. -/
theorem ret_nested (c p : Ptr) (cap : Nat) (i j n : BitVec 64) (hj : j.toNat = i.toNat + n.toNat)
    (hc : j.toNat ≤ cap) :
    FTotalTriple (up (pts c 8 j) ⋆ Free p cap i.toNat) (pure ())
      (fun _ => Named c p cap ⋆ Got p i.toNat n.toNat) := by
  fsym [body_upd (n := n)]

/-! ## The first Boolean fact in an attempt that is undone (ledger #cached-set-lost-lemma) -/

set_option linter.unusedVariables false in
/-- `u` is tried first, and its fact is the run's first Boolean test: what that attempt caches still holds for
`w`, whose fact is a test too. -/
theorem test_after_failed_update (X Y Z : FAssn) (a b : BitVec 64)
    (u : EUpd X (⟪(!decide (a = b)) = true⟫ ⋆ Y)) (w : EUpd X (⟪(!decide (b = a)) = true⟫ ⋆ Z)) :
    FTotalTriple X (pure ()) (fun _ => ⟪a.toNat ≠ b.toNat⟫ ⋆ Z) := by
  fsym [u, w]

/-- The simp sets of a run outlive a restore: they name no lemma made after its start. -/
example (a b : Nat) (h : (!decide (a = b)) = true) : a ≠ b := by
  run_tac Zig.Auto.withRunCaches do
    Zig.Auto.runSimpSets
    let g ← Lean.Elab.Tactic.getMainGoal
    let h ← g.withContext do return (← Lean.Meta.getLocalDeclFromUserName `h).fvarId
    let s ← Lean.Elab.Tactic.saveState
    discard <| Zig.Auto.destruct g h
    s.restore
    Lean.Elab.Tactic.replaceMainGoal [← Zig.Auto.destruct g h]
  assumption

end SepAuto.RegisteredUpd
