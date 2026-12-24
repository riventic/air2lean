import ZigLean.Sep.Core.Turns
import ZigLean.Sep.Core.Cost
import ZigLean.Sep.Core.Init

/-!
# Turns and duties: what nobody can make, and what each condition is for

`ZigLean/Sep/Core/Turns.lean` has the two assertions and the theorem that every update and every
triple keeps a bound on the turns (`EUpd.atMost` and the others, from `Holds.atMost`).

1. `no_turn_from_nothing`, `no_turn_from_a_run`: no update, and no program that returns from the
   start memory, ends with a turn that nobody gave it. `free_iff`: a key that the memory does not
   read is free exactly when it has no authority. `no_turn_in_plain_mode`: the plain mode,
   which makes credits for free (`EUpd.credits_mint`), makes no turn. This is why turns have a key
   of their own.
2. The conditions of `EUpd.atMost`, each dropped once: the start holds no authority
   (`atMost_needs_no_authority`: the owner of `●N` raises it and takes a turn, `authority_mints`), the
   key has an authority (`atMost_needs_hasAuth`: a duty is taken from nothing), and the memory does
   not read the key (`atMost_needs_unread`: credits in the plain mode).
3. `turn_authority_survives_a_step` and `credit_authority_does_not`: a step of the program keeps
   `●N` of the turns, and it ends `●0` of the credits, so `MemAuth.auth_iff` needs `memRead = false`
   (`auth_iff_needs_unread`).
4. `room_needed`: a fragment can be added only where every authority has room (`Holds.addFrag`).
   `onlyAuth_needed`: next to an authority `●0` of its key, no duty could be taken, so
   `EUpd.duty_take` rests on `MemAuth.onlyAuth`.
-/

namespace Zig.TurnsCx

open Zig Zig.FAssn

/-- The memory at program start with no globals. -/
abbrev m0 : Mem := Mem.ofGlobals Placement.fresh []

/-- The empty resource. -/
abbrev r0 : Res := ⟨FHeap.empty, Know.none, Ghost.unit⟩

theorem m0_fseq : m0.FSeq := Mem.init_fseq _ [] (by decide)

theorem m0_noStack : m0.NoStack := Mem.noStack_of_stacks rfl

theorem start_unit : Holds m0 r0 r0 := (initRes_holds Placement.fresh [] (by simp)).1

theorem emp_atMost (k : AKey) {r : Res} (h : emp r) : r.AtMost k 0 := by
  constructor <;> simp [h.2.2]

/-- The assertion of the turn authority `●N`. The library has none: it is given to no program. -/
def turnAuth (N : Nat) : FAssn := fun r =>
  r.heap = FHeap.empty ∧ r.know = Know.none ∧ r.gh = Ghost.ofAC (ACell.authAt .turn N)

/-- The frame that holds `●N`. -/
def rA (N : Nat) : Res := r0.setAuth .turn N

theorem start_auth (N : Nat) : Holds m0 r0 (rA N) :=
  start_unit.setAuth rfl rfl (by simp) (by simp)

/-! ## Nobody makes a turn -/

/-- **No update makes a turn.** -/
theorem no_turn_from_nothing : ¬ EUpd emp (turns 1) := fun h => by
  obtain ⟨r', -, hq, hb⟩ := h.atMost (k := .turn) (n := 0) rfl rfl m0 r0 r0 start_unit
    ⟨⟨rfl, rfl, rfl⟩, emp_atMost _ ⟨rfl, rfl, rfl⟩⟩ m0_fseq
  have := turns_le (R := emp) (sep_emp.mpr hq)
  have := hb.2; omega

/-- **Which ghost keys are free**: of the keys that the memory does not read, exactly those without an
authority (`AKey.hasAuth`) can be made from nothing. -/
theorem free_iff {k : AKey} (hr : k.memRead = false) : EUpd emp (fragOwn k 1) ↔ k.hasAuth = false := by
  refine ⟨fun h => ?_, fun hk =>
    (EUpd.fragOwn_take hr hk 1).trans (EUpd.of_imp fun _ h => sep_emp.mp (sep_comm h))⟩
  cases hk : k.hasAuth
  · rfl
  · obtain ⟨r', -, ⟨-, -, g⟩, hb⟩ := h.atMost (n := 0) hr hk m0 r0 r0 start_unit
      ⟨⟨rfl, rfl, rfl⟩, emp_atMost k ⟨rfl, rfl, rfl⟩⟩ m0_fseq
    have := hb.2; simp [g] at this

/-- **No program makes a turn**: one that is proved to end with a turn, from nothing, does not return
from the start memory. -/
theorem no_turn_from_a_run {α : Type} {c : MemM α} {Q : α → FAssn}
    (h : FTriple emp c (fun v => turns 1 ⋆ Q v)) (v : α) (m' : Mem) : c.run m0 ≠ pure (v, m') := by
  intro hr
  have := h.atMost (k := .turn) (n := 0) rfl rfl m0 r0 r0 start_unit
    ⟨⟨rfl, rfl, rfl⟩, emp_atMost _ ⟨rfl, rfl, rfl⟩⟩ m0_fseq
  rw [hr] at this
  obtain ⟨r', -, ⟨hq, hb⟩, -⟩ := this
  have := turns_le hq
  have := hb.2; omega

/-- The start memory holds the plain mode. -/
theorem start_plain : ∃ r, Holds m0 r r0 ∧ plain r ∧ r.AtMost .turn 0 ∧ r.AtMost .cred 0 :=
  ⟨_, start_unit.addPlain m0_noStack (by simp), by simpa using plain_intro,
    by constructor <;> simp [Ghost.plain], by constructor <;> simp [Ghost.plain]⟩

/-- **The plain mode makes no turn.** It makes credits (`EUpd.credits_mint`). -/
theorem no_turn_in_plain_mode : ¬ EUpd plain (turns 1 ⋆ plain) := fun h => by
  obtain ⟨r, hh, hp, hb, -⟩ := start_plain
  obtain ⟨r', -, hq, hb'⟩ := h.atMost (k := .turn) rfl rfl m0 r r0 hh ⟨hp, hb⟩ m0_fseq
  have := turns_le hq
  have := hb'.2; omega

/-! ## The conditions of `EUpd.atMost` -/

/-- **The owner of the authority makes turns**: it raises `●N` and takes one. -/
theorem authority_mints (N : Nat) : EUpd (turnAuth N) (turnAuth (N + 1) ⋆ turns 1) := by
  rintro m ⟨h, k, g⟩ rF hh ⟨rfl, rfl, rfl⟩ -
  have hV := hh.ghost.1.1.2.2.2
  have hF : ∀ L, rF.gh.ac.auth .turn L = 0 := fun L => by
    obtain ⟨h1, h2, -⟩ := hV .turn
    by_cases e : L = N
    · have := h1 L; simp [e] at this ⊢; omega
    · refine Nat.eq_zero_of_not_pos fun hp => e (h2 L N ?_ ?_) <;> simp <;> omega
  have hle : rF.gh.ac.frag .turn ≤ N := by simpa using (hV .turn).2.2.1 N (by simp; omega)
  have h1 := (hh.swap.setAuth (k := .turn) (N := N + 1) rfl rfl hF (by simp; omega)).swap
  have e : (⟨FHeap.empty, Know.none, Ghost.ofAC (ACell.authAt .turn N)⟩ : Res).setAuth .turn (N + 1) =
      ⟨FHeap.empty, Know.none, Ghost.ofAC (ACell.authAt .turn (N + 1))⟩ := by
    simp only [Res.setAuth, Ghost.ofAC, Res.mk.injEq, true_and]
    congr 1
    ext k' L
    · simp
    · simp
    · by_cases hk : k' = .turn <;> simp [hk]
  rw [e] at h1
  refine ⟨_, h1.addFrag (k := .turn) rfl 1 fun L hL => ?_, sep_fragOwn_intro ⟨rfl, rfl, rfl⟩ _ _⟩
  have hL' : L = N + 1 := Classical.byContradiction fun hne => by simp [hne, hF L] at hL
  subst hL'; simp; omega

/-- `EUpd.atMost` for the key `k`, with `B r n` for the bound on `r`. -/
def AtMostWith (k : AKey) (B : Res → AKey → Nat → Prop) : Prop :=
  ∀ (P P' : FAssn) (n : Nat), EUpd P P' → EUpd (fun r => P r ∧ B r k n) (fun r => P' r ∧ B r k n)

/-- The bound without the condition that the resource holds no authority. -/
def FragsOnly (r : Res) (k : AKey) (n : Nat) : Prop := r.gh.ac.frag k ≤ n

/-- With every condition the statement holds. -/
theorem atMost_full : AtMostWith .turn Res.AtMost := fun _ _ _ h => h.atMost rfl rfl

/-- **The start must hold no authority.** -/
theorem atMost_needs_no_authority : ¬ AtMostWith .turn FragsOnly := fun h => by
  have hh : Holds m0 (rA 0) r0 := (start_auth 0).swap
  have hp : turnAuth 0 (rA 0) := ⟨rfl, rfl, by
    simp only [rA, Res.setAuth, Ghost.ofAC]
    congr 1
    ext k' L
    · simp
    · simp
    · by_cases hk : k' = .turn <;> simp [hk]⟩
  obtain ⟨r', -, hq, hb⟩ := h _ _ 0 (authority_mints 0) m0 _ r0 hh
    ⟨hp, by simp [FragsOnly, rA, Res.setAuth]⟩ m0_fseq
  have := turns_le (sep_comm hq)
  simp only [FragsOnly] at hb; omega

/-- **The key must have an authority**: anybody takes a duty. -/
theorem atMost_needs_hasAuth : ¬ AtMostWith (.duty 0) Res.AtMost := fun h => by
  obtain ⟨r', -, ⟨r₁, r₂, -, rfl, -, ⟨-, -, g⟩⟩, hb⟩ := h _ _ 0 (EUpd.duty_take 0 (R := emp)) m0 r0 r0
    start_unit ⟨⟨rfl, rfl, rfl⟩, emp_atMost _ ⟨rfl, rfl, rfl⟩⟩ m0_fseq
  have := hb.2; simp [g] at this

/-- **The memory must not read the key**: in the plain mode credits are free. -/
theorem atMost_needs_unread : ¬ AtMostWith .cred Res.AtMost := fun h => by
  obtain ⟨r, hh, hp, -, hb⟩ := start_plain
  have hu : EUpd plain ((noStack ⋆ unmetered) ⋆ credits 1) :=
    EUpd.trans (EUpd.credits_mint 1).frameL (EUpd.of_imp fun _ h => sep_assoc' h)
  obtain ⟨r', -, ⟨r₁, r₂, -, rfl, -, ⟨-, -, g⟩⟩, hb'⟩ := h _ _ 0 hu m0 r r0 hh ⟨hp, hb⟩ m0_fseq
  have := hb'.2; simp [g, Ghost.cred] at this

/-! ## Memory steps and the authority -/

/-- **A step of the program keeps the authority of the turns**, with its value. -/
theorem turn_authority_survives_a_step (N : Nat) :
    MemAuth m0.ticked ((ACell.authAt .turn N).add ACell.unit) EnvCell.unit :=
  (MemAuth.auth_iff rfl rfl N).mpr (MemAuth.unit (Mem.noStack_of_stacks rfl))

/-- The same step ends the authority `●0` of the credits. -/
theorem credit_authority_does_not :
    MemAuth m0 ((ACell.authAt .cred 0).add ACell.unit) EnvCell.unit ∧
      ¬ MemAuth m0.ticked ((ACell.authAt .cred 0).add ACell.unit) EnvCell.unit := by
  constructor
  · have h := (start_unit.addCredits 0 (by simp) (by simp) (by simp)).ghost.2.2.2
    have e : m0.ticks + 0 = 0 := rfl
    simpa [e, Ghost.credAuth, EnvCell.unit] using h
  · intro h
    have := h.tick.meter 0 (by simp)
    exact absurd this (by decide)

/-- `MemAuth.auth_iff` for the key `k`. -/
def AuthIff (k : AKey) : Prop :=
  ∀ (m : Mem) (c : KCell) (d : EnvCell) (N : Nat),
    MemAuth m ((ACell.authAt k N).add c) d ↔ MemAuth m c d

/-- **The memory must not read the key** for its steps to keep the authority. -/
theorem auth_iff_needs_unread : ¬ AuthIff .cred := fun h =>
  credit_authority_does_not.2 ((h _ _ _ _).mpr (MemAuth.unit (Mem.noStack_of_stacks rfl)))

/-! ## Room -/

/-- `Holds.addFrag` for one turn, under the condition `C` on the cell. -/
def AddTurn (C : KCell → Prop) : Prop :=
  ∀ (m : Mem) (r rF : Res), Holds m r rF → C (r.gh.add rF.gh).ac →
    Holds m ⟨r.heap, r.know, r.gh.add (Ghost.ofAC (ACell.fragAt .turn 1))⟩ rF

/-- Every turn authority has room for one more turn. -/
def Room (c : KCell) : Prop := ∀ L, 0 < c.auth .turn L → 1 + c.frag .turn ≤ L

/-- No condition on the cell. -/
def Anything (_ : KCell) : Prop := True

/-- With room the turn can be added. -/
theorem addTurn_full : AddTurn Room := fun _ _ _ hh h => hh.addFrag rfl 1 h

/-- **The authority must have room.** -/
theorem room_needed : ¬ AddTurn Anything := fun h => by
  have hV := (h m0 r0 (rA 0) (start_auth 0) trivial).ghost.1.1.2.2.2
  have := (hV .turn).2.2.1 0 (by simp [rA, Res.setAuth])
  simp [rA, Res.setAuth] at this

/-- **Next to an authority `●0` of its key no fragment can be taken**, for any key: that anybody may
take a duty rests on `MemAuth.onlyAuth`. -/
theorem onlyAuth_needed (k : AKey) :
    ¬ ((ACell.fragAt k 1).add ((ACell.authAt k 0).add ACell.unit) : KCell).Valid := fun h => by
  have := ACell.frag_le h; omega

end Zig.TurnsCx
