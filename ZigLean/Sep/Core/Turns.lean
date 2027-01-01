import ZigLean.Sep.Core.Tick
import ZigLean.Sep.Core.Conc

/-!
# Turns and duties (`docs/research/C13.md`, "Wait tokens: the design")

Two assertions over the counter cell `Ghost.ac`, for the termination of code that waits:

* `turns n`: `n` turns of the scheduler that the owner may spend or give away;
* `duty ℓ`: the owner must act, at level `ℓ`.

Both are ghost state that the memory does not read (`AKey.memRead`), so no memory step has a say in
them, and every frame rule carries them (`FTriple.frame`, `FTTriple.frame`, `CTriple.frame`).
They differ in who may make one (`AKey.hasAuth`):

* **Nobody makes a turn.** A resource without a turn authority keeps its bound on the turns
  (`Res.AtMost`) through every update and every triple: `EUpd.atMost`, `FTriple.atMost`,
  `FTotalTriple.atMost`, `FTTriple.atMost`, `FTTotalTriple.atMost`, `CTriple.atMost`. The plain mode
  makes credits for free (`EUpd.credits_mint`), and it makes no turn. Turns can be dropped: that is
  how a turn is paid.
* **Anybody may take a duty** (`EUpd.duty_take`). It binds only its owner: the stop of a thread that
  is due must pay. A duty can also be dropped, because the resource does not know when a turn ends.
  That a duty is given up only in a turn that pays is a condition of the protocol, which compares
  the parts of the threads at two stops. `fsym` does not drop a duty by itself.

Kernel-checked counterexamples: `tests/roadmap/fair-progress/FairProgress/Turns.lean`.

Proof-only: not reachable from `ZigLean.lean`.
-/

namespace Zig

open FAssn Conc

/-! ## Assertions -/

/-- **`n` turns**: the owner may spend them or give them away. Nobody can make one. -/
def turns (n : Nat) : FAssn := fragOwn .turn n

/-- **A duty at level `ℓ`**: the owner must act. -/
def duty (ℓ : Nat) : FAssn := fragOwn (.duty ℓ) 1

attribute [fsym_atom] turns duty

/-- Turns split and join: an equality. -/
theorem turns_add (a b : Nat) : turns (a + b) = (turns a ⋆ turns b) := fragOwn_add .turn a b

theorem turns_zero : turns 0 = emp := fragOwn_zero .turn

attribute [fsym_plan] turns_add turns_zero

/-- **Turns that are not used are dropped.** -/
@[fsym_drop] theorem EUpd.turns_drop {n : Nat} {R : FAssn} : EUpd (turns n ⋆ R) R :=
  EUpd.fragOwn_drop (k := .turn)

/-- **Fragments of a key without an authority are free**, if the memory does not read the key. -/
theorem EUpd.fragOwn_take {k : AKey} (hr : k.memRead = false) (hk : k.hasAuth = false) (n : Nat)
    {R : FAssn} : EUpd R (R ⋆ fragOwn k n) := fun _ _ _ hh hp _ =>
  ⟨_, hh.addFrag hr n fun L hL => by
      rw [hh.ghost.2.2.2.onlyAuth k L hk] at hL; exact absurd hL (Nat.lt_irrefl 0),
    sep_fragOwn_intro hp _ _⟩

/-- **A thread may take a duty at any time**, at any level. -/
theorem EUpd.duty_take (ℓ : Nat) {R : FAssn} : EUpd R (R ⋆ duty ℓ) :=
  EUpd.fragOwn_take (k := .duty ℓ) rfl rfl 1

/-- **A duty can be dropped.** Not an `@[fsym_drop]` lemma: a proof that gives up a duty says so. -/
theorem EUpd.duty_drop {ℓ : Nat} {R : FAssn} : EUpd (duty ℓ ⋆ R) R :=
  EUpd.fragOwn_drop (k := .duty ℓ)

/-! ## Bounds on the fragments of a resource -/

theorem Res.AtMost.mono {r : Res} {k : AKey} {n n' : Nat} (h : r.AtMost k n) (hn : n ≤ n') :
    r.AtMost k n' := ⟨h.1, Nat.le_trans h.2 hn⟩

/-- The fragments of two parts add up. -/
theorem Res.AtMost.sep {P Q : FAssn} {k : AKey} {a b : Nat} (hP : ∀ r, P r → r.AtMost k a)
    (hQ : ∀ r, Q r → r.AtMost k b) {r : Res} (h : (P ⋆ Q) r) : r.AtMost k (a + b) := by
  obtain ⟨r₁, r₂, -, rfl, h1, h2⟩ := h
  exact ⟨fun L => by simp [(hP _ h1).1 L, (hQ _ h2).1 L], Nat.add_le_add (hP _ h1).2 (hQ _ h2).2⟩

/-- `turns n` holds exactly `n` turns and no authority. -/
theorem turns_atMost {n : Nat} {r : Res} (h : turns n r) : r.AtMost .turn n := by
  constructor <;> simp [h.2.2]

/-- A resource with `turns n` holds at least `n` turns. -/
theorem turns_le {n : Nat} {R : FAssn} {r : Res} (h : (turns n ⋆ R) r) : n ≤ r.gh.ac.frag .turn := by
  obtain ⟨r₁, r₂, -, rfl, ⟨-, -, g⟩, -⟩ := h
  simp [g]

/-! ## Nobody makes a turn

For every key `k` with an authority that the memory does not read. The condition on the start is
needed: whoever holds the authority `●N` can raise it and take a fragment
(`tests/roadmap/fair-progress/FairProgress/Turns.lean`, `authority_mints`). -/

section AtMost

variable {k : AKey} {n : Nat} {α Tgt : Type} {P P' : FAssn} {Q : α → FAssn}

theorem EUpd.atMost (hr : k.memRead = false) (hk : k.hasAuth = true) (h : EUpd P P') :
    EUpd (fun r => P r ∧ r.AtMost k n) (fun r => P' r ∧ r.AtMost k n) := fun m r rF hh hp hs => by
  obtain ⟨N, hh', hb⟩ := hh.atMost hr hk hp.2
  obtain ⟨r', h', hp'⟩ := h m r _ hh' hp.1 hs
  exact ⟨r', (hb _ _ h').1, hp', (hb _ _ h').2⟩

theorem FTriple.atMost {c : MemM α} (hr : k.memRead = false) (hk : k.hasAuth = true)
    (h : FTriple P c Q) :
    FTriple (fun r => P r ∧ r.AtMost k n) c (fun v r => Q v r ∧ r.AtMost k n) :=
  fun m r rF hh hp hs => by
    obtain ⟨N, hh', hb⟩ := hh.atMost hr hk hp.2
    have := h m r _ hh' hp.1 hs
    split at this
    · trivial
    · exact this
    · obtain ⟨r', h', hq, hs'⟩ := this
      exact ⟨r', (hb _ _ h').1, ⟨hq, (hb _ _ h').2⟩, hs'⟩

theorem FTotalTriple.atMost {c : MemM α} (hr : k.memRead = false) (hk : k.hasAuth = true)
    (h : FTotalTriple P c Q) :
    FTotalTriple (fun r => P r ∧ r.AtMost k n) c (fun v r => Q v r ∧ r.AtMost k n) :=
  ⟨h.1.atMost hr hk, fun m r rF hh hp hs => h.2 m r rF hh hp.1 hs⟩

theorem FTTriple.atMost {c : MemM α} (hr : k.memRead = false) (hk : k.hasAuth = true)
    (h : FTTriple P c Q) :
    FTTriple (fun r => P r ∧ r.AtMost k n) c (fun v r => Q v r ∧ r.AtMost k n) :=
  fun m r rF hh hp hc ho => by
    obtain ⟨N, hh', hb⟩ := hh.atMost hr hk hp.2
    have := h m r _ hh' hp.1 hc ho
    split at this
    · trivial
    · exact this
    · obtain ⟨r', h', hq, hst⟩ := this
      exact ⟨r', (hb _ _ h').1, ⟨hq, (hb _ _ h').2⟩, hst⟩

theorem FTTotalTriple.atMost {c : MemM α} (hr : k.memRead = false) (hk : k.hasAuth = true)
    (h : FTTotalTriple P c Q) :
    FTTotalTriple (fun r => P r ∧ r.AtMost k n) c (fun v r => Q v r ∧ r.AtMost k n) :=
  ⟨h.1.atMost hr hk, fun m r rF hh hp hc ho => h.2 m r rF hh hp.1 hc ho⟩

/-- Stop by stop: a part that holds at most `n` fragments goes on with at most `n`. -/
theorem CTriple.Run.atMost (hr : k.memRead = false) (hk : k.hasAuth = true) :
    ∀ {d : Nat} (t : CoN Tgt (α × Mem) d) {m₀ : Mem} {r₀ rF : Res}, Holds m₀ r₀ rF →
      r₀.AtMost k n → (∀ rF, Holds m₀ r₀ rF → CTriple.Run Q m₀ r₀ rF t) →
      CTriple.Run (fun v r => Q v r ∧ r.AtMost k n) m₀ r₀ rF t
  | _, .leaf none, _, _, _, _, _, _ => CTriple.Run.out
  | _, .leaf (some (.error _)), _, _, _, hh, _, h =>
    CTriple.Run.error_iff.mpr (CTriple.Run.error_iff.mp (h _ hh))
  | _, .leaf (some (.ok (_, _))), _, _, _, hh, hn, h => by
    obtain ⟨N, hh', hb⟩ := hh.atMost hr hk hn
    obtain ⟨r', h', hq, hst⟩ := CTriple.Run.ok_iff.mp (h _ hh')
    exact CTriple.Run.ok_iff.mpr ⟨r', (hb _ _ h').1, ⟨hq, (hb _ _ h').2⟩, hst⟩
  | _, .sync _ _ kont, _, _, _, hh, hn, h => by
    obtain ⟨N, hh', hb⟩ := hh.atMost hr hk hn
    obtain ⟨hs, r', h', hc, ho, hst, hk'⟩ := CTriple.Run.sync_iff.mp (h _ hh')
    exact CTriple.Run.sync_iff.mpr ⟨hs, r', (hb _ _ h').1, hc, ho, hst,
      fun m₂ rF₂ e hh₂ hc₂ ho₂ ρ hρ hm =>
        CTriple.Run.atMost hr hk (kont ρ m₂) hh₂ (hb _ _ h').2 fun rF₃ hh₃ =>
          hk' m₂ rF₃ e hh₃ hc₂ ho₂ ρ hρ hm⟩

theorem CTriple.atMost {x : ConcM Tgt α} (hr : k.memRead = false) (hk : k.hasAuth = true)
    (h : CTriple P x Q) :
    CTriple (fun r => P r ∧ r.AtMost k n) x (fun v r => Q v r ∧ r.AtMost k n) :=
  fun d m r _ hh hp hc ho => CTriple.Run.atMost hr hk (x d m) hh hp.2 fun rF hh' =>
    h d m r rF hh' hp.1 hc ho

end AtMost

end Zig
