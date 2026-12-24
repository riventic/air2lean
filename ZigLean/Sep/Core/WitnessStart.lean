import ZigLean.Sep.Core.Witness
import ZigLean.Sep.Core.Init
import ZigLean.Sep.Core.Claims
import ZigLean.Sep.Atomic.AtomicPtr
import ZigLean.Sep.Core.Const
import ZigLean.Sep.Core.ErrTriple

/-!
# Admissible inputs built from the start memory (`docs/claim-strength.md` §Witnesses)

A non-vacuity witness of a full-state claim shows its precondition `P` in some `Mem.FSeq` memory
(`FAdmit P`). A precondition over an allocator's invariant holds ghost state that only updates
create: shares of a block's extent lent out of its authority (`EUpd.lend`), byte-range claims
(`bclaim`), the persistent vtable (`vtR_intro`). Such a precondition is shown admissible in the
memory at program start (`FAdmit.init_claims`) and carried there by the updates that create its
ghost state, which change the resources and not the memory. Each closure lemma is proved once on
`FAdmit.At m P` (`m` holds `P`, the base of `FAdmit` and `FAdmit.Start`), and the two
admissibility predicates inherit it:

* `eupd`: an update keeps admissibility;
* `frame`: a part of an admissible input is one (the rest joins the frame);
* `ex`: an admissible existential has an admissible instance (`sep_ex_eq_right` with
  `sep_ex_eq` moves a start resource's existentials outside);
* `FAdmit.init_claims`: the globals at program start (`globals`, `FAdmit.init`) **with the claim
  on every global's bytes** (`gclaims`). Claims are created with their block
  (`FTriple.mintClaim`); no one holds a claim at program start, so the start resource can hold
  all of them (`Holds.addClaim`).
* `Holds.addGlobalClaims`: that induction over any unchanged memory and frame, preserving the
  original assertion; `initRes_holds_stack_claims` instantiates it at the actual stack-budget
  start, and `FTotalTriple.run_init_stack_claims` gives total adequacy there.
* `FAdmit.At.aptsE` makes a word's plain bytes its atomic points-to before the first atomic op
  (`Holds.retag`: no atomic location constrains a tag); a counterexample that the kernel runs
  from a given memory states its input with `FAdmit.At`.
* `FAdmit.At.init_cbytesAt`: the start memory knows every `const` global's bytes;
  `FErrTriple.run_init` and `FErrTriple.result_throw` read an error claim (`ErrTriple.lean`)
  back as the run from the start memory and as the equation of a pure `Result`.

The bound of owned bytes below `2 ^ 63` (the memory's live layout) is a facts lemma
(`MemFacts.bytesAt_bound`, `MemFacts.regionIn_bound` in `Alloc/Region`); a witness that needs it
makes it `local fsym_facts`, and `fsym_entail` adds it to the state's facts, e.g. for the region
view of a global's bytes.
-/

namespace Zig
namespace Witness

open Zig FAssn

/-! ## In a given memory

`FAdmit.At m P` (`Core/Witness`) is the base: the closure lemmas are proved on it once, for the
memory they keep, and `FAdmit` and `FAdmit.Start` (below) inherit them with their condition on
the memory. -/

/-- **An update keeps the memory**: it replaces the resources. -/
theorem FAdmit.At.eupd {m : Mem} {P P' : FAssn} (h : FAdmit.At m P) (hs : m.FSeq) (hu : EUpd P P') :
    FAdmit.At m P' := by
  obtain ⟨r, rF, hh, hp⟩ := h
  obtain ⟨r', hh', hp'⟩ := hu m r rF hh hp hs
  exact ⟨r', rF, hh', hp'⟩

/-- **A part is held**: the other part joins the frame. -/
theorem FAdmit.At.frame {m : Mem} {P R : FAssn} (h : FAdmit.At m (P ⋆ R)) : FAdmit.At m P := by
  obtain ⟨r, rF, hh, ⟨r₁, r₂, hd, rfl, h1, -⟩⟩ := h
  exact ⟨r₁, _, Holds.split hd hh, h1⟩

/-- The left part joins the frame. -/
theorem FAdmit.At.dropL {m : Mem} {P R : FAssn} (h : FAdmit.At m (R ⋆ P)) : FAdmit.At m P :=
  (h.mono fun _ h => Zig.sep_comm h).frame

/-- A held existential has a held instance. -/
theorem FAdmit.At.ex {m : Mem} {γ : Type} {P : γ → FAssn} (h : FAdmit.At m (FAssn.ex P)) :
    ∃ x, FAdmit.At m (P x) :=
  have ⟨r, rF, hh, ⟨x, h⟩⟩ := h
  ⟨x, r, rF, hh, h⟩

theorem FAdmit.At.lift {m : Mem} {φ : Prop} {P : FAssn} (h : FAdmit.At m (⟪φ⟫ ⋆ P)) :
    φ ∧ FAdmit.At m P :=
  have ⟨r, rF, hh, h⟩ := h
  ⟨(Zig.sep_lift.mp h).1, r, rF, hh, (Zig.sep_lift.mp h).2⟩

/-- An existential on the right of `⋆` scopes over both parts (`sep_ex_eq`, mirrored): with it
`simp` moves the existentials of a start resource (the globals' addresses) outside. -/
theorem _root_.Zig.sep_ex_eq_right {γ : Type} (P : FAssn) (Q : γ → FAssn) :
    (P ⋆ FAssn.ex Q) = FAssn.ex fun x => P ⋆ Q x := by
  rw [Zig.sep_comm_eq, sep_ex_eq]; congr; funext x; exact Zig.sep_comm_eq _ _

/-- A `Result` that the kernel evaluates to `v` (a global's decoding, a run's value). -/
theorem result_eq {ε α : Type} [DecidableEq α] (r : Option (Except ε α)) {v : α}
    (h : (match r with | some (.ok w) => decide (w = v) | _ => false) = true) :
    r = some (.ok v) := by
  match r, h with
  | some (.ok w), h => simp only [decide_eq_true_eq] at h; subst h; rfl

/-! ## Admissible inputs -/

/-- **An update keeps admissibility**: it replaces the resources and keeps the memory. -/
theorem FAdmit.eupd {P P' : FAssn} (h : FAdmit P) (hu : EUpd P P') : FAdmit P' :=
  have ⟨m, hs, h⟩ := FAdmit.iff_at.mp h
  FAdmit.iff_at.mpr ⟨m, hs, h.eupd hs hu⟩

/-- **A part of an admissible input is admissible**: the other part joins the frame. -/
theorem FAdmit.frame {P R : FAssn} (h : FAdmit (P ⋆ R)) : FAdmit P :=
  have ⟨m, hs, h⟩ := FAdmit.iff_at.mp h
  FAdmit.iff_at.mpr ⟨m, hs, h.frame⟩

/-- An admissible existential has an admissible instance. -/
theorem FAdmit.ex {γ : Type} {P : γ → FAssn} (h : FAdmit (FAssn.ex P)) : ∃ x, FAdmit (P x) :=
  have ⟨m, hs, h⟩ := FAdmit.iff_at.mp h
  have ⟨x, h⟩ := h.ex
  ⟨x, FAdmit.iff_at.mpr ⟨m, hs, h⟩⟩

/-! ## Admissible at program start, for a thread

A concurrent claim (`CTriple`) is non-vacuous when its precondition holds in a thread's memory
that the thread owns (`CAdmit`, `FTTAdmit`). A memory with no recorded access is one (every heap
is the current thread's, `owns_of_footprint`), and the updates above keep the memory, so they keep
that too: `FAdmit.Start` is `FAdmit` in a memory with no recorded access, the memory at program
start (`FAdmit.Start.init_claims`), and gives `CAdmit` (`FAdmit.Start.cadmit`). -/

/-- An admissible input in a memory with no recorded access. -/
def FAdmit.Start (P : FAssn) : Prop := ∃ m : Mem, (m.FSeq ∧ m.footprint = #[]) ∧ FAdmit.At m P

theorem FAdmit.Start.toFAdmit {P : FAssn} (h : FAdmit.Start P) : FAdmit P :=
  have ⟨m, ⟨hs, _⟩, h⟩ := h
  FAdmit.iff_at.mpr ⟨m, hs, h⟩

/-- A thread's admissible input: the thread owns every heap of a memory with no recorded access. -/
theorem FAdmit.Start.fttadmit {P : FAssn} (h : FAdmit.Start P) : FTTAdmit P :=
  have ⟨m, ⟨hs, hf⟩, r, rF, hh, hp⟩ := h
  ⟨m, r, rF, hh, hp, hs.fconc, .of_owns (owns_of_footprint hf _ _), trivial⟩

theorem FAdmit.Start.cadmit {P : FAssn} (h : FAdmit.Start P) : CAdmit P :=
  CAdmit.of h.fttadmit

theorem FAdmit.Start.eupd {P P' : FAssn} (h : FAdmit.Start P) (hu : EUpd P P') :
    FAdmit.Start P' :=
  have ⟨m, hm, h⟩ := h
  ⟨m, hm, h.eupd hm.1 hu⟩

theorem FAdmit.Start.frame {P R : FAssn} (h : FAdmit.Start (P ⋆ R)) : FAdmit.Start P :=
  have ⟨m, hm, h⟩ := h
  ⟨m, hm, h.frame⟩

theorem FAdmit.Start.ex {γ : Type} {P : γ → FAssn} (h : FAdmit.Start (FAssn.ex P)) :
    ∃ x, FAdmit.Start (P x) :=
  have ⟨m, hm, h⟩ := h
  have ⟨x, h⟩ := h.ex
  ⟨x, m, hm, h⟩

theorem FAdmit.Start.lift {φ : Prop} {P : FAssn} (h : FAdmit.Start (⟪φ⟫ ⋆ P)) : φ ∧ FAdmit.Start P :=
  have ⟨m, hm, h⟩ := h
  have ⟨hφ, h⟩ := h.lift
  ⟨hφ, m, hm, h⟩

theorem FAdmit.Start.mono {P P' : FAssn} (h : FAdmit.Start P) (hp : ∀ r, P r → P' r) :
    FAdmit.Start P' :=
  have ⟨m, hm, h⟩ := h
  ⟨m, hm, h.mono hp⟩

/-- The run ends in `.illegal` before any stop, as a `Bool` that the kernel decides. -/
def illegalNow {Tgt α : Type} {n : Nat} : CoN Tgt α n → Bool
  | .leaf d => isIllegal d
  | .sync .. => false

/-- **A run that is `.illegal` from an admissible memory refutes the triple** (`CTriple`: a run
from its precondition throws nothing but `.stackOverflow`). -/
theorem FAdmit.At.refute {Tgt α : Type} {m : Mem} {P : FAssn} (h : FAdmit.At m P) (hs : m.FSeq)
    (hf : m.footprint = #[]) {x : ConcM Tgt α} {Q : α → FAssn} (n : Nat)
    (hr : illegalNow (x n m) = true) : ¬ CTriple P x Q := fun ht => by
  obtain ⟨r, rF, hh, hp⟩ := h
  have t := ht n m r rF hh hp hs.fconc (.of_owns (owns_of_footprint hf _ _))
  revert t hr
  cases x n m with
  | sync => exact fun hr => absurd hr (by simp [illegalNow])
  | leaf d =>
    intro hr t
    rw [eq_of_isIllegal (d := d) hr] at t
    exact absurd (show Error.illegal = .stackOverflow from t) (by simp)

/-- **A memory without atomic locations meets every tag constraint** (`TagSat`): a resource with
the cells of a held one, and any constraints, is held. -/
theorem _root_.Zig.Holds.retag {m : Mem} {r r' rF : Res} (hh : Holds m r rF)
    (hsh : shapes m = []) (hc : ∀ l, (r'.heap l).map (·.cell) = (r.heap l).map (·.cell))
    (hk : r'.know = r.know) (hg : r'.gh = r.gh) : Holds m r' rF := by
  have hn : ∀ l, r'.heap l = none ↔ r.heap l = none := fun l => by
    have := hc l
    cases e' : r'.heap l <;> cases e : r.heap l <;> simp_all
  have hu : ∀ l, ((r'.heap ∪ rF.heap) l).map (·.cell.norm) =
      ((r.heap ∪ rF.heap) l).map (·.cell.norm) := fun l => by
    have := hc l
    simp only [FHeap.union_apply]
    cases e' : r'.heap l <;> cases e : r.heap l <;> simp_all
  have hu' : ∀ l, ((r'.heap ∪ rF.heap ∪ SCells (r.gh.add rF.gh).share) l).map (·.cell.norm) =
      ((r.heap ∪ rF.heap ∪ SCells (r.gh.add rF.gh).share) l).map (·.cell.norm) := fun l => by
    have := hu l
    simp only [FHeap.union_apply] at this ⊢
    revert this
    cases (r'.heap l).or (rF.heap l) <;> cases (r.heap l).or (rF.heap l) <;> simp
  have hd' : ∀ l, (r'.heap ∪ rF.heap) l ≠ none → (r.heap ∪ rF.heap) l ≠ none := fun l => by
    simp only [FHeap.union_apply, ne_eq, Option.or_eq_none_iff, hn l]; exact id
  refine ⟨fun l => ?_, (hh.heap.of_whole ⟨fun l => by rw [hh.heap.whole.1 l, hu'],
    fun l fc _ => ?_⟩ hd').reShare (by rw [hg]), hk ▸ hh.know, hh.knowF, hg ▸ hh.ghost⟩
  · rcases hh.disj l with e | e
    · exact .inl ((hn l).mpr e)
    · exact .inr e
  · rw [hsh]
    cases fc.atom with
    | none => trivial
    | some s => exact .inl rfl

/-- **An atomic word before the first atomic op** (e.g. a global at program start): in a memory
without atomic locations, owned plain bytes of an aligned word are its atomic points-to `aptsE`. -/
theorem FAdmit.At.aptsE {α : Type} [Enc α] {m : Mem} {R : FAssn} {p : Ptr} {A S : Nat}
    {K : BlockKind} {bs : Array Byte} {v : α} (h : FAdmit.At m (FAssn.up (bytesAt p A S K bs) ⋆ R))
    (hsh : shapes m = []) (hal : (A + p.off.toNat) % 8 = 0) (hK : K ≠ .constGlobal)
    (hsz : bs.size = 8) (hv : Enc.decode bs = pure v) : FAdmit.At m (Zig.aptsE p v ⋆ R) := by
  obtain ⟨_, rF, hh, ⟨r₁, r₂, hd, rfl, ⟨⟨b, hpb, h0, hl⟩, hk1, hg1⟩, hR⟩⟩ := h
  -- the word's bytes, with the location `(p.off, 8)` as their constraint
  let r₁' : Res := ⟨fun l => (r₁.heap l).map fun fc => ⟨fc.cell, some (p.off.toNat, 8)⟩, r₁.know,
    r₁.gh⟩
  have hd' : FHeap.Disjoint r₁'.heap r₂.heap := fun l => by
    rcases hd l with e | e
    · exact .inl (by simp [r₁', e])
    · exact .inr e
  refine ⟨⟨r₁'.heap ∪ r₂.heap, r₁'.know.union r₂.know, r₁'.gh.add r₂.gh⟩, rF,
    Holds.retag hh hsh (fun l => ?_) rfl rfl, r₁', r₂, hd', rfl, ?_, hR⟩
  · simp only [FHeap.union_apply, r₁']
    cases r₁.heap l <;> simp
  · refine ⟨A, S, K, bs, hal, hK, hsz, hv, hk1, hg1, b, hpb, h0, fun l => ?_⟩
    have := hl l
    simp only [FHeap.erase] at this
    simp only [r₁']
    split
    · rename_i hc
      simp only [hc, and_self, ↓reduceIte] at this
      cases e : r₁.heap l with
      | none => rw [e] at this; cases this
      | some fc =>
        rw [e] at this
        simp only [Option.map_some] at this ⊢
        rw [Option.some.inj this]
    · rename_i hc
      simp only [hc, ↓reduceIte] at this
      cases e : r₁.heap l with
      | none => rfl
      | some fc => rw [e] at this; cases this

/-- Select an encoded word at any global index in the actual initial memory. Other globals and
the selected block's knowledge and extent join the frame. The target memory may change fields
irrelevant to these resources, such as its arbitrary input stream, with `MemAuth.Keep` retaining
counter authorization. The width and alignment are those of the existing `aptsE` rule. -/
theorem FAdmit.At.global_aptsE {α : Type} [Enc α] {m : Mem}
    (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (hb : m.blocks = (Mem.ofGlobals σ gs).blocks)
    (ha : m.atomics = (Mem.ofGlobals σ gs).atomics)
    (hk : MemAuth.Keep (Mem.ofGlobals σ gs) m)
    (hlo : ∀ g ∈ gs, g.2.2.mappedLo = 0)
    (j : Nat) (bs : Array Byte) (a : Nat) (K : BlockKind) (v : α)
    (hg : gs[j]? = some (bs, a, K)) (hapos : 0 < a) (halign : 8 ∣ a)
    (hK : K ≠ .constGlobal) (hsz : bs.size = 8) (hv : Enc.decode bs = pure v) :
    FAdmit.At m (Zig.aptsE ⟨some j, 0⟩ v) := by
  obtain ⟨hh, hp⟩ := initRes_holds σ gs hlo
  have h : FAdmit.At m (globals gs) :=
    ⟨_, _, Holds.congrMem hb ha hh hk, hp⟩
  rw [globals_pick hg] at h
  have h := h.frame
  unfold gblock at h
  obtain ⟨A, h⟩ := h.ex
  obtain ⟨hA, h⟩ := h.lift
  have h8 : A % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans halign (Nat.dvd_of_mod_eq_zero (hA.2 hapos)))
  exact (h.aptsE (v := v) (by simp [shapes, ha]) (by simpa using h8) hK hsz hv).frame

/-! ## Claims at program start -/

/-- **A claim on a block that no one claims can be added** (`GOk.addCl`, the step of
`FTriple.mintClaimOpt` without the program). -/
theorem _root_.Zig.Holds.addClaim {m : Mem} {r rF : Res} {b : BlockId} {lo hi : Nat}
    (hh : Holds m r rF) (hr : ∀ x, r.gh.cl b x = ECell.unit) (hF : ∀ x, rF.gh.cl b x = ECell.unit)
    (hb : b < m.blocks.size) :
    Holds m ⟨r.heap ∪ FHeap.empty, r.know.union Know.none,
      r.gh.add (Ghost.atCl b (ECell.onRange lo hi (ECell.shareT none Frac.one 0)))⟩ rF :=
  ⟨by rw [FHeap.union_empty]; exact hh.disj,
    by rw [FHeap.union_empty]; exact hh.heap.reShare (Ghost.share_add₂ Ghost.share_add_none rfl),
    by rw [Know.union_none]; exact hh.know, hh.knowF,
    GOk.addCl hh.ghost (fun y => by rw [hr y, hF y, ECell.add_unit]) hb
      (fun y ls hu => onRange_share_ok lo hi y ls hu) (fun y γ e k => onRange_share_tags lo hi y γ e k)⟩

/-- The claim on every byte of every global. -/
def gclaims (gs : List (Array Byte × Nat × BlockKind)) : FAssn :=
  sepN gs.length fun j => match gs[j]? with
    | some (bs, _, _) => bclaim j 0 bs.size
    | none => emp

/-- The claims on the globals `gs` at the blocks from `n` on (`gclaims gs` at `0`). -/
def gclaimsAt (n : Nat) (gs : List (Array Byte × Nat × BlockKind)) : FAssn :=
  sepN gs.length fun j => match gs[j]? with
    | some (bs, _, _) => bclaim (n + j) 0 bs.size
    | none => emp

/-- **The claims of `gs ++ rest`**: those of `rest` at the blocks after `gs`'s, and `gs`'s
(`globals_append`). -/
theorem gclaims_append (gs rest : List (Array Byte × Nat × BlockKind)) :
    gclaims (gs ++ rest) = (gclaimsAt gs.length rest ⋆ gclaims gs) :=
  sepN_list_append (fun j (o : Option (Array Byte × Nat × BlockKind)) => match o with
    | some (bs, _, _) => bclaim j 0 bs.size
    | none => emp) gs rest

/-- **Add the claims of existing blocks to the same memory and frame.** Neither the owned part
nor its frame may already claim one of the named blocks. The original assertion stays beside
the new claims; claims on other blocks are unrestricted. -/
theorem _root_.Zig.Holds.addGlobalClaims {m : Mem} {r rF : Res} {P : FAssn}
    (hh : Holds m r rF) (gs : List (Array Byte × Nat × BlockKind)) (hp : P r)
    (hr : ∀ b x, b < gs.length → r.gh.cl b x = ECell.unit)
    (hF : ∀ b x, b < gs.length → rF.gh.cl b x = ECell.unit)
    (hb : gs.length ≤ m.blocks.size) :
    ∃ r', Holds m r' rF ∧ (P ⋆ gclaims gs) r' := by
  let f : Nat → FAssn := fun j => match gs[j]? with
    | some (bs, _, _) => bclaim j 0 bs.size
    | none => emp
  have key : ∀ n, n ≤ gs.length → ∃ r', Holds m r' rF ∧
      (P ⋆ sepN n f) r' ∧ ∀ b x, n ≤ b → b < gs.length → r'.gh.cl b x = ECell.unit := by
    intro n hn
    induction n with
    | zero => exact ⟨r, hh, Zig.sep_emp.mpr hp, fun b x _ hbg => hr b x hbg⟩
    | succ n ih =>
      obtain ⟨r', hh', hp', hz⟩ := ih (by omega)
      have hgn : gs[n]? = some gs[n] := List.getElem?_eq_getElem (by omega)
      have hnb : n < m.blocks.size := Nat.lt_of_lt_of_le (by omega) hb
      refine ⟨_, hh'.addClaim (b := n) (lo := 0) (hi := (gs[n]'(by omega)).1.size)
        (fun x => hz n x (Nat.le_refl n) (by omega)) (fun x => hF n x (by omega)) hnb,
        ?_, fun b x hbn hbg => ?_⟩
      · have hc : f n ⟨FHeap.empty, Know.none,
            Ghost.atCl n (ECell.onRange 0 (gs[n]'(by omega)).1.size (ECell.shareT none Frac.one 0))⟩ := by
          simp only [f, hgn]; exact ⟨rfl, rfl, rfl⟩
        have hj : ((P ⋆ sepN n f) ⋆ f n) _ :=
          ⟨r', _, FHeap.disjoint_empty _, rfl, hp', hc⟩
        show (P ⋆ (f n ⋆ sepN n f)) _
        exact ac_cast hj (by ac_rfl)
      · simp only [Ghost.add_cl, hz b x (by omega) hbg, Ghost.atCl,
          show b ≠ n by omega, ↓reduceIte, ECell.add_unit]
  obtain ⟨r', hh', hp', -⟩ := key gs.length (Nat.le_refl _)
  exact ⟨r', hh', hp'⟩

theorem noCl_known (b : BlockId) (A : Nat) : NoCl (known b A) := by
  rintro _ ⟨-, -, hg⟩ b' x; rw [hg]; rfl

theorem noCl_sepN {n : Nat} {f : Nat → FAssn} (h : ∀ j, j < n → NoCl (f j)) : NoCl (sepN n f) := by
  induction n with
  | zero => exact noCl_emp
  | succ n ih => exact noCl_sep (h n (by omega)) (ih fun j hj => h j (by omega))

/-- The globals at program start hold no claim. -/
theorem noCl_globals (gs : List (Array Byte × Nat × BlockKind)) : NoCl (globals gs) := by
  refine noCl_sepN fun j _ => ?_
  split
  · refine noCl_ex fun _ => noCl_sep (noCl_lift _) (noCl_sep (noCl_up _) (noCl_sep (noCl_known _ _) ?_))
    unfold gext; split
    · exact noCl_bauth _ _ _ _
    · exact noCl_emp
  · exact noCl_emp

/-- **The globals at program start, with the claim on every global's bytes, are admissible**
(`FAdmit.init` with `gclaims`), under every placement, in the memory at program start, which has
no recorded access, in the plain mode (`plain`, `initRes_holds_plain`: the start memory has no
stack yet). -/
theorem FAdmit.At.init_claims (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) :
    FAdmit.At (Mem.ofGlobals σ gs) ((globals gs ⋆ plain) ⋆ gclaims gs) := by
  obtain ⟨hh, hp⟩ := initRes_holds_plain σ gs hK
  obtain ⟨r, hh', hp'⟩ := hh.addGlobalClaims gs hp
    (fun b x _ => noCl_sep (noCl_globals gs) noCl_plain _ hp b x) (fun _ _ _ => rfl)
    (by simp [Mem.ofGlobals_size])
  exact ⟨r, _, hh', hp'⟩

/-- `FAdmit.At.init_claims` with the memory forgotten. -/
theorem FAdmit.Start.init_claims (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (h : Mem.GlobalsFit gs) (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) :
    FAdmit.Start ((globals gs ⋆ plain) ⋆ gclaims gs) :=
  ⟨_, ⟨Mem.init_fseq σ gs h, Mem.ofGlobals_footprint σ gs⟩, FAdmit.At.init_claims σ gs hK⟩

/-- **The real stack-budget start holds the globals and their claims.** The claims augment the
resources from `initRes_holds_stack`; the memory, budget and empty frame are unchanged. -/
theorem _root_.Zig.initRes_holds_stack_claims (σ : Placement)
    (gs : List (Array Byte × Nat × BlockKind)) (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0)
    (S : Nat) (hr : ((Mem.ofGlobals σ gs).reserveAt? 0 S).isSome) :
    ∃ r, Holds ((Mem.ofGlobals σ gs).withStack S) r ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧
      ((globals gs ⋆ stackStart S) ⋆ gclaims gs) r := by
  obtain ⟨hh, hp⟩ := initRes_holds_stack σ gs hK S hr
  refine hh.addGlobalClaims gs hp (fun b x _ => ?_) (fun _ _ _ => rfl) ?_
  · simp only [Ghost.add_cl, noCl_globals gs _ (initRes_holds σ gs hK).2 b x]
    simp [Ghost.stackStart, Ghost.cur, Ghost.ofAC, Ghost.unit]
  · unfold Mem.withStack
    split <;> simp [Mem.ofGlobals_size]

/-- **Total adequacy from the actual stack-budget start, with global claims**, for every sequence of
the oracle's words (`mem0 σ arbitrary` of a program that reads them). The same-memory augmentation
above supplies the claims beside the stack-start resources. -/
theorem _root_.Zig.FTotalTriple.run_init_stack_claims {α : Type} {c : MemM α}
    {Q : α → FAssn} (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (h : Mem.GlobalsFit gs) (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (S : Nat)
    (hr : ((Mem.ofGlobals σ gs).reserveAt? 0 S).isSome) (arbitrary : Array (BitVec 64))
    (ht : FTotalTriple ((globals gs ⋆ stackStart S) ⋆ gclaims gs) c Q) :
    ∃ v m' r', c.run (({ Mem.ofGlobals σ gs with arbitrary } : Mem).withStack S) = pure (v, m') ∧
      Holds m' r' ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧ Q v r' ∧ m'.FSeq := by
  obtain ⟨r, hh, hp⟩ := initRes_holds_stack_claims σ gs hK S hr
  rw [Mem.withStack_oracle]
  exact ht.runs (hh.withOracle arbitrary) hp (((Mem.init_fseq σ gs h).withStack S).withOracle arbitrary)

/-- **Total adequacy for a client of some of the globals.** A triple from the start resources of
the globals `gs` the client uses runs from the start memory of `gs ++ rest`; the others (`rest`,
the generated `globals0` after `gs`, whatever their number) and their claims stay a frame. -/
theorem _root_.Zig.FTotalTriple.run_init_stack_claims_prefix {α : Type} {c : MemM α}
    {Q : α → FAssn} (σ : Placement) (gs rest : List (Array Byte × Nat × BlockKind))
    (h : Mem.GlobalsFit (gs ++ rest)) (hK : ∀ g ∈ gs ++ rest, g.2.2.mappedLo = 0) (S : Nat)
    (hr : ((Mem.ofGlobals σ (gs ++ rest)).reserveAt? 0 S).isSome) (arbitrary : Array (BitVec 64))
    (ht : FTotalTriple ((globals gs ⋆ stackStart S) ⋆ gclaims gs) c Q) :
    ∃ v m' r', c.run (({ Mem.ofGlobals σ (gs ++ rest) with arbitrary } : Mem).withStack S) =
        pure (v, m') ∧
      Holds m' r' ⟨FHeap.empty, Know.none, Ghost.unit⟩ ∧
      (Q v ⋆ (globalsAt gs.length rest ⋆ gclaimsAt gs.length rest)) r' ∧ m'.FSeq := by
  refine FTotalTriple.run_init_stack_claims σ _ h hK S hr arbitrary ?_
  rw [globals_append, gclaims_append]
  exact (ht.frame (R := globalsAt gs.length rest ⋆ gclaimsAt gs.length rest)).pre
    fun _ h => ac_cast h (by
      rw [sep_assoc_eq (globalsAt gs.length rest), sep_comm_eq (globalsAt gs.length rest),
        sep_comm_eq (gclaimsAt gs.length rest), sep_assoc_eq (globals gs ⋆ stackStart S),
        sep_left_comm_eq (globalsAt gs.length rest), ← sep_assoc_eq (globals gs ⋆ stackStart S)])

/-- **The globals at program start, with their claims, are admissible** (`FAdmit.Start.init_claims`). -/
theorem FAdmit.init_claims (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (h : Mem.GlobalsFit gs) (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) :
    FAdmit (globals gs ⋆ gclaims gs) :=
  FAdmit.frame (R := plain) ((FAdmit.Start.init_claims σ gs h hK).toFAdmit.mono
    fun _ h => ac_cast h (by
      rw [sep_assoc_eq (globals gs), sep_comm_eq plain, ← sep_assoc_eq (globals gs)]))

/-! ## A byte no resource holds

A refutation of a no-leak property (a run that returns with a byte live that no resource holding
`P` with the same frame accounts for) shows that the precondition holds nothing at the byte
(`Avoids`) and that the frame holds nothing there either, since the byte is not live at start
(`Holds.avoids_of_none`). A memory with a live byte is then held by neither
(`Holds.none_of_avoids`). Holding a byte means its exclusive cell or a read share of it
(`SMatch`): both count. -/

/-- **`P` holds nothing at `l`**: no resource of `P` has the exclusive cell at `l` or a share of
it. -/
def Avoids (P : FAssn) (l : Loc) : Prop := ∀ r, P r → r.heap l = none ∧ (r.gh.share l).Empty

/-- A part without bytes or ghost state holds nothing anywhere. -/
theorem Avoids.of_persistent {P : FAssn} (hP : Persistent P) (l : Loc) : Avoids P l := fun r h => by
  obtain ⟨e1, e2⟩ := hP r h
  rw [e1, e2]; exact ⟨rfl, SCell.empty_zero⟩

theorem Avoids.sep {P Q : FAssn} {l : Loc} (hP : Avoids P l) (hQ : Avoids Q l) : Avoids (P ⋆ Q) l := by
  rintro _ ⟨r₁, r₂, -, rfl, h1, h2⟩
  obtain ⟨a1, b1⟩ := hP r₁ h1
  obtain ⟨a2, b2⟩ := hQ r₂ h2
  exact ⟨by simp [FHeap.union_apply, a1, a2], by simpa using b1.add b2⟩

theorem Avoids.ex {γ : Type} {P : γ → FAssn} {l : Loc} (h : ∀ x, Avoids (P x) l) :
    Avoids (FAssn.ex P) l := fun r ⟨x, hx⟩ => h x r hx

/-- The plain mode holds counter fragments only. -/
theorem Avoids.plain (l : Loc) : Avoids plain l :=
  Avoids.sep (fun r h => by rw [h.1, h.2.2]; exact ⟨rfl, SCell.empty_zero⟩)
    fun r h => by rw [h.1, h.2.2]; exact ⟨rfl, SCell.empty_zero⟩

/-- Bytes of another block hold nothing at `l`. -/
theorem Avoids.abytesAt {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte}
    {tg : Option (Nat × Nat)} {l : Loc} (hl : p.block ≠ some l.1) : Avoids (abytesAt p A S K bs tg) l :=
  fun r h => by
    obtain ⟨-, hg, b, hb, -, hr⟩ := h
    rw [hr, hg]
    refine ⟨?_, SCell.empty_zero⟩
    have : l.1 ≠ b := fun e => hl (e ▸ hb)
    simp [this]

theorem Avoids.aptsE {α : Type} [Enc α] {p : Ptr} {v : α} {l : Loc} (hl : p.block ≠ some l.1) :
    Avoids (aptsE p v) l := fun r ⟨_, _, _, _, _, _, _, _, h⟩ => Avoids.abytesAt hl r h

/-- **A byte that is not live is held by neither side**: no exclusive cell and no share. -/
theorem _root_.Zig.Holds.avoids_of_none {m : Mem} {r rF : Res} (hh : Holds m r rF) {l : Loc}
    (hm : m.heap l = none) :
    (r.heap l = none ∧ (r.gh.share l).Empty) ∧ (rF.heap l = none ∧ (rF.gh.share l).Empty) := by
  have := hh.heap.whole.1 l
  rw [hm, Option.map_none, eq_comm, Option.map_eq_none_iff, FHeap.union_apply,
    Option.or_eq_none_iff, FHeap.union_apply, Option.or_eq_none_iff] at this
  obtain ⟨⟨h1, h2⟩, hs⟩ := this
  have hp := (SCell.cell_eq_none_iff.mp hs : ¬ ((r.gh.add rF.gh).share l).Pos)
  rw [Ghost.add_share, SCell.pos_add_iff, not_or] at hp
  exact ⟨⟨h1, SCell.not_pos_iff.mp hp.1⟩, h2, SCell.not_pos_iff.mp hp.2⟩

/-- **A byte neither side holds is not live.** -/
theorem _root_.Zig.Holds.none_of_avoids {m : Mem} {r rF : Res} (hh : Holds m r rF) {l : Loc}
    (h : r.heap l = none ∧ (r.gh.share l).Empty) (hF : rF.heap l = none ∧ (rF.gh.share l).Empty) :
    m.heap l = none :=
  hh.heap.none (by simp [FHeap.union_apply, h.1, hF.1])
    (SCell.cell_eq_none (by rw [Ghost.add_share]; exact h.2.add hF.2))

/-! ## `const` globals and error claims at program start -/

/-- **A `const` global is known at program start**: the start memory holds the knowledge of its
bytes (`Mem.ofGlobals_kn`, `cbytesAt_of_kn`), at a nonzero address aligned as the global. -/
theorem FAdmit.At.init_cbytesAt (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) {j : Nat} (hj : j < gs.length)
    (hk : gs[j].2.2 = .constGlobal) :
    ∃ A, 0 < A ∧ (0 < gs[j].2.1 → A % gs[j].2.1 = 0) ∧
      FAdmit.At (Mem.ofGlobals σ gs) (cbytesAt ⟨some j, 0⟩ A gs[j].1) := by
  obtain ⟨A, hA0, hA, hkn⟩ := Mem.ofGlobals_kn σ gs hj hk
  have hi := initRes_holds σ gs hK
  obtain ⟨r, hh, hp⟩ := cbytesAt_of_kn (p := ⟨some j, 0⟩) rfl (by simp) hkn hi.1 hi.2
  exact ⟨A, hA0, hA, FAdmit.At.dropL ⟨r, _, hh, hp⟩⟩

end Witness

section

open FAssn

/-- **An error claim about the program's entry** (`FErrTriple`) applied to the run from the memory
at program start: it ends in an error that the claim allows. -/
theorem FErrTriple.run_init {α : Type} {E : Error → Prop} {c : MemM α} (σ : Placement)
    (gs : List (Array Byte × Nat × BlockKind)) (h : Mem.GlobalsFit gs)
    (hK : ∀ g ∈ gs, g.2.2.mappedLo = 0) (ht : FErrTriple E (globals gs) c (fun _ => ⟪False⟫)) :
    ∃ e, E e ∧ c.run (Mem.ofGlobals σ gs) = MonadExcept.throw e :=
  have hi := initRes_holds σ gs hK
  ht.run_err hi.1 hi.2 (Mem.init_fseq σ gs h)

/-- A pure `Result` with an error claim equals the error: the `Result` equation `x = throw e` of a
pure function is the error claim of its lifted program, which `fsym` walks (as
`FTotalTriple.result_spec` for a value). -/
theorem FErrTriple.result_throw {α : Type} {x : Result α} {e : Error}
    (ht : FErrTriple (· = e) emp (StateT.lift x : MemM α) (fun _ => ⟪False⟫)) :
    x = MonadExcept.throw e := by
  obtain ⟨e', rfl, hr⟩ := FErrTriple.run_init default [] (by decide) (by simp) ht
  have hr' := congrArg ExceptT.run hr
  change (x >>= fun a => pure (a, Mem.ofGlobals default [])).run = some (.error e') at hr'
  rcases Result.bind_run_error hr' with h | ⟨_, -, h⟩
  · exact h
  · cases h

end
end Zig
