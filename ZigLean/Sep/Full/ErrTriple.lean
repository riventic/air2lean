import ZigLean.Sep.Full.AutoRules
import ZigLean.Sep.Full.Const

/-!
# Error outcomes in the full-state logic (`docs/sep-full-state.md` §Error outcomes)

`FErrTriple E P c Q`: **total correctness with an error postcondition**. From every `Mem.FSeq`
memory that holds `P` with a frame, `c` terminates; a return of `v` holds `Q v` with the frame
kept, and an error `e` meets `E e`. The memory at an error is not part of the outcome
(`MemM = StateT Mem (ExceptT Error Option)` drops it), so `E` is a predicate on the error alone.

* **No triple gets weaker.** `FTriple` and `FTotalTriple` are unchanged and still exclude every
  error (but `stackOverflow` in the partial one). An error outcome is a judgment of its own, with
  its error predicate in the statement, so a client cannot read "may throw `E`" as "throws
  nothing": `FErrTriple (fun _ => False) P c Q` is exactly `FTotalTriple P c Q`
  (`FErrTriple.ofTotal`, `FErrTriple.toTotal`).
* **An error claim** is `FErrTriple (· = e) P c (fun _ => ⟪False⟫)`: `c` throws `e` from every
  memory that holds `P`, never returns, never hangs, and no other error (`stackOverflow`
  included) occurs. `FErrTriple.run_err` reads the run back from one memory,
  `FErrTriple.run_init` the run from the memory at program start and `FErrTriple.result_throw`
  (both `WitnessStart.lean`) the equation `x = throw e` of a pure `Result`.
* **Structural rules**: `conseq`, `frame`, `bind`, `ex`, `lift`, `eupd`, `eupd_post`, `congr`,
  `ofTotal` (every total rule is a rule here), `throw` (an error that `E` allows).
* **Step rules** of the commands that throw (`@[fsym]`): a store to a `const` global
  (`store_cpts`, `store_cbytesAt`: `.illegal`, `Mem.accessW`), invalid bits as a packed value
  (`packedOfBits_invalid`: `.illegal`) and an index check that fails (`checkIndex_oob`:
  `.illegal`). Each one's postcondition is `⟪False⟫`: the rest of the program is not reached.
* **The `fsym` backend** (`Auto.Er`, `docs/proof-automation.md` §Error outcomes): the structural
  steps of `Auto` & co. with the error predicate in place of the `FLogic`, with the same
  arguments; a total rule of a command is a step (`Er.step`), an `FErrTriple` rule of a command
  too (`Er.stepE`, its `E` the goal's), and a `throw e` closes a branch by `E e` (`Er.throw`).
-/

namespace Zig
namespace Full

open FAssn

/-- **Total correctness with an error postcondition** (module doc): from every memory that holds
`P` with a frame, `c` terminates, a return of `v` holds `Q v` with the frame kept, and an error
`e` meets `E e`. `E := fun _ => False` is `FTotalTriple` (`FErrTriple.toTotal`). -/
def FErrTriple (E : Error → Prop) {α : Type} (P : FAssn) (c : MemM α) (Q : α → FAssn) : Prop :=
  ∀ m r rF, Holds m r rF → P r → m.FSeq →
    match (c.run m).run with
    | none => False
    | some (.error e) => E e
    | some (.ok (v, m')) => ∃ r', Holds m' r' rF ∧ Q v r' ∧ m'.FSeq

namespace FErrTriple

variable {E E' : Error → Prop} {α β : Type} {P P' R : FAssn} {Q Q' : α → FAssn} {c c' : MemM α}

theorem conseq (ht : FErrTriple E P c Q) (hp : ∀ r, P' r → P r) (hq : ∀ v r, Q v r → Q' v r) :
    FErrTriple E P' c Q' := by
  intro m r rF hh hp' hs
  have := ht m r rF hh (hp _ hp') hs
  split at this
  · exact this.elim
  · exact this
  · obtain ⟨r', a, b, s⟩ := this; exact ⟨r', a, hq _ _ b, s⟩

theorem pre (ht : FErrTriple E P c Q) (hp : ∀ r, P' r → P r) : FErrTriple E P' c Q :=
  ht.conseq hp fun _ _ h => h

theorem post (ht : FErrTriple E P c Q) (hq : ∀ v r, Q v r → Q' v r) : FErrTriple E P c Q' :=
  ht.conseq (fun _ h => h) hq

/-- A larger error predicate. -/
theorem errs (ht : FErrTriple E P c Q) (he : ∀ e, E e → E' e) : FErrTriple E' P c Q := by
  intro m r rF hh hp hs
  have := ht m r rF hh hp hs
  split at this
  · exact this.elim
  · exact he _ this
  · exact this

/-- **The frame rule.** -/
theorem frame (ht : FErrTriple E P c Q) : FErrTriple E (P ⋆ R) c (fun v => Q v ⋆ R) := by
  intro m r rF hh hpr hs
  obtain ⟨rP, rR, hd, rfl, hp, hr⟩ := hpr
  obtain ⟨hdisj, hheap, hk, hkF, hg⟩ := hh
  obtain ⟨hPF, hRF⟩ := FHeap.disjoint_union_left.mp hdisj
  have := ht m rP ⟨rR.heap ∪ rF.heap, rR.know.union rF.know, rR.gh.add rF.gh⟩
    ⟨FHeap.disjoint_union_right.mpr ⟨hd, hPF⟩,
      by rw [← FHeap.union_assoc, ← Ghost.add_assoc]; exact hheap, hk.left,
      hk.right.union hkF, GOk.assoc.mp hg⟩ hp hs
  split at this
  · exact this.elim
  · exact this
  · obtain ⟨r', ⟨hd', hh', hk', hkF', hg'⟩, hq, hs'⟩ := this
    obtain ⟨hQR, hQF⟩ := FHeap.disjoint_union_right.mp hd'
    exact ⟨⟨r'.heap ∪ rR.heap, r'.know.union rR.know, r'.gh.add rR.gh⟩,
      ⟨FHeap.disjoint_union_left.mpr ⟨hQF, hRF⟩,
        by rw [FHeap.union_assoc, Ghost.add_assoc]; exact hh',
        hk'.union hkF'.left, hkF'.right, GOk.assoc.mpr hg'⟩, ⟨r', rR, hQR, rfl, hq, hr⟩, hs'⟩

theorem bind {S : β → FAssn} {f : α → MemM β} (hc : FErrTriple E P c Q)
    (hf : ∀ v, FErrTriple E (Q v) (f v) S) : FErrTriple E P (c >>= f) S := by
  intro m r rF hh hp hs
  have h1 := hc m r rF hh hp hs
  simp only [StateT.run_bind, ExceptT.run_bind]
  revert h1
  cases (c.run m).run with
  | none => intro h; exact h.elim
  | some x =>
    cases x with
    | error e => intro h1; exact h1
    | ok x =>
      obtain ⟨v, m'⟩ := x
      rintro ⟨r', hh', hq, hs'⟩
      exact hf v m' r' rF hh' hq hs'

theorem ex {γ : Type} {P : γ → FAssn} (h : ∀ x, FErrTriple E (P x) c Q) :
    FErrTriple E (FAssn.ex P) c Q := by
  intro m r rF hh ⟨x, hp⟩ hs
  exact h x m r rF hh hp hs

theorem lift {φ : Prop} (h : φ → FErrTriple E P c Q) : FErrTriple E (⟪φ⟫ ⋆ P) c Q := by
  intro m r rF hh hp hs
  obtain ⟨hφ, hp⟩ := sep_lift.mp hp
  exact h hφ m r rF hh hp hs

/-- An update of the precondition. -/
theorem eupd (hu : EUpd P P') (ht : FErrTriple E P' c Q) : FErrTriple E P c Q :=
  fun m r rF hh hp hs => by
    obtain ⟨r', hh', hp'⟩ := hu m r rF hh hp hs
    exact ht m r' rF hh' hp' hs

/-- An update of the postcondition. -/
theorem eupd_post (ht : FErrTriple E P c Q) (hu : ∀ v, EUpd (Q v) (Q' v)) : FErrTriple E P c Q' := by
  intro m r rF hh hp hs
  have := ht m r rF hh hp hs
  split at this
  · exact this.elim
  · exact this
  · obtain ⟨r', hh', hq, hs'⟩ := this
    obtain ⟨r'', hh'', hq'⟩ := hu _ _ r' rF hh' hq hs'
    exact ⟨r'', hh'', hq', hs'⟩

/-- Two programs with the same runs from every full-state sequential memory. -/
theorem congr (he : ∀ m, m.FSeq → c'.run m = c.run m) (ht : FErrTriple E P c Q) :
    FErrTriple E P c' Q := by
  intro m r rF hh hp hs
  rw [he m hs]; exact ht m r rF hh hp hs

/-- **A total triple is an error triple** of every error predicate: it has no error at all. -/
theorem ofTotal (ht : FTotalTriple P c Q) : FErrTriple E P c Q := by
  intro m r rF hh hp hs
  obtain ⟨v, m', hr⟩ := ht.2 m r rF hh hp hs
  have h1 := ht.1 m r rF hh hp hs
  rw [hr] at h1 ⊢
  exact h1

/-- **No error allowed is a total triple** (the converse of `ofTotal`): `FErrTriple` with the
empty error predicate states exactly `FTotalTriple`. -/
theorem toTotal (ht : FErrTriple (fun _ => False) P c Q) : FTotalTriple P c Q := by
  refine ⟨fun m r rF hh hp hs => ?_, fun m r rF hh hp hs => ?_⟩
  · have h := ht m r rF hh hp hs
    revert h
    cases (c.run m).run with
    | none => exact False.elim
    | some x =>
      cases x with
      | error e => exact False.elim
      | ok x => exact id
  · have h := ht m r rF hh hp hs
    revert h
    rcases hr : (c.run m).run with _ | _ | ⟨v, m'⟩
    · exact False.elim
    · exact False.elim
    · exact fun _ => ⟨v, m', hr⟩

theorem ret (v : α) : FErrTriple E (Q v) (pure v : MemM α) Q := ofTotal (FTotalTriple.ret v)

/-- **An error that `E` allows** ends the program. -/
theorem throw {e : Error} (h : E e) : FErrTriple E P (throw e : MemM α) Q :=
  fun _ _ _ _ _ _ => h

/-- **The run of an error claim** from one memory that holds its precondition: an error that `E`
allows. -/
theorem run_err {m : Mem} {r rF : Res} (ht : FErrTriple E P c (fun _ => ⟪False⟫))
    (hh : Holds m r rF) (hp : P r) (hs : m.FSeq) : ∃ e, E e ∧ c.run m = MonadExcept.throw e := by
  have h := ht m r rF hh hp hs
  revert h
  rcases hr : (c.run m).run with _ | _ | ⟨v, m'⟩
  · exact False.elim
  · exact fun he => ⟨_, he, hr⟩
  · rintro ⟨_, _, hq, _⟩; exact hq.1.elim

end FErrTriple

/-! ## Commands that throw -/

/-- A write access to a block that is a `const` global throws `.illegal` (`Mem.accessW`), in
bounds or not. -/
theorem Mem.accessW_const {m : Mem} {q : Ptr} {b : BlockId} {blk : Block} (hq : q.block = some b)
    (hb : m.blocks[b]? = some blk) (hk : blk.kind = .constGlobal) (n al : Nat) :
    m.accessW q n al = throw .illegal := by
  unfold Mem.accessW Mem.access
  rw [hq]
  simp only [hb]
  split
  · simp [hk]
  · rfl

/-- A store into a block that is a `const` global throws `.illegal`. -/
theorem store_const_run {T : Type} [Enc T] {m : Mem} {q : Ptr} {b : BlockId} {blk : Block}
    (hq : q.block = some b) (hb : m.blocks[b]? = some blk) (hk : blk.kind = .constGlobal)
    (al : Nat) (x : T) : (Zig.store al q x).run m = throw .illegal := by
  simp [Zig.store, storeBytes, Mem.accessW_const hq hb hk, StateT.run, bind, StateT.bind, get,
    getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.lift,
    pure, ExceptT.pure, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, throw, throwThe,
    MonadExceptOf.throw]

namespace FErrTriple

variable {E : Error → Prop}

/-- A store through a pointer into the block of known `const` bytes (a provider `ConstAt`):
`.illegal`. -/
theorem store_const {T : Type} [Enc T] {p q : Ptr} {φ : Nat → Array Byte → Prop} {P : FAssn}
    {Q : Unit → FAssn} (h : ConstAt p φ P) (hb : q.block = p.block) (hE : E .illegal) (al : Nat)
    (x : T) : FErrTriple E P (Zig.store al q x) Q := by
  intro m r rF hh hp _
  obtain ⟨b, blk, -, hpb, hblk, hk, -⟩ := h m r rF hh hp
  rw [store_const_run (hb.trans hpb) hblk hk]
  exact hE

/-- **A store into a read-only typed value's block** (`@[fsym]`): `.illegal`. -/
@[fsym] theorem store_cpts {T U : Type} [Enc T] [Enc U] {p q : Ptr} {a al : Nat} {v : T} {x : U}
    (hb : q.block = p.block) (hn : 0 < Enc.size T) (hE : E .illegal) :
    FErrTriple E (cpts p a v) (Zig.store al q x) (fun _ => ⟪False⟫) :=
  store_const (ConstAt.cpts hn) hb hE al x

/-- **A store into the block of known `const` bytes** (`@[fsym]`): `.illegal`. -/
@[fsym] theorem store_cbytesAt {U : Type} [Enc U] {p q : Ptr} {A al : Nat} {bs : Array Byte}
    {x : U} (hb : q.block = p.block) (hn : 0 < bs.size) (hE : E .illegal) :
    FErrTriple E (cbytesAt p A bs) (Zig.store al q x) (fun _ => ⟪False⟫) :=
  store_const (ConstAt.cbytesAt hn) hb hE al x

/-- **Bits that are not a value of a packed type** (`@bitCast` to a packed struct with an enum
field that has no name for them, `Packed.ofBits?`, `@[fsym]`): `.illegal`. -/
@[fsym] theorem packedOfBits_invalid {α : Type} {n : Nat} [Packed α n] {b : BitVec n} {P : FAssn}
    (h : Packed.valid (α := α) b = false) (hE : E .illegal) :
    FErrTriple E P (StateT.lift (Packed.ofBits? (α := α) b) : MemM α) (fun _ => ⟪False⟫) := by
  intro _ _ _ _ _ _
  simp only [Packed.ofBits?, h]
  exact hE

/-- **An index check that fails** (`checkIndex`, an index at or past the length, `@[fsym]`):
`.illegal`. -/
@[fsym] theorem checkIndex_oob {w : Nat} {len i : BitVec w} {P : FAssn}
    (h : len.toNat ≤ i.toNat) (hE : E .illegal) :
    FErrTriple E P (checkIndex len i) (fun _ => ⟪False⟫) := by
  intro _ _ _ _ _ _
  simp only [checkIndex, show ¬ i.toNat < len.toNat by omega, ↓reduceIte]
  exact hE

end FErrTriple

/-! ## Structural steps of the `fsym` backend -/

namespace Auto.Er

/- The variables mirror `Auto.step` & co. (`AutoRules.lean`), with the error predicate `E` in
place of the `FLogic`: `fsym` applies both families with the same arguments. -/
variable (E : Error → Prop) {α β γ : Type} {P P' P₀ R : FAssn} {Q : β → FAssn} {c : MemM β}

theorem pre_eq (h : P = P') (t : FErrTriple E P' c Q) : FErrTriple E P c Q := h ▸ t

theorem bind_pure (t : FErrTriple E P (c >>= pure) Q) : FErrTriple E P c Q := by
  simpa only [_root_.bind_pure] using t

/-- A command proved by a total rule on the part `P₀`, framed by `R`. -/
theorem step {c : MemM α} {f : α → MemM β} {Q₀ : α → FAssn} (r : FTotalTriple P₀ c Q₀)
    (k : ∀ v, FErrTriple E (Q₀ v ⋆ R) (f v) Q) : FErrTriple E (P₀ ⋆ R) (c >>= f) Q :=
  (FErrTriple.ofTotal r).frame.bind k

/-- A command proved by a total rule on the whole precondition. -/
theorem stepAll {c : MemM α} {f : α → MemM β} {Q₀ : α → FAssn} (r : FTotalTriple P c Q₀)
    (k : ∀ v, FErrTriple E (Q₀ v) (f v) Q) : FErrTriple E P (c >>= f) Q :=
  (FErrTriple.ofTotal r).bind k

/-- A command proved by an error rule (its error predicate the goal's) on the part `P₀`. -/
theorem stepE {c : MemM α} {f : α → MemM β} {Q₀ : α → FAssn} (r : FErrTriple E P₀ c Q₀)
    (k : ∀ v, FErrTriple E (Q₀ v ⋆ R) (f v) Q) : FErrTriple E (P₀ ⋆ R) (c >>= f) Q :=
  r.frame.bind k

/-- A command proved by an error rule on the whole precondition. -/
theorem stepAllE {c : MemM α} {f : α → MemM β} {Q₀ : α → FAssn} (r : FErrTriple E P c Q₀)
    (k : ∀ v, FErrTriple E (Q₀ v) (f v) Q) : FErrTriple E P (c >>= f) Q :=
  r.bind k

/-- **A return**, after a frame-preserving update into the postcondition. -/
theorem ret {v : β} (h : EUpd P (Q v)) : FErrTriple E P (pure v) Q :=
  FErrTriple.ofTotal (FTotalTriple.eupd h (FTotalTriple.ret v))

/-- **An error** that the goal's predicate allows (`fsym`'s close of a `throw`). -/
theorem throw {e : Error} (h : E e) : FErrTriple E P (MonadExcept.throw e : MemM β) Q :=
  FErrTriple.throw h

theorem ex_sep {F : γ → FAssn} (t : ∀ x, FErrTriple E (F x ⋆ R) c Q) :
    FErrTriple E (FAssn.ex F ⋆ R) c Q :=
  (FErrTriple.ex (P := fun x => F x ⋆ R) t).pre fun _ h => sep_ex.mp h

theorem lift_sep {φ : Prop} (t : φ → FErrTriple E R c Q) : FErrTriple E (⟪φ⟫ ⋆ R) c Q :=
  FErrTriple.lift t

theorem of_false (h : False) : FErrTriple E P c Q := h.elim

/-- The join of two branches' posts (`Auto.join_l`). -/
theorem join_l {Q₁ Q₂ : β → FAssn} (t : FErrTriple E P c Q₁) :
    FErrTriple E P c (fun v => FAssn.ex fun b : Bool => if b = true then Q₁ v else Q₂ v) :=
  t.post fun _ _ h => ⟨true, h⟩

/-- The join of two branches' posts (`Auto.join_r`). -/
theorem join_r {Q₁ Q₂ : β → FAssn} (t : FErrTriple E P c Q₂) :
    FErrTriple E P c (fun v => FAssn.ex fun b : Bool => if b = true then Q₁ v else Q₂ v) :=
  t.post fun _ _ h => ⟨false, h⟩

/-- A fact of a part `X` of the precondition, in the context. -/
theorem pre_fact {X : FAssn} {φ : Prop} (hX : AtomFacts X φ) (t : φ → FErrTriple E (X ⋆ R) c Q) :
    FErrTriple E (X ⋆ R) c Q :=
  (FErrTriple.lift t).pre fun _ h => sep_lift.mpr ⟨hX.sepL h, h⟩

/-- An update of the precondition (a view of an atom, `@[fsym_view]`). -/
theorem pre_eupd (h : EUpd P P') (t : FErrTriple E P' c Q) : FErrTriple E P c Q :=
  FErrTriple.eupd h t

/-- A fact of a part `X` of the precondition that needs the memory, in the context. -/
theorem pre_mfact {X : FAssn} {φ : Prop} (hX : MemFacts X φ) (t : φ → FErrTriple E (X ⋆ R) c Q) :
    FErrTriple E (X ⋆ R) c Q :=
  FErrTriple.eupd hX.sepL.eupd (FErrTriple.lift t)

end Auto.Er

end Full
end Zig
