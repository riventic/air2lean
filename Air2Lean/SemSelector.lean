import Air2Lean.CertAnswers
import Air2Lean.Renumber
import Air2Lean.SemLocals

/-!
# The cells that a run starts with

The frame cell of a labelled switch or of a register local is absent until the switch or the `alloc` runs, and
keeps its last value afterwards. The generated state has a field for it from the start. Nothing can tell: only the
switch's own rounds and the instructions with the local's address read the cell, and the entry of the switch and the
`alloc` write it first. `execFunc_selectors` proves this once for every function and every call oracle that
does not name cells: a run gives the same result and memory from the empty frame and from a frame that has any
values in any cells (`selFrame`). A certificate starts from the defaults of the generated fields, so that each
state of the frame is that of a generated state, wherever in the body the `alloc` is.

The proof: `Blind D x` says that `x` gives the same, up to the cells `D`, from two frames that are equal up to
`D`. A body is blind to every `D` without the cells whose address its environment has (`Shut`) and without the
switches that enclose it (`execBody_blind`); a labelled switch and an `alloc` write their cell, and what follows
may read it (`blind_open`).
-/

namespace Air2Lean.Renumber

open Zig hiding Env
open Air2Lean.Sem

/-- The frame without the cells `D`. -/
def hide (D : InstId → Bool) (fr : Frame) : Frame := { cells := fun k => if D k then none else fr.cells k }

theorem hide_hide (D : InstId → Bool) (fr : Frame) : hide D (hide D fr) = hide D fr := by
  simp only [hide, Frame.mk.injEq]; funext k; split <;> rfl

theorem hide_setCell {D : InstId → Bool} {s s' : Frame} (h : hide D s = hide D s') (k : InstId) (v : Option Value) :
    hide D (s.setCell k v) = hide D (s'.setCell k v) := by
  have h := fun j => congrFun (congrArg Frame.cells h) j
  simp only [hide] at h
  simp only [hide, Frame.setCell, Frame.mk.injEq]
  funext j
  by_cases hd : D j = true
  · simp only [hd, ↓reduceIte]
  · by_cases hj : j = k <;> simp only [hd, hj, Bool.false_eq_true, ↓reduceIte]
    have := h j; simpa only [hd, Bool.false_eq_true, ↓reduceIte] using this

theorem hide_cell {D : InstId → Bool} {s s' : Frame} (h : hide D s = hide D s') {k : InstId} (hk : D k = false) :
    s.cells k = s'.cells k := by
  have h := congrFun (congrArg Frame.cells h) k
  simpa only [hide, hk, Bool.false_eq_true, ↓reduceIte] using h

/-- `D` without `id`. -/
def openAt (D : InstId → Bool) (id : InstId) : InstId → Bool := fun k => D k && k != id

theorem hide_openAt (D : InstId → Bool) (id : InstId) (fr : Frame) : hide D (hide (openAt D id) fr) = hide D fr := by
  simp only [hide, openAt, Frame.mk.injEq]; funext k
  by_cases hd : D k = true <;> simp [hd]

/-- Once the cell `id` is written, two frames equal up to `D` are equal up to `D` without `id`. -/
theorem hide_written {D : InstId → Bool} {s s' : Frame} (h : hide D s = hide D s') (id : InstId) (v : Option Value) :
    hide (openAt D id) (s.setCell id v) = hide (openAt D id) (s'.setCell id v) := by
  have h := fun j => congrFun (congrArg Frame.cells h) j
  simp only [hide] at h
  simp only [hide, openAt, Frame.setCell, Frame.mk.injEq]
  funext j
  by_cases hj : j = id
  · simp [hj]
  · have := h j
    by_cases hd : D j = true <;> simp_all

section Blind
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M] [LoopMonad M]

/-- From two frames that are equal up to the cells `D`, `x` gives the same result up to `D`. -/
def Blind (D : InstId → Bool) {α : Type} (x : StateT Frame M α) : Prop :=
  ∀ s s', hide D s = hide D s' → mapRes id (hide D) <$> x.run s = mapRes id (hide D) <$> x.run s'

variable {D : InstId → Bool}

theorem blind_offFrame {α : Type} {x : StateT Frame M α} (h : OffFrame x) : Blind D x := by
  obtain ⟨y, h⟩ := h
  intro s s' hs
  simp only [h, Functor.map_map, mapRes, hs]

theorem blind_onEnv {w : ProgramEnv} {f : Func} {env : Env} {i : Inst} {x : StateT Frame M Value} (h : Blind D x) :
    Blind D (onEnv w f env i x) := by
  unfold onEnv
  split
  · rename_i s _
    cases s <;> exact blind_offFrame (offFrame_lift _)
  · exact h

theorem blind_liftR {α : Type} (x : Result α) : Blind D (liftR x : StateT Frame M α) := blind_offFrame (offFrame_lift _)

theorem blind_liftMem {α : Type} (x : MemM α) : Blind D (liftMem x : StateT Frame M α) := blind_offFrame (offFrame_lift _)

theorem blind_pure {α : Type} (a : α) : Blind D (pure a : StateT Frame M α) := blind_offFrame (offFrame_pure a)

theorem blind_bind' {α β : Type} {Q : α → Prop} {x : StateT Frame M α} {k : α → StateT Frame M β}
    (hx : Blind D x) (hok : Ok Q x) (hk : ∀ a, Q a → Blind D (k a)) : Blind D (x >>= k) := by
  -- What follows `x` depends only on `x`'s result up to `D`.
  have key (s : Frame) : mapRes id (hide D) <$> (x >>= k).run s =
      (mapRes id (hide D) <$> x.run s) >>= fun p => mapRes id (hide D) <$> (k p.1).run p.2 := by
    rw [StateT.run_bind, map_bind, bind_map_left]
    exact LoopMonad.returns_congr (hok s) fun p hp => hk p.1 hp _ _ (hide_hide D p.2).symm
  intro s s' hs
  rw [key, key, hx s s' hs]

include Tgt in
theorem blind_bind {α β : Type} {x : StateT Frame M α} {k : α → StateT Frame M β} (hx : Blind D x)
    (hk : ∀ a, Blind D (k a)) : Blind D (x >>= k) := blind_bind' hx (ok_true x) fun a _ => hk a

theorem blind_ite {α : Type} {c : Prop} [Decidable c] {x y : StateT Frame M α} (hx : Blind D x) (hy : Blind D y) :
    Blind D (if c then x else y) := by split <;> assumption

theorem blind_setCell (k : InstId) (v : Option Value) :
    Blind D (modify fun fr => fr.setCell k v : StateT Frame M PUnit) := fun s s' hs => by
  simp only [StateT.run_modify, map_pure, mapRes, hide_setCell hs]

/-- A step that reads the cell `k`, which is none of `D`. -/
theorem blind_cell {α : Type} {k : InstId} (hk : D k = false) {g : Option Value → StateT Frame M α}
    (hg : ∀ v, Blind D (g v)) : Blind D (get >>= fun fr : Frame => g (fr.cells k)) := fun s s' hs => by
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hide_cell hs hk]
  exact hg _ s s' hs

/-- Writing the cell `id` makes what follows free to read it. -/
theorem blind_open {α : Type} (id : InstId) (v : Option Value) {x : StateT Frame M α} (hx : Blind (openAt D id) x) :
    Blind D (modify (fun fr => fr.setCell id v) >>= fun _ => x) := fun s s' hs => by
  have h := congrArg (mapRes _root_.id (hide D) <$> ·) (hx _ _ (hide_written hs id v))
  simp only [Functor.map_map, mapRes, _root_.id, hide_openAt] at h
  simp only [StateT.run_bind, StateT.run_modify, pure_bind]
  exact h

theorem blind_iteration {α : Type} (c : Ctx M) {x : StateT Frame M α} (h : Blind D x) : Blind D (iteration c x) := by
  unfold iteration
  split
  · exact blind_bind (blind_liftMem _) fun _ => h
  · exact h

include Tgt in
theorem blind_loop {b : StateT Frame M Exit} (a : Exit → Bool) (h : Blind D b) : Blind D (Zig.loop b a) := by
  -- The loop of `b` with the cells hidden after each round.
  let b' : StateT Frame M Exit := fun s => mapRes id (hide D) <$> b.run s
  have key (s : Frame) : mapRes id (hide D) <$> (Zig.loop b a).run s = (Zig.loop b' a).run (hide D s) :=
    (loop_comm b' b a a id (hide D) (fun s => h _ _ (hide_hide D s)) (fun _ => rfl) s).symm
  intro s s' hs
  rw [key, key, hs]

end Blind

section Body
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M] [LoopMonad M]
variable {c : Ctx M} (hcf : CallsFree c) (hargs : c.args.all Value.noCell = true)
  (hview : ∀ k items, c.view k = some items → items.all Value.noCell = true)

/-- No slot of `env` has an address in a cell of `D`: no instruction can read one. -/
def Shut (D : InstId → Bool) (env : Env) : Prop := ∀ j t k pt path, env j = some (t, .cell k pt path) → D k = false

theorem Shut.openAt {D : InstId → Bool} {env : Env} (h : Shut D env) (id : InstId) : Shut (openAt D id) env :=
  fun j t k pt path e => by simp only [Renumber.openAt, h j t k pt path e, Bool.false_and]

theorem Shut.setSlot {D : InstId → Bool} {env : Env} (h : Shut D env) (id : InstId) (t : TyId) {v : Value}
    (hv : ∀ k pt path, v = .cell k pt path → D k = false) : Shut D (env.set id t v) := by
  intro j t' k pt path e
  simp only [Env.set] at e
  split at e
  · cases e; exact hv _ _ _ rfl
  · exact h j t' k pt path e

theorem Shut.set {D : InstId → Bool} {env : Env} (h : Shut D env) (id : InstId) (t : TyId) {v : Value}
    (hv : v.noCell = true) : Shut D (env.set id t v) :=
  h.setSlot id t fun _ _ _ e => by subst e; simp [Value.noCell] at hv

theorem Shut.setFrom {f : Func} {D : InstId → Bool} {env : Env} (h : Shut D env) (id : InstId) (t : TyId) {v : Value}
    (hv : SlotFrom f env id v) : Shut D (env.set id t v) :=
  h.setSlot id t fun k pt path e => by
    subst e
    rcases hv with (hv | ⟨_, hv⟩) | ⟨_, _, _, _, e, a, t', pt', path', ha⟩
    · simp [Value.noCell] at hv
    · simp [IsRef] at hv
    · cases e; exact h a t' _ pt' path' ha

theorem Shut.hold {f : Func} {D : InstId → Bool} {env : Env} (h : Shut D env) {p : Val} {held : Option Value}
    (hv : Held f p held) : Shut D (env.hold p held) := by
  cases held with
  | none => exact h
  | some w =>
    obtain ⟨hw, a, rfl, _⟩ := hv w rfl
    intro j t k pt path e
    simp only [Env.hold] at e
    split at e
    · cases hq : env a with
      | none => rw [hq] at e; cases e
      | some q => rw [hq] at e; cases e; simp [IsRef] at hw
    · exact h j t k pt path e

/-- The `alloc` of a register local clears its cell, and only then has a slot its address. -/
theorem Shut.setReg {D : InstId → Bool} {env : Env} (h : Shut D env) (id : InstId) (t : TyId) :
    Shut (Renumber.openAt D id) (env.set id t (.cell id t [])) :=
  (h.openAt id).setSlot id t fun k pt path e => by cases e; simp [Renumber.openAt]

/-- An operand with an address in a cell has it from a slot. -/
theorem Shut.operand {f : Func} {D : InstId → Bool} {env : Env} (h : Shut D env) (v : Val) {k : InstId} {pt : TyId}
    {path : List Nat} (hw : (operand f env v).run = some (.ok (.cell k pt path))) : D k = false := by
  cases v
  case inst j =>
    simp only [Sem.operand] at hw
    cases hj : env j with
    | none => rw [hj] at hw; cases hw
    | some p =>
      obtain ⟨t, u⟩ := p
      rw [hj] at hw
      have e : Value.cell k pt path = u := rok_pure (P := fun x => x = u) rfl _ hw
      subst e
      exact h j t k pt path hj
  all_goals
    have h := rok_operand_const f env _ (by intro _ h; cases h) _ hw
    simp [Value.noCell] at h

/-- A read through the operand `p`: of a local's cell, or a step that does not read the frame. -/
theorem blind_read {f : Func} {env : Env} {D : InstId → Bool} (hD : Shut D env) (p : Val)
    {α : Type} {g : Value → StateT Frame M α} (hcell : ∀ k pt path, D k = false → Blind D (g (.cell k pt path)))
    (hg : ∀ w, (∀ k pt path, w ≠ .cell k pt path) → Blind D (g w)) : Blind D (liftR (operand f env p) >>= g) :=
  blind_bind' (Q := fun w => (operand f env p).run = some (.ok w)) (blind_liftR _) (ok_lift fun _ h => h) fun w hw => by
    by_cases h : ∃ k pt path, w = .cell k pt path
    · obtain ⟨k, pt, path, rfl⟩ := h
      exact hcell k pt path (hD.operand p hw)
    · exact hg w fun k pt path e => h ⟨k, pt, path, e⟩

/-- An assembly block reads and writes the cells of locals only. -/
theorem blind_asmStep {f : Func} {env : Env} {D : InstId → Bool} (hD : Shut D env)
    (run : AsmRun) (i : Inst) : Blind D (asmStep run f env i : StateT Frame M Value) := by
  have hk : ∀ {o : AsmOperand} {d : AsmCell}, asmCell? f env o = some d → D d.1 = false := by
    intro o d h
    obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
    unfold cellOf? at h
    split at h
    · rename_i hw; cases h; exact hD.operand r hw
    · cases h
  have hcells : ∀ d, some d ∈ asmCells f env i.op → D d.1 = false := by
    intro d h
    obtain ⟨id, ty, op⟩ := i
    cases op <;> first
      | (obtain ⟨o, _, h⟩ := List.mem_map.1 h; exact hk h)
      | cases h
  have hwrites : ∀ (cs : List (Option AsmCell)) (vs : List Value), (∀ d, some d ∈ cs → D d.1 = false) →
      Blind D (asmWrites f (cs.zip vs) : StateT Frame M Unit) := by
    intro cs
    induction cs with
    | nil => intro vs _; exact blind_pure _
    | cons c cs ih =>
      intro vs h
      have hr := fun vs => ih vs fun d hd => h d (List.mem_cons_of_mem _ hd)
      cases vs with
      | nil => exact blind_pure _
      | cons v vs =>
        cases c with
        | none => exact hr vs
        | some c =>
          obtain ⟨k, pt, path⟩ := c
          exact blind_bind (blind_cell (h _ List.mem_cons_self) (g := fun o => liftR (cellWrite f pt o (some v) path))
            fun _ => blind_liftR _) fun _ => blind_bind (blind_setCell _ _) fun _ => hr vs
  have heval : ∀ s s' : Frame, hide D s = hide D s' → evalAsm run f env s.cells i = evalAsm run f env s'.cells i := by
    intro s s' hs
    obtain ⟨id, ty, op⟩ := i
    cases op
    case asm source vol clobbers outs ins =>
      have ho : ∀ o ∈ outs.toList, asmOutput f env s.cells ty o = asmOutput f env s'.cells ty o := fun o _ => by
        unfold asmOutput
        cases hc : asmCell? f env o with
        | none => rfl
        | some d => simp only [hide_cell hs (hk hc)]
      have h := mapM_map_congr _root_.id (asmOutput f env s.cells ty) (asmOutput f env s'.cells ty) outs.toList ho
      rw [List.map_id] at h
      simp only [evalAsm, h]
    all_goals rfl
  unfold asmStep
  split
  · exact blind_offFrame offFrame_spin
  split
  · intro s s' hs
    simp only [StateT.run_bind, StateT.run_get, pure_bind, heval s s' hs]
    have h := blind_bind (D := D) (blind_liftMem (M := M) (evalAsm run f env s'.cells i))
      (fun r => blind_bind (hwrites (asmCells f env i.op) r.2 hcells) fun _ => blind_pure r.1) s s' hs
    simpa only [StateT.run_bind] using h
  · exact blind_liftR _

include hcf hargs hview

/-- A body is blind to cells whose address its environment does not have and that are no enclosing labelled switch's. -/
theorem execBody_blind : ∀ l env, InvEnv c.func env → BodyOk c.func l → ∀ D, Shut D env →
    Blind D (execBody c l env) := by
  have flow := execBody_flow hcf hargs hview
  apply execBody.induct c
    (motive2 := fun i rest env => InvEnv c.func env → BodyOk c.func (i :: rest) → ∀ D, Shut D env →
      Blind D (execInst c i rest env))
    (motive4 := fun x cs el env => InvEnv c.func env → CasesOk c.func cs ∧ BodyOk c.func el.toList →
      ∀ D, Shut D env → Blind D (execSwitch c x cs el env))
    (motive5 := fun id body env => InvEnv c.func env → BodyOk c.func body.toList → ∀ D, Shut D env →
      Blind D (execLoop c id body env))
    (motive3 := fun id cs el env => InvEnv c.func env → CasesOk c.func cs.toList ∧ BodyOk c.func el.toList →
      ∀ D, Shut D env → D id = false → Blind D (execDispatch c id cs el env))
  case case1 => intro env _ _ D _; simp only [execBody]; exact blind_liftR _
  case case2 => intro i rest env ih hinv hreg; simp only [execBody]; exact ih hinv hreg
  case case33 => intro x el env ih hinv hreg D hD; simp only [execSwitch]; exact ih hinv hreg.2 D hD
  case case34 =>
    intro x sc more el env ihb ihm hinv hreg D hD
    simp only [execSwitch]
    exact blind_bind (blind_liftMem _) fun _ =>
      blind_ite (ihb hinv hreg.1.cons.1 D hD) (ihm hinv ⟨hreg.1.cons.2, hreg.2⟩ D hD)
  case case35 =>
    intro id body env ih hinv hreg D hD
    simp only [execLoop]
    exact blind_loop _ (blind_iteration c (ih hinv hreg D hD))
  case case32 =>
    intro id cs el env ih hinv hreg D hD hid
    simp only [execDispatch]
    refine blind_loop _ (blind_iteration c (blind_cell hid (g := fun v => match v with
      | some x => execSwitch c x cs.toList el env
      | none => liftR stuck) fun v => ?_))
    cases v with
    | none => exact blind_liftR _
    | some x => exact ih x hinv hreg D hD
  case case28 =>
    intro i rest env v cs el hop ih hinv hreg D hD
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    exact blind_bind (blind_liftR _) fun _ => blind_open id _
      (ih hinv ((BodyOk.cons hreg).1.switchBr (.inr rfl)) _ (hD.openAt id) (by simp [openAt]))
  case case29 =>
    intro i rest env t v hop _ _ D _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    exact blind_bind (blind_liftR _) fun _ => blind_bind (blind_setCell _ _) fun _ => blind_pure _
  case case3 =>
    intro i rest env index hop v hv ih hinv hreg D hD
    have hc : v.noCell = true := List.all_eq_true.mp hargs v (List.mem_of_getElem? hv)
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, hv]
    exact ih (hinv.set _ _ hc) (BodyOk.cons hreg).2 D (hD.set _ _ hc)
  case case4 =>
    intro i rest env index hop hv _ _ D _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, hv]; exact blind_liftR _
  case case5 =>
    intro i rest env body hop ihb ihr hinv hreg D hD
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨h1, h2⟩ := BodyOk.cons hreg
    simp only [execInst]
    refine blind_bind' (ihb hinv h1.block D hD) (flow _ _ hinv h1.block) fun e he => ?_
    split
    · rename_i t v
      split
      · subst_vars; exact ihr _ _ rfl (hinv.set _ _ he) h2 D (hD.set _ _ he)
      · exact blind_pure _
    · exact blind_pure _
  case case6 =>
    intro i rest env body hop ih hinv hreg D hD
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    exact ih hinv (BodyOk.cons hreg).1.loop D hD
  case case7 | case9 =>
    intro i; obtain ⟨id, ty, op⟩ := i; intros; rename_i hop _ _ D _
    simp only at hop; subst hop
    simp only [execInst]
    exact blind_bind (blind_liftR _) fun _ => blind_pure _
  case case8 =>
    intro i; obtain ⟨id, ty, op⟩ := i; intros; rename_i hop _ _ D _
    simp only at hop; subst hop
    simp only [execInst]; exact blind_pure _
  case case10 | case11 =>
    intro i; obtain ⟨id, ty, op⟩ := i; intros; rename_i hop _ _ D _
    simp only at hop; subst hop
    simp only [execInst]; exact blind_liftR _
  case case12 =>
    intro i rest env cv th el hop iht ihe hinv hreg D hD
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨h1, _⟩ := BodyOk.cons hreg
    simp only [execInst]
    exact blind_bind (blind_liftR _) fun _ => blind_bind (blind_liftR _) fun _ =>
      blind_ite (iht hinv h1.condBr.1 D hD) (ihe hinv h1.condBr.2 D hD)
  case case13 =>
    intro i rest env v cs el hop ih hinv hreg D hD
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    exact blind_bind (blind_liftR _) fun x => ih x hinv ((BodyOk.cons hreg).1.switchBr (.inl rfl)) D hD
  case case14 =>
    intro i rest env hop hr ih hinv hreg D hD
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, hr, ite_true]
    exact blind_open id none
      (ih (hinv.setReg hr (BodyOk.cons hreg).1) (BodyOk.cons hreg).2 _ (hD.setReg id ty))
  case case15 =>
    intro i rest env hop hr v hv ih hinv hreg D hD
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, hr, Bool.false_eq_true, ite_false, hv]
    have hs := slot_allocVal? hv
    exact ih (hinv.setSlot _ _ (.inl hs)) (BodyOk.cons hreg).2 D (hD.setFrom _ _ (.inl hs))
  case case16 =>
    intro i rest env hop hr hv _ _ D _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, hr, Bool.false_eq_true, ite_false, hv]
    exact blind_liftR _
  case case17 =>
    intro i rest env p hop ih hinv hreg D hD
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    refine blind_bind' (Q := (Value.noCell · = true)) ?_ ?_ fun v hv => ih v (hinv.set _ _ hv) (BodyOk.cons hreg).2 D (hD.set _ _ hv)
    · refine blind_read hD p (fun k pt path hk =>
        blind_cell hk (g := fun o => liftR (cellRead c.func ty o path)) fun _ => blind_liftR _) fun w hw => ?_
      split
      · exact absurd rfl (hw _ _ _)
      · exact blind_liftR _
      · exact blind_onEnv (blind_liftMem _)
    · refine ok_bind' (ok_lift fun w hw => operand_inv hinv p hw) fun w hw => ?_
      split
      · exact ok_bind fun _ => ok_lift (rok_cellRead _ _ _ _)
      · exact ok_lift (rok_refLoad hw (by rintro ⟨_, _, _, h⟩; cases h))
      · exact ok_onEnv (fun _ hv => hv) (ok_liftMem (evalMem_cf _ _ _ rok_stuck rok_stuck nofun nofun))
  case case18 =>
    intro i rest env p v hop ih hinv hreg D hD
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst]
    refine blind_bind' ?_ (ok_held hinv _ (p, v)) fun held hh =>
      ih held ((hinv.hold hh).set _ _ rfl) (BodyOk.cons hreg).2 D ((hD.hold hh).set _ _ rfl)
    refine blind_read hD p (fun k pt path hk => blind_bind (blind_liftR _) fun x =>
      blind_cell hk (g := fun o => liftR (cellWrite c.func pt o x path) >>= fun w =>
        modify (fun fr : Frame => fr.setCell k w) >>= fun _ => pure none) fun _ =>
        blind_bind (blind_liftR _) fun _ => blind_bind (blind_setCell _ _) fun _ => blind_pure _) fun w hw => ?_
    split
    · exact absurd rfl (hw _ _ _)
    · rw [← bind_pure_comp]; exact blind_bind (blind_liftR _) fun _ => blind_pure _
    · exact blind_bind (blind_onEnv (blind_liftMem _)) fun _ => blind_pure _
  case case19 =>
    intro i rest env name nr sp args hop e he _ _ D _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, he]; exact blind_liftR _
  case case20 =>
    intro i rest env name nr sp args hop hn ih hinv hreg D hD
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have ho := operands_noCell hinv (BodyOk.cons hreg).1 (by simp) (by simp) (by simp) (by simp) rfl
    simp only [execInst, hn]
    exact blind_bind' (blind_offFrame (offFrame_callValue c env name sp args))
      (ok_callValue c (hcf.oracle (BodyOk.cons hreg).1 (by simp [asks, hn])) name sp fun v hv => ho v (List.mem_cons_of_mem _ hv))
      fun v hv => ih v (hinv.set _ _ hv) (BodyOk.cons hreg).2 D (hD.set _ _ hv)
  case case30 =>
    intro i rest env callee args hnf hop ih hinv hreg D hD
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have ho := operands_noCell hinv (BodyOk.cons hreg).1 (by simp) (by simp) (by simp) (by simp) rfl
    rw [execInst_call hnf]
    exact blind_bind' (blind_offFrame (offFrame_callPtr c env callee args))
      (ok_callPtr c (hcf.oracle (BodyOk.cons hreg).1 (asks_ptr hnf)) callee fun v hv => ho v (List.mem_cons_of_mem _ hv))
      fun v hv => ih v (hinv.set _ _ hv) (BodyOk.cons hreg).2 D (hD.set _ _ hv)
  case case21 | case22 =>
    intro i; obtain ⟨id, ty, op⟩ := i; intros; rename_i hop ih hinv hreg D hD
    simp only at hop; subst hop
    simp only [execInst]; exact ih hinv (BodyOk.cons hreg).2 D hD
  case case23 =>
    intro i rest env v eb hop ihr ihe hinv hreg D hD
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨h1, h2⟩ := BodyOk.cons hreg
    have ho := operands_noCell hinv h1 (by simp) (by simp) (by simp) (by simp) rfl
    simp only [execInst]
    refine blind_bind' (Q := (Value.noCell · = true)) (blind_liftR _) (ok_lift ?_) fun w hw => ?_
    · unfold errUnionOperand
      split
      · exact ho v (by simp [topVals])
      · exact rok_stuck
    · split
      · rename_i x; exact ihr x (hinv.set _ _ (v := x) hw) h2 D (hD.set _ _ (v := x) hw)
      · exact ihe hinv h1.try D hD
      · exact blind_liftR _
  case case24 =>
    intro i rest env k idx hop items hv ih hinv hreg D hD
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, hv]
    refine blind_bind (blind_liftR _) fun a => blind_bind (blind_liftR _) fun j => ?_
    split
    · exact blind_bind' (blind_liftR _) (ok_lift (rok_index (hview k items hv) j)) fun v hv =>
        ih v (hinv.set _ _ hv) (BodyOk.cons hreg).2 D (hD.set _ _ hv)
    · exact blind_liftR _
  case case25 =>
    intro i rest env k idx hop hv ih hinv hreg D hD
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have ho := operands_noCell hinv (BodyOk.cons hreg).1 (by simp) (by simp) (by simp) (by simp) rfl
    simp only [execInst, hv]
    exact blind_bind' (blind_liftMem _)
      (ok_liftMem (evalMem_cf _ _ _ (evalPure_cf _ _ _ ho) (evalLanes_cf _ _ _ ho) nofun nofun))
      fun v hv => ih v (hinv.set _ _ hv) (BodyOk.cons hreg).2 D (hD.set _ _ hv)
  case case26 =>
    intro i rest env p hop hinv _ D hD
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [execInst, retLoadVal]
    refine blind_bind ?_ fun _ => blind_pure _
    cases (operandTy env p).bind (retLoadTy? c.func) with
    | none => cases (operandTy env p).bind (retUnit? c.func) <;> first | exact blind_liftR _ | exact blind_pure _
    | some t =>
      refine blind_read hD p (fun k pt path hk =>
        blind_cell hk (g := fun o => liftR (cellRead c.func t o path)) fun _ => blind_liftR _) fun w hw => ?_
      split
      · exact absurd rfl (hw _ _ _)
      · exact blind_liftMem _
  case case27 =>
    intro i rest env p eb hop ihr ihe hinv hreg D hD
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    obtain ⟨h1, h2⟩ := BodyOk.cons hreg
    simp only [execInst]
    refine blind_bind' (Q := (Value.noCell · = true)) (blind_liftMem _)
      (ok_liftMem (evalMem_cf _ _ _ rok_stuck rok_stuck nofun nofun)) fun w hw => ?_
    split
    · rename_i x; exact ihr x (hinv.set _ _ (v := x) hw) h2 D (hD.set _ _ (v := x) hw)
    · exact ihe hinv h1.tryPtr D hD
    · exact blind_liftR _
  case case31 =>
    intro i rest env h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 ih hinv
      hreg D hD
    obtain ⟨id, ty, op⟩ := i
    rw [execInst_default (fun index e => h1 index e) (fun b e => h2 b e) (fun b e => h3 b e)
      (fun t v e => h4 t v e) (fun t e => h5 t e) (fun v e => h6 v e) (fun e => h7 e) (fun e => h8 e)
      (fun v t el e => h9 v t el e) (fun v cs el e => h10 v cs el e) (fun e => h11 e)
      (fun p e => h12 p e) (fun p v e => h13 p v e) (fun v a e => h23 v a e)
      (fun n e => h15 n e) (fun n v e => h16 n v e) (fun v b e => h17 v b e)
      (fun k idx e => h18 k idx e) (fun p e => h19 p e) (fun p b e => h20 p b e)
      (fun v cs el e => h21 v cs el e) (fun t v e => h22 t v e)]
    have hstep : Blind D (evalStep c.prog.toProgramEnv c.func env ⟨id, ty, op⟩ : StateT Frame M Value) := by
      cases hm : asmOp op with
      | true => cases op <;> first | (cases hm; done) | exact blind_onEnv (blind_asmStep hD _ _)
      | false => exact blind_offFrame (offFrame_evalStep c.prog.toProgramEnv c.func env _ hm)
    exact blind_bind' hstep
      (evalStep_slotFrom hinv (BodyOk.cons hreg).1 (fun p e => h12 p e) fun p v e => h13 p v e) fun v hv =>
      ih v (hinv.setSlot _ _ (hv.slotOk hinv)) (BodyOk.cons hreg).2 D (hD.setFrom _ _ hv)

end Body

/-! ## Functions -/

/-- The empty frame with the cells `sel`. -/
def selFrame : List (InstId × Value) → Frame
  | [] => {}
  | (k, v) :: rest => (selFrame rest).setCell k (some v)

/-- The items of a view, each the encoding of a value, hold no cell name. -/
theorem all_noCell {α : Type} {enc : α → Value} (h : ∀ x, (enc x).noCell = true) (a : Array α) :
    (a.map enc).all Value.noCell = true := by
  simp only [Array.all_map, Function.comp_def, h, Array.all_eq_true, implies_true]

/-- No instruction of a body satisfies `P`, evaluated by the kernel over the flat list of its instructions
(`Air2Lean/SemLocals.lean`). -/
theorem cntBody_zero (n : Nat) {P : Inst → Bool} {l : List Inst} (h : (flat n l).map (cntFlat P) = some 0) :
    cntBody P l = 0 := by
  obtain ⟨xs, hx, h⟩ := Option.map_eq_some_iff.mp h
  exact (cntBody_flat hx).trans h

theorem hide_selFrame : ∀ sel : List (InstId × Value), ∀ D : InstId → Bool, (∀ p ∈ sel, D p.1 = true) →
    hide D (selFrame sel) = hide D {}
  | [], _, _ => rfl
  | (k, v) :: rest, D, h => by
    have ih := hide_selFrame rest D fun p hp => h p (List.mem_cons_of_mem _ hp)
    refine Eq.trans ?_ ih
    have hk := h (k, v) (List.mem_cons_self ..)
    simp only [hide, selFrame, Frame.setCell, Frame.mk.injEq]
    funext j
    by_cases hj : j = k
    · subst hj; simp only [hk, ↓reduceIte]
    · simp only [hj, ↓reduceIte]

/-- `execFunc` from the frame `fr`. Not the meaning of AIR: a certificate of a function with loops starts from the
defaults of the generated fields, and `execFunc_selectors` relates it to `execFunc`. -/
def execFuncAt {M : Type → Type} {Tgt : Type} [Monad M] [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M]
    [BodyMonad M Tgt] (fr : Frame) (prog : Prog) (call : Oracle M) (f : Func) (args : List Value) : M Value :=
  if argsOk f f.params.toList args then do
    ownerCheck f.name args
    if prog.entryTicked f.name then BodyMonad.mem Zig.tick
    if prog.framed f.name then BodyMonad.mem Zig.enterFrame
    let slots ← allocSlots (slotsOf f)
    let (e, _) ← (execBody ⟨prog, f, args, call, fun _ => none, slots⟩ f.body.toList (fun _ => none)).run fr
    slots.reverse.forM fun s => BodyMonad.mem (Zig.free s.2)
    if prog.framed f.name then BodyMonad.mem Zig.leaveFrame
    match e with
    | .ret v => pure v
    | _ => BodyMonad.mem (StateT.lift stuck)
  else BodyMonad.mem (StateT.lift stuck)

/-- `execFuncV` from the frame `fr`, as `execFuncAt`. -/
def execFuncVAt (fr : Frame) (prog : Prog) (call : Oracle) (view : InstId → Option (Array Value)) (f : Func)
    (args : List Value) : MemM Value :=
  if argsOk f f.params.toList args then do
    ownerCheck f.name args
    if prog.entryTicked f.name then Zig.tick
    if prog.framed f.name then Zig.enterFrame
    let (e, _) ← (execBody ⟨prog, f, args, call, view, []⟩ f.body.toList (fun _ => none)).run fr
    if prog.framed f.name then Zig.leaveFrame
    match e with
    | .ret v => pure v
    | _ => StateT.lift stuck
  else StateT.lift stuck

section Functions
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M] [LoopMonad M]

/-- What follows a body and reads only its exit is the same from both frames. -/
theorem run_selectors {c : Ctx M} (hcf : CallsFree c) (hargs : c.args.all Value.noCell = true)
    (hview : ∀ k items, c.view k = some items → items.all Value.noCell = true) (sel : List (InstId × Value))
    {α : Type} (k : Exit → M α) :
    ((execBody c c.func.body.toList fun _ => none).run {} >>= fun r => k r.1) =
      (execBody c c.func.body.toList fun _ => none).run (selFrame sel) >>= fun r => k r.1 := by
  have hb := execBody_blind hcf hargs hview c.func.body.toList (fun _ => none) (fun _ _ _ h => by cases h)
    (fun _ h => h) (fun k => sel.any (·.1 == k)) (fun _ _ _ _ _ h => by cases h) {} (selFrame sel) (hide_selFrame sel _ fun p hp =>
      List.any_eq_true.mpr ⟨p, hp, by simp⟩).symm
  have := congrArg (· >>= fun r => k r.1) hb
  simpa only [bind_map_left, mapRes, id_eq] using this

/-- **A run does not depend on the cells it starts with**: `execFunc` from the empty frame is the run from any
values `sel` in any cells. The entry of a labelled switch writes the cell of its selector, and the `alloc` of a
register local clears its cell, before anything reads it. -/
theorem execFunc_selectors (sel : List (InstId × Value)) (prog : Prog) (call : Oracle M) (f : Func) (args : List Value)
    (hcf : Oracle.CellFree call ∨ cntBody asks f.body.toList = 0) :
    execFunc prog call f args = execFuncAt (selFrame sel) prog call f args := by
  unfold execFunc execFuncAt
  by_cases ha : argsOk f f.params.toList args = true
  · have key := fun slots => run_selectors (c := ⟨prog, f, args, call, fun _ => none, slots⟩) hcf
      (noCell_of_argsOk f _ _ ha) (fun _ _ h => by cases h) sel fun e => do
        slots.reverse.forM fun s => BodyMonad.mem (Zig.free s.2)
        if prog.framed f.name then BodyMonad.mem Zig.leaveFrame
        match e with
        | .ret v => pure v
        | _ => BodyMonad.mem (StateT.lift stuck)
    have hk := bind_congr (x := (allocSlots (slotsOf f) : M _)) key
    simp only [ha, ↓reduceIte]
    refine bind_congr fun _ => ?_
    by_cases ht : prog.entryTicked f.name = true <;> by_cases hf : prog.framed f.name = true <;>
      simp only [ht, hf, Bool.false_eq_true, ↓reduceIte] at hk ⊢ <;>
      first
        | exact hk
        | exact bind_congr fun _ => hk
        | exact bind_congr fun _ => bind_congr fun _ => hk
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]

/-- `execFunc_selectors` for a run with a view. -/
theorem execFuncV_selectors (sel : List (InstId × Value)) (prog : Prog) (call : Oracle)
    (view : InstId → Option (Array Value)) (f : Func) (args : List Value)
    (hcf : Oracle.CellFree call ∨ cntBody asks f.body.toList = 0)
    (hview : ∀ k items, view k = some items → items.all Value.noCell = true) :
    execFuncV prog call view f args = execFuncVAt (selFrame sel) prog call view f args := by
  unfold execFuncV execFuncVAt
  by_cases ha : argsOk f f.params.toList args = true
  · have key := run_selectors (c := ⟨prog, f, args, call, view, []⟩) hcf
      (noCell_of_argsOk f _ _ ha) hview sel fun e => do
        if prog.framed f.name then Zig.leaveFrame
        match e with
        | .ret v => pure v
        | _ => StateT.lift stuck
    simp only [ha, ↓reduceIte]
    refine bind_congr fun _ => ?_
    by_cases ht : prog.entryTicked f.name = true <;> by_cases hf : prog.framed f.name = true <;>
      simp only [ht, hf, Bool.false_eq_true, ↓reduceIte] at key ⊢ <;>
      first
        | exact key
        | exact bind_congr fun _ => key
        | exact bind_congr fun _ => bind_congr fun _ => key
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]

end Functions

/-! ## The oracles of a certificate

The generated definitions as answers to calls (`gen`, `callGen`, `viewGen`, `genC`): each is an encoding of a generated
result, and no encoding has a cell. -/

section Answers
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [BodyMonad M Tgt] [LoopMonad M] {α : Type} {enc : α → Value}

theorem returns_enc (h : ∀ a, (enc a).noCell = true) (x : M α) : Returns (Value.noCell · = true) (enc <$> x) := by
  rw [map_eq_pure_bind]
  exact LoopMonad.returns_bind (LoopMonad.returns_true x) fun a _ => LoopMonad.returns_pure (h a)

theorem returns_enc_lift (h : ∀ a, (enc a).noCell = true) (x : Result α) :
    Returns (Value.noCell · = true) (StateT.lift (enc <$> x) : MemM Value) := by
  rw [show (StateT.lift (enc <$> x) : MemM Value) = enc <$> (StateT.lift x : MemM α) from by
    apply StateT.ext; intro m; rw [lift_map_run, StateT.run_map, StateT.run_lift, bind_pure_comp, Functor.map_map]]
  exact returns_enc (M := MemM) h _

theorem returns_lift_bind {β : Type} {P : β → Prop} {x : Result α} {f : α → Result β}
    (h : ∀ a, Returns P (StateT.lift (f a) : MemM β)) : Returns P (StateT.lift (x >>= f) : MemM β) := by
  rw [show (StateT.lift (x >>= f) : MemM β) = StateT.lift x >>= fun a => StateT.lift (f a) from by
    apply StateT.ext; intro m; simp only [StateT.run_lift, StateT.run_bind, bind_assoc, pure_bind]]
  exact LoopMonad.returns_bind (M := MemM) (LoopMonad.returns_true _) fun a _ => h a

theorem returns_shared {P : α → Prop} [SpawnTargets Tgt] {x : MemM α} (h : Returns P x) :
    Returns P (Zig.ConcM.shared x : Zig.ConcM Tgt α) :=
  LoopMonad.returns_shared (M := Zig.ConcM Tgt) h

/-- The oracle of a certificate (`answer`), a proof for each of its names. -/
theorem cellFree_of_answers {other : Oracle M} {arms : List (String × (List Value → M Value))}
    (ha : Arms (fun _ x => Oracle.CellFree fun _ => x) arms) (ho : Oracle.CellFree other) :
    Oracle.CellFree (answer other arms) := fun name args h =>
  answer_of (P := fun _ x => Oracle.CellFree fun _ => x) name (fun _ => ho name) ha name args h

end Answers

/-! ## The oracles of a completeness proof

A recursive clique's completeness is stated below every oracle that its bodies do not leave (`CompleteEnv.least`), also
one whose answers name cells. An oracle below another has only its answers (`cellFree_of_le`), and the part `answered o`
of an oracle whose answers name none is such an oracle if `o` is one (`least_of_cellFree`). -/

section Least
open Lean.Order

theorem cellFree_of_le {o G : Oracle} (h : o ⊑ G) (hG : Oracle.CellFree G) : Oracle.CellFree o := by
  intro n args ha m r hr
  rcases Result.stuck_or_eq (h n args m) with e | e
  · rw [show (o n args).run m = stuck from e] at hr; cases hr
  · rw [show (o n args).run m = (G n args).run m from e] at hr; exact hG n args ha m r hr

/-- A result that names a cell is no behaviour. -/
def noCells (v : Value) : MemM Value := if v.noCell then pure v else StateT.lift stuck

theorem returns_noCells (x : MemM Value) : Returns (Value.noCell · = true) (x >>= noCells) :=
  LoopMonad.returns_bind (M := MemM) (LoopMonad.returns_true _) fun v _ => by
    unfold noCells
    split
    · exact LoopMonad.returns_pure (M := MemM) ‹_›
    · exact returns_stuck (M := MemM)

theorem noCells_of_returns {x : MemM Value} (h : Returns (Value.noCell · = true) x) : x >>= noCells = x := by
  exact (LoopMonad.returns_congr (M := MemM) h (k₁ := noCells) (k₂ := pure) fun v hv => by
    unfold noCells; exact if_pos hv).trans (bind_pure x)

theorem noCells_le (x : MemM Value) : x >>= noCells ⊑ x := by
  refine PartialOrder.rel_trans (MonoBind.bind_mono_right (f₂ := pure) fun v => ?_) (rel_of_eq (bind_pure x))
  unfold noCells
  split
  · exact PartialOrder.rel_refl
  · exact fun _ => FlatOrder.rel.bot

/-- The answers of `o` that name no cell. -/
def answered (o : Oracle) : Oracle := fun n args => if args.all Value.noCell then o n args >>= noCells else o n args

theorem answered_cellFree (o : Oracle) : Oracle.CellFree (answered o) := fun n args ha => by
  simp only [answered, ha, ↓reduceIte]; exact returns_noCells _

theorem answered_le (o : Oracle) : answered o ⊑ o := fun n args => by
  show answered o n args ⊑ o n args
  unfold answered
  split
  · exact noCells_le _
  · exact PartialOrder.rel_refl

/-- What is below every oracle without cells that the functions `ns` do not leave is below every oracle that they do not
leave (the premise `hleast` of `Sem.run_eq_recursive` and `Sem.agrees_eq_recursive`). -/
theorem least_of_cellFree {p : Prog} {ns names : List String} {G : Oracle} (hG : Oracle.CellFree G)
    (h : ∀ o : Oracle, Oracle.CellFree o →
      (∀ n ∈ ns, ∀ f, p.lookup n = some f → ∀ args, execFunc p o f args ⊑ o n args) →
      (∀ c ∈ names, ∀ args, o c args = G c args) → ∀ n ∈ ns, ∀ args, G n args ⊑ o n args) (o : Oracle)
    (h₁ : ∀ n ∈ ns, ∀ f, p.lookup n = some f → ∀ args, execFunc p o f args ⊑ o n args)
    (h₂ : ∀ c ∈ names, ∀ args, o c args = G c args) : ∀ n ∈ ns, ∀ args, G n args ⊑ o n args := by
  intro n hn args
  refine PartialOrder.rel_trans (h (answered o) (answered_cellFree o) ?_ ?_ n hn args) (answered_le o n args)
  · intro n hn f hf args
    have hle : execFunc p (answered o) f args ⊑ o n args :=
      PartialOrder.rel_trans (execFunc_le (answered_le o) p f args) (h₁ n hn f hf args)
    by_cases ha : args.all Value.noCell = true
    · rw [← noCells_of_returns (execFunc_cellFree p (answered_cellFree o) f args)]
      simp only [answered, ha, ↓reduceIte]
      exact MonoBind.bind_mono_left hle
    · simpa only [answered, ha, Bool.false_eq_true, ↓reduceIte] using hle
  · intro c hc args
    by_cases ha : args.all Value.noCell = true
    · simp only [answered, ha, ↓reduceIte]
      rw [h₂ c hc args]; exact noCells_of_returns (hG c args ha)
    · simp only [answered, ha, Bool.false_eq_true, ↓reduceIte]; exact h₂ c hc args

end Least

end Air2Lean.Renumber
