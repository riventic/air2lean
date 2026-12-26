import Air2Lean.Renumber
import Air2Lean.SemRewrite
import Air2Lean.SemItem
import Air2Lean.SemFree

/-!
# Rewrites of one instruction list, in every body: moving a pointer formation later

Canon's `sinkPastChecks` moves a pointer formation past the safety checks that guard it, to just
before its first use. This file proves the semantics of that move against `Air2Lean.Sem`, in two
parts that do not know each other.

* **The walk** (`Walk`): a rewrite `g` of one instruction list, applied at every suffix of every
  body of a function, nested bodies first. For each of the three relations `r` (`Sem.Rel`: `=`,
  `⊑`, `≼`): if `g` is in `r` on every list in every environment, and keeps the register
  classification of the function's `alloc`s (`Walk.keeps`), then the function before is in `r` to
  the function after (`Walk.execFunc_walk`). It is the congruence of the relation for the whole
  body structure, proved once: a rewrite supplies only its list-level step.
* **The sink** (`Sink`): `sinkHead` moves the head of a list, if it is a pointer formation in the
  given set, past the longest prefix of the rest that it may pass (`passable`): instructions
  that do not name it, do not bind one of its operands and leave the frame and the memory alone
  (`Still`): debug information, comparisons, integer and boolean operations, pointer formations
  and safety checks. The formation is silent (`Sem.evalMem_silent`), so where it has a value it
  has the same value after those instructions, and where it is illegal the function before is
  (`Sink.execBody_sinkHead`).

`Sink.execFunc_sink` is the result: for every function and every set of instructions, the
function before is stuck, illegal, or has the outcome of the function after. It has no
obligation: an instruction that may not move stays, so a certificate only compares the rewritten
function with Canon's. It is no equality and no refinement in `⊑`: before the rewrite an
out-of-bounds formation is illegal where the function after panics at the check
(`tests/roadmap/air-semantics/CanonSink.lean`).
-/

namespace Air2Lean.Sem

open Zig

/-! ## Steps that leave the frame and the memory alone -/

/-- A memory step that is stuck, an error, or a value with the memory unchanged. -/
def StillM {α : Type} (x : MemM α) : Prop :=
  ∀ m, (x.run m).run = none ∨ (∃ e, (x.run m).run = some (.error e)) ∨
    ∃ a, (x.run m).run = some (.ok (a, m))

namespace StillM

theorem of_silent {α : Type} {x : MemM α} (h : Silent x) : StillM x := fun m => by
  rcases h m with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨_, h⟩)
  · exact .inr (.inr h)

theorem lift {α : Type} (x : Result α) : StillM (StateT.lift x : MemM α) := by
  intro m
  rw [StateT.run_lift, ExceptT.run_bind]
  rcases result_trichotomy x with h | ⟨e, h⟩ | ⟨a, h⟩ <;> subst h
  · exact .inl rfl
  · exact .inr (.inl ⟨e, rfl⟩)
  · exact .inr (.inr ⟨a, rfl⟩)

theorem pure {α : Type} (a : α) : StillM (Pure.pure a : MemM α) := fun _ => .inr (.inr ⟨a, rfl⟩)

theorem bind {α β : Type} {x : MemM α} {k : α → MemM β} (hx : StillM x) (hk : ∀ a, StillM (k a)) :
    StillM (x >>= k) := by
  intro m
  rw [StateT.run_bind, ExceptT.run_bind]
  rcases hx m with h | ⟨e, h⟩ | ⟨a, h⟩
  · left; rw [h]; rfl
  · right; left; exact ⟨e, by rw [h]; rfl⟩
  · rw [h]; exact hk a m

end StillM

/-! ## Steps that read no memory -/

/-- A memory step that only lifts a result: it neither reads nor writes the memory. -/
def Lifted {α : Type} (x : MemM α) : Prop := ∃ R : Result α, x = StateT.lift R

namespace Lifted

theorem lift {α : Type} (R : Result α) : Lifted (StateT.lift R : MemM α) := ⟨R, rfl⟩

theorem stuck_bind {α β : Type} (k : α → MemM β) :
    Lifted ((StateT.lift (stuck : Result α) : MemM α) >>= k) := by
  refine ⟨stuck, StateT.ext fun m => ?_⟩
  first
    | rfl
    | simp only [StateT.run_bind, StateT.run_lift, Sem.stuck_bind]

/-- A lifted result before continuations that are lifted wherever the result has their value. -/
theorem lift_bind {α β : Type} {x : Result α} {k : α → MemM β}
    (hk : ∀ a, x = pure a → Lifted (k a)) : Lifted ((StateT.lift x : MemM α) >>= k) := by
  rcases result_trichotomy x with rfl | ⟨e, rfl⟩ | ⟨a, rfl⟩
  · exact Lifted.stuck_bind k
  · refine ⟨throw e, StateT.ext fun m => ?_⟩
    first
      | rfl
      | simp only [StateT.run_bind, StateT.run_lift, Sem.Cert.throw_bind]
  · obtain ⟨R, hR⟩ := hk a rfl
    exact ⟨R, by rw [lift_pure_bind, hR]⟩

theorem bind {α β : Type} {x : MemM α} {k : α → MemM β} (hx : Lifted x)
    (hk : ∀ a, Lifted (k a)) : Lifted (x >>= k) := by
  obtain ⟨R, rfl⟩ := hx
  exact Lifted.lift_bind fun a _ => hk a

/-- **A lifted step has its value on every memory**: where it has the value `a` on one memory
(which it leaves alone), it has `a` on every memory. -/
theorem run_ok {α : Type} {x : MemM α} (hx : Lifted x) {m : Zig.Mem} {a : α}
    (h : (x.run m).run = some (.ok (a, m))) (m' : Zig.Mem) :
    (x.run m').run = some (.ok (a, m')) := by
  obtain ⟨R, rfl⟩ := hx
  rcases result_trichotomy R with rfl | ⟨e, rfl⟩ | ⟨b, rfl⟩
  · have h' : (none : Option (Except Zig.Error (α × Zig.Mem))) = some (.ok (a, m)) := h
    cases h'
  · have h' : (some (.error e) : Option (Except Zig.Error (α × Zig.Mem))) = some (.ok (a, m)) := h
    cases h'
  · have h' : (some (.ok (b, m)) : Option (Except Zig.Error (α × Zig.Mem))) = some (.ok (a, m)) :=
      h
    cases h'
    rfl

end Lifted

section StillBody
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]

/-- A step of a body that is stuck, an error, or a value with the frame and the memory
unchanged: a still memory step, so a body in `Zig.ConcM` does not stop in it. -/
def Still {α : Type} (x : StateT Frame M α) : Prop := ∃ y : MemM α, StillM y ∧ x = liftMem y

namespace Still

omit [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [LawfulMonad M]
  [LawfulBody M] in
theorem liftMem {α : Type} {x : MemM α} (h : StillM x) : Still (Sem.liftMem x : StateT Frame M α) :=
  ⟨x, h, rfl⟩

omit [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [LawfulMonad M]
  [LawfulBody M] in
theorem liftR {α : Type} (x : Result α) : Still (Sem.liftR x : StateT Frame M α) := liftMem (StillM.lift x)

theorem pure {α : Type} (a : α) : Still (Pure.pure a : StateT Frame M α) :=
  ⟨Pure.pure a, StillM.lift (Pure.pure a), (liftMem_pure a).symm⟩

theorem bind {α β : Type} {x : StateT Frame M α} {k : α → StateT Frame M β} (hx : Still x)
    (hk : ∀ a, Still (k a)) : Still (x >>= k) := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice hk
  exact ⟨y >>= z, StillM.bind hy fun a => (hz a).1,
    by rw [liftMem_bind]; exact bind_congr fun a => (hz a).2⟩

/-- A still step before two continuations, on one frame and memory: the continuations decide. -/
theorem step {α β : Type} {x : StateT Frame M α} (hx : Still x) {k₁ k₂ : α → StateT Frame M β}
    (fr : Frame) (m : Zig.Mem)
    (hk : ∀ a, UbM (startAt m ((k₁ a).run fr)) (startAt m ((k₂ a).run fr))) :
    UbM (startAt m ((x >>= k₁).run fr)) (startAt m ((x >>= k₂).run fr)) := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [liftMem_bind_run, liftMem_bind_run, startAt_mem, startAt_mem]
  rcases hy m with h | ⟨e, h⟩ | ⟨a, h⟩ <;> rw [h]
  · exact UbM.refl _
  · exact UbM.refl _
  · exact hk a

/-- A still step before two continuations that agree after it, on one frame and memory. -/
theorem step_eq {α β : Type} {x : StateT Frame M α} (hx : Still x) {k₁ k₂ : α → StateT Frame M β}
    (fr : Frame) (m : Zig.Mem) (hk : ∀ a, startAt m ((k₁ a).run fr) = startAt m ((k₂ a).run fr)) :
    startAt m ((x >>= k₁).run fr) = startAt m ((x >>= k₂).run fr) := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [liftMem_bind_run, liftMem_bind_run, startAt_mem, startAt_mem]
  rcases hy m with h | ⟨e, h⟩ | ⟨a, h⟩ <;> rw [h]
  · rfl
  · rfl
  · exact hk a

end Still

/-- A silent memory step before, on one frame and memory: where it has a value, its continuation
decides. -/
theorem ub_silent_at {α β : Type} {x : MemM α} (hx : Silent x) {k : α → StateT Frame M β}
    {y : StateT Frame M β} (fr : Frame) (m : Zig.Mem)
    (hk : ∀ a, (x.run m).run = some (.ok (a, m)) →
      UbM (startAt m ((k a).run fr)) (startAt m (y.run fr))) :
    UbM (startAt m ((liftMem x >>= k).run fr)) (startAt m (y.run fr)) := by
  rw [liftMem_bind_run, startAt_mem]
  rcases hx m with h | h | ⟨a, h⟩ <;> rw [h]
  · exact UbM.stuck _
  · exact UbM.illegal _
  · exact hk a h

end StillBody

/-! ## Instructions that are still -/

theorem Silent.get : Silent (get : MemM Zig.Mem) := fun m => .inr (.inr ⟨m, rfl⟩)

/-- An observation of an address leaves the memory alone; it is no silent step, since the address of an
`undefined` pointer is `.unspecified`. -/
theorem ptrAddr_still (p : Zig.Ptr) : StillM (Zig.ptrAddr p) := fun m => by
  rw [Zig.ptrAddr_run_addrIn]
  cases Zig.addrIn m.blocks p with
  | none => exact .inr (.inl ⟨_, rfl⟩)
  | some v => exact .inr (.inr ⟨_, rfl⟩)

theorem ptrEqAddr_still (p q : Zig.Ptr) : StillM (Zig.ptrEqAddr p q) :=
  StillM.bind (ptrAddr_still p) fun _ => StillM.bind (ptrAddr_still q) fun _ => StillM.pure _

theorem ptrLt_still (p q : Zig.Ptr) : StillM (Zig.ptrLt p q) :=
  StillM.bind (ptrAddr_still p) fun _ => StillM.bind (ptrAddr_still q) fun _ => StillM.pure _

theorem ptrLe_still (p q : Zig.Ptr) : StillM (Zig.ptrLe p q) :=
  StillM.bind (ptrAddr_still p) fun _ => StillM.bind (ptrAddr_still q) fun _ => StillM.pure _

theorem optPtrEqAddr_still (p q : Option Zig.Ptr) : StillM (Zig.optPtrEqAddr p q) := by
  cases p <;> cases q <;> first
    | exact StillM.pure _
    | exact ptrEqAddr_still _ _
    | exact StillM.bind (StillM.lift _) fun _ => StillM.pure _

theorem ptrIsNull_still (p : Zig.Ptr) : StillM (Zig.ptrIsNull p) :=
  StillM.bind (ptrAddr_still p) fun _ => StillM.pure _

theorem sameAddr_silent (f : Func) (t rt : TyId) (p : Zig.Ptr) : Silent (sameAddr f t rt p) := by
  unfold sameAddr
  split
  · exact ptrRequireNonNull_silent p
  · exact Silent.pure _

/-- The null tests and the unwrap leave the memory alone: a nullable pointer's read its address. -/
theorem evalMem_null_still (f : Func) (env : Env) (id : InstId) (ty : TyId) {op : Op} {a : Val}
    (h : op = .isNull a ∨ op = .isNonNull a ∨ op = .optPayload a) :
    StillM (evalMem f env ⟨id, ty, op⟩) := by
  rcases h with rfl | rfl | rfl <;> simp only [evalMem] <;> split <;>
    first
      | exact StillM.lift _
      | exact StillM.bind (StillM.lift _) fun _ =>
          StillM.bind (ptrIsNull_still _) fun _ => StillM.pure _
      | exact StillM.bind (StillM.lift _) fun _ => StillM.of_silent
          (Silent.bind (ptrRequireNonNull_silent _) fun _ => Silent.pure _)

/-- A comparison leaves the memory alone: of integers and booleans it reads none, of pointers it
reads their blocks' addresses. -/
theorem evalMem_cmp_still (f : Func) (env : Env) (id : InstId) (ty : TyId) (o : CmpOp) (a b : Val) :
    StillM (evalMem f env ⟨id, ty, .cmp o a b⟩) := by
  simp only [evalMem]
  split
  · refine StillM.bind (StillM.lift _) fun _ => StillM.bind (StillM.lift _) fun _ => ?_
    cases o <;> simp only <;> first
      | exact StillM.bind (optPtrEqAddr_still _ _) fun _ => StillM.pure _
      | exact StillM.lift _
  refine StillM.bind (StillM.lift _) fun w => ?_
  split
  · refine StillM.bind (StillM.lift _) fun ⟨p, _⟩ => StillM.bind (StillM.lift _) fun ⟨q, _⟩ => ?_
    cases o <;> simp only <;> first
      | exact StillM.bind (ptrEqAddr_still _ _) fun _ => StillM.pure _
      | exact StillM.bind (ptrLt_still _ _) fun _ => StillM.pure _
      | exact StillM.bind (ptrLe_still _ _) fun _ => StillM.pure _
  · exact StillM.lift _

/-- An operation that leaves the memory alone and binds its value: a pointer formation, a
comparison, an integer, boolean, optional or error-union operation. -/
def quiet : Op → Bool
  | .cmp .. | .arith .. | .div .. | .minMax .. | .bit .. | .not .. | .boolAnd .. | .boolOr ..
  | .intCast .. | .trunc .. | .isNull .. | .isNonNull .. | .optPayload .. | .wrapOptional ..
  | .isErr .. | .isNonErr .. | .errPayload .. | .errCode .. | .wrapErr .. | .wrapErrPayload .. => true
  | op => formation op

theorem quiet_of_formation {op : Op} (h : formation op = true) : quiet op = true := by
  cases op <;> first | rfl | simp [formation] at h

theorem evalMem_still (f : Func) (env : Env) (id : InstId) (ty : TyId) {op : Op}
    (h : quiet op = true) : StillM (evalMem f env ⟨id, ty, op⟩) := by
  cases op
  case cmp o a b => exact evalMem_cmp_still f env id ty o a b
  case isNull a => exact evalMem_null_still f env id ty (.inl rfl)
  case isNonNull a => exact evalMem_null_still f env id ty (.inr (.inl rfl))
  case optPayload a => exact evalMem_null_still f env id ty (.inr (.inr rfl))
  case elemPtr p idx => exact StillM.of_silent (evalMem_silent f env id ty rfl)
  case fieldPtr p idx => exact StillM.of_silent (evalMem_silent f env id ty rfl)
  case ptrAdd s p n => exact StillM.of_silent (evalMem_silent f env id ty rfl)
  all_goals first
    | (simp [quiet, formation] at h; done)
    | exact StillM.lift (evalLanes f env _)
    | exact StillM.lift (evalPure f env _)

section Exec
variable {M : Type → Type} {Tgt : Type} [Monad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [BodyMonad M Tgt]

/-- A quiet operation runs by `execInst`'s last arm. -/
theorem execInst_quiet (c : Ctx M) (id : InstId) (ty : TyId) {op : Op} (rest : List Inst) (env : Env)
    (h : quiet op = true) :
    execInst c ⟨id, ty, op⟩ rest env =
      liftMem (evalMem c.func env ⟨id, ty, op⟩) >>= fun v => execBody c rest (env.set id ty v) := by
  cases op <;> first
    | (simp [quiet, formation] at h; done)
    | (rw [execInst] <;> rfl)

/-- `env'` is `env`, or `env` after a store that gives a read-only copy its value (`Env.hold`). -/
def Held (f : Func) (env env' : Env) : Prop :=
  env' = env ∨ ∃ a t w, env a = some (t, .refNew) ∧ (pointee? f t).isSome = true ∧
    env' = env.hold (.inst a) (some w)

/-- The environment after a store is `Held`. -/
theorem held_store {f : Func} {env : Env} {p v : Val} (hp : operand f env p = pure .refNew) {w : Value}
    (hw : (refStore f env p v).run = some (.ok w)) : Held f env (env.hold p (some w)) := by
  cases p with
  | inst a =>
    cases ha : env a with
    | none => simp only [operand, ha] at hp; cases congrArg ExceptT.run hp
    | some q =>
      obtain ⟨t, u⟩ := q
      simp only [operand, ha] at hp
      have hu : u = .refNew := by
        have h := congrArg ExceptT.run hp
        change some (Except.ok u) = some (Except.ok Value.refNew) at h
        cases h; rfl
      subst hu
      refine .inr ⟨a, t, w, ha, ?_, rfl⟩
      unfold refStore at hw
      split at hw
      · rename_i t' _ ht _
        simp only [operandTy, ha, Option.map_some, Option.bind_some] at ht
        simp only [ht, Option.isSome_some]
      · cases hw
  | _ => exact .inl rfl

/-- **An instruction runs the rest of its list only in its own binding** (or, debug information,
in the environment it found), after a store to a read-only copy in the environment with its value:
two rests that run alike there give the instruction one run. -/
theorem execInst_congr [LawfulMonad M] [MonadExceptOf Zig.Error M] [LawfulBody M]
    (c : Ctx M) (id : InstId) (ty : TyId) (op : Op) {r r' : List Inst}
    {env : Env} (hh : ∀ env' w, Held c.func env env' →
      execBody c r (env'.set id ty w) = execBody c r' (env'.set id ty w))
    (h0 : execBody c r env = execBody c r' env) :
    execInst c ⟨id, ty, op⟩ r env = execInst c ⟨id, ty, op⟩ r' env := by
  have h := fun w => hh env w (.inl rfl)
  cases op
  case store p v =>
    simp only [execInst]
    rcases result_split (operand c.func env p) with hx | ⟨e, hx⟩ | ⟨w, hx⟩
    · simp only [hx, liftR_stuck_bind]
    · simp only [hx, liftR_throw_bind]
    · cases w
      case refNew =>
        rcases result_split (refStore c.func env p v) with hs | ⟨e, hs⟩ | ⟨w, hs⟩
        · simp only [hx, liftR_pure_bind, hs, map_eq_pure_bind, liftR_stuck_bind]
        · simp only [hx, liftR_pure_bind, hs, map_eq_pure_bind, liftR_throw_bind]
        · have hk := hh _ .void (held_store hx (congrArg ExceptT.run hs))
          simp only [hx, liftR_pure_bind, hs, map_eq_pure_bind, pure_bind, hk]
      all_goals
        rw [hx]
        simp only [liftR_pure_bind, pure_bind, bind_assoc, Env.hold_none, h]
  case call cv args =>
    cases cv <;> first
      | (simp only [execInst, h]; done)
      | (rw [execInst, execInst]; simp only [h])
  case sliceElemVal sv idx =>
    cases sv <;> first
      | (simp only [execInst, h]; done)
      | (rw [execInst, execInst]; simp only [h])
  all_goals first
    | (simp only [execInst, h, h0]; done)
    | (rw [execInst, execInst]; simp only [h, h0])
    | rfl

/-- A body that starts with a panic: `unreach`, `trap`, or a call to a panic handler. -/
def panicHead : List Inst → Bool
  | ⟨_, _, .unreach⟩ :: _ | ⟨_, _, .trap⟩ :: _ => true
  | ⟨_, _, .call (.func name _ _) _⟩ :: _ => (panicOf? name).isSome
  | _ => false

/-- The body of a safety check: one `cond_br` whose `then` body is one `br` and whose `else` body
starts with a panic. -/
def checkBody : List Inst → Bool
  | [⟨_, _, .condBr _ th el⟩] =>
    (match th.toList with
      | [⟨_, _, .br _ _⟩] => true
      | _ => false) && panicHead el.toList
  | _ => false

/-- A body that starts with a panic is that panic. -/
theorem execBody_panicHead (c : Ctx M) {l : List Inst} (env : Env) (h : panicHead l = true) :
    ∃ e, execBody c l env = liftR (throw e) := by
  rcases l with _ | ⟨⟨id, ty, op⟩, rest⟩
  · simp [panicHead] at h
  · cases op <;> try (simp [panicHead] at h; done)
    case unreach | trap => simp only [execBody, execInst]; exact ⟨_, rfl⟩
    case call cv args =>
      cases cv <;> try (simp [panicHead] at h; done)
      case func name nr sp =>
        simp only [panicHead] at h
        cases he : panicOf? name with
        | none => rw [he] at h; cases h
        | some e => simp only [execBody, execInst, he]; exact ⟨_, rfl⟩

/-- A safety check's body leaves the frame and the memory alone: it reads its condition and
branches or panics. -/
theorem execBody_check [LawfulMonad M] [MonadExceptOf Zig.Error M] [LawfulBody M]
    (c : Ctx M) {l : List Inst} (env : Env) (h : checkBody l = true) :
    Still (execBody c l env) := by
  rcases l with _ | ⟨⟨id, ty, op⟩, _ | ⟨j, rest⟩⟩
  · simp [checkBody] at h
  · cases op <;> try (simp [checkBody] at h; done)
    case condBr cv th el =>
      simp only [checkBody, Bool.and_eq_true] at h
      obtain ⟨hth, hel⟩ := h
      simp only [execBody, execInst]
      refine Still.bind (Still.liftR _) fun w => Still.bind (Still.liftR _) fun bv => ?_
      split
      · rcases hl : th.toList with _ | ⟨⟨bi, bt, bop⟩, _ | ⟨_, _⟩⟩ <;> rw [hl] at hth <;>
          try (simp at hth; done)
        cases bop <;> try (simp at hth; done)
        case br t u =>
          simp only [execBody, execInst]
          exact Still.bind (Still.liftR _) fun _ => Still.pure _
      · obtain ⟨e, he⟩ := execBody_panicHead c env hel
        rw [he]; exact Still.liftR _
  · simp [checkBody] at h

end Exec

end Air2Lean.Sem

namespace Air2Lean.Walk

open Zig hiding Env
open Sem

/-! ## A rewrite of one instruction list, in every body -/

section Rewrite
variable (g : List Inst → List Inst)

mutual

/-- `l` with `g` applied at each of its suffixes, last first, after its nested bodies. -/
def body : List Inst → List Inst
  | [] => []
  | i :: rest => g (inst i :: body rest)
termination_by l => (sizeOf l, 0)

def inst (i : Inst) : Inst :=
  let op := match _h : i.op with
    | .block b => .block (body b.toList).toArray
    | .loop b => .loop (body b.toList).toArray
    | .condBr v t e => .condBr v (body t.toList).toArray (body e.toList).toArray
    | .switchBr v cs e => .switchBr v (cases cs.toList).toArray (body e.toList).toArray
    | .loopSwitchBr v cs e => .loopSwitchBr v (cases cs.toList).toArray (body e.toList).toArray
    | .«try» v b => .«try» v (body b.toList).toArray
    | .tryPtr v b => .tryPtr v (body b.toList).toArray
    | op => op
  { id := i.id, ty := i.ty, op }
termination_by (sizeOf i, 1)
decreasing_by
  all_goals
    obtain ⟨id, ty, op⟩ := i
    simp only at _h
    subst _h
    simp_wf
    try simp only [sizeOf_toList]
    omega

def cases : List SwitchCase → List SwitchCase
  | [] => []
  | sc :: more =>
    { items := sc.items, ranges := sc.ranges, body := (body sc.body.toList).toArray } :: cases more
termination_by cs => (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

/-- `f` after the rewrite (`Func.withBody`: everything but the body reads the same). -/
abbrev func (f : Func) : Func := f.withBody (body g f.body.toList).toArray

end Rewrite

/-! ## The register classification -/

section Reg
variable (g : List Inst → List Inst) (a : InstId)

/-- The rewrite keeps every case's items and ranges. -/
theorem all_cases (P : Array Val → Array (Val × Val) → Bool) (cs : List SwitchCase) :
    ((cases g cs).all fun sc => P sc.items sc.ranges) = cs.all fun sc => P sc.items sc.ranges := by
  induction cs with
  | nil => simp only [cases]
  | cons sc more ih => simp only [cases, List.all_cons, ih]

variable (hg : ∀ l, regBody a (g l) = regBody a l)
include hg

-- `regCases_cases` uses `hg` only through `regBody_body`, which the linter does not follow.
set_option linter.unusedSectionVars false in
mutual

theorem regBody_body : ∀ l, regBody a (body g l) = regBody a l
  | [] => by simp only [body]
  | i :: rest => by
    simp only [body]
    rw [hg]
    simp only [regBody, regInst_inst i, regBody_body rest]
termination_by l => (sizeOf l, 0)

theorem regInst_inst (i : Inst) : regInst a (inst g i) = regInst a i := by
  obtain ⟨id, ty, op⟩ := i
  cases op
  case block b | loop b | «try» _ b =>
    simp only [inst]; unfold regInst; dsimp only
    rw [regBody_body b.toList]; rfl
  case condBr v t e =>
    simp only [inst]; unfold regInst; dsimp only
    rw [regBody_body t.toList, regBody_body e.toList]; rfl
  case switchBr v cs e | loopSwitchBr v cs e =>
    simp only [inst]; unfold regInst; dsimp only
    rw [regCases_cases cs.toList, regBody_body e.toList]
    have h := all_cases g (fun items ranges => items.toList.all (clearOf a ·) &&
      ranges.toList.all fun (l, h) => clearOf a l && clearOf a h) cs.toList
    simp only [regUse]
    exact congrArg (fun z => (clearOf a v && z) && (regCases a cs.toList && regBody a e.toList)) h
  case tryPtr => simp only [inst]; unfold regInst; rfl
  all_goals simp only [inst]
termination_by (sizeOf i, 1)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals omega

theorem regCases_cases : ∀ cs, regCases a (cases g cs) = regCases a cs
  | [] => by simp only [cases]
  | sc :: more => by
    simp only [cases, regCases, regBody_body sc.body.toList, regCases_cases more]
termination_by cs => (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

end Reg

/-! ## The read-only copies -/

/-- Two operations use every local alike, as a read-only copy or a cast of one
(`Sem.copyAlloc`). -/
def SameUse (o o' : Op) : Prop := ∀ a, copyStore a o = copyStore a o' ∧ copyCast a o = copyCast a o' ∧
  otherUse a o = otherUse a o' ∧ readUse a o = readUse a o'

/-- A test of an instruction by its ID, its type and its uses of locals. -/
def UseTest (P : Inst → Bool) : Prop :=
  ∀ i j : Inst, i.id = j.id → i.ty = j.ty → SameUse i.op j.op → P i = P j

theorem sameUse_inst (g : List Inst → List Inst) (i : Inst) : SameUse (inst g i).op i.op := by
  intro a
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [inst] <;> try trivial
  case switchBr v cs e | loopSwitchBr v cs e =>
    have h : regUse a (.switchBr v (cases g cs.toList).toArray (body g e.toList).toArray) =
        regUse a (.switchBr v cs e) := congrArg (clearOf a v && ·)
      (all_cases g (fun items ranges => items.toList.all (clearOf a ·) &&
        ranges.toList.all fun (l, h) => clearOf a l && clearOf a h) cs.toList)
    exact ⟨rfl, rfl, h, h⟩

section Count
variable (g : List Inst → List Inst) (P : Inst → Bool) (hP : UseTest P)
  (hg : ∀ l, cntBody P (g l) = cntBody P l)
include hP hg

-- `cntCases_cases` uses the hypotheses only through `cntBody_body`, which the linter does not follow.
set_option linter.unusedSectionVars false in
mutual

theorem cntBody_body : ∀ l, cntBody P (body g l) = cntBody P l
  | [] => by simp only [body]
  | i :: rest => by
    simp only [body]
    rw [hg]
    simp only [cntBody, cntInst_inst i, cntBody_body rest]
termination_by l => (sizeOf l, 0)

theorem cntInst_inst (i : Inst) : cntInst P (inst g i) = cntInst P i := by
  have hi : P (inst g i) = P i := hP _ _ (by simp only [inst]) (by simp only [inst]) (sameUse_inst g i)
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [inst] at hi ⊢ <;> unfold cntInst <;> simp only [hi]
  case block b | loop b | «try» _ b | tryPtr _ b => exact congrArg _ (cntBody_body b.toList)
  case condBr v t e =>
    exact congrArg _ (congr (congrArg _ (cntBody_body t.toList)) (cntBody_body e.toList))
  case switchBr v cs e | loopSwitchBr v cs e =>
    exact congrArg _ (congr (congrArg _ (cntCases_cases cs.toList)) (cntBody_body e.toList))
termination_by (sizeOf i, 1)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals omega

theorem cntCases_cases : ∀ cs, cntCases P (cases g cs) = cntCases P cs
  | [] => by simp only [cases]
  | sc :: more => by
    simp only [cases, cntCases, cntBody_body sc.body.toList, cntCases_cases more]
termination_by cs => (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

end Count

/-- A rewrite that keeps the count of every test of the uses of locals keeps the read-only
copies. -/
theorem copyAlloc_func (g : List Inst → List Inst) (f : Func)
    (hg : ∀ P, UseTest P → ∀ l, cntBody P (g l) = cntBody P l) (a : InstId) (pt : TyId) :
    copyAlloc (func g f) a pt = copyAlloc f a pt := by
  have h : ∀ P, UseTest P → cntBody P (body g f.body.toList) = cntBody P f.body.toList :=
    fun P hP => cntBody_body g P hP (hg P hP) _
  have h1 := h (fun i => copyStore a i.op) fun _ _ _ _ hu => (hu a).1
  have h2 := h (fun i => !copyUse f a pt i) fun _ _ _ ht hu => by
    simp only [copyUse, (hu a).1, (hu a).2.1, (hu a).2.2.1, ht]
  have h3 : ∀ b, _ := fun b => h (fun j => !readUse b j.op) fun _ _ _ _ hu => by
    simp only [(hu b).2.2.2]
  have h4 := h (fun i => copyCast a i.op && cntBody (fun j => !readUse i.id j.op) f.body.toList != 0)
    fun _ _ hi _ hu => by simp only [(hu a).2.1, hi]
  have hu : (fun i => !copyUse (func g f) a pt i) = fun i => !copyUse f a pt i := rfl
  simp only [func, Func.withBody] at hu
  simp only [copyAlloc_eq, func, Func.withBody, hu, List.toList_toArray, h1, h2, h3, h4]
  rfl

/-! ## The stack blocks -/

section Allocs
variable (g : List Inst → List Inst) (hg : ∀ l, allocsBody (g l) = allocsBody l)
include hg

-- `allocsCases_cases` uses `hg` only through `allocsBody_body`, which the linter does not follow.
set_option linter.unusedSectionVars false in
mutual

/-- A rewrite that keeps every list's `alloc`s and their order keeps the function's. -/
theorem allocsBody_body : ∀ l, allocsBody (body g l) = allocsBody l
  | [] => by simp only [body]
  | i :: rest => by
    simp only [body]
    rw [hg]
    simp only [allocsBody, allocsInst_inst i, allocsBody_body rest]
termination_by l => (sizeOf l, 0)

theorem allocsInst_inst (i : Inst) : allocsInst (inst g i) = allocsInst i := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> simp only [inst] <;> unfold allocsInst <;> simp only
  case block b | loop b | «try» _ b | tryPtr _ b => exact allocsBody_body b.toList
  case condBr v t e => exact congr (congrArg _ (allocsBody_body t.toList)) (allocsBody_body e.toList)
  case switchBr v cs e | loopSwitchBr v cs e =>
    exact congr (congrArg _ (allocsCases_cases cs.toList)) (allocsBody_body e.toList)
termination_by (sizeOf i, 1)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals omega

theorem allocsCases_cases : ∀ cs, allocsCases (cases g cs) = allocsCases cs
  | [] => by simp only [cases]
  | sc :: more => by
    simp only [cases, allocsCases, allocsBody_body sc.body.toList, allocsCases_cases more]
termination_by cs => (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

end Allocs

/-! ## The instructions that a body runs

The walk carries two kinds of facts about the instructions that a body runs, nested bodies
included: that an `alloc` keeps its register classification (`keeps`; a rewrite that drops an
instruction can drop the use that kept an `alloc` in the memory, `Sem.regAlloc`), and that a
binding keeps an invariant of the environment (`execFunc_walk_inv`). Both are a test of each
instruction (`everyBody`, `Air2Lean/SemView.lean`). -/

section Every
variable (P Q R : Inst → Bool) (hR : ∀ i, P i = true → Q i = true → R i = true)
include hR

-- `everyCases_both` uses `hR` only through `everyBody_both`, which the linter does not follow.
set_option linter.unusedSectionVars false in
mutual

/-- Two tests of every instruction give every test that follows from both. -/
theorem everyBody_both : ∀ l, everyBody P l = true → everyBody Q l = true → everyBody R l = true
  | [] => fun _ _ => by simp only [everyBody]
  | i :: rest => fun hp hq => by
    simp only [everyBody, Bool.and_eq_true] at hp hq ⊢
    exact ⟨everyInst_both i hp.1 hq.1, everyBody_both rest hp.2 hq.2⟩
termination_by l => (sizeOf l, 0)

theorem everyInst_both (i : Inst) :
    everyInst P i = true → everyInst Q i = true → everyInst R i = true := by
  obtain ⟨id, ty, op⟩ := i
  cases op
  case block b | loop b | «try» _ b | tryPtr _ b =>
    intro hp hq
    unfold everyInst at hp hq ⊢
    simp only [Bool.and_eq_true] at hp hq ⊢
    exact ⟨hR _ hp.1 hq.1, everyBody_both b.toList hp.2 hq.2⟩
  case condBr v t e =>
    intro hp hq
    unfold everyInst at hp hq ⊢
    simp only [Bool.and_eq_true] at hp hq ⊢
    exact ⟨hR _ hp.1 hq.1, everyBody_both t.toList hp.2.1 hq.2.1,
      everyBody_both e.toList hp.2.2 hq.2.2⟩
  case switchBr v cs e | loopSwitchBr v cs e =>
    intro hp hq
    unfold everyInst at hp hq ⊢
    simp only [Bool.and_eq_true] at hp hq ⊢
    exact ⟨hR _ hp.1 hq.1, everyCases_both cs.toList hp.2.1 hq.2.1,
      everyBody_both e.toList hp.2.2 hq.2.2⟩
  all_goals
    intro hp hq
    unfold everyInst at hp hq ⊢
    simp only [Bool.and_true] at hp hq ⊢
    exact hR _ hp hq
termination_by (sizeOf i, 1)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals omega

theorem everyCases_both : ∀ cs, everyCases P cs = true → everyCases Q cs = true →
    everyCases R cs = true
  | [] => fun _ _ => by simp only [everyCases]
  | sc :: more => fun hp hq => by
    simp only [everyCases, Bool.and_eq_true] at hp hq ⊢
    exact ⟨everyBody_both sc.body.toList hp.1 hq.1, everyCases_both more hp.2 hq.2⟩
termination_by cs => (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

end Every

section All
variable (P : Inst → Bool) (hP : ∀ i, P i = true)
include hP

-- `everyCases_of_all` uses `hP` only through `everyBody_of_all`, which the linter does not
-- follow.
set_option linter.unusedSectionVars false in
mutual

/-- A test that holds of every instruction holds of every instruction of a body. -/
theorem everyBody_of_all : ∀ l, everyBody P l = true
  | [] => by simp only [everyBody]
  | i :: rest => by
    simp only [everyBody, everyInst_of_all i, everyBody_of_all rest, Bool.and_self]
termination_by l => (sizeOf l, 0)

theorem everyInst_of_all (i : Inst) : everyInst P i = true := by
  obtain ⟨id, ty, op⟩ := i
  cases op
  case block b | loop b | «try» _ b | tryPtr _ b =>
    unfold everyInst
    simp only [hP, Bool.true_and]
    exact everyBody_of_all b.toList
  case condBr v t e =>
    unfold everyInst
    simp only [hP, everyBody_of_all t.toList, everyBody_of_all e.toList, Bool.and_self]
  case switchBr v cs e | loopSwitchBr v cs e =>
    unfold everyInst
    simp only [hP, everyCases_of_all cs.toList, everyBody_of_all e.toList, Bool.and_self]
  all_goals unfold everyInst; simp only [hP, Bool.and_true]
termination_by (sizeOf i, 1)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals omega

theorem everyCases_of_all : ∀ cs, everyCases P cs = true
  | [] => by simp only [everyCases]
  | sc :: more => by
    simp only [everyCases, everyBody_of_all sc.body.toList, everyCases_of_all more,
      Bool.and_self]
termination_by cs => (sizeOf cs, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

end All

/-- `i` is no `alloc`, or `P` holds of its ID and type. -/
def allocAt (P : InstId → TyId → Bool) (i : Inst) : Bool :=
  match i.op with
  | .alloc => P i.id i.ty
  | _ => true

/-- What a list rewrite of `f` has to keep: each `alloc` of `f` is a register local of the
function after exactly when it is one of `f`, and so for a read-only copy; and the function after has
the stack blocks of `f`, in the same order. A rewrite that only moves instructions keeps every
list's classification (`keeps_of_reg`); one that drops instructions is checked. -/
def keeps (g : List Inst → List Inst) (f : Func) : Bool :=
  -- The two bodies, once: not once for each `alloc`.
  let before := f.body.toList
  let after := body g before
  let f' := f.withBody after.toArray
  everyBody (allocAt fun a t => regBody a after == regBody a before &&
    copyAlloc f' a t == copyAlloc f a t) before && slotsOf f' == slotsOf f

theorem keeps_of_reg (g : List Inst → List Inst) (f : Func)
    (hreg : ∀ a l, regBody a (g l) = regBody a l)
    (hcnt : ∀ P, UseTest P → ∀ l, cntBody P (g l) = cntBody P l)
    (hall : ∀ l, allocsBody (g l) = allocsBody l) : keeps g f = true :=
  (Bool.and_eq_true _ _).mpr ⟨everyBody_of_all _ (fun i => by
    unfold allocAt
    split
    · exact (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr (regBody_body g i.id (hreg i.id) f.body.toList),
        beq_iff_eq.mpr (copyAlloc_func g f hcnt i.id i.ty)⟩
    · rfl) _, beq_iff_eq.mpr (by
      simp only [slotsOf, show (f.withBody (body g f.body.toList).toArray).body.toList =
        body g f.body.toList from rfl, allocsBody_body g hall]
      exact congrArg (List.filterMap · _) (funext fun i =>
        slotOf_withBody f _ (regBody_body g i.id (hreg i.id) f.body.toList) (copyAlloc_func g f hcnt i.id i.ty)))⟩

/-! ## The simulation -/

section Sim
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]
variable {r : Rel} (c : Ctx M) (b : Array Inst) (g : List Inst → List Inst) (I : Env → Prop)
  (Q : Inst → Bool)

/-- `c` running the body `b`. -/
abbrev wctx : Ctx M := { c with func := c.func.withBody b }

/-- **The walk**: a body before and after a list rewrite that is in the relation `r` (`=`, `⊑`
or `≼`) on every list in every environment of the invariant `I`, where every instruction of the
body (`Q`) keeps `I` in its binding and, if it is an `alloc`, its register classification. -/
theorem execBody_walk
    (hg : ∀ l env, I env → Rl r (execBody (wctx c b) l env) (execBody (wctx c b) (g l) env))
    (hset : ∀ i env v, Q i = true → I env → I (env.set i.id i.ty v))
    (hhold : ∀ env p held, I env → I (env.hold p held))
    (hreg : ∀ i, Q i = true → i.op = .alloc →
      regAlloc (c.func.withBody b) i.id = regAlloc c.func i.id ∧
        copyAlloc (c.func.withBody b) i.id i.ty = copyAlloc c.func i.id i.ty) :
    ∀ l env, I env → everyBody Q l = true →
      Rl r (execBody c l env) (execBody (wctx c b) (body g l) env) := by
  apply execBody.induct c
    (motive1 := fun l env => I env → everyBody Q l = true →
      Rl r (execBody c l env) (execBody (wctx c b) (body g l) env))
    (motive2 := fun i rest env => I env → everyInst Q i = true → everyBody Q rest = true →
      Rl r (execInst c i rest env) (execInst (wctx c b) (inst g i) (body g rest) env))
    (motive3 := fun x cs el env => I env → everyCases Q cs = true →
      everyBody Q el.toList = true →
      Rl r (execSwitch c x cs el env)
        (execSwitch (wctx c b) x (cases g cs) (body g el.toList).toArray env))
    (motive4 := fun id bd env => I env → everyBody Q bd.toList = true →
      Rl r (execLoop c id bd env) (execLoop (wctx c b) id (body g bd.toList).toArray env))
    (motive5 := fun id cs el env => I env → everyCases Q cs.toList = true →
      everyBody Q el.toList = true →
      Rl r (execDispatch c id cs el env)
        (execDispatch (wctx c b) id (cases g cs.toList).toArray (body g el.toList).toArray env))
  case case1 => intro env _ _; simp only [body, execBody]; exact Rl.refl _
  case case2 =>
    intro i rest env ih hI hl
    simp only [everyBody, Bool.and_eq_true] at hl
    simp only [body, execBody]
    refine Rl.trans ?_ (hg _ env hI)
    simp only [execBody]
    exact ih hI hl.1 hl.2
  case case31 =>
    intro x el env ih hI _ hel
    simp only [cases, execSwitch]
    exact ih hI hel
  case case32 =>
    intro x sc more el env ihb ihm hI hcs hel
    simp only [everyCases, Bool.and_eq_true] at hcs
    simp only [cases, execSwitch, wctx, caseHit_withBody]
    exact Rl.bind_right fun hit => Rl.ite (ihb hI hcs.1) (ihm hI hcs.2 hel)
  case case33 =>
    intro id bd env ih hI hbd
    simp only [execLoop]
    exact Rl.loop _ (Rl.iteration c (wctx c b) rfl rfl (ih hI hbd))
  case case34 =>
    intro id cs el env ih hI hcs hel
    simp only [execDispatch]
    refine Rl.loop _ (Rl.iteration c (wctx c b) rfl rfl (Rl.bind_right fun fr => ?_))
    cases fr.cells id with
    | none => exact Rl.refl _
    | some x => exact ih x hI hcs hel
  case case28 =>
    intro i rest env v cs el hop ih hI hi _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [everyInst, Bool.and_eq_true] at hi
    simp only [inst, execInst, wctx, selectorOf_withBody]
    exact Rl.bind_right fun _ => Rl.bind_right fun _ => ih hI hi.2.1 hi.2.2
  case case29 =>
    intro i rest env t v hop _ _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [inst, execInst, wctx, selectorOf_withBody]
    exact Rl.refl _
  case case3 =>
    intro i rest env index hop v hv ih hI hi hrest
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [inst, execInst, wctx, hv]
    exact ih (hset _ env v (everyInst_self hi) hI) hrest
  case case4 =>
    intro i rest env index hop hv _ _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [inst, execInst, wctx, hv]
    exact Rl.refl _
  case case5 =>
    intro i rest env bd hop ihb ihr hI hi hrest
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [everyInst, Bool.and_eq_true] at hi
    simp only [inst, execInst]
    refine Rl.bind (ihb hI hi.2) fun e => ?_
    cases e with
    | br t v =>
      by_cases ht : t = id
      · subst ht
        simp only [↓reduceIte]
        exact ihr _ _ rfl (hset ⟨t, ty, .block bd⟩ env v hi.1 hI) hrest
      · simp only [ht, ↓reduceIte]
        exact Rl.refl _
    | rep t => exact Rl.refl _
    | ret v => exact Rl.refl _
  case case6 =>
    intro i rest env bd hop ih hI hi _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [everyInst, Bool.and_eq_true] at hi
    simp only [inst, execInst]
    exact ih hI hi.2
  case case7 =>
    intro i rest env t v hop _ _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [inst, execInst, wctx, operand_withBody]
    exact Rl.refl _
  case case8 | case10 | case11 =>
    intro i rest env; intros
    obtain ⟨id, ty, op⟩ := i; simp only at *; subst_vars
    simp only [inst, execInst]
    exact Rl.refl _
  case case9 =>
    intro i rest env v hop _ _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [inst, execInst, wctx, operand_withBody]
    exact Rl.refl _
  case case12 =>
    intro i rest env cv th el hop iht ihe hI hi _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [everyInst, Bool.and_eq_true] at hi
    simp only [inst, execInst, wctx, operand_withBody]
    exact Rl.bind_right fun w => Rl.bind_right fun bv =>
      Rl.ite (iht hI hi.2.1) (ihe hI hi.2.2)
  case case13 =>
    intro i rest env v cs el hop ih hI hi _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [everyInst, Bool.and_eq_true] at hi
    simp only [inst, execInst, wctx, selectorOf_withBody]
    exact Rl.bind_right fun x => ih x hI hi.2.1 hi.2.2
  case case14 =>
    intro i rest env hop hr ih hI hi hrest
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hr
    have hq := everyInst_self hi
    have hra : regAlloc (c.func.withBody b) id = regAlloc c.func id := (hreg _ hq rfl).1
    simp only [inst, execInst, wctx, hra, hr, ↓reduceIte]
    exact Rl.bind_right fun _ => ih (hset _ env (.cell id) hq hI) hrest
  case case15 =>
    intro i rest env hop hr v hv ih hI hi hrest
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hr hv
    have hq := everyInst_self hi
    have hra : regAlloc (c.func.withBody b) id = regAlloc c.func id := (hreg _ hq rfl).1
    simp only [inst, execInst, wctx, hra, hr, Bool.false_eq_true, ↓reduceIte,
      allocVal?_withBody b c (i := ⟨id, ty, .alloc⟩) (hreg _ hq rfl).2, hv]
    exact ih (hset _ env v hq hI) hrest
  case case16 =>
    intro i rest env hop hr hv _ hi _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only at hr hv
    have hq := everyInst_self hi
    have hra : regAlloc (c.func.withBody b) id = regAlloc c.func id := (hreg _ hq rfl).1
    simp only [inst, execInst, wctx, hra, hr, Bool.false_eq_true, ↓reduceIte,
      allocVal?_withBody b c (i := ⟨id, ty, .alloc⟩) (hreg _ hq rfl).2, hv]
    exact Rl.refl _
  case case17 =>
    intro i rest env p hop ih hI hi hrest
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hq := everyInst_self hi
    simp only [inst, execInst, wctx, operand_withBody, evalMem_withBody, tyOf_withBody]
    exact Rl.bind_right fun v => ih v (hset _ env v hq hI) hrest
  case case18 =>
    intro i rest env p v hop ih hI hi hrest
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hq := everyInst_self hi
    simp only [inst, execInst, wctx, operand_withBody, evalMem_withBody, cellVal_withBody,
      refStore_withBody]
    exact Rl.bind_right fun held => ih held (hset _ _ .void hq (hhold env p held hI)) hrest
  case case19 =>
    intro i rest env name nr sp args hop e he _ _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [inst, execInst, he]
    exact Rl.refl _
  case case20 =>
    intro i rest env name nr sp args hop hn ih hI hi hrest
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hq := everyInst_self hi
    simp only [inst, execInst, wctx, hn]
    exact Rl.bind_right fun v => ih v (hset _ env v hq hI) hrest
  case case21 =>
    intro i rest env n hop ih hI _ hrest
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [inst, execInst]
    exact ih hI hrest
  case case22 =>
    intro i rest env n v hop ih hI _ hrest
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [inst, execInst]
    exact ih hI hrest
  case case23 =>
    intro i rest env v eb hop ihr ihe hI hi hrest
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [everyInst, Bool.and_eq_true] at hi
    simp only [inst, execInst, wctx, errUnionOperand_withBody]
    refine Rl.bind_right fun w => ?_
    cases w
    case errOk x => exact ihr x (hset _ env x hi.1 hI) hrest
    case errErr n => exact ihe hI hi.2
    all_goals exact Rl.refl _
  case case24 =>
    intro i rest env k idx hop items hv ih hI hi hrest
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hq := everyInst_self hi
    simp only [inst, execInst, wctx, hv, sliceOperand_withBody, indexOperand_withBody,
      itemLayout_withBody]
    refine Rl.bind_right fun sa => Rl.bind_right fun j => ?_
    cases hL : itemLayout c.func ty sa.2 with
    | none => exact Rl.refl _
    | some lay => exact Rl.bind_right fun v => ih v (hset _ env v hq hI) hrest
  case case25 =>
    intro i rest env k idx hop hv ih hI hi hrest
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    have hq := everyInst_self hi
    simp only [inst, execInst, wctx, hv, evalMem_withBody]
    exact Rl.bind_right fun v => ih v (hset _ env v hq hI) hrest
  case case26 =>
    intro i rest env p hop _ _ _
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [inst, execInst, wctx, retLoadVal_withBody]
    exact Rl.refl _
  case case27 =>
    intro i rest env p eb hop ihr ihe hI hi hrest
    obtain ⟨id, ty, op⟩ := i; simp only at hop; subst hop
    simp only [everyInst, Bool.and_eq_true] at hi
    simp only [inst, execInst, wctx, evalMem_withBody]
    refine Rl.bind (Rl.refl _) fun w => ?_
    cases w
    case errOk x => exact ihr x (hset _ env x hi.1 hI) hrest
    case errErr n => exact ihe hI hi.2
    all_goals exact Rl.refl _
  case case30 =>
    intro i rest env h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 ih hI hi
      hrest
    obtain ⟨id, ty, op⟩ := i
    have hq := everyInst_self hi
    cases op
    case call cv args =>
      cases cv <;> first
        | exact (h14 _ _ _ _ rfl).elim
        | (simp only [inst, execInst, wctx, evalStep_withBody]
           exact Rl.bind_right fun v => ih v (hset _ env v hq hI) hrest)
    case sliceElemVal sv idx =>
      cases sv <;> first
        | exact (h18 _ _ rfl).elim
        | (simp only [inst, execInst, wctx, evalStep_withBody]
           exact Rl.bind_right fun v => ih v (hset _ env v hq hI) hrest)
    all_goals first
      | exact (h1 _ rfl).elim | exact (h2 _ rfl).elim | exact (h3 _ rfl).elim
      | exact (h4 _ _ rfl).elim | exact (h5 _ rfl).elim | exact (h6 _ rfl).elim | exact (h7 rfl).elim
      | exact (h8 rfl).elim | exact (h9 _ _ _ rfl).elim | exact (h10 _ _ _ rfl).elim
      | exact (h11 rfl).elim | exact (h12 _ rfl).elim | exact (h13 _ _ rfl).elim
      | exact (h15 _ rfl).elim | exact (h16 _ _ rfl).elim | exact (h17 _ _ rfl).elim
      | exact (h19 _ rfl).elim | exact (h20 _ _ rfl).elim | exact (h21 _ _ _ rfl).elim
      | exact (h22 _ _ rfl).elim
      | (simp only [inst, execInst, wctx, evalStep_withBody]
         exact Rl.bind_right fun v => ih v (hset _ env v hq hI) hrest)

end Sim

section Lift
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]

/-- **A list rewrite that is in a relation on every list of an invariant is in it on every
function**: for every relation `r` (`=`, `⊑` or `≼`), every function `f`, every invariant `I` of
the environment that holds of the empty one and that every binding of an instruction of `f` (`P`, a
test of every instruction of `f`) and every store to a read-only copy (`Env.hold`) keep, and every rewrite `g` of an instruction list that is in
`r` on every list, in every environment of `I` and every context that runs `f` with some body
(the rewrite may read `f`'s types), and that keeps the register classification of `f`'s `alloc`s
(`keeps`), every argument list, memory and oracle: the function before is in `r` to the function
with `g` applied at every suffix of every body. -/
theorem execFunc_walk_inv {r : Rel} (g : List Inst → List Inst) (f : Func) (I : Env → Prop)
    (P : Inst → Bool) (h0 : I fun _ => none)
    (hset : ∀ i env v, P i = true → I env → I (env.set i.id i.ty v))
    (hhold : ∀ env p held, I env → I (env.hold p held))
    (hP : everyBody P f.body.toList = true)
    (hg : ∀ (c : Ctx M), (∃ b, c.func = f.withBody b) → ∀ l env, I env →
      Rl r (execBody c l env) (execBody c (g l) env))
    (hreg : keeps g f = true)
    (prog : Prog) (o : Oracle M) (args : List Value) :
    RlM r (execFunc prog o f args) (execFunc prog o (func g f) args) := by
  let K := allocAt fun a t => regBody a (body g f.body.toList) == regBody a f.body.toList &&
    copyAlloc (func g f) a t == copyAlloc f a t
  obtain ⟨hreg, hslots⟩ := (Bool.and_eq_true _ _).mp hreg
  have hs := fun slots => (execBody_walk ⟨prog, f, args, o, fun _ => none, slots⟩ (body g f.body.toList).toArray g I
    (fun i => K i && P i) (hg _ ⟨_, rfl⟩)
    (fun i env v h hI => hset i env v ((Bool.and_eq_true _ _).mp h).2 hI) hhold
    (fun i h ha => by
      have hk := ((Bool.and_eq_true _ _).mp h).1
      simp only [K, allocAt, ha, Bool.and_eq_true] at hk
      exact ⟨beq_iff_eq.mp hk.1, beq_iff_eq.mp hk.2⟩)
    f.body.toList (fun _ => none) h0
    (everyBody_both K P _ (fun _ hk hp => by simp only [hk, hp, Bool.and_self]) _ hreg hP)).run {}
  exact execFunc_of_body prog o f _ args (beq_iff_eq.mp hslots) hs

/-- **A list rewrite that is in a relation on every list is in it on every function**:
`execFunc_walk_inv` for the trivial invariant (the rewrite in `r` in every environment). -/
theorem execFunc_walk {r : Rel} (g : List Inst → List Inst) (f : Func)
    (hg : ∀ (c : Ctx M), (∃ b, c.func = f.withBody b) → ∀ l env,
      Rl r (execBody c l env) (execBody c (g l) env))
    (hreg : keeps g f = true)
    (prog : Prog) (o : Oracle M) (args : List Value) :
    RlM r (execFunc prog o f args) (execFunc prog o (func g f) args) :=
  execFunc_walk_inv g f (fun _ => True) (fun _ => true) trivial (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial)
    (everyBody_of_all _ (fun _ => rfl) _) (fun c hc l env _ => hg c hc l env) hreg prog o args

end Lift

end Air2Lean.Walk

namespace Air2Lean.Sink

open Zig hiding Env
open Sem

/-! ## Moving a pointer formation later -/

/-- An operation that a pointer formation may be moved past: debug information, a safety check,
a quiet operation. -/
def passOp : Op → Bool
  | .line _ | .dbg .. => true
  | .block b => checkBody b.toList
  | op => quiet op

/-- An instruction of type `ty` in `f` that makes a pointer, which may be moved: a pointer formation
or a pointer cast. -/
def makesPtr (f : Func) (ty : TyId) (op : Op) : Bool := formation op || ptrCast f ty op

/-- Making a pointer is silent: stuck, illegal, or a value with the memory unchanged. -/
theorem evalMem_makesPtr (f : Func) (env : Env) (id : InstId) (ty : TyId) {op : Op}
    (h : makesPtr f ty op = true) : Silent (evalMem f env ⟨id, ty, op⟩) := by
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact evalMem_silent f env id ty h
  · exact evalMem_ptrCast_silent f env id ty h

/-- An instruction that makes a pointer runs by `execInst`'s last arm. -/
theorem execInst_makesPtr {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M]
    [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt]
    [LawfulBody M]
    (c : Ctx M) (id : InstId) {f : Func} (ty : TyId) {op : Op} (rest : List Inst)
    (env : Env) (h : makesPtr f ty op = true) :
    execInst c ⟨id, ty, op⟩ rest env =
      liftMem (evalMem c.func env ⟨id, ty, op⟩) >>= fun v => execBody c rest (env.set id ty v) := by
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact execInst_quiet c id ty rest env (quiet_of_formation h)
  · cases op <;> first
      | (simp [ptrCast] at h; done)
      | (rw [execInst] <;> rfl)

/-- The instruction `x` with the operation `xop` may be moved past `j`: `j` does not name `x`,
is not `x`, does not bind an operand of `xop`, and leaves the frame and the memory alone. -/
def passable (x : InstId) (xop : Op) (j : Inst) : Bool :=
  -- The walk of `j`'s nested bodies comes last.
  passOp j.op && j.id != x && freeOp j.id xop && freeInst x j

/-- The head of `l`, if it is in `S` and makes a pointer in `f`, moved past the longest prefix of the
rest that it may pass. -/
def sinkHead (f : Func) (S : InstId → Bool) : List Inst → List Inst
  | [] => []
  | i :: r =>
    if S i.id && makesPtr f i.ty i.op then
      r.takeWhile (passable i.id i.op) ++ i :: r.dropWhile (passable i.id i.op)
    else i :: r

/-- `f` with each pointer formation and pointer cast in `S` moved later (`sinkHead`), in every body. -/
abbrev sinkFunc (S : InstId → Bool) (f : Func) : Func := Walk.func (sinkHead f S) f

theorem passOp_cases {op : Op} (h : passOp op = true) :
    (∃ n, op = .line n) ∨ (∃ n v, op = .dbg n v) ∨
      (∃ b, op = .block b ∧ checkBody b.toList = true) ∨ quiet op = true := by
  cases op
  case line n => exact .inl ⟨n, rfl⟩
  case dbg n v => exact .inr (.inl ⟨n, v, rfl⟩)
  case block b => exact .inr (.inr (.inl ⟨b, rfl, h⟩))
  all_goals exact .inr (.inr (.inr h))

theorem set_comm (env : Env) {x j : InstId} (h : ¬j = x) (tx tj : TyId) (v w : Value) :
    (env.set x tx v).set j tj w = (env.set j tj w).set x tx v := by
  funext d
  simp only [Env.set]
  by_cases h1 : d = j
  · subst h1
    simp only [↓reduceIte, h]
  · simp only [h1, ↓reduceIte]

section Run
variable {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M] [∀ α, Lean.Order.CCPO (M α)]
  [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt] [LawfulBody M]

/-- The formation `x`, with the value `v` on the memory `m`, after the instructions `B` that it
may pass: the body that ran it first has the outcome of the body that runs it after `B`. -/
theorem execBody_sink_at (c : Ctx M) (x : InstId) (tx : TyId) {xop : Op} {f : Func}
    (hx : makesPtr f tx xop = true) (R : List Inst) : ∀ (B : List Inst), (∀ j ∈ B, passable x xop j = true) →
    ∀ (env : Env) (fr : Frame) (m : Zig.Mem) (v : Value),
      ((evalMem c.func env ⟨x, tx, xop⟩).run m).run = some (.ok (v, m)) →
      UbM (startAt m ((execBody c (B ++ R) (env.set x tx v)).run fr))
        (startAt m ((execBody c (B ++ ⟨x, tx, xop⟩ :: R) env).run fr)) := by
  intro B
  induction B with
  | nil =>
    intro _ env fr m v hv
    simp only [List.nil_append, execBody]
    rw [execInst_makesPtr c x tx R env hx, liftMem_bind_run, startAt_mem, hv]
    exact UbM.refl _
  | cons j B ih =>
    intro hB env fr m v hv
    have hj := hB j (List.mem_cons_self ..)
    have hB' : ∀ j' ∈ B, passable x xop j' = true := fun j' h' => hB j' (List.mem_cons_of_mem _ h')
    obtain ⟨jid, jty, jop⟩ := j
    simp only [passable, Bool.and_eq_true, bne_iff_ne, ne_eq] at hj
    obtain ⟨⟨⟨hpass, hne⟩, hxfree⟩, hfree⟩ := hj
    have hset : ∀ w, ((evalMem c.func (env.set jid jty w) ⟨x, tx, xop⟩).run m).run =
        some (.ok (v, m)) := fun w => by
      rw [evalMem_off (EnvOff.unset jid env jty w) c.func ⟨x, tx, xop⟩ hxfree]; exact hv
    simp only [List.cons_append, execBody]
    rcases passOp_cases hpass with ⟨n, rfl⟩ | ⟨n, dv, rfl⟩ | ⟨bd, rfl, hck⟩ | hq
    · simp only [execInst]
      exact ih hB' env fr m v hv
    · simp only [execInst]
      exact ih hB' env fr m v hv
    · have hfb : freeBody x bd.toList = true := by
        unfold freeInst at hfree
        simp only [Bool.and_eq_true] at hfree
        exact hfree.2
      simp only [execInst]
      rw [execBody_off c x _ _ _ (EnvOff.unset x env tx v) hfb]
      refine Still.step (execBody_check c env hck) fr m fun e => ?_
      cases e with
      | br t u =>
        by_cases ht : t = jid
        · subst ht
          simp only [↓reduceIte]
          rw [set_comm env hne]
          exact ih hB' _ fr m v (hset u)
        · simp only [ht, ↓reduceIte]
          exact UbM.refl _
      | rep t => exact UbM.refl _
      | ret u => exact UbM.refl _
    · rw [execInst_quiet c jid jty _ _ hq, execInst_quiet c jid jty _ _ hq,
        evalMem_off (EnvOff.unset x env tx v) c.func ⟨jid, jty, jop⟩ (freeInst_op hfree)]
      refine Still.step (Still.liftMem (evalMem_still c.func env jid jty hq)) fr m fun w => ?_
      rw [set_comm env hne]
      exact ih hB' _ fr m v (hset w)

/-- **Moving a pointer formation past instructions that leave the state alone**: the list before
is stuck, illegal, or has the outcome of the list after, in every context and environment. -/
theorem execBody_sinkHead (f : Func) (S : InstId → Bool) (c : Ctx M) (hc : ∃ b, c.func = f.withBody b)
    (l : List Inst) (env : Env) : Ub (execBody c l env) (execBody c (sinkHead f S l) env) := by
  rcases l with _ | ⟨⟨x, tx, xop⟩, r⟩
  · exact Ub.refl _
  · simp only [sinkHead]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      have hr : r.takeWhile (passable x xop) ++ r.dropWhile (passable x xop) = r := by simp
      refine fun fr => UbM.ext_startAt fun m => ?_
      rw [show execBody c (⟨x, tx, xop⟩ :: r) env = execBody c (⟨x, tx, xop⟩ ::
        (r.takeWhile (passable x xop) ++ r.dropWhile (passable x xop))) env from by rw [hr]]
      simp only [execBody]
      rw [execInst_makesPtr c x tx _ env h.2]
      have hx : makesPtr c.func tx xop = true := by obtain ⟨b, hb⟩ := hc; rw [hb]; exact h.2
      exact ub_silent_at (evalMem_makesPtr c.func env x tx hx) fr m fun v hv =>
        execBody_sink_at c x tx h.2 _ _ (List.all_eq_true.mp List.all_takeWhile) env fr m v hv
    · exact Ub.refl _

end Run

theorem regBody_append (a : InstId) (l₁ l₂ : List Inst) :
    regBody a (l₁ ++ l₂) = (regBody a l₁ && regBody a l₂) := by
  induction l₁ with
  | nil => simp only [List.nil_append, regBody, Bool.true_and]
  | cons i l ih => simp only [List.cons_append, regBody, ih, Bool.and_assoc]

/-- Moving an instruction keeps the list's register classification. -/
theorem regBody_sinkHead (f : Func) (S : InstId → Bool) (a : InstId) (l : List Inst) :
    regBody a (sinkHead f S l) = regBody a l := by
  rcases l with _ | ⟨i, r⟩
  · rfl
  · simp only [sinkHead]
    split
    · have hr : regBody a r = (regBody a (r.takeWhile (passable i.id i.op)) &&
          regBody a (r.dropWhile (passable i.id i.op))) := by
        rw [← regBody_append]; simp
      simp only [regBody_append, regBody, hr]
      exact Bool.and_left_comm ..
    · rfl

theorem cntBody_append (P : Inst → Bool) (l₁ l₂ : List Inst) :
    cntBody P (l₁ ++ l₂) = cntBody P l₁ + cntBody P l₂ := by
  induction l₁ with
  | nil => simp only [List.nil_append, cntBody, Nat.zero_add]
  | cons i l ih => simp only [List.cons_append, cntBody, ih, Nat.add_assoc]

/-- Moving an instruction keeps every count. -/
theorem cntBody_sinkHead (f : Func) (S : InstId → Bool) (P : Inst → Bool) (l : List Inst) :
    cntBody P (sinkHead f S l) = cntBody P l := by
  rcases l with _ | ⟨i, r⟩
  · rfl
  · simp only [sinkHead]
    split
    · have hr : cntBody P r = cntBody P (r.takeWhile (passable i.id i.op)) +
          cntBody P (r.dropWhile (passable i.id i.op)) := by
        rw [← cntBody_append]; simp
      simp only [cntBody_append, cntBody, hr]
      omega
    · rfl

theorem allocsBody_append (l₁ l₂ : List Inst) :
    allocsBody (l₁ ++ l₂) = allocsBody l₁ ++ allocsBody l₂ := by
  induction l₁ with
  | nil => simp only [List.nil_append, allocsBody]
  | cons i l ih => simp only [List.cons_append, allocsBody, ih, List.append_assoc]

/-- An instruction that makes a pointer has no `alloc`. -/
theorem allocsInst_makesPtr {f : Func} {i : Inst} (h : makesPtr f i.ty i.op = true) : allocsInst i = [] := by
  obtain ⟨id, ty, op⟩ := i
  unfold allocsInst
  cases op <;> first | rfl | simp [makesPtr, formation, ptrCast] at h

/-- Moving an instruction that makes a pointer keeps the `alloc`s and their order. -/
theorem allocsBody_sinkHead (f : Func) (S : InstId → Bool) (l : List Inst) :
    allocsBody (sinkHead f S l) = allocsBody l := by
  rcases l with _ | ⟨i, r⟩
  · rfl
  · simp only [sinkHead]
    split
    · rename_i h
      have hr : allocsBody r = allocsBody (r.takeWhile (passable i.id i.op)) ++
          allocsBody (r.dropWhile (passable i.id i.op)) := by
        rw [← allocsBody_append]; simp
      simp only [allocsBody_append, allocsBody, allocsInst_makesPtr ((Bool.and_eq_true _ _).mp h).2,
        List.nil_append, hr]
    · rfl

/-- **Moving pointer formations and casts past safety checks refines a function's execution up to
illegal behaviour before** (V02, Canon `sinkPastChecks`): for every function, every set `S` of
instruction IDs, every argument list, the full memory and every oracle, the function before is
stuck, illegal, or has the outcome of the function in which each pointer formation and pointer cast
in `S` is moved past the instructions after it that it may pass (`sinkFunc`). It is no refinement in
`⊑`: the function before forms the pointer first, which is illegal for a base outside its block,
where the function after panics at the check. -/
theorem execFunc_sink {M : Type → Type} {Tgt : Type} [Monad M] [LawfulMonad M]
    [∀ α, Lean.Order.CCPO (M α)] [Lean.Order.MonoBind M] [MonadExceptOf Zig.Error M] [BodyMonad M Tgt]
    [LawfulBody M] (S : InstId → Bool) (prog : Prog) (o : Oracle M) (f : Func)
    (args : List Value) : UbM (execFunc prog o f args) (execFunc prog o (sinkFunc S f) args) :=
  Walk.execFunc_walk (r := .ub) (sinkHead f S) f (execBody_sinkHead f S)
    (Walk.keeps_of_reg _ f (regBody_sinkHead f S) (fun P _ => cntBody_sinkHead f S P)
      (allocsBody_sinkHead f S)) prog o args

/-- Where the function before the move returns or panics on the memory `m` otherwise than by
illegal behaviour, the function after has the same outcome. -/
theorem execFunc_sink_eq (S : InstId → Bool) (prog : Prog) (o : Oracle) (f : Func)
    (args : List Value) (m : Zig.Mem) (hs : ((execFunc prog o f args).run m).run ≠ none)
    (hi : ((execFunc prog o f args).run m).run ≠ some (.error .illegal)) :
    ((execFunc prog o (sinkFunc S f) args).run m).run = ((execFunc prog o f args).run m).run := by
  rcases ubM_memM.mp (execFunc_sink S prog o f args) m with h | h | h
  · exact absurd h hs
  · exact absurd h hi
  · exact h.symm

end Air2Lean.Sink
