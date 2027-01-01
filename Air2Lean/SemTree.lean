import Air2Lean.SemUb
import Air2Lean.SemGlobals
import Air2Lean.CertAnswers

/-!
# The semantics of concurrent AIR functions

`Sem.execFunc` runs a function in the monad `M` of its body (`Sem.BodyMonad`). This file is the
program semantics of the functions in `Zig.ConcM`, the monad of the generated concurrent
functions: a run is a tree that stops at each sync op (`ZigLean/Conc/Basic.lean`), and what other
threads do between two stops is the scheduler's part (`Sched.run`), outside both sides of a
certificate. So a certificate of a concurrent function is an equation of trees
(`docs/air-semantics.md` §Concurrent functions): for every scheduler, every memory at each stop and
every choice of the oracle, the AIR's run and the generated function's are the same.
`Sched.soloRun` and `CTriple` are functions of the tree, so each statement about one side is a
statement about the other.

A spawn holds its child as data (`SpawnTargets`). What the child runs is `Sem.dispatch`, the
interpreter's dispatcher: a certificate proves it equal to the generated one on the certified workers,
and `Air2Lean/SemSched.lean` carries the two equations to the whole program under `Sched.run`.
-/

namespace Air2Lean.Sem

open Zig (ConcM MemM Result)
open Lean.Order

variable {Tgt : Type}

section Program

variable [SpawnTargets Tgt]

/-- The semantics of a program's functions, with those named in `conc` in `ConcM`: their
concurrent callees run by this oracle; every other name is `runOn`'s, a run with no stop (as
`Zig.callMC` calls it). An atomic op of a function that is not in `conc` is stuck there
(`Sem.evalStep_memM`), and so is a bound call (`Sem.callValue_memM`). `Tgt`: the program's spawn
targets (`Emit.lean`). A registry model can step on state that other threads change, so the
interpreter stops before it (`ConcM.shared`), as the generated call does (`Zig.callSharedC`). An open type's
name is the environment's functions (`openCall`), which stop where they do. -/
def runConc (Tgt : Type) [SpawnTargets Tgt] (p : Prog) [Models p] [Environment Tgt p] (names conc : List String) (name : String)
    (args : List Value) : ConcM Tgt Value :=
  if p.isModel name then ConcM.shared (modelCall p name args)
  else if p.isOpen name then openCall Tgt p name args
  else if conc.contains name then
    match p.lookup name with
    | some f => execFunc p (runConc Tgt p names conc) f args
    | none => ConcM.liftMem (StateT.lift stuck)
  else ConcM.liftMem (runOn p names name args)
partial_fixpoint

/-- `SpawnTargets.ofTask` makes a target that decodes to a target of just this function and these
arguments. -/
theorem target_ofTask {Tgt : Type} {policy : Zig.SpawnPolicy} {task : Tgt → Option (String × List Value)}
    {dec : String → List Value → Option Tgt} {group : Tgt → Option Zig.Ptr}
    {groupDec : Zig.Ptr → String → List Value → Option Tgt} {osEnv : Option Zig.Os.Env} {name : String}
    {args : List Value} {t : Tgt}
    (hd : dec name args = some t) (ht : task t = some (name, args)) (hg : group t = none) :
    (SpawnTargets.ofTask policy task dec group groupDec osEnv).target? none name args = some t := by
  show (dec name args).filter _ = some t
  rw [hd]
  exact Option.filter_eq_some_iff.mpr
    ⟨rfl, Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨beq_iff_eq.mpr ht, beq_iff_eq.mpr hg⟩, rfl⟩⟩

/-- `target_ofTask` for a task of the group `g`. -/
theorem group_ofTask {Tgt : Type} {policy : Zig.SpawnPolicy} {task : Tgt → Option (String × List Value)}
    {dec : String → List Value → Option Tgt} {group : Tgt → Option Zig.Ptr}
    {groupDec : Zig.Ptr → String → List Value → Option Tgt} {osEnv : Option Zig.Os.Env} {g : Zig.Ptr}
    {name : String} {args : List Value}
    {t : Tgt} (hd : groupDec g name args = some t) (ht : task t = some (name, args)) (hg : group t = some g) :
    (SpawnTargets.ofTask policy task dec group groupDec osEnv).target? (some g) name args = some t := by
  show (groupDec g name args).filter _ = some t
  rw [hd]
  exact Option.filter_eq_some_iff.mpr
    ⟨rfl, Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨beq_iff_eq.mpr ht, beq_iff_eq.mpr hg⟩, rfl⟩⟩

/-- The last step of a task of `Io.async`: its result `r`, a value of the function's result type `w`,
goes into the runtime record `slot` (`Zig.Future.complete`). -/
def completeTask (slot : Zig.Ptr) (w : Option ResultTy) (r : Value) : MemM Unit :=
  match w with
  | none => StateT.lift stuck
  | some w => match resultEnc? w with
    | some e => if valOkIn w.func (w.types.size + 1) w.ret r then @Zig.Future.complete Value e slot r
      else StateT.lift stuck
    | none => StateT.lift stuck

/-- What a thread spawned for `t` runs if `G` answers calls: the function that `t` stands for, on the
captured arguments, a task of a group between its two steps on the group (`Zig.ConcM.groupTask`). The
result is dropped, as `Thread.spawn` and `Io.Group` do; a task of `Io.async` writes it into its record. -/
def runTask (G : Oracle (ConcM Tgt)) (t : Tgt) : ConcM Tgt Unit :=
  match SpawnTargets.task t, SpawnTargets.group t with
  | some (name, args), none => match SpawnTargets.slot t with
    | none => discard (G name args)
    | some slot => G name args >>= fun r =>
      ConcM.liftMem (completeTask slot (SpawnTargets.worker Tgt name) r)
  | some (name, args), some g => ConcM.groupTask g (discard (G name args))
  | none, _ => ConcM.liftMem (StateT.lift stuck)

/-- Is the result type of the function `name` that the targets give (`SpawnTargets.worker`) the one of `p`? -/
def workerOk (Tgt : Type) [SpawnTargets Tgt] (p : Prog) (name : String) : Bool :=
  match SpawnTargets.worker Tgt name, p.lookup name with
  | some w, some f => w == f.resultTy
  | _, _ => false

/-- `x`, the run of the target `t`, in the program `p`: a task of `Io.async` writes its result by the result
type of its function, which the targets give, so it is stuck if that is not the one in `p`. -/
def checkedTask (p : Prog) (t : Tgt) (x : ConcM Tgt Unit) : ConcM Tgt Unit :=
  match SpawnTargets.slot t with
  | none => x
  | some _ => if (SpawnTargets.task t).any (workerOk Tgt p ·.1) then x else ConcM.liftMem (StateT.lift stuck)

/-- The interpreter's dispatcher: a child runs the semantics of its function, between making and freeing
its own instances of the program's `threadlocal` globals (`threadStorage`). -/
def dispatch (p : Prog) [Models p] [Environment Tgt p] (names conc : List String) (t : Tgt) : ConcM Tgt Unit :=
  threadStorage (tlsOf p) (checkedTask p t (runTask (runConc Tgt p names conc) t))

/-- A task by its data: a function on argument values, with its group or the record of its result. -/
structure AnyTask where
  group : Option Zig.Ptr := none
  slot : Option Zig.Ptr := none
  name : String
  args : List Value

/-- Every function of `p` on every argument list is a spawn target. An executable run of a program without a
generated one uses these. -/
@[instance_reducible] def SpawnTargets.any (p : Prog) (policy : Zig.SpawnPolicy) (osEnv : Option Zig.Os.Env := none) :
    SpawnTargets AnyTask :=
  .ofTask policy (fun t => some (t.name, t.args)) (fun name args => some { name, args }) (·.group)
    (fun g name args => some { group := g, name, args }) osEnv (·.slot) (fun s name args => some { slot := s, name, args })
    fun name => (p.lookup name).map Func.resultTy

theorem runTask_mono {G H : Oracle (ConcM Tgt)} (h : G ⊑ H) (t : Tgt) : runTask G t ⊑ runTask H t := by
  unfold runTask
  split
  · split
    · exact MonoBind.bind_mono_left (h _ _)
    · exact MonoBind.bind_mono_left (h _ _)
  · exact MonoBind.bind_mono_right fun _ => MonoBind.bind_mono_left (MonoBind.bind_mono_left (h _ _))
  · exact PartialOrder.rel_refl

omit [SpawnTargets Tgt] in
theorem threadStorage_mono (tls : List (Zig.BlockId × Array Zig.Byte × Nat)) {x y : ConcM Tgt Unit}
    (h : x ⊑ y) : threadStorage tls x ⊑ threadStorage tls y := by
  unfold threadStorage
  split
  · exact h
  · exact MonoBind.bind_mono_right fun _ => MonoBind.bind_mono_left h

omit [SpawnTargets Tgt] in
theorem liftMem_stuck_le {α : Type} (y : ConcM Tgt α) :
    (ConcM.liftMem (StateT.lift (stuck : Result α)) : ConcM Tgt α) ⊑ y :=
  fun _ _ => Zig.CoN.le.bot _

/-- The check of a task only loses behaviour. -/
theorem checkedTask_le (p : Prog) (t : Tgt) (x : ConcM Tgt Unit) : checkedTask p t x ⊑ x := by
  unfold checkedTask
  split
  · exact PartialOrder.rel_refl
  · split
    · exact PartialOrder.rel_refl
    · exact liftMem_stuck_le _

omit [SpawnTargets Tgt] in
theorem shared_mono {α : Type} {x y : MemM α} (h : x ⊑ y) : (ConcM.shared x : ConcM Tgt α) ⊑ ConcM.shared y :=
  MonoBind.bind_mono_right fun _ => ConcM.monotone_liftMem (fun x : MemM α => x) monotone_id _ _ h

/-- `G` answers the names outside `conc` with `H`: a registry model after a stop, any other function
without one. An open type's name it answers as the environment, or with more: `openCall` is stuck at a result that is
no value of its type, and the generated code goes on. -/
def Lifts (p : Prog) [Environment Tgt p] (conc : List String) (G : Oracle (ConcM Tgt)) (H : Oracle) : Prop :=
  ∀ name args, (p.isModel name = true → G name args = ConcM.shared (H name args)) ∧
    (p.isOpen name = true → openCall Tgt p name args ⊑ G name args) ∧
    (p.isModel name = false → p.isOpen name = false → name ∉ conc → G name args = ConcM.liftMem (H name args))

variable (Tgt) in
omit [SpawnTargets Tgt] in
/-- `Lifts` as one function: the answer for a name outside `conc`. -/
def others (p : Prog) [Environment Tgt p] (H : Oracle) (name : String) (args : List Value) : ConcM Tgt Value :=
  if p.isModel name then ConcM.shared (H name args) else if p.isOpen name then openCall Tgt p name args
  else ConcM.liftMem (H name args)

/-- `p` has a function of each name. -/
def Found (p : Prog) : List String → Prop
  | [] => True
  | name :: names => (∃ f, p.lookup name = some f) ∧ Found p names

theorem Found.lookup {p : Prog} : ∀ {names : List String}, Found p names → ∀ name ∈ names, ∃ f, p.lookup name = some f
  | _ :: _, h, name, hn => by
    rcases List.mem_cons.mp hn with rfl | hn
    · exact h.1
    · exact h.2.lookup name hn

section
omit [SpawnTargets Tgt]
variable {p : Prog} [Environment Tgt p] {H : Oracle} {name : String} {args : List Value}

/-- The answer `x` for the name `name` is that of `others`, or for an open type's name above it. -/
def Answers (Tgt : Type) (p : Prog) [Environment Tgt p] (H : Oracle) (name : String) (args : List Value)
    (x : ConcM Tgt Value) : Prop :=
  x = others Tgt p H name args ∨ p.isOpen name = true ∧ openCall Tgt p name args ⊑ x

theorem Lifts.of_others {conc : List String} {G : Oracle (ConcM Tgt)} (hc : Found p conc)
    (hm : ∀ name args, name ∉ conc → Answers Tgt p H name args (G name args)) : Lifts p conc G H := fun name args => by
  refine ⟨fun h => ?_, fun h => ?_, fun h ho hn => ?_⟩
  · have hn : name ∉ conc := fun hn =>
      have ⟨_, hl⟩ := hc.lookup name hn
      Bool.false_ne_true ((isModel_of_lookup hl).symm.trans h)
    rcases hm name args hn with he | ⟨ho, _⟩
    · rw [he, others, ite_eq_left h]
    · exact (Bool.false_ne_true ((isModel_of_isOpen ho).symm.trans h)).elim
  · have hn : name ∉ conc := fun hn =>
      have ⟨_, hl⟩ := hc.lookup name hn
      Bool.false_ne_true ((isOpen_of_lookup hl).symm.trans h)
    rcases hm name args hn with he | ⟨_, hx⟩
    · rw [he, others, ite_eq_right (Bool.eq_false_iff.mp (isModel_of_isOpen h)), ite_eq_left h]
    · exact hx
  · rcases hm name args hn with he | ⟨h', _⟩
    · rw [he, others, ite_eq_right (Bool.eq_false_iff.mp h), ite_eq_right (Bool.eq_false_iff.mp ho)]
    · exact (Bool.false_ne_true (ho.symm.trans h')).elim

/-- `Lifts` for the oracle of a certificate (`answer`), a proof for each of its names. -/
theorem Lifts.of_answers {conc : List String} {other : Oracle (ConcM Tgt)} {arms : List (String × (List Value → ConcM Tgt Value))}
    (hc : Found p conc) (ha : Arms (fun name x => name ∉ conc → ∀ args, Answers Tgt p H name args (x args)) arms)
    (ho : ∀ name args, other name args = others Tgt p H name args) : Lifts p conc (answer other arms) H :=
  .of_others hc fun name args hn => answer_of (P := fun name x => name ∉ conc → ∀ args, Answers Tgt p H name args (x args))
    name (fun _ args => .inl (ho name args)) ha hn args

theorem others_of_lookup {f : Func} (h : p.lookup name = some f) : Answers Tgt p H name args (ConcM.liftMem (H name args)) := by
  refine .inl ?_
  rw [others, ite_eq_right (Bool.eq_false_iff.mp (isModel_of_lookup h)), ite_eq_right (Bool.eq_false_iff.mp (isOpen_of_lookup h))]

theorem others_of_isModel {x : MemM Value} (h : p.isModel name = true) (hx : x = H name args) :
    ConcM.shared x = others Tgt p H name args := by
  rw [others, ite_eq_left h, hx]

/-- Without an open type. -/
theorem others_of_empty (ho : p.funcs.all (·.openFnTys.isEmpty) = true) :
    (if p.isModel name then ConcM.shared (H name args) else ConcM.liftMem (H name args)) = others Tgt p H name args := by
  rw [others, ite_eq_right (Bool.eq_false_iff.mp (isOpen_of_empty ho name))]

/-- Without a registry or an open type. -/
theorem others_of_plain (h : p.models = #[]) (ho : p.funcs.all (·.openFnTys.isEmpty) = true) :
    ConcM.liftMem (H name args) = others Tgt p H name args := by
  rw [others, ite_eq_right (Bool.eq_false_iff.mp (isModel_of_empty h name)), ite_eq_right (Bool.eq_false_iff.mp (isOpen_of_empty ho name))]
end

/-- Soundness of any fixpoint, as `runOn_le_of_fixpoint`: `G` answers the names in `conc` with a
solution of their equations and the others with `H`, which is above their semantics. -/
theorem runConc_le_of_fixpoint (p : Prog) [Models p] [Environment Tgt p] (names conc : List String) (G : Oracle (ConcM Tgt))
    (H : Oracle) (hH : runOn p names ⊑ H)
    (hG : ∀ name f args, name ∈ conc → p.lookup name = some f →
      argsOk f f.params.toList args = true → execFunc p G f args = G name args)
    (hm : Lifts p conc G H) :
    runConc Tgt p names conc ⊑ G := by
  apply runConc.fixpoint_induct Tgt p names conc (motive := fun r => r ⊑ G)
  · exact fun c hc h => csup_le hc h
  · intro r hr name args
    show (if p.isModel name then ConcM.shared (modelCall p name args) else if p.isOpen name then openCall Tgt p name args
      else if conc.contains name then
      match p.lookup name with | some f => execFunc p r f args | none => ConcM.liftMem (StateT.lift stuck)
      else ConcM.liftMem (runOn p names name args)) ⊑ G name args
    split
    · rename_i h
      rw [(hm name args).1 h, ← runOn_of_model (names := names) h]
      exact shared_mono (hH name args)
    rename_i hx
    split
    · rename_i h
      exact (hm name args).2.1 h
    rename_i ho
    split
    · rename_i hn
      split
      · rename_i f hf
        by_cases ht : argsOk f f.params.toList args = true
        · rw [← hG name f args (List.contains_iff_mem.mp hn) hf ht]
          exact execFunc_mono p (fun o : Oracle (ConcM Tgt) => o) monotone_id f args _ _ hr
        · simp only [execFunc, ht]
          exact liftMem_stuck_le _
      · exact liftMem_stuck_le _
    · rename_i hn
      rw [(hm name args).2.2 (Bool.eq_false_iff.mpr hx) (Bool.eq_false_iff.mpr ho) fun h => hn (List.contains_iff_mem.mpr h)]
      exact ConcM.monotone_liftMem (fun x : MemM Value => x) monotone_id _ _ (hH name args)

theorem runConc_of_lookup {p : Prog} [Models p] [Environment Tgt p] {names conc : List String} {name : String} {f : Func}
    (hn : name ∈ conc) (hf : p.lookup name = some f) (args : List Value) :
    runConc Tgt p names conc name args = execFunc p (runConc Tgt p names conc) f args := by
  rw [runConc]
  simp only [isModel_of_lookup hf, isOpen_of_lookup hf, Bool.false_eq_true, ite_false, List.contains_iff_mem.mpr hn, ite_true, hf]

/-- A registry model's call stops first: another thread can run between the last step and the model's. -/
theorem runConc_of_model {p : Prog} [Models p] [Environment Tgt p] {names conc : List String} {name : String}
    (h : p.isModel name = true) (args : List Value) :
    runConc Tgt p names conc name args = ConcM.shared (modelCall p name args) := by
  rw [runConc]
  simp only [h, ite_true]

/-- An open type's name runs the environment's function. -/
theorem runConc_of_open {p : Prog} [Models p] [Environment Tgt p] {names conc : List String} {name : String}
    (h : p.isOpen name = true) (args : List Value) :
    runConc Tgt p names conc name args = openCall Tgt p name args := by
  rw [runConc]
  simp only [isModel_of_isOpen h, h, Bool.false_eq_true, ite_false, ite_true]

/-- A function outside `conc` runs without a stop. -/
theorem runConc_of_not_mem {p : Prog} [Models p] [Environment Tgt p] {names conc : List String} {name : String}
    (hx : p.isModel name = false) (ho : p.isOpen name = false) (hn : name ∉ conc) (args : List Value) :
    runConc Tgt p names conc name args = ConcM.liftMem (runOn p names name args) := by
  rw [runConc]
  simp only [hx, ho, mt List.contains_iff_mem.mp hn, Bool.false_eq_true, ite_false]

/-- The semantics answers the names outside `conc` with `runOn`'s. -/
theorem runConc_lifts (p : Prog) [Models p] [Environment Tgt p] (names conc : List String) :
    Lifts p conc (runConc Tgt p names conc) (runOn p names) := fun _ args =>
  ⟨fun h => by rw [runConc_of_model h, runOn_of_model h], fun h => by rw [runConc_of_open h],
    fun hx ho hn => runConc_of_not_mem hx ho hn args⟩

/-- Every selected concurrent function satisfies its equation under `G` on well-typed arguments. -/
def FixpointC (p : Prog) (G : Oracle (ConcM Tgt)) : Table → Prop
  | [] => True
  | n :: t =>
    (∀ f args, p.lookup n = some f → argsOk f f.params.toList args = true →
      execFunc p G f args = G n args) ∧ FixpointC p G t

theorem runConc_le_of_table {p : Prog} [Models p] [Environment Tgt p] {names conc : Table} {G : Oracle (ConcM Tgt)} {H : Oracle}
    (hH : runOn p names ⊑ H) (h : FixpointC p G conc)
    (hm : Lifts p conc G H) :
    runConc Tgt p names conc ⊑ G := by
  refine runConc_le_of_fixpoint p names conc G H hH (fun name f args hmem hp => ?_) hm
  clear hm hH
  induction conc with
  | nil => cases hmem
  | cons n t ih =>
    obtain ⟨hn, ht⟩ := h
    rcases List.mem_cons.mp hmem with he | he
    · subst name; exact hn f args hp
    · exact ih ht he

end Program

/-! ## Loops

The loop lemmas of the certificates (`Sem.loop_comm`, `Sem.execLoop_ok`) hold for `ConcM`: mapping
the results of a tree is continuous, and a tree's results are those of its leaves. -/

section Trees
open Zig (CoN Mem)

variable {α β γ : Type}

/-- The tree `x` with its results mapped. -/
def mapTree {n : Nat} (g : α → β) (x : CoN Tgt α n) : CoN Tgt β n :=
  x.bind fun a _ => .leaf (some (.ok (g a)))

/-- What is below `leaf (some r)`, in a chain with this supremum: that leaf is in the chain. -/
theorem mem_of_sup_leaf {n : Nat} {c : CoN Tgt α n → Prop} {r : Except Zig.Error α}
    (hs : is_sup c (.leaf (some r))) : c (.leaf (some r)) := by
  apply Classical.byContradiction
  intro h
  have hb : (CoN.leaf (some r) : CoN Tgt α n) ⊑ .leaf none := (hs _).mpr fun y hy => by
    have hle : CoN.le y (.leaf (some r)) := (hs _).mp PartialOrder.rel_refl y hy
    cases hle with
    | bot => exact .bot _
    | leaf => exact absurd hy h
  exact nomatch hb

/-- A change of a tree's leaves that keeps `stuck` and the order is continuous: the changed supremum
is below every bound of the changed chain. -/
theorem leafwise_sup_le (F : {n : Nat} → CoN Tgt α n → CoN Tgt β n)
    (hbot : ∀ n, F (.leaf none : CoN Tgt α n) = .leaf none)
    (hsync : ∀ {n : Nat} (op : Zig.SyncOp Tgt) (m₀ : Mem) (k : op.Resp → Mem → CoN Tgt α n),
      F (.sync op m₀ k) = .sync op m₀ fun r m => F (k r m))
    (hmono : ∀ {n : Nat} {x y : CoN Tgt α n}, x ⊑ y → F x ⊑ F y) :
    ∀ {n : Nat} {c : CoN Tgt α n → Prop} {s : CoN Tgt α n},
      chain c → is_sup c s → ∀ z, (∀ y, c y → F y ⊑ z) → F s ⊑ z := by
  intro n
  induction n with
  | zero =>
    intro c s _ hs z h
    cases s with
    | leaf r => cases r with
      | none => rw [hbot]; exact CoN.le.bot _
      | some r => exact h _ (mem_of_sup_leaf hs)
  | succ n ih =>
    intro c s hc hs z h
    cases s with
    | leaf r => cases r with
      | none => rw [hbot]; exact CoN.le.bot _
      | some r => exact h _ (mem_of_sup_leaf hs)
    | sync op m₀ k =>
      -- Every element is `leaf none` or stops at `op`; one stops.
      have shape : ∀ y, c y → y = .leaf none ∨ ∃ k', y = .sync op m₀ k' := fun y hy =>
        (CoN.le_of_le_sync ((hs _).mp PartialOrder.rel_refl y hy)).imp id fun ⟨k', e, _⟩ => ⟨k', e⟩
      have hex : ∃ k', c (.sync op m₀ k') := by
        apply Classical.byContradiction
        intro hn
        have hb : (CoN.sync op m₀ k : CoN Tgt α (n + 1)) ⊑ .leaf none := (hs _).mpr fun y hy => by
          rcases shape y hy with e | ⟨k', e⟩
          · subst e; exact .bot _
          · subst e; exact absurd ⟨k', hy⟩ hn
        exact nomatch hb
      obtain ⟨k₀, hk₀⟩ := hex
      have hz₀ := h _ hk₀
      rw [hsync] at hz₀
      obtain ⟨kz, ez, -⟩ := CoN.le_sync hz₀
      subst ez
      let c' (r : op.Resp) (m : Mem) : CoN Tgt α n → Prop := fun z => ∃ k', c (.sync op m₀ k') ∧ z = k' r m
      have hc' : ∀ r m, chain (c' r m) := by
        rintro r m _ _ ⟨k₁, h₁, rfl⟩ ⟨k₂, h₂, rfl⟩
        rcases hc _ _ h₁ h₂ with h | h
        · obtain ⟨k', e, h⟩ := CoN.le_sync h
          cases e; exact .inl (h r m)
        · obtain ⟨k', e, h⟩ := CoN.le_sync h
          cases e; exact .inr (h r m)
      rw [hsync]
      refine CoN.le.sync op m₀ _ _ fun r m => ?_
      obtain ⟨s', hs'⟩ := CoN.has_csup (hc' r m)
      -- The rest of `s` is below the supremum of the rests.
      have hk : k r m ⊑ s' := by
        have hub : (CoN.sync op m₀ k : CoN Tgt α (n + 1)) ⊑
            .sync op m₀ (fun r m => Classical.choose (CoN.has_csup (hc' r m))) := (hs _).mpr fun y hy => by
          rcases shape y hy with e | ⟨k', e⟩
          · subst e; exact .bot _
          · subst e
            exact .sync op m₀ _ _ fun r m =>
              (Classical.choose_spec (CoN.has_csup (hc' r m)) _).mp PartialOrder.rel_refl _ ⟨k', hy, rfl⟩
        obtain ⟨k', e, hle⟩ := CoN.le_sync hub
        cases e
        refine PartialOrder.rel_trans (hle r m) ?_
        exact (Classical.choose_spec (CoN.has_csup (hc' r m)) _).mpr
          fun y hy => (hs' _).mp PartialOrder.rel_refl y hy
      refine PartialOrder.rel_trans (hmono hk) (ih (hc' r m) hs' (kz r m) ?_)
      rintro _ ⟨k', hk', rfl⟩
      have hz := h _ hk'
      rw [hsync] at hz
      obtain ⟨kz', e, hle⟩ := CoN.le_sync hz
      cases e; exact hle r m

/-- A mapped supremum is below every bound of the mapped chain. -/
theorem mapTree_sup_le (g : α → β) {n : Nat} {c : CoN Tgt α n → Prop} {s : CoN Tgt α n} (hc : chain c)
    (hs : is_sup c s) (z : CoN Tgt β n) (h : ∀ y, c y → mapTree g y ⊑ z) : mapTree g s ⊑ z :=
  leafwise_sup_le (mapTree g) (fun _ => rfl) (fun _ _ _ => rfl) CoN.bind_mono_left hc hs z h

/-- A tree with its illegal leaves taken as `stuck` (`Sem.noIllegal`). -/
def cutTree : {n : Nat} → CoN Tgt α n → CoN Tgt α n
  | _, .leaf (some (.error .illegal)) => .leaf none
  | _, .leaf r => .leaf r
  | _, .sync op m₀ k => .sync op m₀ fun r m => cutTree (k r m)

theorem cutTree_leaf {n : Nat} (r : Option (Except Zig.Error α)) :
    cutTree (.leaf r : CoN Tgt α n) = .leaf none ∧ r = some (.error .illegal) ∨
      cutTree (.leaf r : CoN Tgt α n) = .leaf r := by
  rcases r with _ | (_ | _) | _ <;> first | exact .inr rfl | exact .inl ⟨rfl, rfl⟩

theorem cutTree_le : ∀ {n : Nat} (x : CoN Tgt α n), cutTree x ⊑ x
  | _, .leaf r => by
    rcases cutTree_leaf (Tgt := Tgt) r with ⟨h, -⟩ | h
    · rw [h]; exact .bot _
    · rw [h]
  | _, .sync op m₀ k => .sync op m₀ _ _ fun r m => cutTree_le (k r m)

theorem cutTree_mono {n : Nat} {x y : CoN Tgt α n} (h : x ⊑ y) : cutTree x ⊑ cutTree y := by
  change CoN.le x y at h
  induction h with
  | bot => exact .bot _
  | leaf => exact CoN.le_refl _
  | sync op m₀ k₁ k₂ _ ih => exact .sync op m₀ _ _ ih

theorem cutTree_idem : ∀ {n : Nat} (x : CoN Tgt α n), cutTree (cutTree x) = cutTree x
  | _, .leaf r => by rcases r with _ | (_ | _) | _ <;> rfl
  | _, .sync op m₀ k => congrArg (CoN.sync op m₀) (funext fun r => funext fun m => cutTree_idem (k r m))

theorem cutTree_bind {f : α → (k : Nat) → CoN Tgt β k} : ∀ {n : Nat} (x : CoN Tgt α n),
    cutTree (x.bind f) = (cutTree x).bind fun a k => cutTree (f a k)
  | _, .leaf r => by rcases r with _ | (_ | _) | _ <;> rfl
  | _, .sync op m₀ k => congrArg (CoN.sync op m₀) (funext fun r => funext fun m => cutTree_bind (k r m))

theorem run_noIllegalC [SpawnTargets Tgt] (x : ConcM Tgt α) (n : Nat) (m : Mem) : noIllegal x n m = cutTree (x n m) := by
  show CoN.tryCatch (x n m) m _ = _
  generalize x n m = t
  induction t generalizing m with
  | leaf r => rcases r with _ | (_ | _) | _ <;> rfl
  | sync op m₀ k ih => exact congrArg (CoN.sync op m₀) (funext fun r => funext fun m => ih r m m)

theorem AllLeaves.intro {P : α → Prop} (h : ∀ a, P a) : ∀ {n : Nat} (x : CoN Tgt α n), AllLeaves P x
  | _, .leaf none => trivial
  | _, .leaf (some (.error _)) => trivial
  | _, .leaf (some (.ok a)) => h a
  | _, .sync _ _ k => fun r m => AllLeaves.intro h (k r m)

theorem AllLeaves.imp {P Q : α → Prop} (h : ∀ a, P a → Q a) : ∀ {n : Nat} (x : CoN Tgt α n),
    AllLeaves P x → AllLeaves Q x
  | _, .leaf none, _ => trivial
  | _, .leaf (some (.error _)), _ => trivial
  | _, .leaf (some (.ok a)), hx => h a hx
  | _, .sync _ _ k, hx => fun r m => AllLeaves.imp h (k r m) (hx r m)

theorem AllLeaves.bind {P : β → Prop} {Q : α → Prop} {f : α → (k : Nat) → CoN Tgt β k}
    (h : ∀ a k, Q a → AllLeaves P (f a k)) :
    ∀ {n : Nat} (x : CoN Tgt α n), AllLeaves Q x → AllLeaves P (x.bind f)
  | _, .leaf none, _ => trivial
  | _, .leaf (some (.error _)), _ => trivial
  | _, .leaf (some (.ok a)), hx => h a _ hx
  | _, .sync _ _ k, hx => fun r m => AllLeaves.bind h (k r m) (hx r m)

/-- Two continuations of a tree that agree on its results give the same tree. -/
theorem AllLeaves.bind_congr {Q : α → Prop} {f g : α → (k : Nat) → CoN Tgt β k}
    (h : ∀ a k, Q a → f a k = g a k) :
    ∀ {n : Nat} (x : CoN Tgt α n), AllLeaves Q x → x.bind f = x.bind g
  | _, .leaf none, _ => rfl
  | _, .leaf (some (.error _)), _ => rfl
  | _, .leaf (some (.ok a)), hx => h a _ hx
  | _, .sync op m₀ k, hx => congrArg (CoN.sync op m₀) (funext fun r => funext fun m =>
      AllLeaves.bind_congr h (k r m) (hx r m))

/-- A supremum has only the chain's results. -/
theorem AllLeaves.sup (P : α → Prop) : ∀ {n : Nat} {c : CoN Tgt α n → Prop} {s : CoN Tgt α n},
    chain c → is_sup c s → (∀ y, c y → AllLeaves P y) → AllLeaves P s := by
  -- Cut a tree at the results outside `P`: the cut chain is the chain.
  classical
  let cut {n : Nat} (x : CoN Tgt α n) : CoN Tgt α n :=
    x.bind fun a _ => if P a then .leaf (some (.ok a)) else .leaf none
  have hcut : ∀ {n : Nat} (x : CoN Tgt α n), AllLeaves P (cut x) := fun x =>
    AllLeaves.bind (Q := fun _ => True) (fun a k _ => by
      show AllLeaves P (if P a then _ else _)
      split
      · assumption
      · trivial) x (AllLeaves.intro (fun _ => trivial) x)
  have hid : ∀ {n : Nat} (x : CoN Tgt α n), AllLeaves P x → cut x = x := fun x hx =>
    (AllLeaves.bind_congr (fun a k (h : P a) => by simp only [h, ite_true]) x hx).trans (CoN.bind_leaf_ok x)
  have hle : ∀ {n : Nat} (x : CoN Tgt α n), cut x ⊑ x := fun x => by
    have h : cut x ⊑ x.bind fun a _ => .leaf (some (.ok a)) := CoN.bind_mono_right x fun a k => by
      split
      · exact CoN.le_refl _
      · exact .bot _
    rwa [CoN.bind_leaf_ok] at h
  intro n c s _ hs h
  have hub : s ⊑ cut s := (hs _).mpr fun y hy => by
    rw [← hid y (h y hy)]
    exact CoN.bind_mono_left ((hs _).mp PartialOrder.rel_refl y hy)
  rw [PartialOrder.rel_antisymm hub (hle s)]
  exact hcut s

end Trees

instance [SpawnTargets Tgt] : LawfulBody (ConcM Tgt) where
  mem_pure _ := rfl
  mem_bind x k := by
    funext n m
    show Zig.CoN.leaf ((x >>= k).run m) = (Zig.CoN.leaf (x.run m)).bind fun p j => ConcM.liftMem (k p.1) j p.2
    rw [StateT.run_bind]
    generalize (x.run m : Option (Except Zig.Error (_ × Zig.Mem))) = o
    rcases o with _ | _ | ⟨a, m'⟩ <;> rfl
  mem_mono h := ConcM.monotone_liftMem (fun x => x) monotone_id _ _ h
  stuck_le _ := liftMem_stuck_le _
  stuck_bind _ := rfl
  throw_bind _ _ := rfl
  conc_map _ _ := rfl
  noIllegal_le x n m := by rw [run_noIllegalC]; exact cutTree_le _
  noIllegal_mono h n m := by rw [run_noIllegalC, run_noIllegalC]; exact cutTree_mono (h n m)
  noIllegal_idem x := by funext n m; rw [run_noIllegalC, run_noIllegalC]; exact cutTree_idem _
  noIllegal_bind x k := by
    funext n m
    rw [run_noIllegalC]
    show cutTree (Zig.CoN.bind _ _) = Zig.CoN.bind _ _
    rw [cutTree_bind, run_noIllegalC]
    exact congrArg _ (funext fun a => funext fun j => (run_noIllegalC (k a.1) j a.2).symm)
  noIllegal_mem x := by
    funext n m
    rw [run_noIllegalC]
    show cutTree (.leaf (x.run m).run) = .leaf ((noIllegal x).run m).run
    rw [run_noIllegal]
    rcases (x.run m).run with _ | (_ | _) | _ <;> rfl
  noIllegal_adm {α} y := by
    have e : (fun x : ConcM Tgt α => noIllegal x ⊑ y) = fun x => ∀ n m, cutTree (x n m) ⊑ y n m :=
      funext fun x => propext ⟨fun h n m => run_noIllegalC x n m ▸ h n m,
        fun h n m => (run_noIllegalC x n m).symm ▸ h n m⟩
    rw [e]
    apply admissible_pi_apply (β := fun n => Zig.Mem → Zig.CoN Tgt (α × Zig.Mem) n)
      (fun n v => ∀ m, cutTree (v m) ⊑ y n m)
    intro n
    apply admissible_pi_apply (β := fun _ : Zig.Mem => Zig.CoN Tgt (α × Zig.Mem) n)
      (fun m v => cutTree v ⊑ y n m)
    intro m c hc h
    exact leafwise_sup_le cutTree (fun _ => rfl) (fun _ _ _ => rfl) cutTree_mono hc (CCPO.csup_spec hc) _ h

instance [SpawnTargets Tgt] : LoopMonad (ConcM Tgt) where
  map_adm {α β} f k := by
    have e : (fun v : ConcM Tgt α => f <$> v ⊑ k) =
        (fun v => ∀ n m, mapTree (fun p : α × Zig.Mem => (f p.1, p.2)) (v n m) ⊑ k n m) := rfl
    rw [e]
    apply admissible_pi_apply (β := fun n => Zig.Mem → Zig.CoN Tgt (α × Zig.Mem) n)
      (fun n v => ∀ m, mapTree (fun p : α × Zig.Mem => (f p.1, p.2)) (v m) ⊑ k n m)
    intro n
    apply admissible_pi_apply (β := fun _ : Zig.Mem => Zig.CoN Tgt (α × Zig.Mem) n)
      (fun m v => mapTree (fun p : α × Zig.Mem => (f p.1, p.2)) v ⊑ k n m)
    intro m c hc h
    exact mapTree_sup_le _ hc (CCPO.csup_spec hc) _ h
  Returns {α} P x := ∀ n m, AllLeaves (fun r : α × Zig.Mem => P r.1) (x n m)
  returns_true x n m := AllLeaves.intro (fun _ => trivial) (x n m)
  returns_pure h _ _ := h
  returns_bind {_ _ _ _ x _} hx h n m := AllLeaves.bind (fun a k ha => h a.1 ha k a.2) (x n m) (hx n m)
  returns_mem {α P x} h n m := by
    show AllLeaves (fun r : α × Zig.Mem => P r.1) (.leaf (x.run m).run)
    rcases hx : (x.run m).run with _ | _ | r
    · trivial
    · trivial
    · exact h m r hx
  returns_shared {α P x} h n m := by
    refine AllLeaves.bind (fun a k _ => ?_) (Zig.ConcM.yield n m) (AllLeaves.intro (fun _ => trivial) _)
    show AllLeaves (fun r : α × Zig.Mem => P r.1) (.leaf (x.run a.2).run)
    rcases hx : (x.run a.2).run with _ | _ | r
    · trivial
    · trivial
    · exact h a.2 r hx
  returns_conc h := h
  returns_adm {α} P := by
    apply admissible_pi_apply (β := fun n => Zig.Mem → Zig.CoN Tgt (α × Zig.Mem) n)
      (fun n v => ∀ m, AllLeaves (fun r : α × Zig.Mem => P r.1) (v m))
    intro n
    apply admissible_pi_apply (β := fun _ : Zig.Mem => Zig.CoN Tgt (α × Zig.Mem) n)
      (fun m v => AllLeaves (fun r : α × Zig.Mem => P r.1) v)
    intro m c hc h
    exact AllLeaves.sup _ hc (CCPO.csup_spec hc) h
  returns_congr {_ _ _ x} hx _ _ h := by
    funext n m
    exact AllLeaves.bind_congr (fun a k ha => congrFun (congrFun (h a.1 ha) k) a.2) (x n m) (hx n m)

end Air2Lean.Sem
