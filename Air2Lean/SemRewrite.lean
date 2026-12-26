import Air2Lean.Sem
import Air2Lean.SemUb

/-!
# Function-body rewrites and the whole program

Canon's rewrites with a preservation theorem (`CanonSem`'s debug-ID erasure, `Renumber`'s
renaming) change only a function's body. This module states once what they share:

* everything `Sem` reads besides the body is the same for `f.withBody b` as for `f`
  (operands, types, layouts, argument checks);
* a body runs the same in two programs with the same step-tick policy for its function
  (`execBody_prog`, `execFunc_prog`): `Sem` reads its program only through the policy;
* the program analyses that fix the policy (`memoryFunctions`, `concFunctions`,
  `callGroups`) read each function only through its name, its globals and types, and its
  local memory, sync, shared-step, task and callee facts (`tickPolicy_map`);
* a whole-program lift (`run_map`, `runOn_map`): rewriting every function of a program by a
  rewrite that preserves each function's execution and the program's policies preserves the
  program's semantics.

These are compiler-correctness equalities about `Sem`, not program judgments or premises.
-/

namespace Air2Lean.Sem

open Zig

/-! ## A function with another body -/

/-- `copyAlloc` with its counted tests written out. -/
theorem copyAlloc_eq (f : Func) (a : InstId) (pt : TyId) :
    copyAlloc f a pt = (f.plainPtr pt && cntBody (fun i => copyStore a i.op) f.body.toList == 1 &&
      cntBody (fun i => !copyUse f a pt i) f.body.toList == 0 &&
      cntBody (fun i => copyCast a i.op && cntBody (fun j => !readUse i.id j.op) f.body.toList != 0)
        f.body.toList == 0) := rfl

/-- `f` with the body `b`, everything else unchanged but, if the body has other instruction IDs, the
values carried as bytes (`Func.raw`), which `Sem` does not read. -/
def _root_.Air2Lean.Func.withBody (f : Func) (b : Array Inst) (raw : RawValues := f.raw) : Func :=
  { f with body := b, raw }

section WithBody
variable (f : Func) (b : Array Inst) {raw : RawValues}

theorem operand_withBody (env : Env) (v : Val) : operand (f.withBody b raw) env v = operand f env v := rfl

theorem cellVal_withBody (env : Env) (v : Val) : cellVal (f.withBody b raw) env v = cellVal f env v := rfl

theorem allocVal_withBody {i : Inst} (h : copyAlloc (f.withBody b raw) i.id i.ty = copyAlloc f i.id i.ty)
    (size align : Nat) : allocVal (f.withBody b raw) i size align = allocVal f i size align := by
  simp only [allocVal, h]

theorem refStore_withBody (env : Env) (p v : Val) :
    refStore (f.withBody b raw) env p v = refStore f env p v := rfl

theorem errUnionOperand_withBody (env : Env) (v : Val) :
    errUnionOperand (f.withBody b raw) env v = errUnionOperand f env v := rfl

theorem sliceOperand_withBody (env : Env) (v : Val) :
    sliceOperand (f.withBody b raw) env v = sliceOperand f env v := rfl

theorem indexOperand_withBody (env : Env) (v : Val) :
    indexOperand (f.withBody b raw) env v = indexOperand f env v := rfl

theorem itemLayout_withBody (t : TyId) (a : Nat) : itemLayout (f.withBody b raw) t a = itemLayout f t a := rfl

theorem tyOf_withBody (t : TyId) : tyOf (f.withBody b raw) t = tyOf f t := rfl

theorem pointee_withBody (t : TyId) : pointee? (f.withBody b raw) t = pointee? f t := rfl

theorem layoutOf_withBody : layoutOf (f.withBody b raw) = layoutOf f := rfl

theorem ptrAlignOf_withBody (t : TyId) : ptrAlignOf (f.withBody b raw) t = ptrAlignOf f t := rfl

theorem caseHit_withBody (env : Env) (s : Bool) {w : Nat} (x : BitVec w) (sc : SwitchCase) :
    caseHit (f.withBody b raw) env s x sc = caseHit f env s x sc := rfl

theorem evalMem_withBody (env : Env) (i : Inst) : evalMem (f.withBody b raw) env i = evalMem f env i := by
  obtain ⟨id, ty, op⟩ := i
  cases op <;> rfl

theorem retLoadVal_withBody (env : Env) (id : InstId) (p : Val) :
    retLoadVal (f.withBody b raw) env id p = retLoadVal f env id p := rfl

theorem valOkIn_withBody (n : Nat) (t : TyId) (v : Value) :
    valOkIn (f.withBody b raw) n t v = valOkIn f n t v := by
  induction n generalizing t v with
  | zero => rfl
  | succ n ih =>
    simp only [Func.withBody] at ih
    simp only [valOkIn, Func.withBody]
    split <;> (try rw [ih]) <;> (try simp only [ih]) <;> rfl

theorem argsOk_withBody (ts : List TyId) (args : List Value) :
    argsOk (f.withBody b raw) ts args = argsOk f ts args := by
  induction ts generalizing args with
  | nil => cases args <;> rfl
  | cons t ts ih => cases args <;> simp only [argsOk, valOkIn_withBody, ih]

theorem iteration_withBody (c : Ctx) {α : Type} (body : SM α) :
    iteration { c with func := c.func.withBody b raw } body = iteration c body := rfl

end WithBody

/-! ## The program enters a body only through its tick policy -/

theorem iteration_prog (c : Ctx) (q : Prog) (h : q.ticked c.func.name = c.prog.ticked c.func.name)
    {α : Type} (body : SM α) : iteration { c with prog := q } body = iteration c body := by
  simp only [iteration, h]

/-- A body runs the same in every program with the same loop-tick policy for its function. -/
theorem execBody_prog (c : Ctx) (q : Prog) (h : q.ticked c.func.name = c.prog.ticked c.func.name) :
    ∀ l env, execBody { c with prog := q } l env = execBody c l env := by
  apply execBody.induct c
    (motive2 := fun i rest env => execInst { c with prog := q } i rest env = execInst c i rest env)
    (motive3 := fun s w x cs el env =>
      execSwitch { c with prog := q } s x cs el env = execSwitch c s x cs el env)
    (motive4 := fun id body env => execLoop { c with prog := q } id body env = execLoop c id body env)
  case case1 => intros; simp only [execBody]
  case case2 =>
    intro i rest env ih
    simp only [execBody]
    exact ih
  case case29 =>
    intro s w x el env ih
    simpa only [execSwitch] using ih
  case case30 =>
    intro s w x sc more el env ihb ihm
    simp only [execSwitch, ihb, ihm]
  case case31 =>
    intro id body env ih
    simp only [execLoop, iteration_prog c q h, ih]
  all_goals
    intro i
    obtain ⟨id, ty, op⟩ := i
    intro rest env
    intros
    simp only at *
    subst_vars
    simp_all only [execInst, ite_true, ite_false, Bool.false_eq_true]
    try rfl

/-- A function runs the same in every program with the same tick policy for it. -/
theorem execFunc_prog (p q : Prog) (o : Oracle) (f : Func) (args : List Value)
    (h : q.tickPolicy f.name = p.tickPolicy f.name) : execFunc q o f args = execFunc p o f args := by
  have hl : q.ticked f.name = p.ticked f.name := congrArg TickPolicy.loop h
  have he : q.entryTicked f.name = p.entryTicked f.name := congrArg TickPolicy.entry h
  have hf : q.framed f.name = p.framed f.name := congrArg TickPolicy.frame h
  have hb := execBody_prog ⟨p, f, args, o, fun _ => none⟩ q hl f.body.toList (fun _ => none)
  simp only [execFunc, he, hf]
  simp only at hb
  rw [hb]

/-! ## The program analyses read each function through its local facts -/

section Analyses
variable (g : Func → Func) (funcs : Array Func)

theorem fnRefs_map (hglobals : ∀ f, (g f).globals = f.globals) (htypes : ∀ f, (g f).types = f.types)
    (habi : ∀ f, (g f).abiCalls = f.abiCalls) :
    fnRefs (funcs.map g) = fnRefs funcs := by
  simp only [fnRefs, Array.foldl_map, hglobals, htypes, habi]

variable (hname : ∀ f, (g f).name = f.name)
  (hrefs : fnRefs (funcs.map g) = fnRefs funcs)
  (hcallees : ∀ f refs, (g f).callees refs = f.callees refs)
include hname hrefs hcallees

theorem memoryFunctions_map (hmem : ∀ f, (g f).usesMemoryLocally = f.usesMemoryLocally)
    (ext : Array String) : memoryFunctions (funcs.map g) ext = memoryFunctions funcs ext := by
  simp only [memoryFunctions, hrefs, Array.filterMap_map, Function.comp_def]
  simp only [hname, hmem, hcallees, Array.size_map]

theorem concFunctions_map (hsync : ∀ f, (g f).syncLocally = f.syncLocally)
    (hopen : ∀ f, (g f).hasOpenCall = f.hasOpenCall)
    (hshared : ∀ f, (g f).sharedLocally = f.sharedLocally) (htasks : ∀ f, (g f).tasks = f.tasks)
    (models : Array String) :
    concFunctions (funcs.map g) models = concFunctions funcs models := by
  have hclosure : ∀ refs n conc reached,
      concClosure (funcs.map g) models refs n conc reached =
        concClosure funcs models refs n conc reached := by
    intro refs n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro conc reached
      simp only [concClosure, Array.filterMap_map, Array.flatMap_map, Function.comp_def, Func.runs,
        ih]
      simp only [hname, hopen, hshared, hcallees]
      rfl
  simp only [concFunctions, hrefs, hclosure, Array.filterMap_map, Array.flatMap_map,
    Function.comp_def]
  simp only [hname, hsync, htasks, Array.size_map]

omit hcallees in
theorem callGroups_map (hcalleesOf : ∀ names refs f, calleesOf names refs (g f) = calleesOf names refs f) :
    callGroups (funcs.map g) =
      (callGroups funcs).map fun (members, recursive) => (members.map g, recursive) := by
  have hnames : (funcs.map g).map (·.name) = funcs.map (·.name) := by
    simp only [Array.map_map, Function.comp_def, hname]
  simp only [callGroups, hnames, hrefs, Graph.callGroupsBy_map, hname, hcalleesOf]

end Analyses

theorem recursiveIn_map (g : Func → Func) (hname : ∀ f, (g f).name = f.name)
    (groups : Array (Array Func × Bool)) (name : String) :
    recursiveIn (groups.map fun (members, recursive) => (members.map g, recursive)) name =
      recursiveIn groups name := by
  simp only [recursiveIn, Array.any_map, Function.comp_def, hname]

/-- **The tick policies of a rewritten program** are the original ones when the rewrite keeps
every function's name, globals, types, C-ABI conversions and local memory, sync, shared-step, task
and callee facts. -/
theorem tickPolicy_map (p q : Prog) (g : Func → Func) (hq : q.funcs = p.funcs.map g)
    (hm : q.models = p.models) (hname : ∀ f, (g f).name = f.name)
    (hglobals : ∀ f, (g f).globals = f.globals) (htypes : ∀ f, (g f).types = f.types)
    (habi : ∀ f, (g f).abiCalls = f.abiCalls)
    (hmem : ∀ f, (g f).usesMemoryLocally = f.usesMemoryLocally)
    (hsync : ∀ f, (g f).syncLocally = f.syncLocally)
    (hopen : ∀ f, (g f).hasOpenCall = f.hasOpenCall)
    (hshared : ∀ f, (g f).sharedLocally = f.sharedLocally) (htasks : ∀ f, (g f).tasks = f.tasks)
    (hcallees : ∀ f refs, (g f).callees refs = f.callees refs)
    (hcalleesOf : ∀ names refs f, calleesOf names refs (g f) = calleesOf names refs f)
    (name : String) : q.tickPolicy name = p.tickPolicy name := by
  have hrefs := fnRefs_map g p.funcs hglobals htypes habi
  simp only [Program.tickPolicy, Program.ticked, Program.entryTicked, Program.framed, Program.recursive,
    Program.usesMemory, Program.concurrent, Program.memFuncs, Program.concFuncs, Program.modelNames,
    Program.groups,
    hq, hm, memoryFunctions_map g p.funcs hname hrefs hcallees hmem,
    concFunctions_map g p.funcs hname hrefs hcallees hsync hopen hshared htasks,
    callGroups_map g p.funcs hname hrefs hcalleesOf, recursiveIn_map g hname]

/-! ## The whole-program lift -/

theorem lookup_map (p q : Prog) (g : Func → Func) (hq : q.funcs = p.funcs.map g)
    (hname : ∀ f, (g f).name = f.name) (name : String) :
    q.lookup name = (p.lookup name).map g := by
  simp only [Program.lookup, hq, Array.find?_map, Function.comp_def, hname]

open Lean.Order in
/-- **A whole-program rewrite preserves the program's semantics** when it keeps the names and
tick policies and preserves each function's execution under both programs' own oracles. -/
theorem run_map (p q : Prog) (g : Func → Func) (hq : q.funcs = p.funcs.map g)
    (hname : ∀ f, (g f).name = f.name) (hpol : ∀ name, q.tickPolicy name = p.tickPolicy name)
    (hexec : ∀ o, (o = run p ∨ o = run q) → ∀ f args, execFunc q o (g f) args = execFunc q o f args) :
    run q = run p := by
  apply PartialOrder.rel_antisymm
  · apply run_le_of_fixpoint q (run p)
    intro name f' args hf' _
    rw [lookup_map p q g hq hname] at hf'
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hf'
    rw [hexec _ (.inl rfl), execFunc_prog p q _ f args (hpol _), run_of_lookup hf]
  · apply run_le_of_fixpoint p (run q)
    intro name f args hf _
    have hgf : q.lookup name = some (g f) := by rw [lookup_map p q g hq hname, hf]; rfl
    rw [run_of_lookup hgf, hexec _ (.inr rfl), execFunc_prog p q _ f args (hpol _)]

open Lean.Order in
/-- `run_map` for a certified subprogram's semantics. -/
theorem runOn_map (p q : Prog) (names : List String) (g : Func → Func) (hq : q.funcs = p.funcs.map g)
    (hname : ∀ f, (g f).name = f.name) (hpol : ∀ name, q.tickPolicy name = p.tickPolicy name)
    (hexec : ∀ o, (o = runOn p names ∨ o = runOn q names) → ∀ f args,
      execFunc q o (g f) args = execFunc q o f args) :
    runOn q names = runOn p names := by
  apply PartialOrder.rel_antisymm
  · apply runOn_le_of_fixpoint q names (runOn p names)
    intro name f' args hn hf' _
    rw [lookup_map p q g hq hname] at hf'
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hf'
    rw [hexec _ (.inl rfl), execFunc_prog p q _ f args (hpol _), runOn_of_lookup hn hf]
  · apply runOn_le_of_fixpoint p names (runOn q names)
    intro name f args hn hf _
    have hgf : q.lookup name = some (g f) := by rw [lookup_map p q g hq hname, hf]; rfl
    rw [runOn_of_lookup hn hgf, hexec _ (.inr rfl), execFunc_prog p q _ f args (hpol _)]

/-- **A relation of the bodies is a relation of the functions**: `f` and `f` with the body `b`, whose
bodies run in the relation `r` from the empty frame and environment. The argument check, the entry
tick, the frame's charge and the frees at the return read nothing of the body. -/
theorem execFunc_of_body {r : Rel} (prog : Prog) (o : Oracle) (f : Func) (b : Array Inst)
    (args : List Value)
    (hs : RlM r
      ((execBody ⟨prog, f, args, o, fun _ => none⟩ f.body.toList (fun _ => none)).run {})
      ((execBody ⟨prog, f.withBody b, args, o, fun _ => none⟩ b.toList (fun _ => none)).run {})) :
    RlM r (execFunc prog o f args) (execFunc prog o (f.withBody b) args) := by
  simp only [execFunc, argsOk_withBody, show (f.withBody b).params = f.params from rfl,
    show (f.withBody b).name = f.name from rfl, show (f.withBody b).body = b from rfl]
  by_cases h : argsOk f f.params.toList args = true
  · simp only [h, ↓reduceIte]
    have hk := RlM.bind hs fun (p : Exit × Frame) => RlM.refl (do
      p.2.blocks.forM Zig.free
      if prog.framed f.name then Zig.leaveFrame
      match p.1 with
      | .ret v => pure v
      | _ => StateT.lift stuck : MemM Value)
    by_cases ht : prog.entryTicked f.name = true <;> by_cases hf : prog.framed f.name = true <;>
      simp only [ht, hf, Bool.false_eq_true, ↓reduceIte] at hk ⊢ <;>
      first
        | exact hk
        | exact RlM.bind_right fun _ => hk
        | exact RlM.bind_right fun _ => RlM.bind_right fun _ => hk
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact RlM.refl _

end Air2Lean.Sem
