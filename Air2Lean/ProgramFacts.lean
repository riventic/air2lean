import Air2Lean.Program
/-!
# The step policies from a table of facts

`Program.tickPolicies` reads a few facts of each function: its name, its callees, and whether its own
instructions use memory, sync or shared state. The definition computes them from the body wherever an
analysis asks for them, once per round and per edge. Compiled code shares the results; the kernel does not,
and evaluates the bodies again until it runs out of memory.

An AIR certificate therefore states the facts as a literal table (`FuncFacts`, one kernel evaluation of the
bodies) and evaluates the analyses on that table. `Program.tickPolicies_of_facts` proves that the result is
`Program.tickPolicies`, for every program.
-/

namespace Air2Lean

/-- What the program analyses read of a function. -/
structure FuncFacts where
  name : String
  /-- `Func.callees` -/
  callees : Array String
  /-- `calleesOf`: the edges of the call graph. -/
  edges : Array String
  /-- `Func.tasks` -/
  tasks : Array String
  /-- `Func.usesMemoryLocally` -/
  mem : Bool
  /-- `Func.syncLocally` -/
  sync : Bool
  /-- `Func.sharedLocally` -/
  shared : Bool
  /-- `Func.hasOpenCall` -/
  opens : Bool
  deriving DecidableEq, Repr

/-- The facts of `f` in a program with the functions `names` and the address-taken functions `refs`. -/
def FuncFacts.of (names : Array String) (refs : Array (String × String)) (f : Func) : FuncFacts :=
  { name := f.name, callees := f.callees refs, edges := calleesOf names refs f, tasks := f.tasks,
    mem := f.usesMemoryLocally, sync := f.syncLocally, shared := f.sharedLocally, opens := f.hasOpenCall }

namespace FuncFacts

/-- The bytes `bs` as digits after `n`. -/
def digits (n : Nat) (bs : List UInt8) : Nat := bs.foldl (fun n b => n * 256 + b.toNat) n

/-- The bytes of a name as one number, with a leading 1. -/
def key (s : String) : Nat := digits 1 s.toByteArray.data.toList

/-- `==` of names. The kernel compares two strings byte by byte, and about 25 thousand times for a program
with 200 address-taken functions. It computes `key` once for each name and compares numbers natively. -/
def same (a b : String) : Bool := Nat.beq (key a) (key b)

theorem digits_pos (bs : List UInt8) : ∀ n, 0 < n → 0 < digits n bs := by
  induction bs with
  | nil => exact fun _ h => h
  | cons b bs ih => exact fun n h => ih _ (Nat.add_pos_left (Nat.mul_pos h (by decide)) _)

theorem digits_inj : ∀ as bs : List UInt8, digits 1 as.reverse = digits 1 bs.reverse → as = bs
  | [], [], _ => rfl
  | [], b :: bs, h | b :: bs, [], h => by
    have := digits_pos bs.reverse 1 (by decide)
    simp only [digits, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.reverse_nil] at h this
    omega
  | a :: as, b :: bs, h => by
    simp only [digits, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hab : a = b := UInt8.toNat_inj.1 (by omega)
    have := digits_inj as bs (by simp only [digits]; omega)
    rw [hab, this]

theorem key_inj {a b : String} (h : key a = key b) : a = b := by
  have := digits_inj a.toByteArray.data.toList.reverse b.toByteArray.data.toList.reverse
    (by simpa only [List.reverse_reverse, key] using h)
  exact String.toByteArray_inj.1 (ByteArray.ext (Array.toList_inj.1 (List.reverse_inj.1 this)))

theorem same_eq (a b : String) : same a b = (a == b) := by
  rw [Bool.eq_iff_iff, same, Nat.beq_eq, beq_iff_eq]
  exact ⟨key_inj, fun h => h ▸ rfl⟩

/-- `same` as the equality of names. The definitions below take the equality as an argument: a certificate
evaluates them with this one (`Program.tickPolicies_of_facts`), and the proofs use the usual one (`byKey_eq`). -/
@[instance_reducible] def byKey : BEq String := ⟨same⟩

theorem byKey_eq : byKey = instBEqOfDecidableEq :=
  congrArg BEq.mk (funext fun a => funext fun b => same_eq a b)

/-- `Array.contains` on names. The loop of `Array.any` indexes the array, and the kernel walks the list from its
head for each index. -/
def has [BEq String] (xs : Array String) (a : String) : Bool := xs.toList.any (a == ·)

theorem has_eq (xs : Array String) (a : String) : has xs a = xs.contains a := by
  rw [has, Array.any_toList]
  rfl

/-- The references without repetition, in the order of their first occurrence; `seen` has those before. The type
of a function can have several hundred characters, so it is compared only for the same function, and by the usual
equality, which stops at the first difference. -/
def distinct [BEq String] : List (String × String) → List (String × String) → List (String × String)
  | [], _ => []
  | r :: rest, seen =>
    if seen.any fun s => s.2 == r.2 && decide (s.1 = r.1) then distinct rest seen
    else r :: distinct rest (r :: seen)

/-- `fnRefs` -/
def refsOf [BEq String] (funcs : Array Func) : Array (String × String) :=
  (distinct ((funcs.toList.flatMap fun f => f.globals.toList.filterMap fun g =>
      match g.init, f.types[g.ty]? with
      | some (.func nm ..), some (.other tn) => some (tn, nm)
      | _, _ => none) ++
    funcs.toList.flatMap fun f => f.abiCalls.toList.filterMap fun c => c.via.map (·, c.callee)) []).toArray

theorem foldl_distinct (rs : List (String × String)) : ∀ (seen : List (String × String))
    (acc : Array (String × String)), (∀ r, r ∈ seen ↔ r ∈ acc) →
    rs.foldl (fun acc r => if acc.contains r then acc else acc.push r) acc =
      acc ++ (distinct rs seen).toArray := by
  induction rs with
  | nil => intros; simp [distinct]
  | cons r rest ih =>
    intro seen acc h
    have hc : (seen.any fun s => s.2 == r.2 && decide (s.1 = r.1)) = acc.contains r := by
      rw [Bool.eq_iff_iff, List.any_eq_true, Array.contains_iff_mem, ← h]
      constructor
      · rintro ⟨s, hm, he⟩
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
        exact Prod.ext he.2 he.1 ▸ hm
      · exact fun hm => ⟨_, hm, by simp⟩
    rw [List.foldl_cons, distinct, hc]
    split
    · exact ih seen acc h
    · rw [ih (r :: seen) (acc.push r) fun x => by simp [h, or_comm]]
      simp

theorem refsOf_eq (funcs : Array Func) : refsOf funcs = fnRefs funcs := by
  have h := foldl_distinct ((funcs.toList.flatMap fun f => f.globals.toList.filterMap fun g =>
      match g.init, f.types[g.ty]? with
      | some (.func nm ..), some (.other tn) => some (tn, nm)
      | _, _ => none) ++
    funcs.toList.flatMap fun f => f.abiCalls.toList.filterMap fun c => c.via.map (·, c.callee)) [] #[] (by simp)
  rw [refsOf, ← Array.empty_append (xs := List.toArray _), ← h, fnRefs]
  simp only [List.foldl_append, List.foldl_flatMap, List.foldl_filterMap, Array.foldl_toList]
  congr 1
  · funext acc f
    congr 1
    funext acc c
    cases c.via <;> rfl
  · congr 1
    funext acc f
    congr 1
    funext acc g
    generalize g.init = a, f.types[g.ty]? = b
    rcases a with _ | a <;> rcases b with _ | b <;> try rfl
    all_goals cases a <;> try rfl
    all_goals cases b <;> rfl

/-- `memoryFunctions` on the facts. -/
def memory [BEq String] (fs : List FuncFacts) (models : Array String) : Array String := Id.run do
  let mut mem := models ++ (fs.filterMap fun f => if f.mem then some f.name else none).toArray
  for _ in [:fs.length] do
    let next := (fs.filterMap fun f =>
      if !has mem f.name && f.callees.toList.any (has mem) then some f.name else none).toArray
    if next.isEmpty then return mem
    mem := mem ++ next
  return mem

/-- `concClosure` on the facts. -/
def concClosure [BEq String] (fs : List FuncFacts) (models : Array String) (refs : Array (String × String)) :
    Nat → Array String → Array String → Array String
  | 0, conc, _ => conc
  | n + 1, conc, reached =>
    let run := (fs.flatMap fun f =>
      if has conc f.name || has reached f.name then
        f.callees.toList ++ if f.opens then refs.toList.map (·.2) else []
      else []).toArray
    let nextReached := (fs.filterMap fun f =>
      if !has reached f.name && has run f.name then some f.name else none).toArray
    let nextConc := (fs.filterMap fun f =>
      if !has conc f.name && (f.callees.toList.any (has conc) ||
          ((has reached f.name || has nextReached f.name) &&
            (f.shared || f.callees.toList.any (has models))))
      then some f.name else none).toArray
    if nextReached.isEmpty && nextConc.isEmpty then conc
    else concClosure fs models refs n (conc ++ nextConc) (reached ++ nextReached)

/-- `concFunctions` on the facts. -/
def conc [BEq String] (fs : List FuncFacts) (models : Array String) (refs : Array (String × String)) :
    Array String :=
  let conc := (fs.filterMap fun f => if f.sync then some f.name else none).toArray
  let tasks := (fs.flatMap fun f => f.tasks.toList).toArray
  if conc.isEmpty && tasks.isEmpty then #[]
  else concClosure fs models refs (2 * fs.length) conc tasks

/-- `Program.tickPolicies` on the facts. -/
def tickPolicies [BEq String] (fs : List FuncFacts) (models : Array String) (refs : Array (String × String)) :
    List (String × TickPolicy) :=
  let groups := Graph.callGroupsBy fs.toArray (·.name) (·.edges)
  let mem := memory fs models
  let conc := conc fs models refs
  fs.map fun f =>
    (f.name, TickPolicy.of
      (groups.toList.any fun (members, recursive) => recursive && members.toList.any (·.name == f.name))
      (has mem f.name) (has conc f.name))

/-- The equality of two lists by `r`. A comparison of two equal literals by `DecidableEq` reads every byte of
every string. -/
def eqAll {α : Type} (r : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => r a b && eqAll r as bs
  | _, _ => false

theorem eq_of_eqAll {α : Type} {r : α → α → Bool} (hr : ∀ a b, r a b = true → a = b) :
    ∀ as bs : List α, eqAll r as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [eqAll, Bool.and_eq_true] at h
    rw [hr a b h.1, eq_of_eqAll hr as bs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [eqAll] at h

/-- The equality of two entries. -/
def eqFacts [BEq String] (a b : FuncFacts) : Bool :=
  a.name == b.name && eqAll (· == ·) a.callees.toList b.callees.toList &&
  eqAll (· == ·) a.edges.toList b.edges.toList && eqAll (· == ·) a.tasks.toList b.tasks.toList &&
  a.mem == b.mem && a.sync == b.sync && a.shared == b.shared && a.opens == b.opens

theorem eq_of_eqFacts (a b : FuncFacts) (h : eqFacts a b = true) : a = b := by
  have hs := eq_of_eqAll (r := fun (a b : String) => a == b) fun _ _ => eq_of_beq
  simp only [eqFacts, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  cases a; cases b
  simp only [FuncFacts.mk.injEq]
  exact ⟨h1, Array.toList_inj.1 (hs _ _ h2), Array.toList_inj.1 (hs _ _ h3), Array.toList_inj.1 (hs _ _ h4),
    h5, h6, h7, h8⟩

variable (names : Array String) (funcs : Array Func) (models : Array String)

theorem memory_of :
    memory (funcs.toList.map (.of names (fnRefs funcs))) models = memoryFunctions funcs models := by
  simp only [memory, memoryFunctions, has_eq, List.filterMap_map, Function.comp_def, FuncFacts.of,
    List.length_map, Array.length_toList, Array.any_toList, ← List.filterMap_toArray, Array.toArray_toList]
  rfl

theorem run_of (refs : Array (String × String)) (conc reached : Array String) :
    ((funcs.toList.map (.of names refs)).flatMap fun f : FuncFacts => if has conc f.name || has reached f.name then
        f.callees.toList ++ if f.opens then refs.toList.map (·.2) else [] else []).toArray =
      funcs.flatMap fun f => if conc.contains f.name || reached.contains f.name then f.runs refs else #[] := by
  apply Array.toList_inj.1
  rw [Array.toList_flatMap, List.flatMap_map]
  refine congrArg (List.flatMap · _) (funext fun f => ?_)
  simp only [has_eq]
  show (if conc.contains f.name || reached.contains f.name then
    (f.callees refs).toList ++ if f.hasOpenCall then _ else _ else _) = _
  split
  · rw [Func.runs, Array.toList_append]
    split <;> simp
  · rfl

theorem concClosure_of (refs : Array (String × String)) (n : Nat) : ∀ conc reached : Array String,
    concClosure (funcs.toList.map (.of names refs)) models refs n conc reached =
      Air2Lean.concClosure funcs models refs n conc reached := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro conc reached
    simp only [concClosure, Air2Lean.concClosure, run_of]
    simp only [has_eq, List.filterMap_map, Function.comp_def, FuncFacts.of, ih, Array.any_toList, ← List.filterMap_toArray,
      Array.toArray_toList]
    rfl

theorem conc_of : conc (funcs.toList.map (.of names (fnRefs funcs))) models (fnRefs funcs) =
    concFunctions funcs models := by
  simp only [conc, concFunctions, concClosure_of, List.filterMap_map, List.flatMap_map,
    Function.comp_def, FuncFacts.of, List.length_map, Array.length_toList, ← List.filterMap_toArray,
    Array.toArray_toList]
  rw [show (funcs.toList.flatMap fun f => f.tasks.toList).toArray = funcs.flatMap Func.tasks from
    Array.toList_inj.1 Array.toList_flatMap.symm]
  rfl

/-! ## The facts of a function by structural recursion

`flattenInst` recurses on a size, and `Func.allInsts` appends one instruction at a time. The kernel pays about
1 MB for each instruction, and a reader of the result walks through every append again. `ofInsts` computes the
same facts from a list that each step extends at its head. -/

/-- `Func.allInsts` as a worklist: each step emits one instruction and puts its bodies in front. -/
def instsOf : Nat → List Inst → List Inst
  | 0, _ => []
  | _, [] => []
  | n + 1, i :: rest => i :: instsOf n (i.op.effects.control.bodies.toList.flatMap (·.toList) ++ rest)

/-- `n` steps visit every instruction of the worklist. -/
def visitsAll : Nat → List Inst → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, i :: rest => visitsAll n (i.op.effects.control.bodies.toList.flatMap (·.toList) ++ rest)

theorem flattenInst_step (acc : Array Inst) (i : Inst) :
    flattenInst acc i =
      (i.op.effects.control.bodies.toList.flatMap (·.toList)).foldl flattenInst (acc.push i) := by
  rw [flattenInst, flattenOp]
  simp only [Array.foldl_attach]
  rw [Array.foldl_attach (f := fun (acc : Array Inst) (b : Array Inst) => b.foldl flattenInst acc)]
  simp only [List.foldl_flatMap, Array.foldl_toList]

theorem foldl_flattenInst : ∀ (n : Nat) (work : List Inst) (acc : Array Inst), visitsAll n work = true →
    work.foldl flattenInst acc = acc ++ (instsOf n work).toArray
  | 0, [], acc, _ | _ + 1, [], acc, _ => by simp [instsOf]
  | 0, _ :: _, _, h => by simp [visitsAll] at h
  | n + 1, i :: rest, acc, h => by
    rw [List.foldl_cons, flattenInst_step, ← List.foldl_append, foldl_flattenInst n _ _ h]
    simp [instsOf]

theorem allInsts_of {f : Func} {n : Nat} (h : visitsAll n f.body.toList = true) :
    f.allInsts = (instsOf n f.body.toList).toArray := by
  rw [Func.allInsts, ← Array.foldl_toList, foldl_flattenInst n _ _ h]
  simp

section
variable (f : Func) (is : List Inst)

/-- `Func.calleeValFnTy?` -/
def fnTy? : Val → Option String
  | .inst id => (is.find? (·.id == id)).bind fun i => fnPtrTyName? f.types i.ty
  | .ptrConst ty .. => fnPtrTyName? f.types ty
  | _ => none

/-- `Func.indirectCallees` -/
def indirect [BEq String] (refs : Array (String × String)) : List String :=
  is.flatMap fun i => match i.op with
    | .call v _ => match fnTy? f is v with
      | some tn => refs.toList.filterMap fun (t, nm) => if t = tn then some nm else none
      | none => []
    | _ => []

/-- `Func.hasOpenCall` -/
def openCall [BEq String] : Bool :=
  !f.openFnTys.isEmpty && is.any fun i => match i.op with
    | .call v _ => (fnTy? f is v).any f.openFnTys.contains
    | _ => false

/-- `Func.operandTy?` -/
def operandTy? : Val → Option TyId
  | .inst id => (is.find? (·.id == id)).map (·.ty)
  | v => v.constTy?

/-- `Func.sharedStepAt` -/
def sharedStep (i : Inst) : Bool :=
  let e := i.op.effectsIn f.ioModel
  e.shared || i.op.isDeviceAsm f.dialect.arch || i.op.isEnvReadAsm f.dialect.arch ||
  e.access.any fun (v, _) => (operandTy? is v).any (volatilePtrTy f.types f.layouts)

/-- `FuncFacts.of` on the instructions `is` of `f`. -/
def ofInsts [BEq String] (names : Array String) (refs : Array (String × String)) : FuncFacts :=
  { name := f.name
    callees := (is.filterMap (fun i => match i.op with
      | .call (.func nm false ..) _ => some nm
      | _ => none) ++ indirect f is refs).toArray
    edges := Graph.dedupKeys ((is.flatMap (fun i => match i.op with
      | .call (.func nm _ spawnFn) _ => (nm :: spawnFn.toList).filter (has names)
      | _ => []) ++ (indirect f is refs).filter (has names)).toArray)
    tasks := (is.filterMap fun i => match i.op with
      | .call (.func _ _ (some task)) _ => some task
      | _ => none).toArray
    mem := f.usesMemoryLocally
    sync := is.any (fun i => (i.op.effectsIn f.ioModel).sync) || openCall f is
    shared := is.any (sharedStep f is)
    opens := openCall f is }

variable {f is} (h : f.allInsts = is.toArray)
include h

theorem fnTy?_eq (v : Val) : f.calleeValFnTy? v = fnTy? f is v := by
  cases v <;> simp only [Func.calleeValFnTy?, fnTy?, Func.calleeFnTy?, h, List.find?_toArray]
  rfl

theorem operandTy?_eq (v : Val) : f.operandTy? v = operandTy? is v := by
  cases v <;> simp only [Func.operandTy?, operandTy?, h, List.find?_toArray]

theorem indirect_eq (refs : Array (String × String)) :
    f.indirectCallees refs = (indirect f is refs).toArray := by
  apply Array.toList_inj.1
  simp only [Func.indirectCallees, indirect, h, fnTy?_eq h, List.flatMap_toArray]
  refine congrArg (List.flatMap · is) (funext fun i => ?_)
  obtain ⟨_, _, op⟩ := i
  cases op <;> try rfl
  rename_i v _
  dsimp only
  cases fnTy? f is v
  · rfl
  · simp only [beq_iff_eq, Array.toList_filterMap]

theorem openCall_eq : f.hasOpenCall = openCall f is := by
  simp only [Func.hasOpenCall, openCall, h, fnTy?_eq h, List.any_toArray]
  try rfl

theorem of_eq_ofInsts (names : Array String) (refs : Array (String × String)) :
    FuncFacts.of names refs f = ofInsts f is names refs := by
  simp only [FuncFacts.of, ofInsts, FuncFacts.mk.injEq, true_and, openCall_eq h, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Func.callees, indirect_eq h, h, List.filterMap_toArray, List.append_toArray]
    rfl
  · have hn : has names = names.contains := funext (has_eq names)
    simp only [calleesOf, indirect_eq h, h, hn]
    refine congrArg dedupNames (Array.toList_inj.1 ?_)
    simp only [List.flatMap_toArray, Array.toList_append, List.filter_toArray]
    refine congrArg (· ++ _) (congrArg (List.flatMap · is) (funext fun i => ?_))
    obtain ⟨_, _, op⟩ := i
    cases op <;> try rfl
    rename_i callee _
    cases callee <;> try rfl
    simp only [Array.toList_filter, Array.toList_append, Option.toList_toArray, List.filter_append, List.filter_cons]
    split <;> simp_all
  · simp only [Func.tasks, h, List.filterMap_toArray]
    rfl
  · simp only [Func.syncLocally, h, List.any_toArray, openCall_eq h]
  · simp only [Func.sharedLocally, h, List.any_toArray]
    congr 1; funext i
    simp only [Func.sharedStepAt, sharedStep, operandTy?_eq h]
end

/-- `fs` has the facts of every function of `p`. -/
def checks [BEq String] (p : Program) (n : Nat) (fs : List FuncFacts) : Bool :=
  let names := p.funcs.map (·.name)
  let refs := refsOf p.funcs
  eqAll eqFacts (p.funcs.toList.map fun f => ofInsts f (instsOf n f.body.toList) names refs) fs

/-- The analyses on `fs` give the policies `xs`. -/
def gives [BEq String] (p : Program) (fs : List FuncFacts) (xs : Array (String × TickPolicy)) : Bool :=
  eqAll (fun a b => a.1 == b.1 && decide (a.2 = b.2)) (tickPolicies fs p.modelNames (refsOf p.funcs)) xs.toList

end FuncFacts

/-- **The step policies of a program are those of its facts.** A certificate gives the number of steps `n`
and the table `fs` as literals, and proves the premises by evaluation. `hn` fails for an `n` that does not
visit every instruction. -/
theorem Program.tickPolicies_of_facts {p : Program} (n : Nat) (fs : List FuncFacts)
    {xs : Array (String × TickPolicy)}
    (hn : p.funcs.toList.all (FuncFacts.visitsAll n ·.body.toList) = true)
    (hf : @FuncFacts.checks FuncFacts.byKey p n fs = true)
    (h : @FuncFacts.gives FuncFacts.byKey p fs xs = true) : p.tickPolicies = xs := by
  rw [FuncFacts.byKey_eq] at hf h
  have hf := FuncFacts.eq_of_eqAll FuncFacts.eq_of_eqFacts _ _ hf
  have h := Array.toList_inj.1 (FuncFacts.eq_of_eqAll (fun a b h => by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact Prod.ext h.1 h.2) _ _ h)
  rw [FuncFacts.refsOf_eq] at hf h
  have hf : p.funcs.toList.map (.of (p.funcs.map (·.name)) (fnRefs p.funcs)) = fs := by
    rw [← hf]
    exact List.map_congr_left fun f hm =>
      FuncFacts.of_eq_ofInsts (FuncFacts.allInsts_of (List.all_eq_true.1 hn f hm)) _ _
  subst hf
  rw [← h]
  have hg (name : String) :
      ((Graph.callGroupsBy (p.funcs.map (FuncFacts.of (p.funcs.map (·.name)) (fnRefs p.funcs)))
          (·.name) (·.edges)).toList.any fun (members, recursive) =>
            recursive && members.toList.any (·.name == name)) = recursiveIn p.groups name := by
    rw [Graph.callGroupsBy_map, Array.any_toList, Array.any_map]
    simp only [Function.comp_def, Array.any_toList, Array.any_map]
    rfl
  simp only [FuncFacts.memory_of, FuncFacts.conc_of, FuncFacts.has_eq, List.map_map,
    ← List.map_toArray, Array.toArray_toList]
  exact Array.map_congr_left fun f _ => by
    simp only [Function.comp_def, FuncFacts.of]
    exact congrArg (fun r => (f.name, TickPolicy.of r _ _)) (hg f.name).symm

end Air2Lean
