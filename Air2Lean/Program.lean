import Air2Lean.ModelRegistry
import Air2Lean.ProgramEnv
import Init.Data.Array.Find
import Init.Data.Array.Lemmas

/-!
# Original source programs

The emitter, reference semantics and certificates share this finite original program. Its
memory effects, concurrency effects and recursive call groups are derived from the complete
source functions and validated external-model bindings, before helper extraction or certificate
fragmentation. There is no second lookup or independently selectable instrumentation policy.
-/

namespace Air2Lean

namespace Graph

/-- Keep the first occurrence of each graph key, retaining successor order. -/
def dedupKeys {κ : Type} [BEq κ] (a : Array κ) : Array κ :=
  a.foldl (fun acc x => if acc.contains x then acc else acc.push x) #[]

/-- One finite adjacency table from the producer's nodes and references. References to external
declarations are excluded from this graph; they cannot form a component with its nodes. -/
private def successorTable {α κ : Type} [BEq κ] (nodes : Array α) (key : α → κ)
    (successors : α → Array κ) : Array (κ × Array κ) :=
  let keys := nodes.map key
  nodes.map fun node => (key node, dedupKeys ((successors node).filter keys.contains))

/-- The successors of `k` in a table (`successorTable`). Each walk binds the table as a value
first and passes `successorsIn table` to the walks, which are not specialized
(`@[nospecialize]`): a specialized walk over a successor function that builds the table itself
rebuilt it, calling `successors` on every node, at each lookup (threadsync: `emit` 0.02 s ->
0.45 s, docs/perf-budgets.md). -/
private def successorsIn {κ : Type} [BEq κ] (edges : Array (κ × Array κ)) (k : κ) : Array κ :=
  ((edges.find? (·.1 == k)).map (·.2)).getD #[]

/-- The single bounded DFS used by both source-function and emitted-declaration graphs. -/
@[nospecialize] private def topoVisitCore {α κ : Type} [BEq κ] (nodes : Array α) (key : α → κ)
    (next : κ → Array κ) (vo : Array κ × Array α) (name : κ) : Array κ × Array α :=
  let rec visit : Nat → (Array κ × Array α) → κ → Array κ × Array α
    | 0, state, _ => state
    | depth + 1, (visited, order), name =>
      if visited.contains name then (visited, order)
      else
        let visited := visited.push name
        match nodes.find? (fun node => key node == name) with
        | none => (visited, order)
        | some node =>
          let (visited, order) := (next name).foldl (visit depth) (visited, order)
          (visited, order.push node)
  -- A descent expands a new node key. The extra step processes the final already-visited
  -- or absent key after at most `nodes.size` expansions.
  visit (nodes.size + 1) vo name

@[nospecialize] private def topoOrderCore {α κ : Type} [BEq κ] (nodes : Array α) (key : α → κ)
    (next : κ → Array κ) : Array α :=
  ((nodes.map key).foldl (topoVisitCore nodes key next) (#[], #[])).2

@[nospecialize] private def reachableCore {κ : Type} [BEq κ] (keys : Array κ) (nextOf : κ → Array κ)
    (name : κ) : Array κ := Id.run do
  let mut seen := #[]
  let mut todo := [name]
  -- Each successor is in `keys` and is added to `seen` before another node is processed.
  -- It is enqueued once; only the initial key can occur once more through a cycle.
  for _ in [:keys.size + 1] do
    let n :: rest := todo | return seen
    let next := (nextOf n).toList.filter (!seen.contains ·)
    seen := seen ++ next.toArray
    todo := rest ++ next
  return seen

def topoOrderBy {α κ : Type} [BEq κ] (nodes : Array α) (key : α → κ)
    (successors : α → Array κ) : Array α :=
  let table := successorTable nodes key successors
  topoOrderCore nodes key (successorsIn table)

/-- The internal node keys reachable by one or more edges, in discovery order. -/
def reachableBy {α κ : Type} [BEq κ] (nodes : Array α) (key : α → κ)
    (successors : α → Array κ) (name : κ) : Array κ :=
  let table := successorTable nodes key successors
  reachableCore (nodes.map key) (successorsIn table) name

/-- Tarjan's walk over node positions (`sccVisit`). `index` holds the preorder number plus one
(0: unvisited); `comp` the component of every finished member, `flags` the recursive flag of
every component in completion order. -/
structure SccState where
  index : Array Nat
  low : Array Nat
  onStack : Array Bool
  stack : Array Nat
  comp : Array Nat
  post : Array Nat
  flags : Array Bool
  counter : Nat

/-- Pop the component of `root` off the Tarjan stack as component `id`. -/
def sccPop (root id : Nat) : Nat → SccState → SccState
  | 0, s => s
  | fuel + 1, s =>
    match s.stack.back? with
    | none => s
    | some w =>
      let s := { s with stack := s.stack.pop, onStack := s.onStack.set! w false,
                        comp := s.comp.set! w id }
      if w == root then s else sccPop root id fuel s

/-- Tarjan's depth-first walk from position `v`, in successor order. A descent enters an
unvisited position, so `positions + 1` fuel never runs out. A component completes at its root,
the member where the walk entered it, which is its last member in DFS post-order. -/
@[nospecialize] def sccVisit (succ : Array (Array Nat)) :
    Nat → Nat → SccState → SccState
  | 0, _, s => s
  | fuel + 1, v, s =>
    let s := { s with index := s.index.set! v (s.counter + 1), low := s.low.set! v (s.counter + 1),
                      counter := s.counter + 1, onStack := s.onStack.set! v true,
                      stack := s.stack.push v }
    let s := succ[v]!.foldl (init := s) fun s w =>
      if s.index[w]! == 0 then
        let s := sccVisit succ fuel w s
        let low := min s.low[v]! s.low[w]!
        { s with low := s.low.set! v low }
      else if s.onStack[w]! then
        let low := min s.low[v]! s.index[w]!
        { s with low := s.low.set! v low }
      else s
    let s := { s with post := s.post.push v }
    if s.low[v]! == s.index[v]! then
      let depth := s.stack.size
      let s := sccPop v s.flags.size depth s
      { s with flags := s.flags.push (depth - s.stack.size > 1 || succ[v]!.contains v) }
    else s

/-- The components over node positions. A key stands for its first node (`successorsIn`), and a
successor outside the keys is dropped (`successorTable`); each key is resolved to its position
once, and the walk then indexes arrays by position. A repeated successor is not removed: the
walk finds it visited, and its lowpoint update is idempotent. -/
def sccCore {κ : Type} [BEq κ] (keys : Array κ) (succs : Array (Array κ)) :
    Array (Array Nat × Bool) :=
  let positions := keys.size
  let first (k : κ) : Option Nat := keys.findIdx? (· == k)
  let succ := succs.map (·.filterMap first)
  let init : SccState :=
    { index := .replicate positions 0, low := .replicate positions 0,
      onStack := .replicate positions false, stack := #[], comp := .replicate positions 0,
      post := #[], flags := #[], counter := 0 }
  -- The roots are the keys in node order; a repeated key is already visited at its first node.
  let s := keys.zipIdx.foldl (init := init) fun s (k, i) =>
    if s.index[i]! == 0 && first k == some i then sccVisit succ (positions + 1) i s else s
  s.post.foldl (init := s.flags.map fun flag => (#[], flag)) fun groups v =>
    groups.modify s.comp[v]! fun (members, flag) => (members.push v, flag)

/-- Ordered strongly connected components, with the original DFS ordering. A component is
emitted at its last member in DFS post-order; members retain that post-order. The Boolean is
true exactly for a multi-node component or a positive self-path. Tarjan's algorithm over node
positions: linear in nodes and edges after one resolution of every key, a scan of the keys
(they have only `BEq`, which the kernel evaluates). -/
def callGroupsBy {α κ : Type} [BEq κ] (nodes : Array α) (key : α → κ)
    (successors : α → Array κ) : Array (Array α × Bool) :=
  (sccCore (nodes.map key) (nodes.map successors)).map fun (members, recursive) =>
    (members.filterMap (nodes[·]?), recursive)

/-- Mapping node payloads preserves the existing ordered components: the walk sees only the keys
and successors, and the members are the nodes at its positions. -/
theorem callGroupsBy_map {A B K : Type} [BEq K]
    (nodes : Array A) (project : A → B) (key : B → K) (next : B → Array K) :
    callGroupsBy (nodes.map project) key next =
      (callGroupsBy nodes (fun x => key (project x)) (fun x => next (project x))).map
        (fun (members, recursive) => (members.map project, recursive)) := by
  simp only [callGroupsBy, Array.map_map, Function.comp_def, Array.getElem?_map,
    Array.map_filterMap]

end Graph

def dedupNames (a : Array String) : Array String := Graph.dedupKeys a

def calleesOf (allNames : Array String) (refs : Array (String × String)) (f : Func) :
    Array String :=
  -- A call with a comptime function argument (`comptime_fn`: a spawned worker, an `Io.async`
  -- task, or any generic instance's function argument) has two edges: the callee itself, when it
  -- is a source function (a generic instance calling itself is recursive), and the function
  -- argument, which runs under the call (the std spawn wrappers are not source functions).
  let direct := f.allInsts.flatMap fun i => match i.op with
    | .call (.func nm _ spawnFn) _ => (#[nm] ++ spawnFn.toArray).filter allNames.contains
    | _ => #[]
  dedupNames (direct ++ (f.indirectCallees refs).filter allNames.contains)

/-- DFS post-order over the original call graph. The explicit-name API retains absent keys in
its visited set, as before; complete-program callers use `Graph.topoOrderBy` below. -/
def topoVisit (funcs : Array Func) (allNames : Array String) (refs : Array (String × String))
    (vo : Array String × Array Func) (name : String) : Array String × Array Func :=
  Graph.topoVisitCore funcs (·.name) (fun n =>
    ((funcs.find? (·.name == n)).map (calleesOf allNames refs)).getD #[]) vo name

def topoOrder (funcs : Array Func) : Array Func :=
  Graph.topoOrderBy funcs (·.name) (calleesOf (funcs.map (·.name)) (fnRefs funcs))

/-- Every original function name reachable from `name` by one or more calls. -/
def reachable (funcs : Array Func) (allNames : Array String) (refs : Array (String × String))
    (name : String) : Array String :=
  Graph.reachableCore allNames (fun n =>
    ((funcs.find? (·.name == n)).map (calleesOf allNames refs)).getD #[]) name

/-- The original source-function components; effect and cost policy never use the emitted
declaration graph. -/
def callGroups (funcs : Array Func) : Array (Array Func × Bool) :=
  Graph.callGroupsBy funcs (·.name) (calleesOf (funcs.map (·.name)) (fnRefs funcs))

/-- A complete normalized source program and its validated project-model bindings. The CLI
constructs this after checking the whole program; reified semantics retain every original body,
including functions outside an individual certificate's supported fragment. -/
structure Program extends ProgramEnv where
  funcs : Array Func
  models : Array ModelBinding := #[]

/-- Lookup never invents a body for an absent source function. -/
def Program.lookup (p : Program) (name : String) : Option Func :=
  p.funcs.find? (·.name == name)

/-- The names of the program's registry models. -/
def Program.modelNames (p : Program) : Array String :=
  p.models.map (·.symbol)

/-- `name` is a function that a registry model stands for: a name of the registry without a body in
the program. -/
def Program.isModel (p : Program) (name : String) : Bool :=
  p.modelNames.contains name && (p.lookup name).isNone

/-- The type of the program's first direct call of `name`, with the function whose type table it is of. -/
def Program.directRet? (p : Program) (name : String) : Option (Func × TyId) :=
  p.funcs.findSome? fun f => f.allInsts.findSome? fun i => match i.op with
    | .call (.func callee ..) _ => if callee == name then some (f, i.ty) else none
    | _ => none

/-- The function types at which the program takes the address of `name`. -/
def Program.takenTys (p : Program) (name : String) : List String :=
  p.funcs.toList.flatMap fun f => f.globals.toList.filterMap fun g => match g.init, f.types[g.ty]? with
    | some (.func n ..), some (.other tn) => if n == name then some tn else none
    | _, _ => none

/-- The result type of `name` from the exported signature of its address's type, with the first function whose
type table has it (`Func.sigRet?`). -/
def Program.takenRet? (p : Program) (name : String) : Option (Func × TyId) :=
  let tns := p.takenTys name
  p.funcs.findSome? fun f => (tns.findSome? f.sigRet?).map (f, ·)

/-- The type of a call of `name`, with the function whose type table it is of: the program's first
direct call, or for a function that is called through its address alone the result of its signature. The
registry's validation (`ModelRegistry.check`) gives every other call of a model, and its signature, the same type. -/
def Program.callRet? (p : Program) (name : String) : Option (Func × TyId) :=
  p.directRet? name <|> p.takenRet? name

def Program.memFuncs (p : Program) : Array String :=
  memoryFunctions p.funcs p.modelNames

def Program.concFuncs (p : Program) : Array String :=
  concFunctions p.funcs p.modelNames

def Program.groups (p : Program) : Array (Array Func × Bool) :=
  callGroups p.funcs

/-- `name` is a member of a recursive group of `groups`. -/
def recursiveIn (groups : Array (Array Func × Bool)) (name : String) : Bool :=
  groups.any fun (members, recursive) => recursive && members.any (·.name == name)

def Program.recursive (p : Program) (name : String) : Bool :=
  recursiveIn p.groups name

def Program.usesMemory (p : Program) (name : String) : Bool :=
  p.memFuncs.contains name

def Program.concurrent (p : Program) (name : String) : Bool :=
  p.concFuncs.contains name

/-- Every memory/concurrent loop iteration pays one tick, including its final exit. -/
def Program.ticked (p : Program) (name : String) : Bool :=
  p.usesMemory name || p.concurrent name

/-- A recursive original memory/concurrent function also pays one entry tick. Extracted loop
helpers use the original function's classification and do not introduce another entry. -/
def Program.entryTicked (p : Program) (name : String) : Bool :=
  p.recursive name && p.ticked name

/-- A recursive original function in `Zig.MemM` (memory, not concurrent) charges its frame to
the running thread's stack budget on entry (`Zig.enterFrame`) and releases it on return
(`Zig.leaveFrame`): MM-5, STK-01. A call graph without recursion bounds the depth, so no other
function is charged. A concurrent function's frames are outside the budget model. -/
def Program.framed (p : Program) (name : String) : Bool :=
  p.recursive name && p.usesMemory name && !p.concurrent name

/-- A function without step ticks has no charged frame. -/
theorem Program.framed_of_ticked {p : Program} {name : String} (h : p.ticked name = false) :
    p.framed name = false := by
  simp only [Program.ticked, Bool.or_eq_false_iff] at h
  simp only [Program.framed, h.1, Bool.and_false, Bool.false_and]

/-- A function's entry/step policy: one tick per loop-body run (`loop`), one per entry (`entry`)
and a charged stack frame per entry (`frame`). The emitter reads it from the same `Program` as
the semantics (`tickPolicy`). -/
structure TickPolicy where
  loop : Bool := false
  entry : Bool := false
  frame : Bool := false
  deriving Inhabited, DecidableEq, Repr

/-- The policy of a function from its classification: the formula of `Program.ticked`,
`Program.entryTicked` and `Program.framed` (`Program.tickPolicy_eq`), also used by standalone
emission. -/
def TickPolicy.of (recursive mem conc : Bool) : TickPolicy :=
  { loop := mem || conc, entry := recursive && (mem || conc), frame := recursive && mem && !conc }

def Program.tickPolicy (p : Program) (name : String) : TickPolicy :=
  { loop := p.ticked name, entry := p.entryTicked name, frame := p.framed name }

theorem Program.tickPolicy_eq (p : Program) (name : String) :
    p.tickPolicy name = TickPolicy.of (p.recursive name) (p.usesMemory name) (p.concurrent name) :=
  rfl

/-- The policy of every function, the call groups and classifications computed once (`let`):
the table the emitter reads and an AIR certificate states in one kernel evaluation. -/
def Program.tickPolicies (p : Program) : Array (String × TickPolicy) :=
  let groups := p.groups
  let mem := p.memFuncs
  let conc := p.concFuncs
  p.funcs.map fun f =>
    (f.name, TickPolicy.of (recursiveIn groups f.name) (mem.contains f.name) (conc.contains f.name))

/-- Every entry of the table is the policy of its name (`Program.tickPolicy`), whatever the
table was computed to be (`h`, in a certificate). -/
theorem Program.tickPolicy_of_tickPolicies {p : Program} {xs : Array (String × TickPolicy)}
    (h : p.tickPolicies = xs) (i : Nat) {name : String} {policy : TickPolicy} (hi : xs.toList[i]? = some (name, policy)) :
    p.tickPolicy name = policy := by
  subst h
  simp only [tickPolicies, Array.toList_map, List.getElem?_map, Option.map_eq_some_iff, Prod.mk.injEq] at hi
  obtain ⟨f, -, rfl, rfl⟩ := hi
  rfl

/-! ## Global blocks

Which globals of a program get a block of the memory at program start, the order of the blocks
and their alignment: the one table that the emitter's `mem0` (`Emit.collectGlobals`) and the AIR
interpreter's (`Sem.withGlobals`) are built on. It is AIR bookkeeping only. The bytes of a block
are each side's own: the emitter's are a Lean term, the interpreter encodes them itself, so the
comparison of the two still checks every byte.

**One block for two unnamed constants** claims that their addresses are equal, in every build. That
holds for one value of one Zig type, which the compiler keeps once (an `InternPool` index, one object),
and for nothing else: its self-hosted backends write one object per type and value, so equal bytes
of two types are two objects there (`docs/architecture-audit/2027-01-01-constant-addresses.md`). Two
blocks claim nothing: the placement may put read-only globals on each other where their bytes
agree (`Zig.Mem.sharedPlace?`). So the key of a constant (`Func.constKey?`) is its type and its value, and
where the AIR does not say whether two types are one (`Func.zigTyKey`) they count as two. -/

/-- The block index of a global without a block (`assignGlobalBlocks`): an unnamed constant that
only debug information names. The emitter writes a pointer constant to it as a placeholder
(`FCtx.resolveVal`), so a use that `Op.effects` missed fails to compile instead of naming another
block. -/
def noGlobalBlock : Nat := 2 ^ 64

/-- Every pointer constant in `v`, at any depth, whose pointer type's alignment `a` (`ptr_align`)
is known and divides its offset: its global and `a`. Zig guarantees `(addr + off) % a = 0`, so
then `addr % a = 0`: `a` is a true lower bound on the global's address alignment. -/
partial def Val.ptrConstAligns (layouts : Array Layout) (v : Val) : Array (Nat × Nat) :=
  match v with
  | .ptrConst ty g off => match layouts[ty]?.bind (·.ptrAlign) with
    | some a => if 0 < a && off % a == 0 then #[(g, a)] else #[]
    | none => #[]
  | .agg _ vs => vs.flatMap (Val.ptrConstAligns layouts)
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => Val.ptrConstAligns layouts v
  | .sliceConst _ p n => Val.ptrConstAligns layouts p ++ Val.ptrConstAligns layouts n
  | _ => #[]

/-- The indices of `f.globals` that the program uses: the globals that a value, place or access
operand (`Op.effects`, not `Effects.debug`) or a named global's initial value points into, and
the globals that their initial values point into, up to a fixpoint. An unnamed constant that
only a `dbg_var_ptr` names (a comptime constant's address, e.g. a `const` packed struct passed
by value) is not used. -/
partial def Func.usedGlobals (f : Func) : Array Nat :=
  let operands := f.allInsts.flatMap fun i =>
    let e := i.op.effects
    e.values ++ e.places ++ e.access.map (·.1) ++ e.derives.toArray
  let named := (f.globals.zipIdx.filter (·.1.name.isSome)).map (·.2)
  let rec go (used : Array Nat) (todo : List Nat) : Array Nat :=
    match todo with
    | [] => used
    | g :: rest =>
      if used.contains g then go used rest else
        let next := ((f.globals[g]?.bind (·.init)).map Val.ptrGlobals).getD #[]
        go (used.push g) (next.toList ++ rest)
  go #[] (named.toList ++ (operands.flatMap Val.ptrGlobals).toList)

/-- The Zig type `id` of `f` as a key: equal keys are one Zig type. An AIR file has one id for each type
of its function, so `f` and `id` name any type; a key without them, which two functions can share, is for
the types that the AIR tells apart from every other: a declared type is its name (the exporter refuses
two declarations with one, `docs/air-json.md` §Identity), and an array, vector, optional or tuple is its
parts. The AIR does not tell apart

* an integer as wide as a C integer or `usize` (`u32` and `c_uint`, `u64` and `usize`, `u8` and a `c_char` of
  that sign), nor a float as wide as a `c_longdouble`;
* in 0.17.1, `*T` and `*align(@alignOf(T)) T`;
* an error set and the inferred one of the same names, nor tuples whose erased comptime fields differ. -/
partial def Func.zigTyKey (f : Func) (id : TyId) : String :=
  let own := s!"{f.name.quote}#{id}"
  let layout := f.layouts[id]?.getD {}
  match f.types[id]? with
  | some (.struct name ..) | some (.enum name ..) | some (.union name ..) | some (.opaque name) => name.quote
  | some .bool => "bool"
  | some .void => "void"
  | some (.int signed bits) =>
    if [16, 32, 64].contains bits || (bits == 8 && f.dialect.cCharSigned?.all (· == signed)) then own
    else s!"{if signed then "i" else "u"}{bits}"
  | some (.float bits) => if bits < 64 then s!"f{bits}" else own
  | some (.array n c sentinel) =>
    match sentinel, layout.sentinelValue with
    | false, _ => s!"[{n}]{f.zigTyKey c}"
    | true, some s => s!"[{n}:{reprStr s}]{f.zigTyKey c}"
    | true, none => own
  | some (.vector n c) => s!"<{n}>{f.zigTyKey c}"
  | some (.optional c) => s!"?{f.zigTyKey c}"
  | some (.tuple fields) =>
    if layout.comptimeFields then own else s!"({",".intercalate (fields.map f.zigTyKey).toList})"
  | _ => own

/-- A constant without its type ids, which mean something in one file only, and with each pointer's block
(`ids`, of the function's globals) in place of the global. The type of the whole gives the types of the
parts, so two constants of one type are one value if these are equal. -/
partial def Val.blockValue (ids : Array Nat) (v : Val) : Val :=
  let go := Val.blockValue ids
  match v with
  | .inst _ | .bool _ | .void | .func .. => v
  | .int _ n => .int 0 n
  | .float _ bits => .float 0 bits
  | .undef _ => .undef 0
  | .optNull _ => .optNull 0
  | .optSome _ v => .optSome 0 (go v)
  | .err _ name => .err 0 name
  | .errUnionErr _ name => .errUnionErr 0 name
  | .errUnionOk _ v => .errUnionOk 0 (go v)
  | .enumTag _ n => .enumTag 0 n
  | .unionVal _ field v => .unionVal 0 field (go v)
  | .agg _ elems => .agg 0 (elems.map go)
  | .ptrConst _ g off => .ptrConst 0 (ids[g]?.getD noGlobalBlock) off
  | .ptrNull _ => .ptrNull 0
  | .ptrOther _ kind => .ptrOther 0 kind
  | .ptrInt _ addr => .ptrInt 0 addr
  | .sliceConst _ p n => .sliceConst 0 (go p) (go n)

/-- The key of the unnamed constant `g` of `f`, whose globals have the blocks `ids` so far: its Zig type and its
value. `none` shares no block: a constant without bytes (or of unknown size) is no object, its address is a
number made from the alignment of the pointer's type, so two of one type can have two addresses. -/
def Func.constKey? (f : Func) (ids : Array Nat) (g : Global) : Option (String × Val) := do
  let size ← (← f.layouts[g.ty]?).size
  let init ← g.init
  guard (size != 0)
  some (f.zigTyKey g.ty, init.blockValue ids)

/-- The global blocks of a program (`assignGlobalBlocks`). -/
structure GlobalBlocks where
  /-- Block `k` is defined by global `defs[k].2` of function `defs[k].1` (indices into the
  program's functions and that function's `globals`): a named global's first occurrence, an
  unnamed constant's first. -/
  defs : Array (Nat × Nat)
  /-- The number of named globals: they are blocks `0 … named - 1`. -/
  named : Nat
  /-- The block of each global of each function, by function name (`noGlobalBlock`: none). -/
  ids : Array (String × Array Nat)
  /-- The alignment of each block: what Zig guarantees for the global's address (MM-1). -/
  aligns : Array Nat
  /-- The unnamed constants (function and global index) placed before a constant they point into
  (a cycle, `Func.constOrder`): their keys saw a block that is not final. -/
  cyclic : Array (Nat × Nat)

/-- The blocks of the globals of `funcs`. A named global is one block, shared by name; the named
globals come first, in the order they first occur. An unnamed constant (a string literal) shares
the block of an earlier one with the same key (`Func.constKey?`); one that the program does not use (`Func.usedGlobals`)
has no block (`noGlobalBlock`). A constant's key sees the blocks of the constants it points into:
they are placed before it (`Func.constOrder`), except on a cycle (`cyclic`).

A block's alignment is what Zig guarantees for the global's address (MM-1): its declared
alignment, which the export does not record. Each pointer constant into it at an offset its
alignment divides is a true lower bound (`Val.ptrConstAligns`); the largest one caps the type's
ABI alignment (`&g` of an `align(1)` global is `*align(1) T`). The smallest one is not a bound:
`&g.a : *u8` or a coercion to `*align(1) T` of an aligned global claims less. -/
def assignGlobalBlocks (funcs : Array Func) : GlobalBlocks := Id.run do
  let mut named : Array String := #[]
  for f in funcs do
    for g in f.globals do
      if let some n := g.name then
        if !named.contains n then named := named.push n
  let mut ids : Array (String × Array Nat) := funcs.map fun f =>
    (f.name, f.globals.map fun g => (g.name.bind named.idxOf?).getD 0)
  let mut defs : Array (Nat × Nat) := named.filterMap fun n =>
    funcs.zipIdx.findSome? fun (f, k) => (f.globals.findIdx? (·.name == some n)).map (k, ·)
  let mut keys : Array (Option (String × Val)) := #[]
  let mut cyclic : Array (Nat × Nat) := #[]
  for (f, k) in funcs.zipIdx do
    let used := f.usedGlobals
    let mut cur := ids[k]!.2
    for j in List.range f.globals.size do
      if f.globals[j]!.name.isNone && !used.contains j then cur := cur.set! j noGlobalBlock
    for (j, early) in f.constOrder used do
      if early then cyclic := cyclic.push (k, j)
      let key := f.constKey? cur f.globals[j]!
      match key.bind fun _ => keys.findIdx? (· == key) with
      | some u => cur := cur.set! j (named.size + u)
      | none =>
        cur := cur.set! j (named.size + keys.size)
        keys := keys.push key
        defs := defs.push (k, j)
    ids := ids.set! k (f.name, cur)
  -- A function's block has the alignment of the target's functions (`fnAlign?`), which every
  -- pointer to it asserts.
  let mut aligns : Array Nat := defs.map fun (k, j) =>
    ((funcs[k]?.bind fun f => f.globals[j]?.bind fun g =>
      if (f.types[g.ty]?.map isFnTy).getD false then fnAlign? f.dialect.arch
      else f.layouts[g.ty]?.bind (·.align))).getD 1
  let mut bound : Array Nat := aligns.map fun _ => 0
  for (f, k) in funcs.zipIdx do
    let vals := f.allInsts.flatMap (placeOperands ·.op) ++ f.globals.filterMap (·.init)
    for (g, a) in vals.flatMap (Val.ptrConstAligns f.layouts) do
      if let some id := ids[k]!.2[g]? then
        if id < bound.size then bound := bound.set! id (Nat.max bound[id]! a)
  for (b, id) in bound.zipIdx do
    if 0 < b && b < aligns[id]! then aligns := aligns.set! id b
  return { defs, named := named.size, ids, aligns, cyclic }

/-- The function whose address is byte 0 of the block `b`, in a program whose globals have their blocks
(`Sem.withGlobals`): a global of `b` with the function as its initial value. `none` for a block of data. -/
def Program.funcOfBlock? (p : Program) (b : Nat) : Option String :=
  p.funcs.toList.findSome? fun f => f.globals.toList.findSome? fun g => match g.block, g.init with
    | some b', some (.func name ..) => if b' = b then some name else none
    | _, _ => none

/-! ## Name blocks

The blocks after the globals' in the memory at program start: the names that `@tagName` and
`@errorName` give, each its UTF-8 bytes and a 0. Like the global blocks, which names there are and
their order is one table for the emitter's `mem0` and the interpreter's `Sem.withGlobals`; the bytes
and what the operations give are each side's own. -/

/-- The enums whose tag names a function reads (`@tagName`), by Zig name in the order of their first
use: `(name, fields, exhaustive, tag bits)`. -/
def tagNameEnums (funcs : Array Func) : Array (String × Array (String × Int) × Bool × Nat) := Id.run do
  let mut out := #[]
  for f in funcs do
    let insts := f.allInsts
    for i in insts do
      if let .tagName a := i.op then
        let tid : Option TyId := match a with
          | .inst id => (insts.find? (fun (j : Inst) => j.id == id)).map Inst.ty
          | v => v.constTy?
        if let some (.enum name tag exhaustive fields) := tid.bind (f.types[·]?) then
          if !out.any (·.1 == name) then
            let bits := match f.types[tag]? with | some (.int _ b) => b | _ => 0
            out := out.push (name, fields, exhaustive, bits)
  return out

/-- The compilation's error numbering, if the export has one (L10): the exporter writes it when
a function converts between errors and integers (`@intFromError`, `@errorFromInt`,
`cmp_lt(e)_errors_len`), which `Check.lean` admits only with it. Every function of one export
directory has the same table. -/
def errorTableOf (funcs : Array Func) : Option (Array String) :=
  funcs.findSome? (·.errorTable)

/-- The error names of the program (the names of its error sets), if a function reads one
(`@errorName`). With the compilation's numbering (L10) they are its names in code order:
`@errorFromInt` reaches errors that no error set of the program names. -/
def errorNames (funcs : Array Func) : Array String :=
  if !funcs.any (·.allInsts.any (·.op.isErrorName)) then #[]
  else if let some table := errorTableOf funcs then table
  else
    let names := funcs.flatMap fun f => f.types.flatMap fun t => match t with
      | .errorSet (some ns) => ns
      | _ => #[]
    (names.foldl (fun acc n => if acc.contains n then acc else acc.push n) #[]).qsort (· < ·)

/-- The name blocks of `funcs` from the block `first` on, and the name of each in block order: the
fields of each enum of `tagNameEnums`, then `errorNames`. -/
def assignNameBlocks (funcs : Array Func) (first : Nat) : NameBlocks × Array String :=
  let (tags, names) := (tagNameEnums funcs).foldl (init := (#[], #[])) fun (tags, names) (enum, fields, _) =>
    (tags.push (enum, first + names.size), names ++ fields.map (·.1))
  let errs := errorNames funcs
  ({ tags, errors := errs.mapIdx fun k n => (n, first + names.size + k) }, names ++ errs)

end Air2Lean
