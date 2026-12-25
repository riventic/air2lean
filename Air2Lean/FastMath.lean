import Air2Lean.Check
import Air2Lean.Air.Normalize

/-!
# Flagged float regions (F03)

A float operation under `@setFloatMode(.optimized)` has a `*_optimized` tag. LLVM rewrites a
connected part of the data flow of such operations as one expression: a *region*. The model gives a
region the expression over its leaves (`ZigLean/Float/Fast.lean`), so a leaf must be a float that
native code uses as it is. That fails for every *computed* float (E3 and E4 of
`docs/architecture-audit/2026-12-08-f03-envelope.md`):

* a flagged result that comes back through memory, an argument or a call result: the compiler
  forwards the store, inlines the call and rewrites across both;
* a strict result: several LLVM folds read the flags of the last operation only and look through a
  strict operand (`(x * 0.1) * 0.7` is `x * 0.07` when only the second product is flagged).

`crossings` finds each region with such a leaf, over the whole program. It is a taint analysis from
the operations that compute a float, without regard to order, paths or addresses: one store of a
computed float taints every load from memory. A local that the translation keeps as a value is no
memory, so an accumulator of a loop stays inside its region. Every other leaf is a constant, an
argument of an entry point or a load of memory that the program stores no computed float to.

Sema also flags the integer operations of an optimized scope (a loop's counter). The backend drops the flag
there (`FuncGen.airAdd`, `cmp`), so such an operation is its strict twin and belongs to no region.

The translator rejects every flagged tag (`normalizeOp`), whatever this analysis finds. It reads the
strict twin of a function (`flaggedTwin`), which is never checked or emitted.
-/

namespace Air2Lean.FastMath

/-- An instruction of a function of the program. -/
structure Site where
  function : String
  inst : InstId
  deriving BEq, Inhabited

instance : ToString Site := ⟨fun s => s!"{s.function} inst {s.inst}"⟩

/-- How a computed float reaches a value other than as a result of the value's own region. -/
inductive Crossing where
  /-- The strict operation `inst` of the same function computes it. -/
  | strict (inst : InstId)
  /-- A flagged result goes through `inst`, which the expression of a region has no node for. -/
  | changed (inst : InstId)
  /-- It is loaded from memory; the program stores a computed float at `store`. -/
  | memory (store : Site)
  /-- It is a parameter; the program passes a computed float at `call`. -/
  | argument (call : Site)
  /-- It is the result of a call; the callee returns a computed float at `ret`. -/
  | result (ret : Site)
  /-- It is a result of `inst`, a call or asm without a body in the program. -/
  | unknown (inst : InstId)
  deriving BEq, Inhabited

/-- The reason of a crossing, after "an operand of the flagged operation". -/
def Crossing.reason : Crossing → String
  | .strict i => s!"is computed by the strict float operation inst {i}: LLVM folds a strict operand \
      into a flagged operation (E4)"
  | .changed i => s!"is a flagged result that passes through inst {i}, which a region's expression \
      has no node for"
  | .memory s => s!"is loaded from memory, and {s} stores a computed float: the region crosses \
      memory (E3)"
  | .argument s => s!"is a parameter, and {s} passes a computed float: the region crosses a call \
      (E3)"
  | .result s => s!"is the result of a call that returns a computed float at {s}: the region \
      crosses a call (E3)"
  | .unknown i => s!"comes from inst {i}, a call or asm whose body is not in the program (E3)"

/-- The computed floats that a value may hold: the flagged operations of its own region, and the
first other source found. -/
structure Origins where
  region : Array InstId := #[]
  outside : Option Crossing := none
  deriving BEq, Inhabited

/-- A value that another source of a computed float reaches, if any. -/
def Origins.crossing (c : Option Crossing) : Origins := { outside := c }

private def addId (ids : Array InstId) (i : InstId) : Array InstId :=
  if ids.contains i then ids else ids.push i

def Origins.union (a b : Origins) : Origins :=
  { region := b.region.foldl addId a.region, outside := a.outside <|> b.outside }

/-- The operation that computes the float, for a value of `function` that may hold one. -/
def Origins.site? (o : Origins) (function : String) : Option Site :=
  match o.outside with
  | some (.strict i) | some (.changed i) | some (.unknown i) => some ⟨function, i⟩
  | some (.memory s) | some (.argument s) | some (.result s) => some s
  | none => (o.region[0]?).map (⟨function, ·⟩)

/-- A function of the program with its flagged operations. For a function that has any, `func` is
its strict twin (`flaggedTwin`). -/
structure Member where
  func : Func
  flagged : Std.HashSet InstId := {}

/-- Where computed floats cross functions: the first site found of each kind. -/
structure Facts where
  /-- A store to memory. -/
  memory : Option Site := none
  /-- A call without a known callee that receives or can load a computed float. The callee may
  pass it to any function of the program. -/
  anyParam : Option Site := none
  params : Std.HashMap (String × Nat) Site := {}
  results : Std.HashMap String Site := {}

/-- The number of facts: each only turns from absent to present. -/
private def Facts.count (f : Facts) : Nat :=
  f.memory.toArray.size + f.anyParam.toArray.size + f.params.size + f.results.size

/-- A value of the type can hold the bits of a float. An address or a `bool` that depends on a
float does not. -/
private def holdsFloat (types : Array Ty) (id : TyId) : Bool :=
  match types[id]? with
  | some .bool | some .void | some .noreturn | some (.ptr ..) => false
  | some (.vector _ c) => !(types[c]? matches some .bool)
  | _ => true

private def tyOf (byId : Std.HashMap InstId Inst) (v : Val) : Option TyId :=
  match v with
  | .inst id => (byId[id]?).map (·.ty)
  | v => v.constTy?

/-- `i` is a strict operation whose float result, or float operand's integer, is rounded: native
code may merge it into a flagged operation. `neg` and a widening cast are exact, so they pass
their operand's origins on; `min` and `max` count as computed, which only rejects more. -/
private def computes (f : Func) (byId : Std.HashMap InstId Inst) (i : Inst) : Bool :=
  let bits (t : TyId) : Nat := (floatLaneBits f.types t).getD 0
  match i.op with
  | .arith .. | .div .. | .divFloat .. | .minMax .. | .reduce .. => floatLanes f.types i.ty
  | .sqrt _ | .libm .. | .mulAdd .. | .floatRound .. | .floatFromInt _ | .intFromFloat .. => true
  | .floatConv a =>
    let operand := ((tyOf byId a).map bits).getD 0
    operand == 0 || bits i.ty < operand
  | _ => false  -- keep: any other op passes the origins of its operands on

/-- `i` changes the representation of its operand: no region's expression has a node for it. -/
private def changes (op : Op) : Bool :=
  match op with
  | .abs _ | .floatConv _ | .bitcast .. => true
  | _ => false  -- keep: only a flagged result that such an op reads is reported

/-- The state of one function: the origins of each instruction's value, of each local kept as a
value (by `alloc`), and the program's facts. -/
private structure State where
  vals : Std.HashMap InstId Origins := {}
  slots : Std.HashMap InstId Origins := {}
  facts : Facts

private def State.origins (s : State) (v : Val) : Origins :=
  match v with
  | .inst id => s.vals.getD id {}
  | _ => {}  -- keep: a constant is computed at compile time

/-- What does not change while a function is analysed. -/
private structure Ctx where
  func : Func
  /-- The flagged operations on floats. -/
  flagged : Std.HashSet InstId
  insts : Array Inst
  byId : Std.HashMap InstId Inst
  /-- The local (`alloc`) of each place that the translation keeps as a value. -/
  locals : Std.HashMap InstId InstId
  /-- The parameter counts of the program's functions. -/
  arity : Std.HashMap String Nat

private def Ctx.of (arity : Std.HashMap String Nat) (member : Member) : Ctx :=
  let func := member.func
  let insts := func.allInsts
  let byId : Std.HashMap InstId Inst := insts.foldl (fun m i => m.insert i.id i) {}
  -- An operand without a known type may be a float.
  let onFloats (i : Inst) : Bool := floatLanes func.types i.ty ||
    i.op.effects.values.any fun v => (tyOf byId v).all (floatLanes func.types)
  let escaping := escapingAllocs func
  { func, insts, arity, byId
    flagged := .ofArray (insts.filterMap fun i =>
      if member.flagged.contains i.id && onFloats i then some i.id else none)
    locals := (placeRoots insts).foldl (init := {}) fun m (p, r) =>
      if escaping.contains r then m else m.insert p r }

private def Ctx.name (c : Ctx) : String := c.func.name

private def Ctx.localOf (c : Ctx) (v : Val) : Option InstId :=
  match v with
  | .inst id => c.locals[id]?
  | _ => none

/-- The origins of what a load through `p` reads. -/
private def Ctx.read (c : Ctx) (s : State) (p : Val) : Origins :=
  match c.localOf p with
  | some a => s.slots.getD a {}
  | none => { outside := s.facts.memory.map .memory }

/-- The program's function that a call certainly runs. -/
private def Ctx.callee? (c : Ctx) (callee : Val) (args : Array Val) : Option String :=
  match callee with
  | .func name .. => if c.arity[name]? == some args.size then some name else none
  | _ => none

/-- The origins of the result of `i`. -/
private def Ctx.result (c : Ctx) (s : State) (i : Inst) : Origins := Id.run do
  let union (vs : Array Val) : Origins := vs.foldl (fun acc v => acc.union (s.origins v)) {}
  if c.flagged.contains i.id then return ({ region := #[i.id] } : Origins)
  if computes c.func c.byId i then return .crossing (some (.strict i.id))
  match i.op with
  | .arg n => .crossing ((s.facts.params[(c.name, n)]? <|> s.facts.anyParam).map .argument)
  | .load p | .atomicLoad p _ | .atomicRmw _ _ p _ | .cmpxchg _ p _ _ _ _ | .ptrElemVal p _
  | .sliceElemVal p _ => c.read s p
  | .call callee args => match c.callee? callee args with
    | some name => .crossing ((s.facts.results[name]?).map .result)
    | none => .crossing (some (.unknown i.id))
  | .asm .. => .crossing (some (.unknown i.id))
  -- The index and the lanes' selector are not part of the value.
  | .arrayElemVal a _ => s.origins a
  | .select _ a b => union #[a, b]
  | op =>
    let o := union op.effects.values |>.union (union op.effects.places)
    if changes op && !o.region.isEmpty then .crossing (some (.changed i.id)) else o

/-- One instruction: the origins of its result, and what it stores, passes or returns. -/
private def Ctx.step (c : Ctx) (s : State) (i : Inst) : State := Id.run do
  let f := c.func
  let grow (m : Std.HashMap InstId Origins) (id : InstId) (o : Origins) :=
    if o == {} then m else m.insert id ((m.getD id {}).union o)
  let setVal (s : State) (id : InstId) (ty : TyId) (o : Origins) : State :=
    if holdsFloat f.types ty then { s with vals := grow s.vals id o } else s
  let store (s : State) (p : Val) (o : Origins) : State := match c.localOf p with
    | some a => { s with slots := grow s.slots a o }
    | none => { s with facts.memory := s.facts.memory <|> (o.site? c.name).map fun _ => ⟨c.name, i.id⟩ }
  let returns (s : State) (o : Origins) : State :=
    if (o.site? c.name).isSome && !s.facts.results.contains c.name then
      { s with facts.results := s.facts.results.insert c.name ⟨c.name, i.id⟩ }
    else s
  let o := s.origins
  let mut s := setVal s i.id i.ty (c.result s i)
  match i.op with
  | .br target v => if let some b := c.byId[target]? then s := setVal s target b.ty (o v)
  | .store p v | .atomicStore p v _ | .memset p v | .cmpxchg _ p _ v _ _
  | .vectorStoreElem p _ v => s := store s p (o v)
  | .atomicRmw op _ p v =>
    s := store s p (if op matches .xchg then o v else
      if (c.byId[i.id]?).any (floatLanes f.types ·.ty) then .crossing (some (.strict i.id)) else o v)
  | .memcpy _ dst src => s := store s dst (c.read s src)
  | .asm _ _ _ outputs inputs =>
    for out in outputs do
      if let some p := out.ref then s := store s p (.crossing (some (.unknown i.id)))
    if let some v := (inputs.filterMap (·.ref)).find? fun v => ((o v).site? c.name).isSome then
      s := store s .void (o v)
  | .ret v => s := returns s (o v)
  | .retLoad p => s := returns s (c.read s p)
  | .call callee args =>
    let here : Site := ⟨c.name, i.id⟩
    let computed (v : Val) : Bool := ((o v).site? c.name).isSome
    match c.callee? callee args with
    | some name =>
      for (v, n) in args.zipIdx do
        if computed v && !s.facts.params.contains (name, n) then
          s := { s with facts.params := s.facts.params.insert (name, n) here }
    | none =>
      -- The callee may store what it receives and call any function of the program with it, or
      -- with what it loads. A noreturn callee ends the run.
      unless i.op.effects.control matches .exit do
        if args.any computed then
          s := { s with facts.memory := s.facts.memory <|> some here
                        facts.anyParam := s.facts.anyParam <|> some here }
        else s := { s with facts.anyParam := s.facts.anyParam <|> s.facts.memory }
  | _ => pure ()  -- keep: no other op stores, passes or returns a value
  return s

private def State.same (a b : State) : Bool :=
  let eq (x y : Std.HashMap InstId Origins) : Bool :=
    x.size == y.size && x.fold (fun ok k v => ok && y[k]? == some v) true
  eq a.vals b.vals && eq a.slots b.slots && a.facts.count == b.facts.count

/-- The fixpoint of one function from `facts`. Each round adds an origin to a value or a local, or
a fact, so it ends. -/
private partial def Ctx.run (c : Ctx) (s : State) : State :=
  let s' := c.insts.foldl c.step s
  if s'.same s then s else c.run s'

/-- The fixpoint of the program. -/
private partial def solve (ctxs : Array Ctx) (facts : Facts) : Facts :=
  let facts' := ctxs.foldl (fun facts c => (c.run { facts }).facts) facts
  if facts'.count == facts.count then facts else solve ctxs facts'

/-- The flagged operations of `ids` and `groups`, with the groups that share an operation merged. -/
private def merge (groups : Array (Array InstId)) (ids : Array InstId) : Array (Array InstId) :=
  let (joined, rest) := groups.partition (·.any ids.contains)
  rest.push (joined.foldl (fun acc g => g.foldl addId acc) ids)

/-- A maximal flagged region of a function: its operations in program order, and each operation
with an operand that a computed float reaches from outside. -/
structure Region where
  function : String
  ops : Array InstId
  crossings : Array (InstId × Crossing) := #[]

private def Ctx.regions (c : Ctx) (facts : Facts) : Array Region :=
  let s := c.run { facts }
  let flagged := c.insts.filter (c.flagged.contains ·.id)
  let operands (i : Inst) : Array Origins := i.op.effects.values.map s.origins
  let groups := flagged.foldl (init := #[]) fun gs i =>
    merge gs ((operands i).foldl (fun acc o => o.region.foldl addId acc) #[i.id])
  groups.map fun ids =>
    let ops := flagged.filter (ids.contains ·.id)
    { function := c.name, ops := ops.map (·.id)
      crossings := ops.filterMap fun i => ((operands i).findSome? (·.outside)).map (i.id, ·) }

/-- The maximal flagged regions of the program, by function. -/
def regions (members : Array Member) : Array Region :=
  let arity := members.foldl (fun m x => m.insert x.func.name x.func.params.size) {}
  let ctxs := members.map (Ctx.of arity)
  let facts := solve ctxs {}
  (ctxs.filter (!·.flagged.isEmpty)).flatMap (·.regions facts)

/-- The operations of a region in a message. -/
private def Region.describe (r : Region) : String :=
  let shown := (r.ops.extract 0 8).toList.map toString
  s!"flagged float region of {r.ops.size} operation(s) (inst {String.intercalate ", " shown}\
    {if r.ops.size > 8 then ", ..." else ""})"

/-- Why the translator rejects a region: each operand that a computed float reaches, or the missing
premise. The first component is the instruction. -/
def Region.rejections (r : Region) : Array (InstId × String) :=
  if r.crossings.isEmpty then
    #[(r.ops[0]?.getD 0, s!"{r.function}: {r.describe}: no computed float enters it from outside, \
      but {optimizedFloatPremise}")]
  else r.crossings.map fun (i, c) =>
    (i, s!"{r.function}: inst {i}: {r.describe}: an operand of the flagged operation {c.reason}")

end Air2Lean.FastMath
