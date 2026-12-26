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

**The program** is every function of the export, so an argument of an entry point is a leaf by an
assumption about its callers: no caller that the compiler can inline it into passes a computed float.
A caller in another object satisfies it. One in the same compilation, outside the export, does not
show in the export; the claim is then about the program without it (docs/research/F03.md).

`lower` rejects each region with a crossing, and each operation of a backend, target or format that the
premise does not cover (`uncovered`). It rejects a rounded result (a rounded quotient, a
remainder, a least or greatest lane, an integer) with more than one use, which the model gives one
float (`usesOf`). In the other functions it makes every value of a region its expression
(`Ty.floatExpr`): the results of the flagged operations, and the blocks and locals that they flow
through. A float that enters is `FastUn.leaf`, and each operand outside a region is a `FastUn.observe`
of its own.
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
  /-- A flagged result goes through `inst`, which is no operation, block or local of a region. -/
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
  /-- The locals that can hold an expression: a float or a vector of floats, only loaded and stored whole. -/
  carriers : Std.HashSet InstId
  /-- The parameter counts of the program's functions. -/
  arity : Std.HashMap String Nat

private def Ctx.of (arity : Std.HashMap String Nat) (func : Func) : Ctx :=
  let insts := func.allInsts
  let byId : Std.HashMap InstId Inst := insts.foldl (fun m i => m.insert i.id i) {}
  let escaping := escapingAllocs func
  let bytes := byteLocals func
  let roots := placeRoots insts
  let whole (a : InstId) : Bool :=
    !bytes.contains a && ((byId[a]?).bind (ptrChild func.types ·.ty)).any (floatLanes func.types) &&
      let places := placesOf roots a
      insts.all fun i => !(placeOperands i.op).any (·.instIn places) || match i.op with
        | .load _ | .retLoad _ | .dbg .. => true
        | .store _ v => !v.instIn places
        -- `*T` as `*const T`.
        | .bitcast .. => places.contains i.id && ((byId[a]?).any fun l => samePointee func.types l.ty i.ty)
        | _ => false
  { func, insts, arity, byId
    flagged := .ofArray (insts.filterMap fun i => if i.op.isFast then some i.id else none)
    locals := roots.foldl (init := {}) fun m (p, r) => if escaping.contains r then m else m.insert p r
    carriers := .ofArray (insts.filterMap fun i =>
      if i.op.isAlloc && !escaping.contains i.id && whole i.id then some i.id else none) }

private def Ctx.name (c : Ctx) : String := c.func.name

private def Ctx.localOf (c : Ctx) (v : Val) : Option InstId :=
  match v with
  | .inst id => c.locals[id]?
  | _ => none

/-- The origins of what a load through `p` reads. -/
private def Ctx.read (c : Ctx) (s : State) (p : Val) : Origins :=
  match c.localOf p with
  | some a =>
    let o := s.slots.getD a {}
    if c.carriers.contains a || o.region.isEmpty then o else .crossing (some (.changed a))
  | none => { outside := s.facts.memory.map .memory }

/-- The program's function that a call certainly runs. -/
private def Ctx.callee? (c : Ctx) (callee : Val) (args : Array Val) : Option String :=
  match callee with
  | .func name .. => if c.arity[name]? == some args.size then some name else none
  | _ => none

/-- The origins of the result of `i`. -/
private def Ctx.result (c : Ctx) (s : State) (i : Inst) : Origins := Id.run do
  let union (vs : Array Val) : Origins := vs.foldl (fun acc v => acc.union (s.origins v)) {}
  -- A region goes on through a block's result (`br`) and a local, and through no other operation.
  let passed (o : Origins) : Origins :=
    if o.region.isEmpty then o else .crossing (some (.changed i.id))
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
  | .arrayElemVal a _ => passed (s.origins a)
  | .select _ a b => passed (union #[a, b])
  | op => passed (union op.effects.values |>.union (union op.effects.places))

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

/-- The functions of the program with the facts at the fixpoint. -/
private def analyse (funcs : Array Func) : Array Ctx × Facts :=
  let arity := funcs.foldl (fun m f => m.insert f.name f.params.size) {}
  let ctxs := funcs.map (Ctx.of arity)
  (ctxs, solve ctxs {})

/-- The maximal flagged regions of the program, by function. -/
def regions (funcs : Array Func) : Array Region :=
  let (ctxs, facts) := analyse funcs
  (ctxs.filter (!·.flagged.isEmpty)).flatMap (·.regions facts)

/-- The operations of a region in a message. -/
private def Region.describe (r : Region) : String :=
  let shown := (r.ops.extract 0 8).toList.map toString
  s!"flagged float region of {r.ops.size} operation(s) (inst {String.intercalate ", " shown}\
    {if r.ops.size > 8 then ", ..." else ""})"

/-- Why the translator rejects a region: each operand that a computed float reaches. The first component
is the instruction. -/
def Region.rejections (r : Region) : Array (InstId × String) :=
  r.crossings.map fun (i, c) =>
    (i, s!"{r.function}: inst {i}: {r.describe}: an operand of the flagged operation {c.reason}")

/-! ## Rounded results -/

/-- The result is one float for all its uses, where the native code may have one for each. -/
def rounded (op : Op) : Bool :=
  match op with
  | .fastBin (.div .divExact) .. => false
  | .fastBin (.div _) .. | .fastUn (.reduce .min) _ | .fastUn (.reduce .max) _ | .fastUn (.toInt _) _ => true
  | _ => false  -- keep: a sum, a product, a quotient and a negation are expressions, a compare may have many uses

/-- The loops around each instruction. -/
private partial def loopsAround (loops : List InstId) (acc : Std.HashMap InstId (List InstId))
    (body : Array Inst) : Std.HashMap InstId (List InstId) :=
  body.foldl (init := acc) fun acc i =>
    let inner := match i.op.effects.control with | .loop _ => i.id :: loops | _ => loops
    i.op.effects.control.bodies.foldl (loopsAround inner) (acc.insert i.id loops)

/-- An upper bound of the uses that one computation of `id` has at run time, where 2 stands for many. The
value of a block (`br`) and of a local with one load is followed to its own uses. A use in a loop that `id`
is not in, and a local whose load the loop repeats, count as many. -/
private partial def Ctx.usesOf (c : Ctx) (loops : Std.HashMap InstId (List InstId)) (id : InstId)
    (fuel : Nat := 64) : Nat := Id.run do
  let around (i : InstId) : List InstId := loops.getD i []
  let repeats (user origin : InstId) : Bool := (around user).any fun l => !(around origin).contains l
  if fuel == 0 then return 2
  let mut n := 0
  for i in c.insts do
    let k := (i.op.effects.values.filter (· == .inst id)).size
    if k == 0 then continue
    if repeats i.id id then return 2
    n := n + (match i.op with
      | .br target _ => c.usesOf loops target (fuel - 1)
      | .store p _ => match c.localOf p with
        | none => k
        | some a =>
          let loads := c.insts.filter fun l => match l.op with
            | .load q | .retLoad q => c.localOf q == some a
            | op => (placeOperands op).any (c.localOf · == some a) && !(op matches .store .. | .dbg .. | .bitcast ..)
          match loads with
          | #[] => 0
          | #[l] => if repeats l.id a then 2 else match l.op with
            | .retLoad _ => 1
            | .load _ => c.usesOf loops l.id (fuel - 1)
            | _ => 2
          | _ => 2
      | _ => k)
  return min n 2

private def Ctx.sharedResults (c : Ctx) : Array (InstId × String) :=
  if c.flagged.isEmpty then #[] else
  let loops := loopsAround [] {} c.func.body
  c.insts.filterMap fun i =>
    if rounded i.op && c.usesOf loops i.id > 1 then
      some (i.id, s!"{c.name}: inst {i.id}: the rounded result of a flagged operation (a rounded quotient, a \
        remainder, a least or greatest lane, an integer) has more than one use: premise MTH-09 gives it one \
        float only for one use; compute it in strict mode")
    else none

/-- Why premise MTH-09 does not cover an operation on floats of `bits` bits of a program with the dialect
`d`, after "a flagged operation". The text of the premise names no format, but its native evidence
(`tests/roadmap/fast-math`) is of `f16`, `f32` and `f64`, and of `f80` on the x87, so the others are rejected
too: a compiler_rt routine of `f128` or of a soft `f80` need not be correctly rounded. -/
private def uncovered (d : Dialect) (bits : Nat) : Option String :=
  if d.backendKind != .llvm then some s!"compiled by backend '{d.backend}'"
  else if ![("x86_64", "linux"), ("aarch64", "macos")].contains (d.arch, d.os) then some s!"on {d.arch}-{d.os}"
  else if [16, 32, 64].contains bits || (bits == 80 && d.arch == "x86_64" && d.f80Arith) then none
  else some s!"on f{bits} on {d.arch}-{d.os}"

private def Ctx.uncoveredOps (c : Ctx) : Array (InstId × String) :=
  c.insts.filterMap fun i =>
    let operand := match i.op with
      | .fastBin _ a _ | .fastUn _ a => (tyOf c.byId a).bind (floatLaneBits c.func.types)
      | _ => none  -- keep: only a flagged operation has a premise
    if !c.flagged.contains i.id then none else
    (uncovered c.func.dialect (operand.getD 0)).map fun why =>
      (i.id, s!"{c.name}: inst {i.id}: a flagged operation {why}")

/-- Every reason for which the program's flagged operations are not translated, by function. -/
def rejections (funcs : Array Func) : Array (String × InstId × String) :=
  let (ctxs, facts) := analyse funcs
  ctxs.flatMap fun c =>
    if c.flagged.isEmpty then #[] else
    (c.uncoveredOps ++ (c.regions facts).flatMap (·.rejections) ++ c.sharedResults).map (c.name, ·)

/-! ## Lowering -/

/-- What the lowering of one function has made: the next fresh instruction, and the type table, whose
first `exported` types are the function's own. -/
private structure Made where
  next : InstId
  exported : Nat
  types : Array Ty

private abbrev LowerM := StateT Made (Except String)

private def tyId (ty : Ty) : LowerM TyId := do
  let s ← get
  -- Only among the new types: an equal AIR type has a layout, which these do not.
  match (s.types.extract s.exported s.types.size).idxOf? ty with
  | some k => pure (s.exported + k)
  | none => modifyGet fun s => (s.types.size, { s with types := s.types.push ty })

/-- The expression type of a float or of a vector of floats. -/
private def exprTy (types : Array Ty) (t : TyId) : LowerM TyId := do
  match types[t]? with
  | some (.float bits) => tyId (.floatExpr bits)
  | some (.vector n c) => match types[c]? with
    | some (.float bits) => tyId (.vector n (← tyId (.floatExpr bits)))
    | _ => throw "a flagged operation on a vector without float lanes"
  | _ => throw "a flagged operation on a value that is no float"

/-- The values and locals of one function that hold an expression. -/
private structure Exprs where
  ctx : Ctx
  vals : Std.HashSet InstId
  slots : Std.HashSet InstId

private def Exprs.of (c : Ctx) (facts : Facts) : Exprs :=
  let s := c.run { facts }
  let slots : Std.HashSet InstId := .ofArray (c.insts.filterMap fun i =>
    if c.carriers.contains i.id && !(s.slots.getD i.id {}).region.isEmpty then some i.id else none)
  let vals := c.insts.filterMap fun i =>
    let held := match i.op with
      | .fastBin .. | .fastUn .. | .block _ => !(s.vals.getD i.id {}).region.isEmpty
      | .load p => (c.localOf p).any slots.contains
      | _ => false
    if held && floatLanes c.func.types i.ty then some i.id else none
  { ctx := c, vals := .ofArray vals, slots }

private def Exprs.holds (e : Exprs) (v : Val) : Bool :=
  match v with
  | .inst id => e.vals.contains id
  | _ => false

private def Exprs.slot (e : Exprs) (p : Val) : Bool := (e.ctx.localOf p).any e.slots.contains

/-- A new instruction before the one that uses it. -/
private def fresh (ty : TyId) (op : Op) : StateT (Array Inst) LowerM Val := do
  let id := (← getThe Made).next
  modifyThe Made ({ · with next := id + 1 })
  modify (·.push { id, ty, op })
  pure (.inst id)

/-- `v` as an operand of a region: its expression. -/
private def Exprs.enter (e : Exprs) (v : Val) : StateT (Array Inst) LowerM Val := do
  if e.holds v then return v
  let some t := tyOf e.ctx.byId v | throw s!"{e.ctx.name}: a flagged operand without a known type"
  let ty ← exprTy e.ctx.func.types t
  if let .undef _ := v then return .undef ty
  fresh ty (.fastUn .leaf v)

/-- `v` as an operand outside a region: a float for this use alone. -/
private def Exprs.leave (e : Exprs) (v : Val) : StateT (Array Inst) LowerM Val := do
  if !e.holds v then return v
  let some t := tyOf e.ctx.byId v | throw s!"{e.ctx.name}: a flagged result without a known type"
  fresh t (.fastUn .observe v)

/-- `op` with `f` applied to each operand that is a value, for the operations that can read a float;
`none` for any other. -/
private def mapOperands {m : Type → Type} [Monad m] (f : Val → m Val) (op : Op) : Option (m Op) :=
  match op with
  | .arith o mode a b => some do return .arith o mode (← f a) (← f b)
  | .div o a b => some do return .div o (← f a) (← f b)
  | .divFloat a b => some do return .divFloat (← f a) (← f b)
  | .minMax o a b => some do return .minMax o (← f a) (← f b)
  | .cmp o a b => some do return .cmp o (← f a) (← f b)
  | .mulAdd a b c => some do return .mulAdd (← f a) (← f b) (← f c)
  | .neg a => some do return .neg (← f a)
  | .abs a => some do return .abs (← f a)
  | .sqrt a => some do return .sqrt (← f a)
  | .libm o a => some do return .libm o (← f a)
  | .floatRound o a => some do return .floatRound o (← f a)
  | .floatConv a => some do return .floatConv (← f a)
  | .intFromFloat s a => some do return .intFromFloat s (← f a)
  | .bitcast s a => some do return .bitcast s (← f a)
  | .splat a => some do return .splat (← f a)
  | .reduce o a => some do return .reduce o (← f a)
  | .select p a b => some do return .select p (← f a) (← f b)
  | .arrayElemVal a i => some do return .arrayElemVal (← f a) i
  | .aggregateInit vs => some do return .aggregateInit (← vs.mapM f)
  | .wrapOptional a => some do return .wrapOptional (← f a)
  | .wrapErrPayload a => some do return .wrapErrPayload (← f a)
  | .unionInit k a => some do return .unionInit k (← f a)
  | .store p v => some do return .store p (← f v)
  | .atomicStore p v o => some do return .atomicStore p (← f v) o
  | .memset p v => some do return .memset p (← f v)
  | .vectorStoreElem p i v => some do return .vectorStoreElem p i (← f v)
  | .call g args => some do return .call g (← args.mapM f)
  | .br t v => some do return .br t (← f v)
  | .ret v => some do return .ret (← f v)
  | _ => none

mutual

private partial def Exprs.body (e : Exprs) (body : Array Inst) : LowerM (Array Inst) :=
  body.foldlM (init := #[]) fun acc i => do
    let (i, before) ← (e.inst i).run #[]
    return acc ++ before.push i

/-- `i` lowered; the state collects the instructions before it. -/
private partial def Exprs.inst (e : Exprs) (i : Inst) : StateT (Array Inst) LowerM Inst := do
  let types := e.ctx.func.types
  let bodies (b : Array Inst) : StateT (Array Inst) LowerM (Array Inst) := e.body b
  let cases (cs : Array SwitchCase) : StateT (Array Inst) LowerM (Array SwitchCase) :=
    cs.mapM fun c => return { c with body := ← bodies c.body }
  let ty ← if e.vals.contains i.id then exprTy types i.ty else pure i.ty
  match i.op with
  | .fastBin o a b => return { i with ty, op := .fastBin o (← e.enter a) (← e.enter b) }
  | .fastUn o a => return { i with ty, op := .fastUn o (← e.enter a) }
  | .block b => return { i with ty, op := .block (← bodies b) }
  | .loop b => return { i with op := .loop (← bodies b) }
  | .condBr c t f => return { i with op := .condBr c (← bodies t) (← bodies f) }
  | .switchBr v cs f => return { i with op := .switchBr v (← cases cs) (← bodies f) }
  | .loopSwitchBr v cs f => return { i with op := .loopSwitchBr v (← cases cs) (← bodies f) }
  | .try v b => return { i with op := .try v (← bodies b) }
  | .tryPtr p b => return { i with op := .tryPtr p (← bodies b) }
  | .alloc | .bitcast .. =>
    if e.slot (.inst i.id) then
      match types[i.ty]? with
      | some (.ptr size const c) => return { i with ty := ← tyId (.ptr size const (← exprTy types c)) }
      | _ => throw s!"{e.ctx.name}: inst {i.id}: a local without a pointer type"
    else outside i
  | .load p => return if e.slot p then { i with ty } else i
  | .retLoad p =>
    if !e.slot p then return i
    let some c := (tyOf e.ctx.byId p).bind (ptrChild types)
      | throw s!"{e.ctx.name}: inst {i.id}: a returned local without a pointer type"
    let v ← fresh (← exprTy types c) (.load p)
    return { i with op := .ret (← fresh c (.fastUn .observe v)) }
  | .store p v => if e.slot p then return { i with op := .store p (← e.enter v) } else outside i
  | .br t v => if e.vals.contains t then return { i with op := .br t (← e.enter v) } else outside i
  | .line _ | .dbg .. => return i
  | _ => outside i
where
  outside (i : Inst) : StateT (Array Inst) LowerM Inst := do
    if !i.op.effects.values.any e.holds then return i
    let some op := mapOperands e.leave i.op
      | throw s!"{e.ctx.name}: inst {i.id}: '{i.op.ctorName}' of a flagged result is outside the subset"
    return { i with op := ← op }

end

private def Ctx.lower (c : Ctx) (facts : Facts) : Except String Func := do
  let f := c.func
  let next := c.insts.foldl (fun n i => max n (i.id + 1)) 0
  let (body, s) ← ((Exprs.of c facts).body f.body).run { next, exported := f.types.size, types := f.types }
  return { f with body, types := s.types
                  layouts := f.layouts ++ Array.replicate (s.types.size - f.layouts.size) { ptrBytes := ptrBytesOf f.layouts } }

/-- Reason and guidance for a flagged operation that is not translated. -/
def guidance : String :=
  "fast-math permits reassociation and value changes: a flagged float operation is translated under premise \
    MTH-09, which covers a region that no computed float enters from outside, compiled by the LLVM backend for \
    x86_64-linux or aarch64-macos; remove @setFloatMode(.optimized) from the function, or make its float \
    operations one region"

/-- The program with the values of its flagged regions as expressions (module doc), or the first reason
why a flagged operation is not translated. A program without one is unchanged. -/
def lower (funcs : Array Func) : Except String (Array Func) := do
  unless funcs.any (·.allInsts.any (·.op.isFast)) do return funcs
  if let some (_, _, message) := (rejections funcs)[0]? then
    throw s!"{message}; {guidance}"
  let (ctxs, facts) := analyse funcs
  ctxs.mapM fun c => if c.flagged.isEmpty then pure c.func else c.lower facts

end Air2Lean.FastMath
