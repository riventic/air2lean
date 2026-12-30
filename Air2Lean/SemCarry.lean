import Air2Lean.Check
import Air2Lean.Sem

/-!
# The program with its values carried as bytes (V01)

A value with undefined parts is no value of its type. The translator decides which instructions, parameters
and results are carried as their bytes instead (`Func.raw`, `Air2Lean/UndefFlow.lean`), and passes
`Zig.undefArg` for an argument with an undefined part that no function reads (`FCtx.callArg`). `carryProgram`
writes that decision into the AIR, for the interpreter (`Air2Lean/Sem.lean` §The types of values carried as bytes):

* an instruction, a parameter and a result that is carried gets the type `carriedId` of its type;
* a constant with an undefined part as a result, an argument or an operand of a part's read is made by
  instructions: `aggregate_init`, `wrap_optional`, `wrap_errunion_payload` and `union_init` of a carried type keep
  an `undefined` operand as undefined bytes. A scalar goes through a tuple of one field, `struct_field_val` of
  which gives the bytes;
* a plain value that is returned, passed or given to a block as a carried one is made its bytes, through a tuple of
  one field too, and so is the result of a call of a function that returns a value;
* a `ret_load` of a carried result is a `load` of the carried type and a `ret`;
* a call whose callee returns bytes, for an instruction that is not carried, decodes them: again through a tuple
  of one field;
* a `load` whose value nothing uses is one of plain bytes, as the generated code decodes nothing
  (`Zig.loadDiscardBytes`): Zig 0.14.1 and 0.15.2 load a whole array for its length;
* a `try` on a carried error union is the `is_err`, `cond_br` and `unwrap_errunion_payload` that it abbreviates;
* a local that such a value is stored to or loaded from is a stack block, as the bytes of a register local are no
  value: a cast of its address that nothing uses says so, where it is none already (`regAlloc`, `copyAlloc`).

A function without any of these stays as it is, and one whose instructions have no type of `extend` keeps its type
table. Where the pass only gives instructions the type of the bytes, `Sem.Retype.run_carried`
(`Air2Lean/CarryTheorem.lean`) relates the runs before and after it. The pass decides nothing: what it does not
write out keeps its operand, which the interpreter reports (`Sem.unsupported`). The generated code, not this pass,
is the certificates' other side: a certificate of a function with a value carried as bytes is of the program after
it, so the pass is trusted for that function (the certificate's report lists them), and an argument that no function
reads stays as it is there (`closed := false`).
-/

namespace Air2Lean.Sem

/-- A pass that writes instructions for each one of a body: `flat i` for an instruction without a body, `onTry i v e`
for a `try` on `v` whose error's body becomes `e`, and any other one with its bodies rewritten and the type `ty i`. -/
structure Expand (m : Type → Type) where
  ty : Inst → TyId
  flat : Inst → m (Array Inst)
  onTry : Inst → Val → m (Array Inst) → m (Array Inst)

namespace Expand
variable {m : Type → Type} [Monad m]

mutual

/-- The instructions for those of a body, in order. -/
def body (x : Expand m) : List Inst → m (Array Inst)
  | [] => return #[]
  | i :: rest => return (← x.inst i) ++ (← x.body rest)
termination_by l => (sizeOf l, 0)

/-- The instructions for `i`. -/
def inst (x : Expand m) (i : Inst) : m (Array Inst) :=
  let bodies (op : m Op) : m (Array Inst) := return #[{ i with ty := x.ty i, op := ← op }]
  match _h : i.op with
  | .block b => bodies (.block <$> x.body b.toList)
  | .loop b => bodies (.loop <$> x.body b.toList)
  | .condBr v t e => bodies (.condBr v <$> x.body t.toList <*> x.body e.toList)
  | .switchBr v cs e => bodies (.switchBr v <$> x.cases cs.toList <*> x.body e.toList)
  | .loopSwitchBr v cs e => bodies (.loopSwitchBr v <$> x.cases cs.toList <*> x.body e.toList)
  | .«try» v e => x.onTry i v (x.body e.toList)
  | .tryPtr p e => bodies (.tryPtr p <$> x.body e.toList)
  | _ => x.flat i
termination_by (sizeOf i, 1)
decreasing_by
  all_goals
    obtain ⟨id, ty, op⟩ := i
    simp only at _h
    subst _h
    simp_wf
    try simp only [sizeOf_toList]
    omega

/-- The cases of a `switch`. -/
def cases (x : Expand m) : List SwitchCase → m (Array SwitchCase)
  | [] => return #[]
  | sc :: more => return #[{ sc with body := ← x.body sc.body.toList }] ++ (← x.cases more)
termination_by l => (sizeOf l, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [sizeOf_toList]
  all_goals (try have := sizeOf_case_body sc); omega

end

end Expand

namespace Carry

/-- What the pass reads of the program: the carried parameters, and the functions that a call runs. -/
structure Facts where
  params : Std.HashSet (String × Nat)
  rets : Std.HashSet String
  targets : Func → Val → Array String
  /-- Is the translator's decision closed over the calls (`carryProgram`)? -/
  closed : Bool

/-- The type table of `f` with, for each type `t`, the tuple of one `t` (`tupleOf`) and the array of `t`'s bytes
(`bytesOf`), then `u8`, `bool` and `noreturn`. -/
def extend (f : Func) : Func :=
  let layoutOf (t : Nat) : Layout := f.layouts[t]?.getD {}
  { f with
    types := f.types ++ (Array.range f.types.size).map (fun t => .tuple #[t]) ++
      (Array.range f.types.size).map (fun t => .array ((layoutOf t).size.getD 0) (3 * f.types.size) false) ++
      #[.int false 8, .bool, .noreturn]
    layouts := (Array.range f.types.size).map layoutOf ++
      (Array.range f.types.size).map (fun t =>
        { size := (layoutOf t).size, align := (layoutOf t).align, offsets := #[0] }) ++
      (Array.range f.types.size).map (fun t => { size := some ((layoutOf t).size.getD 0), align := some 1 }) ++
      #[{ size := some 1, align := some 1 }, {}, {}] }

structure Ctx where
  facts : Facts
  /-- The function before the pass. -/
  f : Func
  /-- The size of the type table after the pass: `f`'s, or that of `extend`. -/
  size : Nat
  /-- The type of each instruction, by id. -/
  tys : Std.HashMap InstId TyId
  /-- The instructions that are carried, by id. -/
  carried : Std.HashSet InstId
  /-- The loads whose value nothing uses. -/
  unused : Std.HashSet InstId
  /-- The locals that must be stack blocks. -/
  blocks : Std.HashSet InstId

/-- The next fresh instruction id. -/
abbrev M := ReaderT Ctx (StateM InstId)

def fresh {m : Type → Type} [MonadStateOf InstId m] : m InstId := modifyGet fun n => (n, n + 1)

/-- The first id after the ids of `insts`. -/
def firstFresh (insts : Array Inst) : InstId := insts.foldl (fun n i => Nat.max n (i.id + 1)) 0

/-- The tuple of one value of the type `t`, in the table of `extend`. -/
def Ctx.tupleOf (c : Ctx) (t : TyId) : TyId := c.f.types.size + t
/-- As many `u8` as a value of the type `t` has bytes. -/
def Ctx.bytesOf (c : Ctx) (t : TyId) : TyId := 2 * c.f.types.size + t
def Ctx.boolTy (c : Ctx) : TyId := 3 * c.f.types.size + 1
def Ctx.noreturnTy (c : Ctx) : TyId := 3 * c.f.types.size + 2
/-- `carriedId` in the table after the pass. -/
def Ctx.carriedTy (c : Ctx) (t : TyId) : TyId := c.size + 1 + t

/-- An operand that no `Value` of its type stands for: a constant with an undefined part. An undefined pointer is a
value (`Zig.undefPtr`). -/
def Ctx.undefd (c : Ctx) (v : Val) : Bool := v.hasUndefExcept c.f.admitsUndefPtr

/-- A constant with any undefined part. Of a value that is carried an undefined pointer is undefined bytes too, and
reads no word (`FCtx.rawBytes`). -/
def anyUndef (v : Val) : Bool := v.hasUndefExcept fun _ => false

/-- The constant `v` has a NaN whose exact bits its bytes have (`nanConstParts`): `v` itself, an array item, or a
field of a struct or tuple. A NaN in an optional, an error union or a union has undefined bits. -/
def Ctx.exactNan (c : Ctx) (v : Val) : Bool := !(nanConstParts c.f.types c.f.layouts v).isEmpty

def Ctx.isCarried (c : Ctx) : Val → Bool
  | .inst x => c.carried.contains x
  | _ => false

/-- One more instruction, of a fresh id. -/
def emit {m : Type → Type} [Monad m] [MonadStateOf InstId m] (is : Array Inst) (ty : TyId) (op : Op) :
    m (Array Inst × Val) := do
  let id ← fresh
  return (is.push ⟨id, ty, op⟩, .inst id)

/-- The value `v` of the type `t`, a constant or one that a call gives, through the tuple of one `t`: carried
(`raw`), or decoded. -/
def viaTuple (is : Array Inst) (t : TyId) (v : Val) (raw : Bool) (id : Option InstId := none) :
    M (Array Inst × Val) := do
  let c ← read
  let (is, x) ← emit is (c.carriedTy (c.tupleOf t)) (.aggregateInit #[v])
  let id ← match id with
    | some id => pure id
    | none => fresh
  return (is.push ⟨id, if raw then c.carriedTy t else t, .structFieldVal x 0⟩, .inst id)

/-- The part `e` of a carried constant, that `make` makes: an `undefined` part and a float stay, for
`carriedOperand`, and so does a part that is a value. `exact`: as in `build`. -/
def part (is : Array Inst) (e : Val) (exact : Bool) (make : M (Array Inst × Val)) : M (Array Inst × Val) := do
  match e with
  | .undef _ | .float .. => return (is, e)
  | e => if anyUndef e || exact && (← read).exactNan e then make else return (is, e)

mutual

/-- The constant `v` as a carried value: `is` with the instructions that make it, and the operand. A constant that
no instruction makes of parts (a `packed` struct, a vector, a slice with one undefined part) stays. `exact`: a NaN
in it has its exact bits where `exactNan` says so, and undefined ones elsewhere. -/
def build (is : Array Inst) (v : Val) (exact : Bool) : M (Array Inst × Val) :=
  match v with
  | .undef t | .float t _ => viaTuple is t v true
  | .optSome t e => do
    let (is, e) ← part is e false (build is e false)
    emit is ((← read).carriedTy t) (.wrapOptional e)
  | .errUnionOk t e => do
    let (is, e) ← part is e false (build is e false)
    emit is ((← read).carriedTy t) (.wrapErrPayload e)
  | .unionVal t k e => do
    let (is, e) ← part is e false (build is e false)
    emit is ((← read).carriedTy t) (.unionInit k e)
  | .agg t ⟨elems⟩ => do
    let c ← read
    if (aggTys? c.f t).isNone then return (is, v)
    let (is, es) ← buildParts is elems exact
    emit is (c.carriedTy t) (.aggregateInit es.toArray)
  | v => return (is, v)
termination_by structural v

/-- The operands of the `aggregate_init` of a carried constant with the parts `es`. -/
def buildParts (is : Array Inst) (es : List Val) (exact : Bool) : M (Array Inst × List Val) :=
  match es with
  | [] => return (is, [])
  | e :: es => do
    -- `aggregate_init` keeps a NaN constant's exact bits, but not those of a value.
    let (is, e) ← match e with
      | .float t _ => if !exact && (← read).exactNan e then viaTuple is t e false else pure (is, e)
      | _ => part is e exact (build is e exact)
    let (is, es) ← buildParts is es exact
    return (is, e :: es)
termination_by structural es

end

/-- `v` for an operand that can be a carried value or a plain one. `nan`: the operand takes the exact bits of a NaN
(`exactNan`) of a constant without an undefined part too. `exact`: as in `build`. `ptrs`: the generated code takes the
bytes, so a constant whose undefined parts are all pointers has none that reads a word (`anyUndef`). -/
def carry (is : Array Inst) (v : Val) (nan : Bool := false) (exact : Bool := true) (ptrs : Bool := false) :
    M (Array Inst × Val) := do
  let c ← read
  if c.undefd v || ptrs && anyUndef v || nan && c.exactNan v then build is v exact else return (is, v)

/-- `v` for a place that takes carried values only: a plain value gives its bytes, through a tuple of one field. -/
def carryTo (is : Array Inst) (v : Val) (nan : Bool := true) : M (Array Inst × Val) := do
  let c ← read
  if c.isCarried v then return (is, v)
  let (is', v') ← carry is v nan (ptrs := true)
  if is'.size != is.size then return (is', v')
  match valTy (c.tys[·]?) v with
  | some t => viaTuple is t v true
  | none => return (is, v)

/-- The type of the instruction `i` after the pass. -/
def Ctx.instTy (c : Ctx) (i : Inst) : TyId := if c.carried.contains i.id then c.carriedTy i.ty else i.ty

/-- The instructions for `i`, which has no body. -/
def flatInst (i : Inst) : M (Array Inst) := do
  let c ← read
  let raw := c.carried.contains i.id
  let ty := c.instTy i
  -- `i` with one operand carried.
  let one (a : Val) (op : Val → Op) (made := false) : M (Array Inst) := do
    let (is, a) ← carry #[] a (exact := !made) (ptrs := made)
    return is.push { i with ty, op := op a }
  -- `i` with one operand in a place for carried values if `to`.
  let place (to : Bool) (a : Val) (op : Val → Op) : M (Array Inst) := do
    let (is, a) ← if to then carryTo #[] a else carry #[] a
    return is.push { i with ty, op := op a }
  match i.op with
  | .load _ => return #[{ i with ty := if c.unused.contains i.id then c.carriedTy (c.bytesOf i.ty) else ty }]
  | .alloc =>
    if c.blocks.contains i.id && (regAlloc c.f i.id i.ty || copyAlloc c.f i.id i.ty) then
      return (← emit #[i] i.ty (.bitcast false (.inst i.id))).1
    else return #[i]
  | .ret v => if c.facts.rets.contains c.f.name then place true v .ret else return #[i]
  | .br t v => if c.carried.contains t then place true v (.br t) else return #[i]
  | .retLoad p =>
    if !raw then return #[i]
    let (is, v) ← emit #[] (c.carriedTy c.f.ret) (.load p)
    return is.push { i with op := .ret v }
  | .structFieldVal a k => place raw a (.structFieldVal · k)
  | .arrayElemVal a k => place raw a (.arrayElemVal · k)
  | .isNull a => one a .isNull
  | .isNonNull a => one a .isNonNull
  | .optPayload a => place raw a .optPayload
  | .isErr a => one a .isErr
  | .isNonErr a => one a .isNonErr
  | .errPayload a => place raw a .errPayload
  | .errCode a => one a .errCode
  | .unionTag a => one a .unionTag
  -- Made of its operands: an operand that is `undefined` itself stays (`carriedOperand`). A NaN in an optional, an
  -- error union or a union has undefined bits.
  | .wrapOptional a => if raw && !a.isUndef then one a .wrapOptional (made := true) else return #[{ i with ty }]
  | .wrapErrPayload a => if raw && !a.isUndef then one a .wrapErrPayload (made := true) else return #[{ i with ty }]
  | .unionInit k a => if raw && !a.isUndef then one a (.unionInit k) (made := true) else return #[{ i with ty }]
  | .aggregateInit elems =>
    if !raw then return #[i]
    let mut is := #[]
    let mut es := #[]
    for e in elems do
      let (is', e') ← if e matches .undef _ | .float .. then pure (is, e) else carry is e (nan := true) (ptrs := true)
      is := is'
      es := es.push e'
    return is.push { i with ty, op := .aggregateInit es }
  | .call callee args =>
    -- A panic handler evaluates no argument, and `Thread.spawn` not its configuration.
    let bound := match callee with
      | .func name .. => (panicOf? name).isSome || (boundFn? c.f name).isSome
      | _ => false
    if bound then return #[{ i with ty }]
    let targets := c.facts.targets c.f callee
    let mut is := #[]
    let mut as := #[]
    for (a, k) in args.zipIdx do
      let nan := targets.any fun n => c.f.raw.args.contains (n, k)
      -- An `undefined` pointer reads a word for each callee that takes no bytes (`undefPtrProgram`): it stays an
      -- operand without a meaning where one of the callees does and another does not.
      let word := anyUndef a && !c.undefd a && !targets.all fun n => c.f.raw.args.contains (n, k)
      let (is', a') ← if word then pure (is, a)
        else if targets.any fun n => c.facts.params.contains (n, k) then carryTo is a nan
        else if c.facts.closed then carry is a nan else pure (is, a)
      is := is'
      as := as.push a'
    let rawRet := targets.any c.facts.rets.contains
    if raw == rawRet then return is.push { i with ty, op := .call callee as }
    let (is', r) ← emit is (if rawRet then c.carriedTy i.ty else i.ty) (.call callee as)
    return (← viaTuple is' i.ty r raw (some i.id)).1
  | _ => return #[{ i with ty }]

/-- The instructions for `i`, a `try` on `v` with the error's body `onErr`. -/
def tryInst (i : Inst) (v : Val) (onErr : M (Array Inst)) : M (Array Inst) := do
  let c ← read
  let ty := c.instTy i
  let (is, a) ← if c.carried.contains i.id then carryTo #[] v else carry #[] v
  if !c.isCarried a && is.isEmpty then return #[{ i with ty, op := .«try» v (← onErr) }]
  -- The error's body ends in an exit, so the payload is the block's only result.
  let (inner, err) ← emit #[] c.boolTy (.isErr a)
  let (ok, payload) ← emit #[] ty (.errPayload a)
  let ok := ok.push ⟨← fresh, c.noreturnTy, .br i.id payload⟩
  let inner := inner.push ⟨← fresh, c.noreturnTy, .condBr err (← onErr) ok⟩
  return is.push { i with ty, op := .block inner }

set_option wf.preprocess false in
/-- The least set with `s` that has all of `to` for each of the `rules` `(on, to)` of which it has one of `on`. A
rule runs once, so the rules that are left are fewer in every round. -/
def close {α : Type} [BEq α] [Hashable α] (s : Std.HashSet α) (rules : List (Array α × Array α)) : Std.HashSet α :=
  let runs (r : Array α × Array α) : Bool := r.1.any s.contains
  if h : rules.any runs = true then
    close ((rules.filter runs).foldl (fun s r => s.insertMany r.2) s) (rules.filter (!runs ·))
  else s
termination_by rules.length
decreasing_by
  obtain ⟨r, hr, h⟩ := List.any_eq_true.1 h
  refine List.length_filter_lt_length_iff_exists.2 ⟨r, hr, ?_⟩
  show ¬ (!runs r) = true
  rw [h]
  decide

/-- The parameters that are carried: those of the type `Zig.Bytes T` (`Func.raw`), and with `closed` those that an
argument without a value reaches, which no function reads (`Zig.undefArg`), and those of the functions that share a
call with one of these. -/
def params (funcs : Array Func) (insts : Array (Array Inst)) (targets : Func → Val → Array String)
    (closed : Bool) : Std.HashSet (String × Nat) :=
  let own : Std.HashSet (String × Nat) := .ofArray (funcs.flatMap fun f => f.raw.params.map (f.name, ·))
  if !closed then own else
  -- Each argument of a call: is it carried in any case, the parameters of its own that carry it, and those it reaches.
  let args := (funcs.zip insts).flatMap fun (f, is) =>
    let carried : Std.HashSet InstId := .ofArray f.raw.insts
    let arg : Std.HashMap InstId Nat := is.foldl (init := {}) fun m i => match i.op with
      | .arg k => m.insert i.id k
      | _ => m
    is.flatMap fun i => match i.op with
      | .call callee args =>
        let ns := targets f callee
        args.zipIdx.map fun (a, k) =>
          (a.hasUndefExcept f.admitsUndefPtr || a.insts.any carried.contains,
            a.insts.filterMap fun x => (arg[x]?).map (f.name, ·), ns.map (·, k))
      | _ => #[]
  let start := args.foldl (init := own) fun s (always, _, to) => if always then s.insertMany to else s
  -- All the functions of one call take the same: bytes if one of them does.
  close start (args.toList.map fun (_, own, to) => (own ++ to, to))

/-- The functions with a carried result: those that return a `Zig.Bytes T` (`Func.raw`), and with `closed` those that
share a call with one of them (the generated call through a pointer encodes the result of each). -/
def rets (funcs : Array Func) (insts : Array (Array Inst)) (targets : Func → Val → Array String)
    (closed : Bool) : Std.HashSet String :=
  let own : Std.HashSet String := .ofArray (funcs.filterMap fun f => if f.raw.ret then some f.name else none)
  if !closed then own else
  close own <| (funcs.zip insts).toList.flatMap fun (f, is) => is.toList.filterMap fun i => match i.op with
    | .call callee _ => let ns := targets f callee; if ns.size > 1 then some (ns, ns) else none
    | _ => none

/-- The function with its carried values, or itself without any. -/
def func (facts : Facts) (f : Func) (insts : Array Inst) : Func :=
  let isParam (k : Nat) : Bool := facts.params.contains (f.name, k)
  let args := insts.filterMap fun i => match i.op with
    | .arg k => if isParam k then some i.id else none
    | _ => none
  let ps := f.params.mapIdx fun k t => (t, isParam k)
  -- A call with an undefined part in an argument, or of a function that takes or returns a carried value.
  let rawCall := insts.any fun i => match i.op with
    | .call callee as =>
      let ns := facts.targets f callee
      facts.closed && as.any (·.hasUndefExcept f.admitsUndefPtr) || ns.any facts.rets.contains ||
        (Array.range as.size).any fun k => ns.any fun n => facts.params.contains (n, k)
    | _ => false
  -- A debug name is no use: `placeOperands` has none.
  let used : Std.HashSet InstId := insts.foldl (init := {}) fun s i =>
    s.insertMany ((placeOperands i.op).flatMap Val.insts)
  let tys : Std.HashMap InstId TyId := insts.foldl (fun m i => m.insert i.id i.ty) {}
  -- The local that each address is of.
  let root : Std.HashMap InstId InstId := insts.foldl (init := {}) fun m i => match i.op with
    | .alloc => m.insert i.id i.id
    | op => match op.effects.derives with
      | some (.inst b) => (m[b]?).elim m (m.insert i.id)
      | _ => m
  -- In a certificate's program a register local stays one: its load gives the value, in the generated code too.
  let inRegister (p : Val) : Bool := !facts.closed && match p with
    | .inst b => (root[b]?).any fun a => !f.raw.locals.contains a && regAlloc f a ((tys[a]?).getD f.types.size)
    | _ => false
  -- An ordinary access: a device access and one of a packed field's bits stay loads of their type.
  let unused : Std.HashSet InstId := .ofArray <| insts.filterMap fun i => match i.op with
    | .load p =>
      if !used.contains i.id && (valTy (tys[·]?) p).any f.plainPtr && ((layoutOf f i.ty).any (·.1 != 0)) &&
        !inRegister p
      then some i.id else none
    | _ => none
  if f.raw == {} && !rawCall && !ps.any (·.2) && !facts.rets.contains f.name && unused.isEmpty then f else
  let carried : Std.HashSet InstId := .ofArray (f.raw.insts ++ args)
  let loaded := insts.filterMap fun i => match i.op with
    | .load (.inst p) | .retLoad (.inst p) =>
      if carried.contains i.id || unused.contains i.id then root[p]? else none
    | _ => none
  -- The function with the types of `g`.
  let over (g : Func) : Func :=
    let c : Ctx :=
      { facts, f, size := g.types.size, tys, carried, unused, blocks := .ofArray (f.raw.locals ++ loaded) }
    { g with
      body := ((Expand.body ⟨c.instTy, flatInst, tryInst⟩ f.body.toList).run c |>.run (firstFresh insts)).1
      params := ps.map fun (t, raw) => if raw then c.carriedTy t else t
      ret := if facts.rets.contains f.name then c.carriedTy f.ret else f.ret }
  -- Past the types of `f` and their bytes: a type that only `extend` has.
  let g := over f
  if g.allInsts.any (·.ty > 2 * f.types.size) then over (extend f) else g

end Carry

/-- The functions of the program (`known`, with its function pointers `refs`) that a call in `f` runs: the named one,
or every one that a call through a pointer can reach (`Func.callTargets?`); none if it can run other code. -/
def callTargets (known : Std.HashSet String) (refs : Array (String × String)) (f : Func) (callee : Val) :
    Array String :=
  match callee with
  | .func name .. => if known.contains name then #[name] else #[]
  | _ => (f.callTargets? refs known.contains callee).getD #[]

/-- The program with its values carried as bytes written out (`Func.raw`, `Zig.undefArg`). `closed`: the decision is
closed over the calls, so that every call runs. A parameter that no function reads is carried if an argument has no
value, and the functions that share a call through a pointer take and return the same. With `closed := false` a
function takes and returns what its generated definition does, for a certificate. -/
def carryProgram (p : Program) (closed : Bool := true) : Program :=
  let insts := p.funcs.map (·.allInsts)
  let targets := callTargets (.ofArray (p.funcs.map (·.name))) (fnRefs p.funcs)
  let facts : Carry.Facts :=
    { params := Carry.params p.funcs insts targets closed, rets := Carry.rets p.funcs insts targets closed, targets, closed }
  { p with funcs := (p.funcs.zip insts).map fun (f, is) => Carry.func facts f is }

end Air2Lean.Sem
