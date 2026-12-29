import Air2Lean.SemCarry

/-!
# The program with a word read for each `undefined` pointer (V01)

An `undefined` single/many-item pointer in an operand is an arbitrary pointer: the generated code reads one word of
the oracle for each, in operand order (`(← Zig.undefPtr)`, `FCtx.resolveVal`). In the interpreter one instruction
reads such a word, the cast of an `undefined` pointer to its own type (`Sem.undefCast`), so `undefPtrProgram` puts
these casts before the instruction and makes the constant around them of its parts: `aggregate_init`,
`wrap_optional`, `wrap_errunion_payload`, `union_init`, `slice`.

It does so where the generated code writes the operand once: the value of a `ret` or `br`, the arguments of a call of
a function, the operands of the instructions that make a value, and the array of an `array_elem_val`. No word is read
for

* the value of a `store` or `@memset`, whose undefined parts are undefined bytes;
* a value that is carried as bytes (`Func.raw`), as there (`Carry.anyUndef`);
* a constant that also has an undefined part of another type: an argument that no function reads (`Zig.undefArg`),
  or one that is carried;
* the arguments of a panic handler.

Everything else keeps its operand, which the interpreter reports (`Sem.undefPtrReason`). The pass runs before
`carryProgram`, whose types are past the end of the type table.
-/

namespace Air2Lean.Sem

namespace UndefPtr

/-- What the pass reads: the function, and the functions that a call in it runs. -/
structure Ctx where
  f : Func
  targets : Val → Array String

/-- The next fresh instruction id. -/
abbrev M := ReaderT Ctx (StateM InstId)

mutual

/-- The operand `v`: `is` with the instructions that read a word for each `undefined` pointer in it and make the
constant of them, and what stands for it. A constant without one stays, and so does one with another undefined
part. -/
partial def value (is : Array Inst) (v : Val) : M (Array Inst × Val) := do
  let f := (← read).f
  if !Carry.anyUndef v || v.hasUndefExcept f.admitsUndefPtr then return (is, v)
  match v with
  | .undef t => Carry.emit is t (.bitcast false v)
  | .optSome t e => part is t e .wrapOptional
  | .errUnionOk t e => part is t e .wrapErrPayload
  | .unionVal t k e => part is t e (.unionInit k)
  | .sliceConst t p n => part is t p (.slice · n)
  | .agg t elems => match initCount? f t with
    -- The operands of an array with a sentinel lack it.
    | some n => do
      let (is, es) ← values is (elems.extract 0 n)
      Carry.emit is t (.aggregateInit es)
    | none => return (is, v)
  | v => return (is, v)

/-- The constant of the type `t` that `op` makes of its one part `e`. -/
partial def part (is : Array Inst) (t : TyId) (e : Val) (op : Val → Op) : M (Array Inst × Val) := do
  let (is, e) ← value is e
  Carry.emit is t (op e)

/-- The operands `vs`, in order. -/
partial def values (is : Array Inst) (vs : Array Val) : M (Array Inst × Array Val) :=
  vs.foldlM (init := (is, #[])) fun (is, out) v => do
    let (is, v) ← value is v
    return (is, out.push v)

end

mutual

/-- The instructions for `i`. -/
partial def inst (i : Inst) : M (Array Inst) := do
  let { f, targets } ← read
  -- `i` with the operand `a`, unless the generated code takes its bytes.
  let one (raw : Bool) (a : Val) (op : Val → Op) : M (Array Inst) := do
    if raw then return #[i]
    let (is, a) ← value #[] a
    return is.push { i with op := op a }
  let made := f.raw.insts.contains i.id
  let bodies (op : M Op) : M (Array Inst) := return #[{ i with op := ← op }]
  let cases (cs : Array SwitchCase) := cs.mapM fun sc => return { sc with body := ← body sc.body }
  match i.op with
  | .ret v => one f.raw.ret v .ret
  | .br t v => one (f.raw.insts.contains t) v (.br t)
  | .wrapOptional a => one made a .wrapOptional
  | .wrapErrPayload a => one made a .wrapErrPayload
  | .unionInit k a => one made a (.unionInit k)
  | .arrayElemVal a k => one made a (.arrayElemVal · k)
  | .aggregateInit elems =>
    if made then return #[i]
    let (is, es) ← values #[] elems
    return is.push { i with op := .aggregateInit es }
  | .call callee args =>
    let bound := match callee with
      | .func name .. => (panicOf? name).isSome || (boundFn? f name).isSome
      | _ => false
    if bound then return #[i]
    let ns := targets callee
    let mut is := #[]
    let mut as := #[]
    for (a, k) in args.zipIdx do
      let (is', a') ← if ns.any fun n => f.raw.args.contains (n, k) then pure (is, a) else value is a
      is := is'
      as := as.push a'
    return is.push { i with op := .call callee as }
  | .block b => bodies (.block <$> body b)
  | .loop b => bodies (.loop <$> body b)
  | .condBr x t e => bodies (.condBr x <$> body t <*> body e)
  | .switchBr v cs e => bodies (.switchBr v <$> cases cs <*> body e)
  | .loopSwitchBr v cs e => bodies (.loopSwitchBr v <$> cases cs <*> body e)
  | .«try» v e => bodies (.«try» v <$> body e)
  | .tryPtr p e => bodies (.tryPtr p <$> body e)
  | _ => return #[i]

partial def body (b : Array Inst) : M (Array Inst) := do
  let mut out := #[]
  for i in b do out := out ++ (← inst i)
  return out

end

end UndefPtr

/-- The program that reads a word of the oracle for each `undefined` pointer in an operand by an instruction of its
own, where the generated code reads one. A function without such an operand stays as it is. -/
def undefPtrProgram (p : Program) : Program :=
  let targets := callTargets (.ofArray (p.funcs.map (·.name))) (fnRefs p.funcs)
  { p with funcs := p.funcs.map fun f =>
      let insts := f.allInsts
      if !insts.any (fun i => f.readsUndefPtr i.op) then f else
      { f with body := ((UndefPtr.body f.body).run { f, targets := targets f } |>.run (Carry.firstFresh insts)).1 } }

end Air2Lean.Sem
