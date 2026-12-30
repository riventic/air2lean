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

/-- The constant of the type `t` that `op` makes of its one part, which `make` makes. -/
def part (t : TyId) (op : Val → Op) (make : M (Array Inst × Val)) : M (Array Inst × Val) := do
  let (is, e) ← make
  Carry.emit is t (op e)

mutual

/-- The operand `v`: `is` with the instructions that read a word for each `undefined` pointer in it and make the
constant of them, and what stands for it. A constant without one stays, and so does one with another undefined
part. -/
def value (is : Array Inst) (v : Val) : M (Array Inst × Val) := do
  let f := (← read).f
  if !Carry.anyUndef v || v.hasUndefExcept f.admitsUndefPtr then return (is, v)
  match v with
  | .undef t => Carry.emit is t (.bitcast false v)
  | .optSome t e => part t .wrapOptional (value is e)
  | .errUnionOk t e => part t .wrapErrPayload (value is e)
  | .unionVal t k e => part t (.unionInit k) (value is e)
  | .sliceConst t p n => part t (.slice · n) (value is p)
  | .agg t ⟨elems⟩ => match initCount? f t with
    -- The operands of an array with a sentinel lack it.
    | some n => do
      let (is, es) ← values is elems n
      Carry.emit is t (.aggregateInit es.toArray)
    | none => return (is, v)
  | v => return (is, v)
termination_by structural v

/-- The first `n` of the operands `vs`, in order. -/
def values (is : Array Inst) (vs : List Val) (n : Nat) : M (Array Inst × List Val) :=
  match vs, n with
  | v :: vs, n + 1 => do
    let (is, v) ← value is v
    let (is, vs) ← values is vs n
    return (is, v :: vs)
  | _, _ => return (is, [])
termination_by structural vs

end

/-- The instructions for `i`, which has no body. -/
def flatInst (i : Inst) : M (Array Inst) := do
  let { f, targets } ← read
  -- `i` with the operand `a`, unless the generated code takes its bytes.
  let one (raw : Bool) (a : Val) (op : Val → Op) : M (Array Inst) := do
    if raw then return #[i]
    let (is, a) ← value #[] a
    return is.push { i with op := op a }
  let made := f.raw.insts.contains i.id
  match i.op with
  | .ret v => one f.raw.ret v .ret
  | .br t v => one (f.raw.insts.contains t) v (.br t)
  | .wrapOptional a => one made a .wrapOptional
  | .wrapErrPayload a => one made a .wrapErrPayload
  | .unionInit k a => one made a (.unionInit k)
  | .arrayElemVal a k => one made a (.arrayElemVal · k)
  | .aggregateInit elems =>
    if made then return #[i]
    let (is, es) ← values #[] elems.toList elems.size
    return is.push { i with op := .aggregateInit es.toArray }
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
  | _ => return #[i]

/-- The pass on each instruction. -/
def pass : Expand M :=
  { ty := (·.ty), flat := flatInst, onTry := fun i v e => return #[{ i with op := .«try» v (← e) }] }

end UndefPtr

/-- The program that reads a word of the oracle for each `undefined` pointer in an operand by an instruction of its
own, where the generated code reads one. A function without such an operand stays as it is. -/
def undefPtrProgram (p : Program) : Program :=
  let targets := callTargets (.ofArray (p.funcs.map (·.name))) (fnRefs p.funcs)
  { p with funcs := p.funcs.map fun f =>
      let insts := f.allInsts
      if !insts.any (fun i => f.readsUndefPtr i.op) then f else
      let c : UndefPtr.Ctx := { f, targets := targets f }
      { f with body := ((UndefPtr.pass.body f.body.toList).run c |>.run (Carry.firstFresh insts)).1 } }

end Air2Lean.Sem
