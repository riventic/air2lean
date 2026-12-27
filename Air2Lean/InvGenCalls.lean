import Air2Lean.InvGenDigest

/-!
# Loops that fold a value by a call (P09, docs/invariant-synthesis.md)

A loop of the family goes through an array in blocks, and a call with a given contract (`--contract`) computes each new
value from the one before and the block: `while (off + 64 <= b.len) : (off += 64) state.round(b[off..][0..64])`.

* The **counter** is a local that goes up by a literal `c` below a bound that the loop does not change. The loop's test is
  a comparison of the counter, or of a sum `i + k'` of it, with the bound: it leaves `i + k ≤ bound`, `k ≥ c`.
* The **contracts** of the calls are applied in order (`Swept.follow`). A cell `pts p al x` that they take and leave with
  another value is folded, and so is a local that the iteration changes. Every other atom must be left as it was taken: it is
  the loop's frame. An array of the frame that a contract states at an open pointer is the one that the program passes a
  pointer into.
* The new value, a term over the value before, the frame's variables and the counter, is the step of `Folded`
  (`ZigLean/Sep/Inv/Fold.lean`) at the number `u` of the iteration: the counter is `lo + c * u` there.

The generator knows no function: what the call computes is what its contract says, and `fsym` checks the step. What a
contract requires besides (`0 ≤ p.off`) is a hypothesis of the step if it says nothing of the iteration; the client
proves it.
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Calls

open Offer (Run norm show' mentions)
open Value

/-- The local that counts the items passed: it goes up by `c`, and the test `t` with the outcome `o` leaves
`idx + k ≤ bound`. -/
structure Counter where
  field : Name
  idx : Expr
  c : Nat
  bound : Expr
  k : Nat
  test : Expr × Bool

/-- The literal that the path adds to `i` for `x`. -/
def plus? (r : Run) (i x : Expr) : MetaM (Option Nat) := do
  if x == i then return some 0
  let some (_, _, a, b) := r.ops.find? fun (y, op, _, _) => y == x && op == `Zig.add | return none
  if a == i then Swept.bvLit? b else if b == i then Swept.bvLit? a else return none

/-- The counter of the repeating path `r`. -/
def counter? (structName : Name) (s : Expr) (r : Run) (fixed : Expr → Bool) : MetaM (Option Counter) := do
  let field (e : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (structName ++ f) []) e)
  (getStructureFields (← getEnv) structName).findSomeM? fun f => do
    let idx ← field s f
    let some c ← plus? r idx (← field r.locals f) | return none
    if c == 0 then return none
    for (t, o) in r.conds do
      let some (strict, a, bound) := Digest.order? t o | continue
      let some d ← plus? r idx a | continue
      let bound ← norm bound
      if fixed bound then
        return some { field := f, idx, c, bound, k := if strict then d + 1 else d, test := (t, o) }
    return none

/-- The array that the atom `a` owns: its item type, its pointer and its items. -/
def arrayOf? (a : Expr) : Option (Expr × Expr × Expr) := do
  let e ← a.find? (·.isAppOfArity `Zig.arr 4)
  return (e.getArg! 0, e.getArg! 2, e.getArg! 3)

/-- The cell that the atom `a` is: its pointer, its alignment and its value. -/
def cellOf? (a : Expr) : Option (Expr × Expr × Expr) := do
  let e := if a.isApp then a.appArg! else a
  guard (e.isAppOfArity `Zig.pts 5)
  return (e.getArg! 2, e.getArg! 3, e.getArg! 4)

/-- A value that the calls fold: a cell, or a local. -/
structure Moved where
  /-- The local, or the cell's pointer and alignment. -/
  place : Name ⊕ (Expr × Expr)
  ty : Expr
  old : Expr
  new : Expr

/-- The definitions of the loop `body` (its parameters `xs`, its code `code`) with the exit test `again`, checked;
`none` if no contract is about a call of it, or no local counts the items. -/
def define (ns body again : Name) (xs : Array Expr) (code : Expr) (contracts : Array (Name × Name)) :
    MetaM (Option LoopOut) := do
  let ty ← inferType code
  let (σ, ε, conc) ←
    if ty.isAppOfArity `Zig.MM 2 then pure (ty.getArg! 0, ty.getArg! 1, false)
    else if ty.isAppOfArity `Zig.CM 3 then pure (ty.getArg! 1, ty.getArg! 2, true) else return none
  let some structName := σ.constName? | return none
  let text := show' ns
  withLocalDeclD `s σ fun s => do
  let runs ← try Offer.steps #[] code { locals := s, anyCmd := true, loops := true } catch _ => return none
  if runs.size > Swept.maxPaths then return none
  let repeats (r : Run) : MetaM Bool := return (← whnf (mkApp (.const again []) r.res)).isConstOf ``Bool.true
  let alive (r : Run) : MetaM Bool := withNewMCtxDepth <| Swept.follow contracts xs r fun p => return !p.dead
  let live ← runs.filterM alive
  let rep ← live.filterM repeats
  let exits ← live.filterM fun r => return !(← repeats r)
  let some r := rep[0]? | return none
  let fixed (e : Expr) : Bool := !e.hasExprMVar && !e.containsFVar s.fvarId!
  let some w ← counter? structName s r fixed | return none
  Swept.follow contracts xs r fun p => do
  if p.rules.isEmpty then return none
  -- (from here on the loop is the family's, and a reason is its reason)
  if rep.size > 1 then throwError "an iteration that folds its block in {rep.size} ways"
  if w.k < w.c then
    throwError "the counter `{w.field}` goes up by {w.c}, and the test leaves only {w.k} items: it can pass the bound"
  for e in exits do
    unless e.conds.any fun (c, o) => c == w.test.1 && o != w.test.2 do
      throwError "an exit before the last block (`break`, `return`): the items from `{w.field}` on are not folded"
  let some e := exits[0]? | throwError "a loop without an exit"
  if exits.any (·.res != e.res) || !fixed e.res then throwError "an exit with a value that is no constant"
  if let some (_, _, q, _) := p.run.stores[0]? then throwError "a store to `{← text q}` besides the calls"
  if let some (x, v) := p.eqs[0]? then throwError "a contract states the parameter `{← text x}` as `{← text v}`"
  if let some y := p.exs[0]? then throwError "a contract with an existential, `{← text y}`"
  -- an array at an open pointer: the one that the program passes a pointer into, at the counter
  let inside := p.run.cmds.flatMap fun (_, c) => c.getAppArgs.filterMap fun a => do
    let a ← access? a
    guard (a.k == w.idx && fixed a.base)
    return a
  for a in p.need do
    let some (_, q, _) := arrayOf? (← instantiateMVars a) | continue
    unless q.isMVar do continue
    let bases := inside.foldl (fun bs a => if bs.contains a.base then bs else bs.push a.base) #[]
    let #[base] := bases | throwError "a contract about an array that {bases.size} pointers of the program point into"
    q.mvarId!.assign base
  let own := #[`s, `s0, `r, `u, `x, `w]
  let mut names := own
  for x in xs do
    let n := (← x.fvarId!.getDecl).userName
    if n.hasMacroScopes || reserved n || own.contains n then throwError "a parameter named {n}"
    names := names.push n
  Offer.withVars (p.rules.flatMap (·.2)).toList names fun vars => do
  let need ← p.need.mapM (norm ·)
  let left ← p.left.mapM (norm ·)
  let frame := need.filter fun a => fixed a && left.contains a
  let taken := need.filter (!frame.contains ·)
  let mut given := left.filter (!frame.contains ·)
  -- the folded values: the cells
  let mut folds : Array Moved := #[]
  for a in taken do
    let some (q, al, x) := cellOf? a | throwError "`{← text a}` is no cell, and the iteration changes it"
    unless fixed q && vars.contains x && !frame.any (mentions x ·) do
      throwError "`{← text a}` is not a cell of any value at a place that the loop does not change"
    let some j := given.findIdx? fun b => (cellOf? b).any fun (q', al', _) => q' == q && al' == al
      | throwError "the calls take the cell at `{← text q}` and do not leave it"
    let some (_, _, v) := cellOf? given[j]! | unreachable!
    given := given.eraseIdx! j
    folds := folds.push { place := .inr (q, al), ty := ← inferType x, old := x, new := v }
  if let some a := given[0]? then throwError "the calls leave `{← text a}`, which they did not take"
  -- and the locals
  let fields := getStructureFields (← getEnv) structName
  let field (e : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (structName ++ f) []) e)
  for f in fields do
    let old ← field s f
    let new ← field p.run.locals f
    if f == w.field || new == old then continue
    folds := folds.push { place := .inl f, ty := ← inferType old, old, new }
  if folds.isEmpty then throwError "the calls change no cell and no local"
  -- the kinds of the contracts' variables
  let olds := folds.map (·.old)
  let varying (e : Expr) : Bool := !fixed e || olds.any (mentions · e)
  let props ← vars.filterM fun v => do isProp (← inferType v)
  let insts ← vars.filterM fun v => return (← v.fvarId!.getBinderInfo).isInstImplicit
  let values := vars.filter fun v => !props.contains v && !insts.contains v && !olds.contains v
  let facts := (← p.facts.mapM (norm ·)).filter (!varying ·)
  let hyps ← props.filterMapM fun v => do
    let ty ← norm (← inferType v)
    return if varying ty then none else some (v, ty)
  -- the steps
  withLocalDeclD `s0 σ fun s0 => withLocalDeclD `u (.const ``Nat []) fun u => do
  let lo ← mkAppM ``BitVec.toNat #[mkApp (.const (structName ++ w.field) []) s0]
  let times (c : Nat) (e : Expr) : MetaM Expr := if c == 1 then pure e else mkAppM ``HMul.hMul #[mkNatLit c, e]
  let at_ ← mkAppM ``HAdd.hAdd #[lo, ← times w.c u]
  let steps ← folds.mapM fun f => withLocalDeclD `x f.ty fun x => do
    if let some y := olds.find? fun y => y != f.old && mentions y f.new then
      throwError "the calls compute a value from another one that the iteration changes, `{← text y}`"
    let v ← Core.transform f.new (pre := fun e => do
      if e == f.old then return .done x
      if e.isAppOfArity ``BitVec.toNat 2 && e.appArg! == w.idx then return .done at_
      -- (how far a pointer into the array is from its start)
      if e.isAppOfArity ``Int.toNat 1 && e.appArg!.isAppOfArity ``HSub.hSub 6 then
        let (a, b) := (e.appArg!.getArg! 4, e.appArg!.getArg! 5)
        if a.isAppOfArity `Zig.Ptr.off 1 && b.isAppOfArity `Zig.Ptr.off 1 then
          if let some q := access? a.appArg! then
            if q.base == b.appArg! && q.k == w.idx then return .done (← times q.stride at_)
      return .continue) (post := fun e => do
      -- (`c * n / c`, in items)
      if e.isAppOfArity ``HDiv.hDiv 6 && (e.getArg! 4).isAppOfArity ``HMul.hMul 6 then
        let (a, c) := (e.getArg! 4, e.getArg! 5)
        if let (some m, some n) := (natLit? (a.getArg! 4), natLit? c) then
          if m == n && n != 0 && a.getArg! 5 == at_ then return .done at_
      return .continue)
    if v.hasExprMVar then throwError "the new value names a value that no contract gives: `{← text v}`"
    if v.containsFVar s.fvarId! then throwError "the new value names a local that the loop changes: `{← text v}`"
    mkLambdaFVars #[u, x] v
  -- the parameters: the variables that the assertions name, and the ones that those have in their types
  let closure (es : Array Expr) : MetaM (Array Expr) := do
    let mut es := es
    let mut out := #[]
    for v in values.reverse do
      if es.any (mentions v ·) then
        es := es.push (← inferType v)
        out := out.push v
    return out.reverse
  let shown := frame ++ steps ++ facts ++ folds.map (·.ty) ++
    folds.flatMap fun f => match f.place with | .inl _ => #[] | .inr (q, al) => #[q, al]
  let params ← closure shown
  let mut binders := ""
  let mut args := ""
  for x in xs ++ params do
    let n ← x.fvarId!.getUserName
    binders := s!"{binders}({n} : {← text (← norm (← inferType x))}) "
    args := s!"{args}{n} "
  let mut tbinders := binders
  for v in ← closure (hyps.map (·.2)) do
    unless params.contains v do tbinders := s!"{tbinders}({← v.fvarId!.getUserName} : {← text (← norm (← inferType v))}) "
  for v in insts do
    tbinders := s!"{tbinders}[{← v.fvarId!.getUserName} : {← text (← norm (← inferType v))}] "
  -- the text of the definitions
  let len ← match ← Swept.bvLit? w.bound with
    | some n => pure (toString n)
    | none => text (← mkAppM ``BitVec.toNat #[w.bound])
  let mut given ← facts.mapM (Swept.clause text)
  -- (an array that the calls read at the counter has the items up to the bound)
  for a in frame do
    let some (T, q, v) := arrayOf? a | continue
    let some i := inside.find? (·.base == q) | continue
    unless (← sizeOf T (← synthInstance (← mkAppM `Zig.Enc #[T]))) == i.stride do
      throwError "the counter `{w.field}` passes parts of the items of `{← text q}`"
    given := given.push s!"{len} ≤ {← text (← mkAppM ``List.length #[v])}"
  let loT := s!"s0.{w.field}.toNat"
  let place (l : String) : Array String :=
    #[s!"{loT} ≤ {l}.{w.field}.toNat"] ++
    (if w.c == 1 then #[] else #[s!"({l}.{w.field}.toNat - {loT}) % {w.c} = 0"]) ++
    #[s!"{l}.{w.field}.toNat ≤ {len}"]
  let count (l : String) : String :=
    if w.c == 1 then s!"({l}.{w.field}.toNat - {loT})" else s!"(({l}.{w.field}.toNat - {loT}) / {w.c})"
  let stepTexts ← steps.mapM fun st => do
    withOptions (fun o => pp.maxSteps.set (pp.deepTerms.set (pp.numericTypes.set o true) true) 1000000) (text st)
  let mut hidden := ""
  let mut atoms := #[]
  let mut oldText := #[]
  let mut whats := #[]
  for f in folds, j in [0:folds.size] do
    match f.place with
    | .inl f =>
      oldText := oldText.push s!"s0.{f}"
      whats := whats.push s!"`{f}`"
    | .inr (q, al) =>
      let (h, ty) := (← f.old.fvarId!.getUserName, ← text f.ty)
      binders := s!"{binders}({h} : {ty}) "
      tbinders := s!"{tbinders}({h} : {ty}) "
      args := s!"{args}{h} "
      oldText := oldText.push h.toString
      whats := whats.push s!"`{← text q}`"
      hidden := s!"{hidden}FAssn.ex fun w{j} : {ty} =>\n  "
      atoms := atoms.push s!"up (pts {paren (← text q)} {← text al} w{j})"
  let state (l : String) : Array String := folds.mapIdx fun j f =>
    s!"Folded ({stepTexts[j]!}) 0 {oldText[j]!} {count l} {match f.place with | .inl f => s!"{l}.{f}" | .inr _ => s!"w{j}"}"
  let rules := p.rules.map (·.1)
  let heads ← rules.mapM fun rule => do
    forallTelescope (← getConstInfo rule).type fun _ concl => return concl.getAppFn.constName
  let handled := ", ".intercalate (rules.map fun r => s!"`{r.componentsRev.head!}`").toList
  some <$> Swept.output ns body again {
    xs, σ, ε, structName, conc, index := w.field, exit := e.res, len, rep, exits, s
    total := !conc && heads.all fun h => h == `Zig.FTotalTriple || h == `Zig.FTTotalTriple
    thread := heads.any fun h => h == `Zig.FTTotalTriple || h == `Zig.FTTriple
    tick := runs.any (·.tick), family := "calls", mode := "unmetered"
    binders, tbinders, args, items := ""
    says := s!"a loop that folds {", ".intercalate whats.toList} by {handled} over the items that `{w.field}` passes"
    hidden, given, place := place "s" ++ state "s", sweep := atoms
    exitPlace := #[s!"{len} < r.2.{w.field}.toNat + {w.k}"] ++ place "r.2", left := hidden, kept := given ++ state "r.2"
    swept := atoms, said := folds.filterMap (·.place.getLeft?), exitSays := "the blocks passed are folded"
    frameText := ← frame.mapM text
    hyps := String.join (← hyps.mapM fun (v, ty) => return s!"({← v.fvarId!.getUserName} : {← text ty}) ").toList
    uses := ← p.rules.mapM fun (rule, ms) => Offer.define.ruleUse text rule ms (!varying ·)
    fails := "the calls do not fold the step", imports := #[`ZigLean.Sep.Inv.Fold] }

end Calls

/-- The loops that fold a value by calls with given contracts (`Air2Lean/InvGenCalls.lean`). -/
def callsFamily : Family := fun ns body again contracts => do
  let some (.defnInfo d) := (← getEnv).find? body | return none
  let used := contracts.filter fun (f, rule) => f != rule && (d.value.find? (·.isConstOf f)).isSome
  if used.isEmpty then return none
  lambdaTelescope (nameInsts 0 d.value) fun xs code => Calls.define ns body again xs code used

end Air2Lean.InvGen
