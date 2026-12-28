import Air2Lean.InvGenValue

/-!
# Loops that write an array by index (P09, docs/invariant-synthesis.md)

A loop of the family counts a local up by 1 below a bound and stores item `i` of an array in iteration `i`:
`w[i] = f(i)`, `w[i] = g(w[i - 16], w[i - 2])`, `s[i] += v[i]`. It is the sweep (`Air2Lean/InvGenSwept.lean`) whose
items are values of one memory, not resources of their own: a later item may be computed from earlier ones. The step
`t`, the stored value as a term over the index `u` and the array's items, is read off the body, and the library states
the array (`ZigLean/Sep/Inv/Fill.lean`):

* a body that reads no item, or items at `i - c` only, may start from undefined memory. The invariant owns the bytes `w`
  with `FirstItems (fillUp t s0.i s.i (itemAt T h)) w s.i`, `h` the bytes at the loop's entry;
* a body that reads the item at the index updates a value, `Folded (fun u y => y.setIfInBounds u (t u y)) s0.i h s.i w`.

What the body reads besides is owned as it is: an array behind a pointer whose index is checked against a literal is a
`Vector`, any other one a list of at least as many items as the loop reads, and items loaded several at once are a
list of the single ones (`Air2Lean/InvGenValue.lean`, which reads the values). `fsym` checks the step.
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Indexed

open Offer (Run norm show')
open Swept (Parts)
open Value

/-- An array that the iteration writes at its index. -/
structure Target where
  base : Expr
  item : Expr
  size : Nat
  al : Expr
  /-- The stored value. -/
  val : Expr
  /-- The type of its value, for an update in place. -/
  typed : Option Expr
  deriving Inhabited

/-- The definitions of the loop `body` (its parameters `xs`, its code `code`) with the exit test `again`, checked;
`none` if it stores no item at its index. `eqs`: the given equations. -/
def define (ns body again : Name) (xs : Array Expr) (code : Expr) (eqs : Array Name) (given : Bool) :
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
  let rep ← runs.filterM repeats
  let exits ← runs.filterM fun r => return !(← repeats r)
  let some r := rep[0]? | return none
  let some (index, idx, bound) ← Swept.indexOf? structName s r | return none
  let (r, used) ← evaluate ns eqs r
  if given && used.isEmpty then return none
  let scale := scaleOf r idx
  let isItem (a : Access) (size : Nat) : MetaM Bool := return (← scale a.k).any (a.stride * · == size)
  let indexed ← r.stores.anyM fun (_, _, p, _) => do
    let some a := access? p | return false
    return (← scale a.k).isSome
  unless indexed do return none
  -- (from here on the loop is the family's, and a reason is its reason)
  if rep.size > 1 then throwError "an iteration that writes its item in {rep.size} ways"
  let fixed (e : Expr) : Bool := !e.hasExprMVar && !e.containsFVar s.fvarId!
  unless fixed bound do throwError "the bound `{← text bound}` of the index `{index}` changes in the loop"
  for e in exits do
    unless e.conds.any fun (c, o) => !o && c.isAppOfArity `Zig.lt 4 && c.getArg! 2 == idx do
      throwError "an exit before the last item (`break`, `return`): the items from the index `{index}` on are not written"
  let some e := exits[0]? | throwError "a loop without an exit"
  if exits.any (·.res != e.res) || !fixed e.res then throwError "an exit with a value that is no constant"
  let fields := getStructureFields (← getEnv) structName
  let field (e : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (structName ++ f) []) e)
  let pinned ← fields.filterM fun f => (rep.push r ++ exits).allM fun p => return (← field p.locals f) == (← field s f)
  let lit? ← Swept.bvLit? bound
  let len ← match lit? with | some n => pure (toString n) | none => text (← mkAppM ``BitVec.toNat #[bound])
  let arrayTy := arrayTypeOf r
  let minus? (k : Expr) : MetaM (Option Nat) := do
    let some (_, op, a, b) := r.ops.find? (·.1 == k) | return none
    if op == `Zig.sub && a == idx then Swept.bvLit? b else return none
  -- the arrays that the iteration writes
  let mut targets : Array Target := #[]
  for (T, al, p, val) in r.stores do
    let some a := access? p | throwError "a store to `{← text p}`, which is no item of an array"
    let d ← synthInstance (← mkAppM `Zig.Enc #[T])
    let size ← sizeOf T d
    unless fixed a.base && (← isItem a size) do throwError "a store to `{← text p}`, which is not the item at the index `{index}`"
    if targets.any (·.base == a.base) then throwError "two stores to `{← text a.base}` in an iteration"
    -- does the body read the item that it is to write?
    let own := (loadsOf r).filterMap fun (_, U, _, _, q) => (access? q).bind fun b => if b.base == a.base then some (U, b) else none
    let mut typed := false
    for (U, b) in own do
      unless U == T && b.stride == size do throwError "items of `{← text a.base}` loaded as another type"
      if b.k == idx then typed := true
      else if (← minus? b.k).isNone then
        throwError "an item of `{← text a.base}` read at `{← text b.k}`, which is not known to be below the index `{index}`"
    if typed && a.k != idx then throwError "an update of an item at a computed index"
    targets := targets.push { base := a.base, item := T, size, al, val, typed := ← if typed then some <$> arrayTy T a.k else pure none }
  -- what it only reads
  let sources ← sourcesOf text r fixed (fun q => targets.any (·.base == q)) arrayTy
  -- the names
  let ghosts := (List.range targets.size).toArray.flatMap (fun j => #[s!"A{j}", s!"S{j}", s!"K{j}", s!"a{j}", s!"h{j}", s!"w{j}"]) ++
    (List.range sources.size).toArray.flatMap (fun j => #[s!"b{j}", s!"v{j}"])
  for x in xs do
    let n := (← x.fvarId!.getDecl).userName
    if n.hasMacroScopes || reserved n || n == `f || ghosts.contains n.toString then throwError "a parameter named {n}"
  let sourceDecls := (sources.zipIdx).map fun (s, j) => (Name.mkSimple s!"v{j}", fun (_ : Array Expr) => (pure s.ty : MetaM Expr))
  withLocalDeclsD sourceDecls fun vs => withLocalDeclD `u (.const ``Nat []) fun u => withLocalDeclD `s0 σ fun s0 => do
  -- the value `e` of the iteration at the index `u`; `arr`: the items of the array at `base`
  let value (own : Expr) (arr : Expr → MetaM Expr) (e : Expr) : MetaM Expr :=
    valueAt { run := r, s, s0, structName, pinned, index? := some (idx, u), fixed, text, load := fun nat T q => do
      let some a := access? q
        | let some j := sources.findIdx? (·.base == q) | throwError "a load from `{← text q}`"
          return vs[j]!
      if a.base == own then return ← arr (← nat a.k)
      let some j := sources.findIdx? (·.base == a.base)
        | throwError "an item of one written array is computed from another one, `{← text a.base}`"
      sources[j]!.read text vs[j]! a.stride (← nat a.k) T } 64 e
  -- the text of the definitions
  let mut binders := ""
  let mut args := ""
  for x in xs do
    let n ← x.fvarId!.getUserName
    binders := s!"{binders}({n} : {← text (← inferType x)}) "
    args := s!"{args}{n} "
  let num (l : String) := s!"{l}.{index}.toNat"
  let typedText (e : Expr) : MetaM String := withOptions (pp.numericTypes.set · true) (text e)
  let isList (ty : Expr) : Bool := ty.isAppOfArity ``List 1
  -- the facts and the atoms, of the invariant (at the place `n`)
  let mut hidden := ""
  let mut facts : Array String := #[]
  let mut state : Array (String → String) := #[]
  let mut atoms : Array String := #[]
  for (t, j) in targets.zipIdx do
    let T ← text t.item
    let al ← text t.al
    let base ← text t.base
    match t.typed with
    | none =>
      let fty ← mkArrow (.const ``Nat []) t.item
      let step ← withLocalDeclD `f fty fun f => do
        let v ← value t.base (fun k => return .app f k) t.val
        typedText (← mkLambdaFVars #[u, f] v)
      hidden := s!"{hidden}FAssn.ex fun w{j} : Array Byte =>\n  "
      -- (the alignment that the store needs: the caller's region may have a stronger one, and keeps the fact)
      binders := s!"{binders}(A{j} S{j} : Nat) (K{j} : BlockKind) (h{j} : Array Byte) "
      args := s!"{args}A{j} S{j} K{j} h{j} "
      facts := facts ++ #[s!"{t.size} * {len} ≤ h{j}.size", s!"w{j}.size = h{j}.size"]
      state := state.push fun n =>
        s!"FirstItems (fillUp (T := {T}) ({step}) {num "s0"} {n} (itemAt {paren T} h{j})) w{j} {n}"
      atoms := atoms.push s!"up (regionIn {paren base} A{j} S{j} K{j} {paren al} w{j})"
    | some ty =>
      let step ← withLocalDeclD `y ty fun y => do
        let v ← value t.base (fun k => total text y k t.item) t.val
        let set ← mkAppM (if isList ty then ``List.set else ``Vector.setIfInBounds) #[y, u, v]
        typedText (← mkLambdaFVars #[u, y] set)
      let ty' ← text ty
      hidden := s!"{hidden}FAssn.ex fun w{j} : {ty'} =>\n  "
      if isList ty then
        binders := s!"{binders}(h{j} : {ty'}) "
        args := s!"{args}h{j} "
        facts := facts ++ #[s!"{len} ≤ h{j}.length", s!"w{j}.length = h{j}.length"]
        atoms := atoms.push s!"up (arr {paren base} w{j})"
      else
        binders := s!"{binders}(a{j} : Nat) (h{j} : {ty'}) "
        args := s!"{args}a{j} h{j} "
        facts := facts.push s!"{al} ∣ a{j}"
        atoms := atoms.push s!"up (pts {paren base} a{j} w{j})"
      state := state.push fun n => s!"Folded ({step}) {num "s0"} h{j} {n} w{j}"
  let owned ← sourceText text sources r scale len
  binders := binders ++ owned.binders
  args := args ++ owned.args
  facts := facts ++ owned.facts
  atoms := atoms ++ owned.atoms
  -- (a checked difference `i - c` needs that the first index is no less than `c`; the largest `c` gives the others)
  let lags ← r.ops.filterMapM fun (_, op, a, b) => if op == `Zig.sub && a == idx then Swept.bvLit? b else return none
  let lag := lags.foldl max 0
  if lag != 0 then facts := facts.push s!"{lag} ≤ {num "s0"}"
  -- (an index checked against another length than the loop's bound)
  for (i, n) in r.bounds do
    if i == idx && n != bound && fixed n && (← Swept.bvLit? n).isNone then
      let φ := s!"{len} ≤ {← text (← mkAppM ``BitVec.toNat #[n])}"
      unless facts.contains φ do facts := facts.push φ
  -- (a store of a whole array: its encoding is lawful, but by no instance)
  let mut first := ""
  for t in targets do
    let T ← whnfR t.item
    if T.isAppOfArity ``Vector 2 then
      first := s!"{first}have := _root_.Zig.lawfulEnc_vector (α := {← text (T.getArg! 0)}) {← text (T.getArg! 1)}\n  "
  let whats ← targets.mapM fun t => return s!"`{← text t.base}`"
  let whats := ", ".intercalate whats.toList
  some <$> Swept.output ns body again {
    xs, σ, ε, structName, conc, total := !conc, index, exit := e.res, len, rep, exits, s, tick := r.tick,
    bound := len, binders, tbinders := binders, args, items := "", family := "indexed", mode := "unmetered",
    says := s!"a loop that writes item `{index}` of {whats}", hidden, given := facts,
    place := #[s!"{num "s0"} ≤ {num "s"}", s!"{num "s"} ≤ {len}"] ++ state.map (· (num "s")),
    sweep := atoms, left := hidden, kept := facts ++ state.map (· (paren len)), swept := atoms,
    exitSays := "every item written", frameText := #[], hyps := "", first, uses := used.map fun n => s!"_root_.{n}",
    fails := "an iteration does not store the step's item", imports := #[`ZigLean.Sep.Inv.Fill] }

end Indexed

/-- The loops that write an array by index (`Air2Lean/InvGenIndexed.lean`). -/
def indexedFamily : Family := fun ns body again contracts => do
  let some (.defnInfo d) := (← getEnv).find? body | return none
  let eqs ← Value.equations contracts
  lambdaTelescope (nameInsts 0 d.value) fun xs code => Indexed.define ns body again xs code eqs (!contracts.isEmpty)

end Air2Lean.InvGen
