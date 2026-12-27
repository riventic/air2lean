import Air2Lean.InvGenSwept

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
list of the single ones. A call has the value that a given equation says (`--contract`), or that its definition is
by unfolding. `fsym` checks the step.
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Indexed

open Offer (Run norm show')
open Swept (Parts)

/-- An access of the body at `base[k]`: the pointer `base.elem stride k`, or `base.elemOf stride k` where a `usize`
has not 64 bits. -/
structure Access where
  base : Expr
  stride : Nat
  k : Expr

/-- The access through the pointer `ptr`. -/
def access? (ptr : Expr) : Option Access := do
  guard (ptr.isAppOfArity `Zig.Ptr.elem 3 || ptr.isAppOfArity `Zig.Ptr.elemOf 4)
  let stride ← natLit? (ptr.getArg! 1)
  return { base := ptr.getArg! 0, stride, k := ptr.appArg! }

/-- The size of a type, given its encoding. -/
def sizeOf (T d : Expr) : MetaM Nat := do
  let e ← withTransparency .all <| whnf (mkApp2 (.const `Zig.Enc.size []) T d)
  let some n := natLit? e | throwError "a value of unknown size: {T}"
  return n

/-- An array (or a cell) that the iteration only reads. -/
structure Source where
  base : Expr
  /-- The type of its value, of one item, and the item's encoding. -/
  ty : Expr
  item : Expr
  size : Nat
  al : Expr
  /-- Whether it is a cell. -/
  cell : Bool := false
  deriving Inhabited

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

/-- The command `c` with its value where it is a pure one: a call that an equation of `eqs` says the value of, or one
that unfolds to `pure v`. The equation's name is returned with it. -/
def valueOf? (ns : Name) (eqs : Array Name) (c : Expr) : MetaM (Option (Expr × Option Name)) := do
  let some f := c.getAppFn.constName? | return none
  for rule in eqs do
    let (ms, _, concl) ← forallMetaTelescope (← getConstInfo rule).type
    let some (_, lhs, rhs) := concl.eq? | continue
    if (unlift lhs).getAppFn.constName? != some f then continue
    unless ← withReducibleAndInstances (isDefEq (unlift lhs) c) do continue
    -- (a premise of the equation is the walk's; it may give no value)
    for m in ms do
      unless (← m.mvarId!.isAssigned) || (← isProp (← inferType m)) do
        throwError "the equation `{rule}` names a value that the call does not give"
    let rhs ← norm rhs
    unless rhs.isAppOfArity ``Pure.pure 4 do throwError "the equation `{rule}` does not say `pure` of a value"
    return some (rhs.appArg!, some rule)
  unless ns.isPrefixOf f do return none
  let ty ← inferType c
  let v ← mkFreshExprMVar ty.appArg!
  let some p ← observing? (mkAppOptM ``Pure.pure #[ty.appFn!, none, none, some v]) | return none
  if ← isDefEq c p then return some (← norm v, none) else return none

/-- The run `r` with the values of its pure commands (`valueOf?`), and the equations used. -/
def evaluate (ns : Name) (eqs : Array Name) (r : Run) : MetaM (Run × Array Name) := do
  let mut r := r
  let mut used := #[]
  for i in [0:r.cmds.size] do
    let (x, c) := r.cmds[i]!
    unless x.isMVar do continue
    let some (v, rule) ← valueOf? ns eqs c | continue
    r := r.subst x v
    if let some rule := rule then unless used.contains rule do used := used.push rule
  return (r, used)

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
  let some w := bitVecWidth? (← whnfR (← inferType idx)) | return none
  -- the index of an access: `c * i` (`some c`), or no such value
  let scale (k : Expr) : MetaM (Option Nat) := do
    if k == idx then return some 1
    let some (_, c) := r.cmds.find? (·.1 == k) | return none
    unless c.isAppOf `Zig.mul do return none
    let args := c.getAppArgs
    let (some a, some b) := (args[2]?, args[3]?) | return none
    if b == idx then Swept.bvLit? a else if a == idx then Swept.bvLit? b else return none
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
  -- a pointer's array has as many items as its index is checked against
  let boundOf (k : Expr) : MetaM (Option Nat) :=
    r.bounds.findSomeM? fun (i, n) => if i == k then Swept.bvLit? n else return none
  let arrayTy (T k : Expr) : MetaM Expr := do
    match ← boundOf k with
    | some n => mkAppM ``Vector #[T, mkNatLit n]
    | none => mkAppM ``List #[T]
  -- the loads: the result, its type and encoding, its alignment and its pointer
  let loads := r.cmds.filterMap fun (x, c) =>
    if c.isAppOfArity `Zig.load 4 then some (x, c.getArg! 0, c.getArg! 1, c.getArg! 2, c.getArg! 3) else none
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
    let own := loads.filterMap fun (_, U, _, _, q) => (access? q).bind fun b => if b.base == a.base then some (U, b) else none
    let mut typed := false
    for (U, b) in own do
      unless U == T && b.stride == size do throwError "items of `{← text a.base}` loaded as another type"
      if b.k == idx then typed := true
      else if (← minus? b.k).isNone then
        throwError "an item of `{← text a.base}` read at `{← text b.k}`, which is not known to be below the index `{index}`"
    if typed && a.k != idx then throwError "an update of an item at a computed index"
    targets := targets.push { base := a.base, item := T, size, al, val, typed := ← if typed then some <$> arrayTy T a.k else pure none }
  -- what it only reads
  let mut sources : Array Source := #[]
  for (_, T, d, al, q) in loads do
    let some a := access? q
      | unless fixed q do throwError "a load from `{← text q}`, which the loop computes"
        if targets.any (·.base == q) then throwError "`{← text q}` is read as a cell and written as an array"
        if let some s := sources.find? (·.base == q) then
          unless s.cell && s.ty == T do throwError "`{← text q}` is read at two types"
        else sources := sources.push { base := q, ty := T, item := T, size := ← sizeOf T d, al, cell := true }
        continue
    unless fixed a.base do throwError "a load from `{← text a.base}`, which the loop computes"
    if targets.any (·.base == a.base) then continue
    -- (`n` items at once are `n` single items)
    let several := (← whnfR T).isAppOfArity ``Vector 2
    let T' ← whnfR T
    let item := if several then T'.getArg! 0 else T
    let ty ← if several then mkAppM ``List #[item] else arrayTy T a.k
    let size ← sizeOf item (← synthInstance (← mkAppM `Zig.Enc #[item]))
    unless size != 0 && a.stride % size == 0 do throwError "an item of `{← text a.base}` at a part of its size"
    match sources.find? (·.base == a.base) with
    | some s => unless s.ty == ty && s.al == al do throwError "`{← text a.base}` is read at two types"
    | none => sources := sources.push { base := a.base, ty, item, size, al }
  -- the names
  let ghosts := (List.range targets.size).toArray.flatMap (fun j => #[s!"A{j}", s!"S{j}", s!"K{j}", s!"a{j}", s!"h{j}", s!"w{j}"]) ++
    (List.range sources.size).toArray.flatMap (fun j => #[s!"b{j}", s!"v{j}"])
  for x in xs do
    let n := (← x.fvarId!.getDecl).userName
    if n.hasMacroScopes || reserved n || n == `f || ghosts.contains n.toString then throwError "a parameter named {n}"
  let sourceDecls := (sources.zipIdx).map fun (s, j) => (Name.mkSimple s!"v{j}", fun (_ : Array Expr) => (pure s.ty : MetaM Expr))
  withLocalDeclsD sourceDecls fun vs => withLocalDeclD `u (.const ``Nat []) fun u => withLocalDeclD `s0 σ fun s0 => do
  -- the value `e` of the iteration at the index `u`; `arr`: the items of the array at `base`
  let total (v k : Expr) (T : Expr) : MetaM Expr := do
    try mkAppM ``getElem! #[v, k] catch _ => throwError "items of the type `{← text T}`, which has no default value"
  let rec value (own : Expr) (arr : Expr → MetaM Expr) (fuel : Nat) (e : Expr) : MetaM Expr := do
    let .succ fuel := fuel | throwError "a value of too many operations"
    let value := value own arr fuel
    -- the number that the word `e` is
    let rec nat (fuel : Nat) (e : Expr) : MetaM Expr := do
      if e == idx then return u
      if let some n ← Swept.bvLit? e then return mkNatLit n
      if let .succ fuel := fuel then
        if let some (_, op, a, b) := r.ops.find? (·.1 == e) then
          return ← mkAppM (if op == `Zig.add then ``HAdd.hAdd else ``HSub.hSub) #[← nat fuel a, ← nat fuel b]
        if let some (_, c) := r.cmds.find? (·.1 == e) then
          if c.isAppOf `Zig.mul then
            -- (a literal factor first, however the program orders them: one text for `4 * i` and `i * 4`)
            let (a, b) := (c.getArg! 2, c.getArg! 3)
            let (a, b) := if (← Swept.bvLit? b).isSome then (b, a) else (a, b)
            return ← mkAppM ``HMul.hMul #[← nat fuel a, ← nat fuel b]
          if c.isAppOf `Zig.intCast then return ← nat fuel (c.getArg! 4)
      mkAppM ``BitVec.toNat #[← value e]
    let word (e : Expr) : MetaM Expr := do
      let some w := bitVecWidth? (← whnfR (← inferType e)) | throwError "a number that is no word: `{← text e}`"
      mkAppM ``BitVec.ofNat #[mkNatLit w, ← nat 16 e]
    if e == idx then return mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) u
    let out ← Core.transform (← instantiateMVars e) (pre := fun e => do
      if e == idx then return .done (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) u)
      if e == s then throwError "the stored value names the locals as a whole"
      -- (the amount of a call's equation, `x.rotateRight (7#32).toNat`: the walk reads the number)
      if e.isAppOfArity ``BitVec.toNat 2 then
        if let some n ← Swept.bvLit? e.appArg! then return .done (mkNatLit n)
      if e.isApp && e.appArg! == s then
        let some f := e.getAppFn.constName? | return .continue
        let f := f.replacePrefix structName .anonymous
        unless pinned.contains f do throwError "the stored value names the local `{f}`, which an iteration changes"
        return .done (.app e.appFn! s0)
      unless e.isMVar do return .continue
      if r.ops.any (·.1 == e) then return .done (← word e)
      let some (_, c) := r.cmds.find? (·.1 == e) | throwError "the stored value names a value that the loop computes"
      if c.isAppOf `Zig.mul || c.isAppOf `Zig.intCast then return .done (← word e)
      if (c.isAppOf `Zig.vindex || c.isAppOf `Zig.vindexOf) && fixed c.appFn!.appArg! then
        return .done (← total c.appFn!.appArg! (← nat 16 c.appArg!) (← inferType e))
      unless c.isAppOfArity `Zig.load 4 do
        throwError "the stored value names what `{← text c.getAppFn}` returns (a `--contract` may say it by an equation)"
      let (T, q) := (c.getArg! 0, c.getArg! 3)
      let some a := access? q
        | let some j := sources.findIdx? (·.base == q) | throwError "a load from `{← text q}`"
          return .done vs[j]!
      if a.base == own then return .done (← arr (← nat 16 a.k))
      let some j := sources.findIdx? (·.base == a.base)
        | throwError "an item of one written array is computed from another one, `{← text a.base}`"
      let k ← nat 16 a.k
      let k ← if a.stride == sources[j]!.size then pure k
        else mkAppM ``HMul.hMul #[mkNatLit (a.stride / sources[j]!.size), k]
      if (← whnfR T).isAppOfArity ``Vector 2 then
        return .done (← mkAppM `Zig.vectorFrom #[vs[j]!, k, (← whnfR T).getArg! 1])
      return .done (← total vs[j]! k T))
    if out.hasExprMVar then throwError "the stored value names a value that the loop computes"
    return out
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
        let v ← value t.base (fun k => return .app f k) 64 t.val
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
        let v ← value t.base (fun k => total y k t.item) 64 t.val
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
  for (s, j) in sources.zipIdx do
    let ty ← text s.ty
    let base ← text s.base
    if !s.cell && isList s.ty then
      -- (`c` items an iteration, and a load of `n` of them at once)
      let mut (c, n) := (1, 1)
      for (_, T, _, _, q) in loads do
        let some a := access? q | continue
        unless a.base == s.base do continue
        if let some k ← scale a.k then c := max c (a.stride * k / s.size)
        if (← whnfR T).isAppOfArity ``Vector 2 then n := max n ((natLit? ((← whnfR T).getArg! 1)).getD 1)
      binders := s!"{binders}(v{j} : {ty}) "
      args := s!"{args}v{j} "
      let k := if c == 1 then "" else s!"{c} * "
      let more := if n ≤ c then "" else s!" + {n - c}"
      facts := facts.push s!"{k}{len}{more} ≤ v{j}.length"
      atoms := atoms.push s!"up (arr {paren base} v{j})"
    else
      binders := s!"{binders}(b{j} : Nat) (v{j} : {ty}) "
      args := s!"{args}b{j} v{j} "
      facts := facts.push s!"{← text s.al} ∣ b{j}"
      atoms := atoms.push s!"up (pts {paren base} b{j} v{j})"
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

/-- The equations among the given contracts: each says the value of a call. -/
def equationsOf (contracts : Array (Name × Name)) : MetaM (Array Name) :=
  contracts.filterMapM fun (f, rule) => do
    unless f == rule do return none
    forallTelescope (← getConstInfo rule).type fun _ ty => return if ty.isAppOf ``Eq then some rule else none

/-- The loops that write an array by index (`Air2Lean/InvGenIndexed.lean`). -/
def indexedFamily : Family := fun ns body again contracts => do
  let some (.defnInfo d) := (← getEnv).find? body | return none
  let eqs ← equationsOf contracts
  lambdaTelescope (nameInsts 0 d.value) fun xs code => Indexed.define ns body again xs code eqs (!contracts.isEmpty)

end Air2Lean.InvGen
