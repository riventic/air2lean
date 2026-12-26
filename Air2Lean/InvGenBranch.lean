import Air2Lean.InvGenOffer

/-!
# The branch family of the invariant generator (P09, docs/invariant-synthesis.md)

A loop of a **pure function** (a body of `Zig.M`) that counts up by 1 below a bound, and whose iteration
branches and calls: `for (s) |c| total += try parseDigit(c)`. The body is run on symbolic values with the
calls of pure functions run in place, whatever their parameters and results are, so an iteration is a
**decision tree**: its tests, and at each leaf an iteration that repeats, one that leaves the loop, or a
failure. Everything that the family states is read off that tree:

* the **passing prefix**: the items at which the iteration repeats (`prefixLen P p`, `P` the tree with its
  repeating leaves true and its leaving ones false). A callee that returns an error at some items is one case of
  it: the loop leaves with that error at the prefix's end;
* each local that only goes up is its entry value plus the **sum** `tsumFrom x₀ x g` of what each iteration adds:
  `g u` is the tree with the amounts at its leaves. An amount may read another such local, at its own sum;
* the **obligations** of the checked operations: each sum, difference, product and narrowing that a path
  computes fits, for every counter value of the passing prefix at which the path's tests hold. A failing leaf is
  the obligation that its last test goes the other way;
* the exits: at the bound, or at the prefix's end with the value that the leaf returns there.

The generator is untrusted: the walks of `fsym` check what it states (`houdini`, `finish`).
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Branch

/-- What a checked operation asks of its operands. -/
inductive Need where
  /-- The value of `e` is below `2 ^ w`. -/
  | fits (e : Expr) (w : Nat)
  /-- `b ≤ a`: the difference `a - b` does not wrap. -/
  | le (b a : Expr)
  /-- The index `i` is within the array `p`. -/
  | within (p i : Expr)
  deriving Inhabited, BEq

/-- One path of an iteration. -/
structure Run where
  /-- The locals, as an expression over their value `s` at the iteration's start. -/
  locals : Expr
  /-- The value of the last statement. -/
  res : Expr := default
  /-- The tests on the path, each with its outcome. -/
  conds : Array (Expr × Bool) := #[]
  /-- What the operations ask, each with the number of tests before it. -/
  needs : Array (Nat × Need) := #[]
  /-- The path fails (after its last test). -/
  fails : Bool := false
  deriving Inhabited

/-- The unknowns of a body: the result of a checked operation with the operation and its operands (a cast: its
operand twice), and an item with its array and index. -/
structure Unknowns where
  ops : Array (Expr × Name × Expr × Expr) := #[]
  items : Array (Expr × Expr × Expr) := #[]
  /-- The functions whose bodies were run in place. -/
  calls : Array Name := #[]

abbrev RunM := StateRefT Unknowns MetaM

/-- A comparison of words or of values with `==`. -/
def isCompare (f : Name) : Bool := [`Zig.lt, `Zig.le, `Zig.gt, `Zig.ge, ``BEq.beq, ``bne].contains f

/-- The outcome of the test `b`, if its form decides it (a test of a constructor: `isNonErr (.ok v)`). -/
def decided? (b : Expr) : MetaM (Option Bool) := do
  if b.getAppFn.constName?.any isCompare && (b.hasFVar || b.hasExprMVar) then return none
  let w ← whnfD b
  return if w.isConstOf ``Bool.true then some true else if w.isConstOf ``Bool.false then some false else none

/-- The paths of the program `e` from the run `r`. `fuel` bounds the calls that are run in place. -/
partial def steps (fuel : Nat) (e : Expr) (r : Run) : RunM (Array Run) := do
  let e := e.headBeta.consumeMData
  let args := e.getAppArgs
  let some f := e.getAppFn.constName? | throwError "a statement that is no known operation: {← ppLine e}"
  let ret (v : Expr) : RunM (Array Run) := return #[{ r with res := ← Offer.norm v }]
  let need (r : Run) (n : Need) : Run := { r with needs := r.needs.push (r.conds.size, n) }
  let unsigned (sgn : Expr) : RunM Unit := do
    unless sgn.isConstOf ``Bool.false do throwError "the signed operation `{f}`"
  match f, args.size with
  | ``Bind.bind, 6 => do
    let mut out := #[]
    for p in ← steps fuel args[4]! r do
      out := out ++ (← if p.fails then pure #[p] else steps fuel (mkApp args[5]! p.res) p)
      if out.size > 64 then throwError "an iteration with more than 64 paths"
    return out
  | ``Pure.pure, 4 => ret args[3]!
  | ``MonadState.get, 3 => ret r.locals
  | ``modify, 4 =>
    return #[{ r with locals := ← Offer.norm (.app args[3]! r.locals), res := .const ``Unit.unit [] }]
  | ``ite, 5 =>
    let c ← Offer.norm args[1]!
    let some (_, b, o) := c.eq? | throwError "a test that is not a `Bool`: {← ppLine c}"
    unless o.isConstOf ``Bool.true do throwError "a test that is not a `Bool`: {← ppLine c}"
    -- (a test that the path has made: its outcome there)
    if let some o := ((r.conds.find? (·.1 == b)).map (·.2)) <|> (← decided? b) then
      return ← steps fuel (if o then args[3]! else args[4]!) r
    return (← steps fuel args[3]! { r with conds := r.conds.push (b, true) }) ++
      (← steps fuel args[4]! { r with conds := r.conds.push (b, false) })
  | ``MonadExcept.throw, _ | ``throwThe, _ => return #[{ r with fails := true }]
  | `Zig.call, _ | ``liftM, _ => steps fuel args.back! r
  | ``StateT.run', 6 =>
    -- (a function's body, over its own locals)
    return (← steps fuel args[4]! { r with locals := args[5]! }).map ({ · with locals := r.locals })
  | `Zig.add, 5 | `Zig.sub, 5 | `Zig.mul, 5 =>
    unsigned args[1]!
    let some w := natLit? args[0]! | throwError "an operation of an unknown width"
    let (a, b) := (← Offer.norm args[2]!, ← Offer.norm args[3]!)
    let x ← Offer.unknown (mkApp (mkConst ``BitVec) args[0]!)
    modify fun u => { u with ops := u.ops.push (x, f, a, b) }
    return #[{ need r (if f == `Zig.sub then .le b a else .fits x w) with res := x }]
  | `Zig.intCast, 6 =>
    unsigned args[1]!
    unsigned args[2]!
    let (some n, some m) := (natLit? args[0]!, natLit? args[3]!) | throwError "a cast of an unknown width"
    let a ← Offer.norm args[4]!
    let x ← Offer.unknown (mkApp (mkConst ``BitVec) args[3]!)
    modify fun u => { u with ops := u.ops.push (x, f, a, a) }
    return #[{ (if m < n then need r (.fits a m) else r) with res := x }]
  | `Zig.index, 3 =>
    let (p, i) := (← Offer.norm args[1]!, ← Offer.norm args[2]!)
    -- (the same item read again is the same unknown)
    let x ← match (← get).items.find? fun (_, q, j) => q == p && j == i with
      | some (x, _, _) => pure x
      | none => do
        let x ← Offer.unknown args[0]!
        modify fun u => { u with items := u.items.push (x, p, i) }
        pure x
    return #[{ need r (.within p i) with res := x }]
  | `Zig.loop, _ => throwError "an inner loop"
  | _, _ =>
    if let some m ← matchMatcherApp? e then
      let discrs ← m.discrs.mapM (Offer.norm ·)
      let .reduced e' ← reduceMatcher? { m with discrs }.toExpr
        | throwError "a `match` that no case decides: {← discrs.mapM (ppLine ·)}"
      return ← steps fuel e' r
    -- a call: a translated function, or a library operation that is only a `match` on its operand
    let inPlace := !(`Zig).isPrefixOf f || f == `Zig.unwrapPayload || f == `Zig.unwrapErr
    let some (.defnInfo d) := (← getEnv).find? f | throwError "the operation `{f}`"
    unless inPlace && (← instantiateForall d.type args).isAppOfArity `Zig.Result 1 do
      throwError "the operation `{f}`"
    if (← groupOf? f).isSome || (d.value.find? (·.isAppOf `Zig.loop)).isSome then
      throwError "a call of `{f}`, which loops or is recursive"
    let fuel + 1 := fuel | throwError "a call of `{f}` too deep"
    modify fun u => if u.calls.contains f then u else { u with calls := u.calls.push f }
    steps fuel (d.value.beta args) r

/-- The paths of an iteration by their tests. -/
inductive Tree where
  | leaf (r : Run)
  | node (c : Expr) (yes no : Tree)
  deriving Inhabited

/-- The tree of the runs `rs`, which agree on their first `k` tests. -/
partial def treeOf (rs : Array Run) (k : Nat := 0) : MetaM Tree := do
  let some r := rs[0]? | throwError "a test with one outcome"
  match r.conds[k]? with
  | none => if rs.size == 1 then return .leaf r else throwError "two paths with the same tests"
  | some (c, _) =>
    let side (o : Bool) := treeOf (rs.filter fun r => (r.conds[k]?.map (·.2)) == some o) (k + 1)
    return .node c (← side true) (← side false)

/-- The value of a tree of conditional parts: `at_` a leaf's value (`none`: no iteration ends there, so any value
will do), joined at a test by `ite` unless both sides agree. -/
partial def Tree.join {α : Type} [BEq α] (at_ : Run → MetaM (Option α)) (ite : Expr → α → α → MetaM α) :
    Tree → MetaM (Option α)
  | .leaf r => at_ r
  | .node c yes no => do
    match ← yes.join at_ ite, ← no.join at_ ite with
    | none, v | v, none => return v
    | some a, some b => if a == b then return some a else some <$> ite c a b

/-- How a value of the iteration is written: at the counter's value `u`, with the locals that no iteration
changes at `base`, and the item at the counter of the array `p` as `item p`. -/
structure At where
  u : Expr
  base : Expr
  item : Expr → MetaM Expr

/-- The item `u` of the array `p` by a total index. -/
def itemAt (u p : Expr) : MetaM Expr := do
  try mkAppM ``getElem! #[p, u]
  catch _ => throwError "items of `{← ppLine p}`, a type without a default value"

/-- The item `u` of the array `p` with `h : u < p.size`. -/
def itemOf (u p h : Expr) : MetaM Expr := do
  let T ← inferType p
  let valid ← withLocalDeclD `xs T fun xs => withLocalDeclD `i (.const ``Nat []) fun i => do
    mkLambdaFVars #[xs, i] (← mkAppM ``LT.lt #[i, ← mkAppM ``Array.size #[xs]])
  mkAppOptM ``GetElem.getElem #[T, mkConst ``Nat, none, valid, none, p, u, h]

/-- What the family reads off the tree. -/
structure Shape where
  structName : Name
  s : Expr
  s0 : Expr
  counter : Name
  /-- The locals that no path changes. -/
  pinned : Array Name
  /-- The locals that go up, each with what the paths add (over the tree). -/
  sums : Array Name
  unknowns : Unknowns
  tree : Tree
  again : Run → MetaM Bool

/-- The local `f` of `s`, if `e` is one. -/
def Shape.local? (sh : Shape) (e : Expr) : Option Name := do
  let .const (.str S f) _ := e.getAppFn | none
  guard (S == sh.structName && e.getAppNumArgs == 1 && e.appArg! == sh.s)
  return .mkSimple f

def Shape.field (sh : Shape) (at_ : Expr) (f : Name) : Expr := mkApp (.const (sh.structName ++ f) []) at_

/-- What the value `v` of the local `f` adds to its value at the iteration's start: the summands. -/
partial def Shape.added? (sh : Shape) (f : Name) (v : Expr) : Option (Array Expr) := do
  if sh.local? v == some f then return #[]
  let (_, `Zig.add, a, b) ← sh.unknowns.ops.find? (·.1 == v) | none
  (sh.added? f a).map (·.push b) <|> (sh.added? f b).map (·.push a)

/-- The sums on the way to the new value `v` of the local `f` (`Shape.added?`), `v` last. -/
partial def Shape.sumsTo (sh : Shape) (f : Name) (v : Expr) : Array Expr :=
  match sh.unknowns.ops.find? (·.1 == v) with
  | some (_, `Zig.add, a, b) =>
    (sh.sumsTo f (if (sh.added? f a).isSome then a else b)).push v
  | _ => #[]

def mkLt (a b : Expr) : MetaM Expr := mkAppM ``LT.lt #[a, b]
def mkLe (a b : Expr) : MetaM Expr := mkAppM ``LE.le #[a, b]
def toNat (e : Expr) : MetaM Expr := mkAppM ``BitVec.toNat #[e]
def pow2 (w : Nat) : MetaM Expr := mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit w]

/-- The sum `a + b` without a zero summand. -/
def addNat (a b : Expr) : Expr :=
  if natLit? a == some 0 then b else if natLit? b == some 0 then a else mkNatAdd a b

/-- The product `a * b`, without a factor 1 and as 0 with a factor 0. -/
def mulNat (a b : Expr) : Expr :=
  if natLit? a == some 0 || natLit? b == some 1 then a else if natLit? b == some 0 || natLit? a == some 1 then b
  else mkNatMul a b

mutual

/-- The word `e` as a natural number. `open_`: the sums whose terms are being written (a sum whose terms read itself
has no closed form). -/
partial def Shape.nat (sh : Shape) (at_ : At) (open_ : List Name) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if let some n := natLit? e then return mkNatLit n
  if e.isAppOfArity ``BitVec.ofNat 2 then
    if let some n := natLit? e.appArg! then return mkNatLit n
  if e.isAppOfArity `Zig.len 2 then return ← mkAppM ``Array.size #[← sh.term at_ open_ e.appArg!]
  if let some (_, op, a, b) := sh.unknowns.ops.find? (·.1 == e) then
    let a' ← sh.nat at_ open_ a
    match op with
    | `Zig.add => return mkNatAdd a' (← sh.nat at_ open_ b)
    | `Zig.sub => return mkNatSub a' (← sh.nat at_ open_ b)
    | `Zig.mul => return mulNat a' (← sh.nat at_ open_ b)
    | _ => return a'
  if let some f := sh.local? e then
    if f == sh.counter then return at_.u
    if sh.sums.contains f then return ← sh.sum at_ open_ f
  toNat (← sh.term at_ open_ e)

/-- The local `f` that goes up, at the counter's value `at_.u`: its entry value and what was added since. -/
partial def Shape.sum (sh : Shape) (at_ : At) (open_ : List Name) (f : Name) : MetaM Expr := do
  let g ← withLocalDeclD `u (.const ``Nat []) fun u => do
    mkLambdaFVars #[u] (← sh.adds { u, base := sh.s0, item := itemAt u } open_ f)
  let x0 ← toNat (sh.field sh.s0 sh.counter)
  return mkNatAdd (← toNat (sh.field sh.s0 f)) (mkApp3 (mkConst `Zig.tsumFrom) x0 at_.u g)

/-- What an iteration adds to the local `f`. -/
partial def Shape.adds (sh : Shape) (at_ : At) (open_ : List Name) (f : Name) : MetaM Expr := do
  if open_.contains f then throwError "a local `{f}` that goes up by a value of itself"
  let value (r : Run) : MetaM (Option Expr) := do
    unless !r.fails && (← sh.again r) do return none
    let some as := sh.added? f (← Offer.norm (sh.field r.locals f))
      | throwError "a local `{f}` whose new value is not itself and a sum"
    return some ((← as.mapM (sh.nat at_ (f :: open_))).foldl addNat (mkNatLit 0))
  let some g ← sh.tree.join value fun c a b => do
      mkAppOptM ``ite #[none, ← sh.prop at_ (f :: open_) c true, none, a, b]
    | throwError "no path repeats"
  return g

/-- The value `e` as a term. -/
partial def Shape.term (sh : Shape) (at_ : At) (open_ : List Name) (e : Expr) : MetaM Expr := do
  let word (e : Expr) : MetaM Expr := do
    let some w := bitVecWidth? (← whnfR (← inferType e)) | throwError "a value that is not a word"
    return mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (← sh.nat at_ open_ e)
  let e' ← Meta.transform e (pre := fun e => do
    if let some (_, p, i) := sh.unknowns.items.find? (·.1 == e) then
      let p ← sh.term at_ open_ p
      if sh.local? i == some sh.counter then return .done (← at_.item p)
      return .done (← itemAt (← sh.nat at_ open_ i) p)
    if sh.unknowns.ops.any (·.1 == e) then return .done (← word e)
    if let some f := sh.local? e then
      if sh.pinned.contains f then return .done (sh.field at_.base f)
      if f == sh.counter || sh.sums.contains f then return .done (← word e)
      throwError "a value of the local `{f}`, which the iteration sets"
    return .continue)
  if e'.containsFVar sh.s.fvarId! || e'.hasExprMVar then
    throwError "a value of all of the locals"
  return e'

/-- The test `c` with the outcome `o` as a proposition. -/
partial def Shape.prop (sh : Shape) (at_ : At) (open_ : List Name) (c : Expr) (o : Bool) : MetaM Expr := do
  let nat := sh.nat at_ open_
  let isWord (e : Expr) : MetaM Bool := return (bitVecWidth? (← whnfR (← inferType e))).isSome
  let args := c.getAppArgs
  match c.getAppFn.constName?, args.size with
  | some ``not, 1 => sh.prop at_ open_ args[0]! !o
  | some f@`Zig.lt, 4 | some f@`Zig.le, 4 | some f@`Zig.gt, 4 | some f@`Zig.ge, 4 =>
    if args[1]!.isConstOf ``Bool.false then
      let (a, b) := (← nat args[2]!, ← nat args[3]!)
      let (a, b) := if f == `Zig.lt || f == `Zig.le then (a, b) else (b, a)
      if (f == `Zig.lt || f == `Zig.gt) == o then mkLt' o a b else mkLe' o a b
    else other
  | some f@``BEq.beq, 4 | some f@``bne, 4 =>
    let eq ← if ← isWord args[2]! then mkEq (← nat args[2]!) (← nat args[3]!)
      else mkEq (← sh.term at_ open_ args[2]!) (← sh.term at_ open_ args[3]!)
    return if (f == ``BEq.beq) == o then eq else mkNot eq
  | _, _ => other
where
  /-- `a < b`, or for a negated `a ≤ b` the test `b < a`. -/
  mkLt' (o : Bool) (a b : Expr) : MetaM Expr := if o then mkLt a b else mkLt b a
  /-- `a ≤ b`, or for a negated `a < b` the test `b ≤ a`. -/
  mkLe' (o : Bool) (a b : Expr) : MetaM Expr := if o then mkLe a b else mkLe b a
  other : MetaM Expr := do
    mkEq (← sh.term at_ open_ c) (mkConst (if o then ``Bool.true else ``Bool.false))

end

/-- The proposition that the need `n` states. -/
def Shape.need (sh : Shape) (at_ : At) : Need → MetaM Expr
  | .fits e w => do mkLt (← sh.nat at_ [] e) (← pow2 w)
  | .le b a => do mkLe (← sh.nat at_ [] b) (← sh.nat at_ [] a)
  | .within p i => do mkLt (← sh.nat at_ [] i) (← mkAppM ``Array.size #[← sh.term at_ [] p])

/-- `φ` follows from the hypotheses `hs` by linear arithmetic (an obligation that asks nothing). -/
def linear (hs : Array Expr) (φ : Expr) : MetaM Bool := do
  let goal ← hs.foldrM (fun h g => mkArrow h g) φ
  let s ← saveState
  try
    let (_, g) ← (← mkFreshExprMVar goal).mvarId!.intros
    let some g ← g.falseOrByContra | return true
    g.withContext do
      Lean.Elab.Tactic.Omega.omega ((← getLocalHyps).toList) g {}
    return true
  catch _ => return false
  finally s.restore

/-- The conjunction (`op`: `∧`) or the disjunction (`∨`) of the propositions `fs`. -/
def join (op : String) (fs : Array String) : String :=
  if fs.isEmpty then "True" else if fs.size == 1 then fs[0]! else
    s!" {op} ".intercalate (fs.map fun f => if f.startsWith "(" then f else s!"({f})").toList

/-- The candidate of the loop `body` (its parameters `xs`, its code `code`) with the exit test `again`. -/
def cand (ns body again : Name) (declTy : Expr) (xs : Array Expr) (tree : Tree) (runs : Array Run)
    (unknowns : Unknowns) (s : Expr) : MetaM Cand := do
  let (σ, ε) := (declTy.getArg! 0, declTy.getArg! 1)
  let some structName := σ.constName? | throwError "locals that are not a structure"
  for x in xs do
    let n := (← x.fvarId!.getDecl).userName
    if n.hasMacroScopes || reserved n then throwError "a parameter named {n}"
  -- (in parentheses where it could go on: a last argument `fun …`, a `∀`)
  let text (e : Expr) : MetaM String := do
    let t ← Offer.show' ns e
    return if e.isForall || (t.splitOn "fun ").length > 1 then s!"({t})" else t
  let fields := getStructureFields (← getEnv) structName
  let isAgain (r : Run) : MetaM Bool :=
    return (← whnf (mkApp (.const again []) r.res)).isConstOf ``Bool.true
  let field (at_ : Expr) (f : Name) : MetaM Expr := Offer.norm (mkApp (.const (structName ++ f) []) at_)
  let ends := runs.filter (!·.fails)
  let rep ← ends.filterM isAgain
  let exits ← ends.filterM fun r => return !(← isAgain r)
  if rep.isEmpty then throwError "no path repeats"
  -- the counter: the local of the first test, which every repeating path moves up by 1
  let some (test, _) := runs[0]!.conds[0]? | throwError "an iteration without a test"
  withLocalDeclD `s0 σ fun s0 => do
  let sh : Shape := { structName, s, s0, counter := .anonymous, pinned := #[], sums := #[], unknowns, tree,
                      again := isAgain }
  let steps1 (f : Name) : MetaM Bool := rep.allM fun r => do
    let some (_, `Zig.add, a, b) := unknowns.ops.find? (·.1 == (r.locals.getAppArgs[(fields.idxOf? f).getD 0]?).getD default)
      | return false
    return sh.local? a == some f && (natLit? (← sh.nat { u := s, base := s, item := pure } [] b)) == some 1
  let #[x] ← fields.filterM fun f => do
      unless test.getAppArgs.any (sh.local? · == some f) do return false
      if rep.all (·.locals == s) then return false
      steps1 f
    | throwError "no local of the first test `{← ppLine test}` goes up by 1"
  let changed (f : Name) (r : Run) : MetaM Bool := return (← field r.locals f) != sh.field s f
  let pinned ← fields.filterM fun f => return f != x && !(← ends.anyM (changed f))
  -- a local that the iteration sets before it reads it: no value of the paths is over it
  let reads (f : Name) (e : Expr) : Bool := (e.find? (sh.local? · == some f)).isSome
  let scratch ← fields.filterM fun f => do
    if f == x || pinned.contains f then return false
    let others ← (fields.filter (· != f)).flatMapM fun g => ends.mapM fun r => field r.locals g
    let vals ← rep.mapM fun r => field r.locals f
    return !(vals ++ others ++ ends.map (·.res) ++ runs.flatMap (·.conds.map (·.1)) ++
      unknowns.ops.flatMap (fun (_, _, a, b) => #[a, b]) ++ unknowns.items.flatMap fun (_, p, i) => #[p, i]).any (reads f)
  let sums := fields.filter fun f => f != x && !pinned.contains f && !scratch.contains f
  let sh := { sh with counter := x, pinned, sums }
  for r in exits do
    for f in #[x] ++ sums do
      if ← changed f r then throwError "an exit that changes the local `{f}`"
  -- the bound, and which outcome of the first test goes on
  let .node _ yes no := tree | throwError "an iteration without a test"
  let isExit : Tree → MetaM Bool
    | .leaf r => return !r.fails && !(← isAgain r)
    | _ => return false
  let targs := test.getAppArgs
  let on ← match ← isExit yes, ← isExit no with
    | false, true => pure true
    | true, false => pure false
    | _, _ => throwError "a first test `{← ppLine test}` that is no loop bound"
  let (rest, .leaf atBound) := if on then (yes, no) else (no, yes) | unreachable!
  let isX (k : Nat) : Bool := (targs[k]?.bind sh.local?) == some x
  let bound ← match test.getAppFn.constName?, on with
    | some `Zig.lt, true | some `Zig.ge, false => if isX 2 then pure targs[3]! else noBound test
    | some `Zig.gt, true | some `Zig.le, false => if isX 3 then pure targs[2]! else noBound test
    | some ``bne, true | some ``BEq.beq, false =>
      if isX 2 then pure targs[3]! else if isX 3 then pure targs[2]! else noBound test
    | _, _ => noBound test
  if targs[1]!.isConstOf ``Bool.true then throwError "a signed loop bound"
  if (fields.any fun f => !pinned.contains f && reads f bound) || (bound.hasExprMVar) then
    throwError "a bound `{← ppLine bound}` that is not fixed in the loop"
  let boundAt (base : Expr) : MetaM Expr := sh.nat { u := s, base, item := pure } [] bound
  let b ← boundAt s0
  let X0 ← toNat (sh.field s0 x)
  let XE ← toNat (sh.field s x)
  -- the array of the items at the counter
  let atX := unknowns.items.filter fun (_, _, i) => sh.local? i == some x
  let arrays := atX.foldl (fun ps (_, p, _) => if ps.contains p then ps else ps.push p) #[]
  for p in arrays do unless xs.contains p do throwError "items of `{← ppLine p}`, which is no parameter"
  let sides := exits.size > 1
  let first? := arrays[0]?
  -- the passing prefix
  let pl? ← if !sides then pure none else do
    let some p := first? | throwError "an exit besides the bound's, in an iteration that reads no item at `{x}`"
    let α := (← whnf (← inferType p)).appArg!
    let P ← withLocalDeclD `u (.const ``Nat []) fun u => withLocalDeclD `y α fun y => do
      let at_ : At := { u, base := s0, item := fun q => if q == p then pure y else itemAt u q }
      let φ? ← rest.join (α := Expr)
        (fun r => do if r.fails then return none else return some (mkConst (if ← isAgain r then ``True else ``False)))
        fun c a b => do
          let (yes, no) := (sh.prop at_ [] c true, sh.prop at_ [] c false)
          let t (e : Expr) := e.isConstOf ``True
          let f (e : Expr) := e.isConstOf ``False
          if t a && f b then yes else if f a && t b then no
          else if t a then return mkOr (← yes) b else if t b then return mkOr (← no) a
          else if f a then return mkAnd (← no) b else if f b then return mkAnd (← yes) a
          else return mkOr (mkAnd (← yes) a) (mkAnd (← no) b)
      let some φ := φ? | throwError "no path repeats"
      if φ.isConstOf ``True then throwError "exits that no test guards"
      mkLambdaFVars #[u, y] φ
    let l ← mkAppM ``Array.toList #[p]
    some <$> mkAppOptM `Zig.prefixLen #[α, P, none, l]
  -- The obligations. Each statement `φ` is at a counter value `u` below the bound, over the item `u`,
  -- from the hypotheses `hs`.
  let forItem (hs : At → MetaM (Array Expr)) (φ : At → MetaM Expr) : MetaM Expr := do
    let some p := first? | throwError "an operation that may fail, in an iteration that reads no item at `{x}`"
    let size ← mkAppM ``Array.size #[p]
    withLocalDeclD `u (.const ``Nat []) fun u => do withLocalDeclD `h (← mkLt u size) fun h => do
      let at_ : At := { u, base := s0, item := fun q => if q == p then itemOf u p h else itemAt u q }
      let below ← mkLt u b
      let hs := #[← mkLe X0 u] ++ (if b == size then #[] else #[below]) ++ (← hs at_)
      -- (what the solver does not read, a Boolean's value, first: it is decided before the rest)
      let isOrder (h : Expr) : Bool := [``LT.lt, ``LE.le, ``Eq, ``Not].any h.isAppOf &&
        !(h.isAppOf ``Eq && !(h.getArg! 0).isConstOf ``Nat)
      let hs := hs.filter (!isOrder ·) ++ hs.filter isOrder
      mkForallFVars #[u, h] (← hs.foldrM (fun h g => mkArrow h g) (← φ at_))
  -- The sums: on the passing prefix, each one with what the iteration adds fits (`total`), which covers the sums on
  -- the way to it. A path that leaves the loop or fails has its own obligations.
  let outside := (← runs.filterM fun r => return r.fails || !(← isAgain r)).flatMap (·.needs)
  let mut covered : Array (Nat × Need) := #[]
  let mut obligations : Array Expr := #[]
  for f in sums do
    let some w := bitVecWidth? (← inferType (sh.field s0 f)) | throwError "a local `{f}` that goes up and is no word"
    let mut own := #[]
    for r in rep do
      let v ← field r.locals f
      let parts := sh.sumsTo f v
      own := own ++ r.needs.filter fun (_, n) => match n with | .fits e _ => parts.contains e | _ => false
    covered := covered ++ own
    if own.any (!outside.contains ·) then
      obligations := obligations.push <| ← forItem (fun at_ => pl?.toArray.mapM fun pl => mkLt at_.u pl) fun at_ => do
        mkLt (mkNatAdd (← sh.sum { at_ with item := itemAt at_.u } [] f) (← sh.adds at_ [] f)) (← pow2 w)
  -- What the other operations ask on each path, at each counter value of the passing prefix and at its end. A
  -- failing leaf asks that its last test goes the other way.
  -- (a length read in the loop is the array's only if that fits the word: a fact)
  let word ← if bound.isAppOfArity `Zig.len 2 then pure #[← mkLt b (← pow2 64)] else pure #[]
  let mut withins : Array Expr := #[]
  let firstOutcome := on
  for r in runs do
    if r.conds[0]?.map (·.2) != some firstOutcome then
      if r.needs.size > 0 then throwError "a checked operation at the loop's bound"
      continue
    let mut asks : Array (Nat × Sum Need (Expr × Bool)) := r.needs.map fun (k, n) => (k, .inl n)
    if r.fails then
      let some (c, o) := r.conds.back? | throwError "a path that fails without a test"
      if r.conds.size == 1 then throwError "an iteration that fails below the bound"
      asks := asks.push (r.conds.size - 1, .inr (c, !o))
    for (k, ask) in asks do
      if k == 0 then throwError "a checked operation before the loop's first test"
      -- (the item at the counter: the bound is within the array)
      if let .inl (.within p i) := ask then
        if sh.local? i == some x then
          let size ← mkAppM ``Array.size #[p]
          unless size == b || withins.contains size do withins := withins.push size
          continue
      if let .inl n := ask then if covered.contains (k, n) && !outside.contains (k, n) then continue
      let tests (at_ : At) := (r.conds.extract 1 k).mapM fun (c, o) => sh.prop at_ [] c o
      let goal (at_ : At) : MetaM Expr := match ask with
        | .inl n => sh.need at_ n
        | .inr (c, o) => sh.prop at_ [] c o
      let trivial ← withLocalDeclD `u (.const ``Nat []) fun u => do
        let at_ : At := { u, base := s0, item := itemAt u }
        let sizes ← arrays.mapM fun p => do mkLt u (← mkAppM ``Array.size #[p])
        linear (sizes ++ #[← mkLt u b] ++ word ++ (← tests at_)) (← goal at_)
      if trivial then continue
      let φ ← forItem (fun at_ => return (← pl?.toArray.mapM fun pl => mkLe at_.u pl) ++ (← tests at_)) goal
      unless obligations.contains φ do obligations := obligations.push φ
  -- The text.
  let mut binders := ""
  let mut args := ""
  for x in xs do
    let decl ← x.fvarId!.getDecl
    if decl.binderInfo.isInstImplicit then throwError "an instance parameter"
    binders := binders ++ s!"({decl.userName} : {← ppLine decl.type}) "
    args := args ++ s!"{decl.userName} "
  let sumsAt (at_ : Expr) : MetaM (Array String) := do
    let u ← toNat (sh.field at_ x)
    sums.mapM fun f => do
      text (← mkEq (← toNat (sh.field at_ f)) (← sh.sum { u, base := s0, item := itemAt u } [] f))
  let pinnedAt (at_ : Expr) : MetaM (Array String) := pinned.mapM fun f => do
    text (← mkEq (sh.field at_ f) (sh.field s0 f))
  let mut facts ← pinnedAt s
  facts := facts ++ #[← text (← mkLe X0 XE), ← text (← mkLe XE b)]
  if let some pl := pl? then facts := facts.push (← text (← mkLe XE pl))
  facts := facts ++ (← sumsAt s) ++ (← obligations.mapM (text ·))
  for size in withins do facts := facts.push (← text (← mkLe b size))
  for φ in word do facts := facts.push (← text φ)
  let post ← withLocalDeclD `r (← mkAppM ``Prod #[ε, σ]) fun r => do
    let s' ← mkAppM ``Prod.snd #[r]
    let XR ← toNat (sh.field s' x)
    let atR : At := { u := XR, base := s0, item := itemAt XR }
    -- the exits by their pattern and what they return; the tests of each path to one at the prefix's end
    let mut found : Array (Bool × String × Array String × Array (Array String)) := #[]
    for e in exits do
      let some c ← isConstructorApp? e.res | throwError "an exit that is not a constructor"
      let ps := e.res.getAppArgs.extract c.numParams e.res.getAppNumArgs
      let bounded := e.conds == atBound.conds
      let names := ps.mapIdx fun i _ => if ps.size == 1 then "w" else s!"w{i}"
      let vals ← (names.zip ps).mapM fun (n, p) => return s!"{n} = {← text (← sh.term atR [] p)}"
      let pat := " ".intercalate (s!".{c.name.componentsRev.head!}" :: names.toList)
      let tests ← (e.conds.extract 1 e.conds.size).mapM fun (c, o) => do text (← sh.prop atR [] c o)
      found := match found.findIdx? fun (b, p, vs, _) => b == bounded && p == pat && vs == vals with
        | some k => found.modify k fun (b, p, vs, ts) => (b, p, vs, ts.push tests)
        | none => found.push (bounded, pat, vals, #[tests])
    -- (the facts that a pattern's exits share are stated once, before the cases)
    let mut arms : Array (String × Array String × Array String) := #[]
    for (bounded, pat, vals, tests) in found do
      let shared ← if bounded then
          pure (#[← text (← mkEq XR b)] ++ (← pl?.toArray.mapM fun pl => do text (← mkLe b pl)))
        else if let some pl := pl? then
          pure (#[← text (← mkEq XR pl), ← text (← mkLt pl b)])
        else pure #[]
      -- (which of the exits it is)
      let which := if !bounded && (found.filter (!·.1)).size > 1 then
        #[s!"({join "∨" (tests.map (join "∧"))})"] else #[]
      let case := join "∧" (which ++ vals)
      arms := match arms.findIdx? fun (p, fs, _) => p == pat && fs == shared with
        | some k => arms.modify k fun (_, _, cs) => (pat, shared, cs.push case)
        | none => arms.push (pat, shared, #[case])
    let mut cases : Array (String × Array String) := #[]
    for (pat, shared, cs) in arms do
      let arm := join "∧" (if cs == #["True"] then shared else shared.push s!"({join "∨" cs})")
      cases := match cases.findIdx? (·.1 == pat) with
        | some k => cases.modify k fun (_, as) => (pat, as.push arm)
        | none => cases.push (pat, #[arm])
    let armTexts := cases.map fun (pat, as) => s!"\n        | {pat} => {join "∨" as}"
    return (← pinnedAt s') ++ (← sumsAt s') ++ #[s!"(match r.1 with{String.join armTexts.toList}\n        | _ => False)"]
  let name := relName ns body
  let loc ← text σ
  let calls := unknowns.calls.filter (!(`Zig).isPrefixOf ·)
  let doc := s!"/-- The invariant of `{name}`, whose iteration branches: `{x}` goes up by 1 below `{← text b}`.\n\
    `s0` holds the locals at loop entry.{String.join (sums.toList.map fun f =>
      s!"\n`{f}` goes up by its term of the sum (`tsumFrom`).")}\
    {if calls.isEmpty then "" else s!"\nThe calls that the terms and tests state in place: \
      {", ".intercalate (calls.map (s!"`{relName ns ·}`")).toList}."}\
    {String.join (scratch.toList.map fun f => s!"\n`{f}` is not stated: the body sets it before it reads it.")} -/\n"
  return {
    name, again := relName ns again, binders, tbinders := binders, args, run := s!"@_root_.{body} {args}",
    loc, entry := "", vargs := "", measEntry := "", measArgs := "", facts := facts.map ({ text := · }), owned := #[],
    meas := s!"{paren (← text (← boundAt s))} - {← text XE}", exit := ← text ε, postFacts := post, postCells := #[],
    imports := (if pl?.isSome then #[`ZigLean.Sep.Inv.Prefix] else #[]) ++
      (if sums.isEmpty then #[] else #[`ZigLean.Sep.Inv.TSum]) ++
      -- (the items by a total index)
      (if arrays.isEmpty then #[] else #[`ZigLean.Sep.Inv.Fold]),
    fam? := some "branch", lift := true, heartbeats? := some 1000000, doc }
where
  noBound (test : Expr) : MetaM Expr := do throwError "a first test `{← ppLine test}` that is no upper bound"

/-- The candidate of the loop `body` with the exit test `again`, or `none` for a loop that the counted loop's
reading takes (`candLoop`), or that runs no call and is none of the family: it keeps the reason of the other
families. -/
def read (ns body again : Name) : MetaM (Option Cand) := do
  let some (.defnInfo d) := (← getEnv).find? body | return none
  lambdaTelescope (nameInsts 0 d.value) fun xs code => do
    let declTy ← instantiateForall d.type xs
    unless declTy.isAppOfArity `Zig.M 2 do return none
    let s ← saveState
    let counted ← try discard <| candLoop ns body again; pure true catch _ => pure false
    s.restore
    if counted then return none
    withLocalDeclD `s (declTy.getArg! 0) fun s => do
      let unknowns ← IO.mkRef ({} : Unknowns)
      try
        let runs ← steps 8 code { locals := s } unknowns
        some <$> cand ns body again declTy xs (← treeOf runs) runs (← unknowns.get) s
      catch ex => if (← unknowns.get).calls.any (!(`Zig).isPrefixOf ·) then throw ex else return none

end Branch

/-- The branch family (`Air2Lean/InvGenBranch.lean`): a pure function's loop whose iteration branches or calls. -/
def branchFamily : Family := fun ns body again contracts => do
  unless contracts.isEmpty && (← groupOf? body).isNone do return none
  (← Branch.read ns body again).mapM (finish ns)

end Air2Lean.InvGen
