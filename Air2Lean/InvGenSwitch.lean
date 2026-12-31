import Air2Lean.InvGenValue

/-!
# Loops of a labelled `switch` (P09, docs/invariant-synthesis.md)

The translation of a labelled `switch` is a loop whose selector is a local, `dispatchValueN`, and which repeats by an
exit `.dispatchN` with the next state. The body is run once for each state, so each path has a state before and one after
it: a graph of transitions. The family reads off it

* the **data**: a local that goes up by 1 below a bound (an index), or down (a number of units). A transition that moves
  it passes an item;
* the **rank** of a state: the longest way from it by transitions that pass no item. A cycle of them is refused: the loop
  may not end there. The measure is `B * data + rank`, with `B` above every rank;
* what every transition to a state has tested of locals that it leaves alone: these facts hold in that state.

A next state may be **computed**, by a transition that passes an item: it is any state then. Where no item is passed, the
selector itself has to count (`else => |v| continue :sw v - 1`): every transition takes a number away from it, or every one
adds one below a bound. The selector is the data then, the states have no ranks, and a local that the iterations set to
the next state is the selector (a **mirror** of it).

What the loop computes is said by a **function of the specification** (`--contract`), `f state … items`: what is left to
compute from the state on the items left. Its other parameters are locals that the iterations move, by their types in
order. If `f` is a number and one more word local is moved, that local counts and `f` is what is still to be added to it,
modulo the word's size, or exactly where a sum is checked. The invariant says that the value of `f` has not changed since
the entry (`ZigLean/Sep/Inv/Switch.lean`: `Pending`), an exit that it is the value returned or the one in the local. The
generator knows no function: it takes the first given one of a fitting type with which `fsym` checks the step.

A `switch` in a state of another one may continue the outer one. It is read first; a path of the outer body that runs it
goes on by one of its exits. Its exits to the outer `switch` have the value of the outer one's function there. If the two
have states of one type, each given function of it is tried for the outer one.
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Switch

open Offer (Run norm show')

/-- The selector of the loop: the local, the exit that repeats, and the type of the states with the ones that are known
by name (all of an enumeration; of a word none). -/
structure Selector where
  field : Name
  again : Name
  ty : Expr
  states : Array Expr
  deriving Inhabited

/-- The selector of a loop with the locals `structName` and the exits `ε`, by the translator's names; `none`: no loop of a
labelled `switch`. -/
def selector? (structName ε again : Name) : MetaM (Option Selector) := do
  let some (.inductInfo info) := (← getEnv).find? ε | return none
  for c in info.ctors do
    let .str _ n := c | continue
    unless n.startsWith "dispatch" do continue
    let ty := (← getConstInfo c).type
    unless ty.isArrow do continue
    let x ← Offer.unknown ty.bindingDomain!
    unless (← whnf (mkApp (.const again []) (.app (.const c []) x))).isConstOf ``Bool.true do continue
    let field := Name.mkSimple s!"dispatchValue{n.drop "dispatch".length}"
    unless (getStructureFields (← getEnv) structName).contains field do return none
    let states := (← enumeration? ty.bindingDomain!).getD #[]
    return some { field, again := c, ty := ty.bindingDomain!, states }
  return none

/-- The exit `res` of a loop, which does not repeat it, goes on in an outer `switch` (by the translator's names). -/
def isOuter (res : Expr) : Bool :=
  match res.getAppFn.constName? with
  | some (.str _ n) => res.getAppNumArgs == 1 && n.startsWith "dispatch"
  | _ => false

/-- What a path does to the data: it leaves it, passes one item, or (an inner loop) passes at least `n`. -/
inductive Move where
  | exactly (n : Nat)
  | atLeast (n : Nat)
  deriving BEq, Inhabited

def Move.passes : Move → Bool
  | .exactly n | .atLeast n => n != 0

/-- The data of the machine: the local, and whether it goes up. -/
structure Data where
  field : Name
  up : Bool
  deriving Inhabited, BEq

/-- A path of the body: the state in which it begins (`none`: a word that no transition goes to), the run, the next state
or the exit, and what it does to the data. -/
structure Step where
  state? : Option Expr
  run : Run
  next? : Option Expr
  move : Move := .exactly 0
  deriving Inhabited

/-- What the outer loop reads of an inner one: its exits, the locals that it leaves alone, its data. -/
structure Inner where
  body : Name
  exits : Array Expr
  pinned : Array Name
  data? : Option Data
  /-- It checks a sum. -/
  checked : Bool
  text : String
  deriving Inhabited

/-- `e` without `let`s. -/
def unlet (e : Expr) : MetaM Expr :=
  Core.transform e (pre := fun
    | .letE _ _ v b _ => return .visit (b.instantiate1 v)
    | _ => return .continue)

/-- The value of a `Bool` that names no local and no unknown. -/
def ground? (b : Expr) : MetaM (Option Bool) := do
  if b.hasFVar || b.hasExprMVar then return none
  let v ← withTransparency .all <| whnf b
  return if v.isConstOf ``Bool.true then some true else if v.isConstOf ``Bool.false then some false else none

/-- The run without the tests that literals decide, or `none` if one of them decides against it. -/
def decided? (r : Run) : MetaM (Option Run) := do
  let mut conds := #[]
  for (c, o) in r.conds do
    match ← ground? c with
    | some v => if v != o then return none
    | none => conds := conds.push (c, o)
  return some { r with conds }

/-- The locals `v` with the field `f` as `x`, by the structure's constructor. -/
def setField (structName : Name) (v : Expr) (f : Name) (x : Expr) : MetaM Expr := do
  let args ← (getStructureFields (← getEnv) structName).mapM fun g =>
    if g == f then pure x else norm (mkApp (.const (structName ++ g) []) v)
  return mkAppN (.const (getStructureCtor (← getEnv) structName).name []) args

/-- The runs that the run `r` of an outer body stands for: an inner loop ends by one of its exits (`inner`), and leaves
the locals that it does not name as they were. -/
partial def throughInner (structName : Name) (inner : Array Inner) (r : Run) : MetaM (Array Run) := do
  let rec go (i : Nat) (r : Run) : MetaM (Array Run) := do
    if h : i < r.cmds.size then
      let (x, c) := r.cmds[i]
      unless x.isAppOfArity ``Prod.mk 4 do return ← go (i + 1) r
      let some l := c.getAppArgs.find? (·.isAppOf `Zig.loop) | return ← go (i + 1) r
      let some m := inner.find? fun m => (l.getAppArgs[5]?.bind (·.getAppFn.constName?)) == some m.body
        | throwError "an inner loop that is no labelled `switch`"
      let (res, after, before) := (x.getArg! 2, x.getArg! 3, c.appArg!)
      let kept (e : Expr) : MetaM Expr := norm <| e.replace fun e =>
        if e.isApp && e.appArg! == after && m.pinned.any (fun f => e.getAppFn.isConstOf (structName ++ f)) then
          some (.app e.appFn! before) else none
      let mut out := #[]
      for e in m.exits do
        -- (an exit that the path does not take is one of another constructor)
        let r? : Option Run := if res.isMVar then some (r.subst res e)
          else if res.getAppFn != e.getAppFn || res.getAppNumArgs != e.getAppNumArgs then none
          else some <| (res.getAppArgs.zip e.getAppArgs).foldl (init := r) fun r (a, b) =>
            if a.isMVar && !b.isMVar then r.subst a b else r
        if let some r := r? then
          let conds ← r.conds.mapM fun (c, o) => return (← kept c, o)
          out := out ++ (← go (i + 1) { r with locals := ← kept r.locals, res := ← kept r.res, conds })
      return out
    else return #[r]
  go 0 r

/-- The word `e` as another one with a number added (`true`) or taken away, checked or modulo the word's size. (A wrong
guess of the second kind fails at the step's check: the measure does not go down.) -/
def moved? (r : Run) (e : Expr) : MetaM (Option (Bool × Expr × Nat)) := do
  let checked := (r.ops.find? (·.1 == e)).map (·.2)
  let wrapped := if e.isAppOfArity `Zig.addWrap 3 || e.isAppOfArity `Zig.subWrap 3 then
    some (e.getAppFn.constName!, e.getArg! 1, e.getArg! 2) else none
  let some (op, a, b) := checked <|> wrapped | return none
  return (← Swept.bvLit? b).map fun n => (op == `Zig.add || op == `Zig.addWrap, a, n)

/-- What a path that leaves `new` in the local with the old value `old` does to it. -/
partial def moveOf (structName : Name) (inner : Array Inner) (d : Data) (r : Run) (old new : Expr) : MetaM (Option Move) := do
  if new == old then return some (.exactly 0)
  if let some (up, a, n) ← moved? r new then
    unless up == d.up do return none
    return match ← moveOf structName inner d r old a with
      | some (.exactly m) => some (.exactly (m + n))
      | some (.atLeast m) => some (.atLeast (m + n))
      | none => none
  -- (after an inner loop with the same data)
  unless new.isApp && new.appArg!.isMVar && new.getAppFn.isConstOf (structName ++ d.field) do return none
  let some (_, c) := r.cmds.find? fun (x, _) => x.isAppOfArity ``Prod.mk 4 && x.appArg! == new.appArg! | return none
  let some m := inner.find? fun m => c.getAppArgs.any fun l =>
      l.isAppOf `Zig.loop && (l.getAppArgs[5]?.bind (·.getAppFn.constName?)) == some m.body | return none
  unless m.data? == some d do return none
  let before ← norm (mkApp (.const (structName ++ d.field) []) c.appArg!)
  return match ← moveOf structName inner d r old before with
    | some (.exactly n) | some (.atLeast n) => some (.atLeast n)
    | none => none

/-- The states with their names: `state` is the one of them that the expression is. -/
def stateName (k : Expr) : MetaM String := do
  if let some n ← Swept.bvLit? k then return toString n
  let .str _ n := k.getAppFn.constName?.getD .anonymous | return toString (← ppExpr k)
  return n

/-- The rank of each of `n` states: the longest way from it by the transitions `next`, or a cycle of them. -/
def ranks (n : Nat) (next : Nat → Array Nat) : Except (List Nat) (Array Nat) := do
  let mut rank : Array (Option Nat) := (List.replicate n none).toArray
  for _ in [0:n] do
    for k in [0:n] do
      if rank[k]!.isNone && (next k).all (rank[·]!.isSome) then
        rank := rank.set! k (some ((next k).foldl (fun m j => max m (rank[j]!.getD 0 + 1)) 0))
  let some k := (List.range n).find? (rank[·]!.isNone) | return rank.map (·.getD 0)
  -- (each state without a rank goes on to another one)
  let mut way := [k]
  for _ in [0:n] do
    let some j := (next (way.headD k)).find? (rank[·]!.isNone) | break
    if way.contains j then throw ((j :: way.takeWhile (· != j)) ++ [j]).reverse
    way := j :: way
  throw way.reverse

/-- A function of the specification that says what is left, with where its parameters come from. -/
structure Reference where
  fn : Name
  /-- Its value at the state `k`, the locals `s` and the items `l`. -/
  at_ : (k s l : Expr) → MetaM Expr
  ty : Expr
  /-- It reads the list of the items, and how many there are. -/
  list : Bool
  used : Array Name
  deriving Inhabited

/-- The next state `n` is computed: it is no state by name and no number. -/
def Selector.computed (sel : Selector) (n : Expr) : MetaM Bool := do
  if sel.states.isEmpty then return (← Swept.bvLit? n).isNone
  return !sel.states.contains n

/-- The computed next state `n` in a reason. -/
def computedText (n : Expr) : MetaM String := do
  if n.hasExprMVar then return "a next state that the iteration reads or computes"
  return s!"the computed next state `{← Offer.show' .anonymous n}`"

/-- The state in which a path begins that has found the selector `sel` equal to a number. -/
def stateOn? (sel : Expr) (r : Run) : MetaM (Option Nat) :=
  r.conds.findSomeM? fun (c, o) => do
    unless o && c.isAppOfArity ``BEq.beq 4 && c.getArg! 2 == sel do return none
    Swept.bvLit? (c.getArg! 3)

/-- The direction in which the selector counts (`true`: up), its mirrors, and the steps with their moves. `steps`: the
paths from any state, at least one of which computes the next one. `field e f`: the local `f` of the locals `e`. -/
def counting (structName : Name) (inner : Array Inner) (s : Expr) (sel : Selector) (field : Expr → Name → MetaM Expr)
    (steps : Array Step) : MetaM (Bool × Array Name × Array Step) := do
  let k ← field s sel.field
  let repeats := steps.filterMap fun st => st.next?.map (st, ·)
  let mirrors ← (getStructureFields (← getEnv) structName).filterM fun f => do
    let v ← field s f
    if f == sel.field || !repeats.any fun (st, n) =>
        (n.find? (· == v)).isSome || st.run.ops.any fun (x, _, a, _) => x == n && a == v then return false
    repeats.allM fun (st, n) => return (← field st.run.locals f) == n
  let olds ← mirrors.mapM (field s)
  -- what a path does to the selector, or why it does not count
  let moveIn (up : Bool) (st : Step) (n : Expr) : MetaM (Except String Move) := do
    let way := if up then "up" else "down"
    if let some c ← Swept.bvLit? n then
      let some j ← stateOn? k st.run | return .ok (.atLeast 1)
      return if (if up then j < c else c < j) then .ok (.exactly (if up then c - j else j - c))
        else .error s!"the state {j} goes to {c}, and the others count {way}: the loop may not end"
    let some m ← moveOf structName inner { field := sel.field, up } (olds.foldl (·.subst · k) st.run) k
        (olds.foldl (fun n v => n.replace fun x => if x == v then some k else none) n)
      | return .error s!"{← computedText n} is not the state moved {way} by a number"
    return if m.passes then .ok m else .error "a transition repeats its state: the loop may not end"
  let mut why := ""
  for up in [false, true] do
    let moves ← repeats.mapM fun (st, n) => moveIn up st n
    let refused? := moves.findSome? fun
      | .error e => some e
      | .ok _ => none
    match refused? with
    | none => return (up, mirrors, ← steps.mapM fun st => do
        let some n := st.next? | return st
        let .ok move ← moveIn up st n | return st
        return { st with move })
    -- (the reason of the direction in which the computed states go)
    | some e =>
      let fits ← (repeats.zip moves).allM fun ((_, n), m) => return m.toOption.isSome || !(← sel.computed n)
      if fits || why.isEmpty then why := e
  throwError why

/-- The loop as a machine, and what its definitions are written from. -/
structure Machine where
  xs : Array Expr
  σ : Expr
  ε : Expr
  structName : Name
  /-- A pure function's loop (`Zig.M`). -/
  pure_ : Bool
  s : Expr
  sel : Selector
  /-- The states, by name or as words that a transition goes to. -/
  states : Array Expr
  steps : Array Step
  data? : Option Data
  /-- The selector is the data: the states are the numbers that it counts through. -/
  counts : Bool
  /-- The locals that are the selector at the start of each iteration (where it counts). -/
  mirrors : Array Name
  inner : Array Inner

/-- The value of the local `f` at `e`. -/
def Machine.field (m : Machine) (e : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (m.structName ++ f) []) e)

/-- The machine that the loop `body` is, with its parameters `xs` and its code `code`; `k` gets it. `inner`: the inner
loops, read already. `counts`: as a selector that counts, or `none` if it is no word or no next state is computed. -/
def withMachine {α : Type} (body again : Name) (inner : Array Inner) (counts : Bool) (k : Machine → MetaM α) :
    MetaM (Option α) := do
  let some (.defnInfo d) := (← getEnv).find? body | return none
  lambdaTelescope (nameInsts 0 d.value) fun xs code => do
  let ty ← inferType code
  unless ty.isAppOfArity `Zig.MM 2 || ty.isAppOfArity `Zig.M 2 do return none
  let (σ, ε) := (ty.getArg! 0, ty.getArg! 1)
  let (some structName, some εn) := (σ.constName?, ε.constName?) | return none
  let some sel ← selector? structName εn again | return none
  -- (from here on the loop is the family's, and a reason is its reason)
  let code ← unlet code
  withLocalDeclD `s σ fun s => do
  let field (e : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (structName ++ f) []) e)
  let runsAt (state? : Option Expr) : MetaM (Array Step) := do
    let locals ← match state? with
      | some k => setField structName s sel.field k
      | none => pure s
    let runs ← Offer.steps #[] code { locals, anyCmd := true, loops := true }
    if runs.size > 4 * Swept.maxPaths then throwError "an iteration of {runs.size} paths (at most {4 * Swept.maxPaths} are read)"
    (← (← runs.filterMapM decided?).flatMapM (throughInner structName inner)).mapM fun r => do
      let next? := if r.res.isAppOfArity sel.again 1 then some r.res.appArg! else none
      return { state?, run := r, next? }
  let readable (steps : Array Step) : MetaM Unit := do
    unless steps.all (·.run.stores.isEmpty) do throwError "a store: the states say nothing of the memory"
  if counts then
    if (bitVecWidth? (← whnfR sel.ty)).isNone then return none
    let steps ← runsAt none
    unless ← (steps.filterMap (·.next?)).anyM sel.computed do return none
    readable steps
    let (up, mirrors, steps) ← counting structName inner s sel field steps
    return some (← k { xs, σ, ε, structName, pure_ := ty.isAppOf `Zig.M, s, sel, states := #[], steps,
                       data? := some { field := sel.field, up }, counts, mirrors, inner })
  -- the states: an enumeration's, or the words that a transition goes to and any other one
  let (states, steps) ← if !sel.states.isEmpty then
      pure (sel.states, ← sel.states.flatMapM fun k => runsAt (some k))
    else do
      let any ← runsAt none
      let mut known : Array Expr := #[]
      for st in any do
        let some k := st.next? | continue
        if ← sel.computed k then continue
        let n ← Swept.bvLit? k
        unless ← known.anyM (fun k' => return (← Swept.bvLit? k') == n) do known := known.push k
      -- (by their numbers)
      let nums ← known.mapM fun k => return ((← Swept.bvLit? k).getD 0, k)
      let states := (nums.qsort (·.1 < ·.1)).map (·.2)
      pure (states, (← states.flatMapM fun k => runsAt (some k)) ++ any)
  readable steps
  -- the data: a local that every path leaves alone or moves in one direction, an index first
  let fields := getStructureFields (← getEnv) structName
  let movesOf (d : Data) : MetaM (Option (Array Move)) := do
    let moves ← steps.mapM fun st => do
      moveOf structName inner d st.run (← field s d.field) (← field st.run.locals d.field)
    return if moves.all (·.isSome) && moves.any (·.any Move.passes) then some (moves.map (·.getD default)) else none
  let indexed (f : Name) : MetaM Bool := do
    let i ← field s f
    return steps.any (fun st => st.run.bounds.any (·.1 == i) || st.run.conds.any fun (c, _) => c.getAppArgs.contains i)
  let words ← fields.filterM fun f => do
    return f != sel.field && (bitVecWidth? (← whnfR (← inferType (← field s f)))).isSome
  let cands := (← words.filterM indexed).map (Data.mk · true) ++ words.map (Data.mk · false)
  let mut found : Option (Data × Array Move) := none
  for d in cands do
    if found.isNone then
      if let some ms ← movesOf d then found := some (d, ms)
  let steps := match found with
    | some (_, ms) => (steps.zip ms).map fun (st, m) => { st with move := m }
    | none => steps
  -- (a computed state is any one, so the ranks say nothing of the way there)
  for st in steps do
    if let some n := st.next? then
      if !st.move.passes && (← sel.computed n) then
        throwError "{← computedText n}, on a path that passes no item: the loop may not end"
  some <$> k { xs, σ, ε, structName, pure_ := ty.isAppOf `Zig.M, s, sel, states, steps, data? := found.map (·.1),
               counts, mirrors := #[], inner }

/-- The state `k` among the machine's, by its place; a word that no transition goes to is after them. -/
def Machine.place (m : Machine) (k? : Option Expr) : MetaM Nat := do
  let some k := k? | return m.states.size
  let n ← Swept.bvLit? k
  let mut i := 0
  for k' in m.states do
    if k' == k || (n.isSome && (← Swept.bvLit? k') == n) then return i
    i := i + 1
  throwError "a next state that is none of the machine's"

/-- The array whose items the machine reads at its index: its pointer, an item's type, the stride and the alignment. -/
structure Items where
  base : Expr
  item : Expr
  deriving Inhabited

/-- The items that the paths load at the index, all from one array. -/
def Machine.items? (m : Machine) : MetaM (Option Items) := do
  let mut out : Option Items := none
  for st in m.steps do
    for (_, T, d, _, q) in Value.loadsOf st.run do
      let some a := Value.access? q | throwError "a load from `{← Offer.show' .anonymous q}`, which is no item of an array"
      let some d' := m.data? | throwError "an item is read, and no local goes up by 1 through the items"
      unless d'.up && a.k == (← m.field m.s d'.field) do
        throwError "an item is read at another place than the index `{d'.field}` of the iteration's start"
      if a.base.hasExprMVar || a.base.containsFVar m.s.fvarId! then throwError "the array of the items changes in the loop"
      unless a.stride == (← Value.sizeOf T d) do throwError "an item is read at another size than its place has"
      match out with
      | some i => unless i.base == a.base && i.item == T do throwError "items of two arrays"
      | none => out := some { base := a.base, item := T }
  return out

/-- The bound of the index: the length that it is checked against, or compared with. (Of a selector that counts up, a
number is the last choice: most tests of the state are no bounds.) -/
def Machine.bounds (m : Machine) : MetaM (Array Expr) := do
  let some d := m.data? | return #[]
  let i ← m.field m.s d.field
  let mut out : Array Expr := #[]
  for st in m.steps do
    let tests := st.run.conds.filterMap fun (c, _) =>
      if c.isAppOfArity `Zig.lt 4 || c.isAppOfArity `Zig.ge 4 || c.isAppOfArity ``BEq.beq 4 || c.isAppOfArity ``bne 4 then
        if c.getArg! 2 == i then some (c.getArg! 3) else none
      else none
    for n in (st.run.bounds.filter (·.1 == i)).map (·.2) ++ tests do
      unless n.hasExprMVar || n.containsFVar m.s.fvarId! || out.contains n do out := out.push n
  unless m.counts do return out
  let numbers ← out.filterMapM fun n => return (← Swept.bvLit? n).map (·, n)
  return (← out.filterM fun n => return (← Swept.bvLit? n).isNone) ++ (numbers.qsort (·.1 > ·.1)).map (·.2)

/-- The locals that no path changes. -/
def Machine.pinned (m : Machine) : MetaM (Array Name) := do
  (getStructureFields (← getEnv) m.structName).filterM fun f =>
    if f == m.sel.field then return false else m.steps.allM fun st => return (← m.field st.run.locals f) == (← m.field m.s f)

/-- The function `fn` as a reference of the state type `K` over the locals `moved` (in order) and the items of the type
`item?`; `none` if its parameters are of other types. -/
def reference? (m : Machine) (K : Expr) (moved : Array Name) (item? : Option Expr) (left? : Option (Expr → MetaM Expr))
    (fn : Name) : MetaM (Option Reference) := do
  let info ← getConstInfo fn
  unless info.isDefinition do return none
  forallTelescope info.type fun ps ty => do
    if ps.isEmpty || !(← isDefEq (← inferType ps[0]!) K) then return none
    -- (where each other parameter comes from)
    let mut froms : Array (Option Name) := #[]
    let mut lists := #[]
    let mut used := #[]
    for p in ps.extract 1 ps.size do
      let t ← inferType p
      if t.isAppOfArity ``List 1 then
        unless item? == some t.appArg! && lists.isEmpty do return none
        lists := lists.push true
        froms := froms.push none
      else if t.isConstOf ``Nat then
        unless left?.isSome && lists.isEmpty do return none
        lists := lists.push false
        froms := froms.push none
      else
        let some f ← moved.findM? fun f => return !used.contains f && (← isDefEq (← inferType (← m.field m.s f)) t) | return none
        used := used.push f
        froms := froms.push (some f)
    if ty.hasFVar then return none
    let at_ (k s l : Expr) : MetaM Expr := do
      let args ← froms.mapM fun
        | some f => m.field s f
        | none => pure l
      return mkAppN (.const fn []) (#[k] ++ args)
    return some { fn, at_, ty, list := lists.contains true, used }

/-- The loop's definitions with the reference `F`, checked. `outer`: a reference for the states of an outer `switch` that an
exit continues. -/
def define (ns body again : Name) (m : Machine) (rank : Array Nat) (items? : Option Items) (bounds : Array Expr)
    (moved : Array Name) (F : Reference) (outer : Array Reference) (uses : Array Name) : MetaM (String × Bool) := do
  let text (e : Expr) := show' ns e
  let name := relName ns body
  let q (n : String) := s!"_root_.{ns}.{n}"
  let σT ← text m.σ
  let K ← text m.sel.ty
  let sel (e : Expr) := mkApp (.const (m.structName ++ m.sel.field) []) e
  let mut (binders, args) := ("", "")
  for x in m.xs do
    let n := (← x.fvarId!.getDecl).userName
    if n.hasMacroScopes || reserved n || n == `l then throwError "a parameter named {n}"
    binders := s!"{binders}({n} : {← text (← inferType x)}) "
    args := s!"{args}{n} "
  let (bodyBinders, bodyArgs) := (binders, args)
  -- the rank
  let B := (rank.foldl max 0) + 1
  let mut rankText := s!"/-- The rank of a state of `{name}`: the longest way from it by transitions that pass no item. -/\n"
  if m.counts then
    rankText := ""
  else if m.sel.states.isEmpty then
    rankText := rankText ++ s!"def {name}.rank (k : {K}) : Nat :=\n  "
    for (k, i) in m.states.zipIdx do
      if rank[i]! != rank[m.states.size]! then rankText := rankText ++ s!"if k = {← text k} then {rank[i]!} else "
    rankText := rankText ++ s!"{rank[m.states.size]!}\n"
  else
    rankText := rankText ++ s!"def {name}.rank : {K} → Nat\n"
    for (k, i) in m.states.zipIdx do rankText := rankText ++ s!"  | {← text k} => {rank[i]!}\n"
  unless m.counts do rankText := rankText ++ "\n"
  let listTy? ← items?.mapM fun it => mkAppM ``List #[it.item]
  let resT ← mkAppM ``Prod #[m.ε, m.σ]
  withLocalDeclD `s0 m.σ fun s0 => withLocalDeclD `r resT fun r => do
  withLocalDeclD `xs (listTy?.getD (.const ``Unit [])) fun xs => withLocalDeclD `l (listTy?.getD (.const ``Unit [])) fun l => do
  let nat (e : Expr) : MetaM Expr := do
    if let some n ← Swept.bvLit? e then return mkNatLit n
    mkAppM ``BitVec.toNat #[e]
  let dataAt? (e : Expr) : MetaM (Option Expr) := m.data?.mapM fun d => do nat (← m.field e d.field)
  -- the number of the items left at the locals `e`: a function of a number reads it
  let bound? ← bounds[0]?.mapM nat
  let leftAt (e : Expr) : MetaM Expr := do
    let some i ← dataAt? e | return mkNatLit 0
    if m.data?.any (!·.up) then return i
    let some n := bound? | throwError "the index has no bound"
    mkAppM ``HSub.hSub #[n, i]
  -- the word local that counts what the function still adds
  let word? ← if !F.ty.isConstOf ``Nat then pure none else do
    let rest ← moved.filterM fun f =>
      return !F.used.contains f && (bitVecWidth? (← whnfR (← inferType (← m.field m.s f)))).isSome
    if rest.size > 1 then throwError "`{F.fn}` is a number, and more than one local counts: {rest}"
    pure rest[0]?
  let checked ← match word? with
    | none => pure false
    | some f => m.steps.anyM fun st => do
        let v ← m.field st.run.locals f
        return st.run.ops.any fun (x, op, _, _) => x == v && op == `Zig.add
  let checked := checked || (word?.isSome && m.inner.any (·.checked))
  let width (e : Expr) : MetaM Nat := do
    let some w := bitVecWidth? (← whnfR (← inferType e)) | throwError "a number that is no word"
    return w
  let modulo (e w : Expr) : MetaM Expr := do
    if checked then return e
    mkAppM ``HMod.hMod #[e, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit (← width w)]]
  -- the value that is kept: the reference `G` at the state `k`, the locals `e` and the items `items`
  let kept (G : Reference) (k e items : Expr) : MetaM Expr := do
    let v ← G.at_ k e items
    let some f := word? | return v
    let c ← m.field e f
    modulo (← mkAppM ``HAdd.hAdd #[← nat c, v]) c
  let itemsAt (e : Expr) : MetaM Expr := do
    if F.list then mkAppM ``List.drop #[(← dataAt? e).getD (mkNatLit 0), xs] else leftAt e
  let r0 ← kept F (sel s0) s0 (← itemsAt s0)
  -- `value` (over the items `l` left) is what the function was at the entry
  let pending (value e : Expr) : MetaM String := do
    if F.list then
      let some i ← dataAt? e | throwError "no data"
      return s!"Pending (fun l => {← text value}) xs ({← text r0}) {paren (← text i)}"
    else return s!"{← text (value.replaceFVar l (← leftAt e))} = {← text r0}"
  let lArg ← if F.list then pure l else leftAt m.s
  let mut (binders, args) := (bodyBinders, bodyArgs)
  let mut given : Array String := #[]
  let mut atoms : Array String := #[]
  if let some it := items? then
    binders := s!"{binders}(xs : {← text listTy?.get!}) "
    args := s!"{args}xs "
    let some n := bound? | throwError "the index has no bound"
    given := given.push s!"{← text n} = xs.length"
    for n in bounds.toList.drop 1 do given := given.push s!"xs.length ≤ {← text (← nat n)}"
    atoms := atoms.push s!"up (arr {paren (← text it.base)} xs)"
  if m.steps.any (·.run.tick) then atoms := atoms.push "plain"
  -- (a checked sum: the whole of it is a word)
  if checked then
    if let some f := word? then given := given.push s!"{← text r0} < 2 ^ {← width (← m.field m.s f)}"
  let place (e : Expr) : MetaM (Array String) := do
    let some d := m.data? | return #[]
    let (i, i0) := (← text (← nat (← m.field e d.field)), ← text (← nat (← m.field s0 d.field)))
    if d.up then
      let some n := bound? | throwError "the index has no bound"
      return #[s!"{i0} ≤ {i}", s!"{i} ≤ {← text n}"]
    return #[s!"{i} ≤ {i0}"]
  let pinned ← m.pinned
  let pins (at_ : String) : Array String := pinned.map fun f => s!"{at_}.{f} = s0.{f}"
  -- what the transitions to a state have tested of the locals that they leave alone
  let mut facts : Array String := #[]
  for (k, i) in m.states.zipIdx do
    let into ← m.steps.filterM fun st => match st.next? with
      | some n => do
        if ← m.sel.computed n then return true
        return (← m.place (some n)) == i
      | none => return false
    let tested ← into.mapM fun st => do
      st.run.conds.filterM fun (c, _) => do
        if c.hasExprMVar || !c.containsFVar m.s.fvarId! then return false
        (getStructureFields (← getEnv) m.structName).allM fun f => do
          let old ← m.field m.s f
          if (c.find? (· == old)).isNone then return true
          return f != m.sel.field && (← m.field st.run.locals f) == old
    let some first := tested[0]? | continue
    let mut all : Array (Expr × Bool) := #[]
    for t in first do
      if tested.all (·.contains t) && !all.contains t then all := all.push t
    for (c, o) in all do facts := facts.push s!"(s.{m.sel.field} = {← text k} → ({← text c}) = {o})"
  let conj (fs : Array String) := s!"⟪{" ∧\n      ".intercalate fs.toList}⟫"
  let assn (fs : Array String) := " ⋆\n    ".intercalate (conj fs :: atoms.toList)
  let lazyOr (fs : Array String) := if fs.isEmpty then #["True"] else fs
  let now ← pending (← kept F (sel m.s) m.s lArg) m.s
  -- (the premise of a checked sum reads the value at the first item left, and so does what an inner loop starts with)
  let due := if (checked || !m.inner.isEmpty) && F.list then #[now.replace "Pending (" "Due ("] else #[]
  let left? ← m.data?.mapM fun _ => leftAt m.s
  -- (the state that an inner loop leaves, or a computed one, is not known here: `% B` says that its rank is below `B`)
  let unknown ← pure !m.inner.isEmpty <||> (m.steps.filterMap (·.next?)).anyM m.sel.computed
  let rankNow := s!"{name}.rank s.{m.sel.field}{if unknown then s!" % {B}" else ""}"
  let meas ← match left? with
    | none => pure rankNow
    | some n => if m.counts then text n else pure s!"{if B == 1 then "" else s!"{B} * "}({← text n}) + {rankNow}"
  -- (a walk puts the state that it splits on for the selector in the hypotheses: this one then says the measure there)
  let ranked := if m.sel.states.isEmpty then #[] else #[s!"{name}.meas {bodyArgs}s = {meas}"]
  let mirrored := m.mirrors.map fun f => s!"s.{f} = s.{m.sel.field}"
  let inv := assn (given ++ (← place m.s) ++ pins "s" ++ mirrored ++ facts ++ ranked ++ due ++ #[now])
  -- the exits, by their constructor
  let s' ← mkAppM ``Prod.snd #[r]
  let mut arms : Array (Name × String × String) := #[]
  for st in m.steps do
    if st.next?.isSome then continue
    let some c := st.run.res.getAppFn.constName? | throwError "an exit that is no known one"
    if arms.any (·.1 == c) then continue
    let ctor := relName ns c
    let ctorShort := s!".{c.componentsRev.head!}"
    let arm ← match st.run.res.getAppArgs with
      | #[] =>
        -- (the value is in the local)
        let v? ← if let some f := word? then some <$> (do nat (← m.field s' f)) else
          (moved.findM? fun f => do isDefEq (← inferType (← m.field m.s f)) F.ty).bind fun f? => f?.mapM (m.field s' ·)
        pure (ctor, ctorShort, ← match v? with
          | some v => pending v s'
          | none => pure "True")
      | #[p] => do
        let ty ← inferType p
        withLocalDeclD `v ty fun v => do
          let says ← if isOuter st.run.res then do
              let some G ← outer.findM? fun G => do
                  forallTelescope (← getConstInfo G.fn).type fun ps _ => return ps.size > 0 && (← isDefEq (← inferType ps[0]!) ty)
                | throwError "an exit to the outer `switch`, and no given function of its state"
              unless G.ty == F.ty && G.list == F.list do throwError "`{G.fn}` and `{F.fn}` are of different types"
              -- (the states of the outer one that the loop goes to: `fsym` takes them one by one)
              let mut to : Array String := #[]
              for st in m.steps do
                if st.next?.isNone && st.run.res.isAppOfArity c 1 then
                  let k := st.run.res.appArg!
                  if k.hasExprMVar || k.hasFVar then throwError "the next state of the outer `switch` is computed"
                  let t := s!"v = {← text k}"
                  unless to.contains t do to := to.push t
              let rest ← if F.list then pure l else leftAt s'
              pure s!"({" ∨ ".intercalate to.toList}) ∧ {← pending (← kept G v s' rest) s'}"
            else if ← isDefEq ty F.ty then pending v s'
            else if F.ty.isConstOf ``Nat && (bitVecWidth? (← whnfR ty)).isSome then pending (← nat v) s'
            else pure "True"
          pure (ctor, s!"{ctorShort} v", says)
      | _ => throwError "an exit with more than one value"
    arms := arms.push (c, arm.2)
  let exits ← match arms with
    | #[] => throwError "a loop without an exit"
    | #[(c, pat, says)] =>
      if pat.contains ' ' then pure #[s!"(match r.1 with\n      | {pat} => {says}\n      | _ => False)"]
      else pure (#[s!"r.1 = {relName ns c}"] ++ if says == "True" then #[] else #[says])
    | _ => pure #[s!"(match r.1 with\n{String.join (arms.toList.map fun (_, pat, says) => s!"      | {pat} => {says}\n")}\
        {if arms.size < ((← getConstInfoInduct m.ε.constName!).ctors.length) then "      | _ => False" else ""})"]
  let post := assn (lazyOr ((← place s') ++ pins "r.2" ++ exits))
  let states := if m.counts then s!"whose state counts {if m.data?.any (·.up) then "up" else "down"}"
    else s!"of {m.states.size} states"
  let machine := s!"a machine {states}, by what `{relName ns F.fn}` says is left"
  let measure := if m.counts then "how far its state still counts"
    else "the items left, and among states that pass none their rank"
  let out := s!"{rankText}\
    /-- The measure of `{name}`: {measure}. -/\n\
    @[fsym_inv] def {name}.meas {bodyBinders}(s : {σT}) : Nat :=\n  {meas}\n\n\
    /-- The invariant of `{name}`, {machine}. `s0` holds the locals at loop entry. -/\n\
    @[fsym_inv] def {name}.inv {binders}(s0 s : {σT}) : FAssn :=\n  {inv}\n\n\
    /-- The exit of `{name}`: nothing is left to compute. -/\n\
    @[fsym_inv] def {name}.post {binders}(s0 : {σT}) (r : {← text m.ε} × {σT}) : FAssn :=\n  {post}\n"
  let run := s!"(@_root_.{body} {bodyArgs}).run s"
  let εT ← text m.ε
  let run := if m.pure_ then s!"(StateT.lift ({run}) : MemM ({εT} × {σT}))" else s!"({run})"
  let check := s!"{String.join (m.inner.map (·.text)).toList}{out}\n\
    set_option fsym.report true in\n\
    set_option maxHeartbeats {Swept.stepHeartbeats} in\n\
    theorem {name}.step {binders}(s0 s : {σT}) :\n    \
      FTotalTriple ({q name}.inv {args}s0 s) {run}\n      \
      (fun r => if {q (relName ns again)} r.1 then ⟪{q name}.meas {bodyArgs}r.2 < {q name}.meas {bodyArgs}s⟫ ⋆ \
        {q name}.inv {args}s0 r.2 else {q name}.post {args}s0 r) := by\n  \
      unfold {q name} {q name}.inv {q name}.post {q name}.meas\n  \
      fsym [{", ".intercalate (uses.map (s!"_root_.{·}")).toList}]\n"
  let residuals ← stepResiduals ns check
  if let some res := residuals[0]? then
    let part (k f : String) := ((res.getObjValD k).getObjValAs? String f).toOption.getD ""
    let goal := part "goal" "text"
    let goal := if goal.length ≤ Swept.maxGoal then goal else s!"{goal.take Swept.maxGoal}…"
    throwError "`{F.fn}` is not kept by an iteration: `{goal}` ({part "origin" "reason"})"
  return (out, checked)

/-- The loop `body` as a machine with its definitions, or `none` if it is no loop of a labelled `switch`. -/
partial def read (ns body again : Name) (contracts : Array (Name × Name)) : MetaM (Option (LoopOut × Inner)) := do
  let some code ← codeOf? body | return none
  -- (cheap: no other loop is read further)
  let some (.defnInfo d) := (← getEnv).find? body | return none
  let isSwitch ← lambdaTelescope d.value fun _ code => do
    let ty ← inferType code
    unless ty.isAppOfArity `Zig.MM 2 || ty.isAppOfArity `Zig.M 2 do return false
    let (some σ, some ε) := ((ty.getArg! 0).constName?, (ty.getArg! 1).constName?) | return false
    return (← selector? σ ε again).isSome
  unless isSwitch do return none
  let inner ← (← loopApps code).mapM fun (b, a) => do
    let some (_, i) ← read ns b a contracts | throwError "an inner loop that is no labelled `switch`"
    return i
  let attempt (counts : Bool) := withMachine body again inner counts fun m => do
    let n := m.states.size
    let edges ← m.steps.filterMapM fun st => do
      if st.move.passes then return none
      st.next?.mapM fun k => return (← m.place st.state?, ← m.place (some k))
    -- (a word that no transition goes to is before all of them)
    let rank ← match ranks (n + 1) fun k => (edges.filter (·.1 == k)).map (·.2) with
      | .ok rank => pure rank
      | .error way =>
        let names ← way.mapM fun k => stateName m.states[k]!
        throwError "the states `{" → ".intercalate names}` pass no item on the way: the loop may not end"
    let items? ← m.items?
    let bounds ← m.bounds
    if m.data?.any (·.up) && bounds.isEmpty then throwError "the index has no bound that the loop leaves alone"
    let pinned ← m.pinned
    let fields := getStructureFields (← getEnv) m.structName
    -- (the selectors of other loops are no values)
    let changed := fields.filter fun f =>
      f != m.sel.field && m.data?.all (·.field != f) && !pinned.contains f && !f.toString.startsWith "dispatchValue"
    -- (what a mirror holds is in the state)
    let moved := changed.filter (!m.mirrors.contains ·)
    let fns := (contracts.filter fun (f, r) => f == r).map (·.1)
    let left? : Option (Expr → MetaM Expr) := if m.data?.isSome && !m.counts then some pure else none
    let ref (moved : Array Name) (K : Expr) (f : Name) :=
      withNewMCtxDepth <| reference? m K moved (items?.map (·.item)) left? f
    let refs ← fns.filterMapM (ref moved m.sel.ty)
    if refs.isEmpty then
      throwError "no given function (`--contract`) says what is left from a state of the type `{← show' ns m.sel.ty}`"
    -- the references for the outer switches' states
    let mut outerTys : Array Expr := #[]
    for st in m.steps do
      if st.next?.isNone && isOuter st.run.res then
        let ty ← inferType st.run.res.appArg!
        unless outerTys.contains ty do outerTys := outerTys.push ty
    let outer ← (outerTys.filter (· != m.sel.ty)).flatMapM fun ty => fns.filterMapM (ref changed ty)
    -- (an outer `switch` with states of this one's type: nothing says which function is whose)
    let outersFor (F : Reference) : MetaM (Array (Array Reference)) := do
      unless outerTys.contains m.sel.ty do return #[outer]
      let same ← fns.filterMapM (ref changed m.sel.ty)
      return (same.filter (·.fn != F.fn) ++ same.filter (·.fn == F.fn)).map (#[·] ++ outer)
    let uses := (← Value.equations contracts)
    let uses ← uses.filterM fun rule => do
      forallTelescope (← getConstInfo rule).type fun _ ty => do
        let some (_, lhs, _) := ty.eq? | return false
        return (unlift lhs).getAppFn.constName?.any fun f => (d.value.find? (·.isConstOf f)).isSome
    let mut why : Option String := none
    let mut out? : Option (String × Bool) := none
    for F in refs do
      for outer in ← outersFor F do
        if out?.isSome then break
        let st ← saveState
        try out? := some (← define ns body again m rank items? bounds moved F outer uses)
        catch ex =>
          st.restore
          why := why <|> some (← reasonOf ex)
    let some (text, checked) := out? | throwError (why.getD "no reference")
    -- (a value that the inner loop computes is an unknown of the outer one)
    let exits ← (m.steps.filter (·.next?.isNone)).mapM fun st => do
      let args ← st.run.res.getAppArgs.mapM fun a => do
        if a.hasFVar || a.hasExprMVar then Offer.unknown (← inferType a) else pure a
      return mkAppN st.run.res.getAppFn args
    return ({ family := "switch", text, pruned := #[],
              credits := Json.mkObj [("none", "the steps of a machine are not counted")],
              imports := #[`ZigLean.Sep.Inv.Switch] },
            { body, exits := exits.foldl (fun es e => if es.contains e then es else es.push e) #[], pinned, data? := m.data?, checked, text })
  -- a selector that counts first: a local that goes with it would be read as the data, without the state
  let st ← saveState
  let mut why : Option String := none
  try
    if let some out ← attempt true then return some out
  catch ex =>
    st.restore
    why := some (← reasonOf ex)
  try attempt false
  catch ex =>
    let some first := why | throw ex
    let second ← reasonOf ex
    if second == first then throw ex
    throwError "{first}; as a machine of fixed states: {second}"

end Switch

/-- The loops of a labelled `switch` (`Air2Lean/InvGenSwitch.lean`). -/
def switchFamily : Family := fun ns body again contracts => return (← Switch.read ns body again contracts).map (·.1)

end Air2Lean.InvGen
