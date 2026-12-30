import Air2Lean.InvGenValue

/-!
# Loops that repair the order of a binary heap (P09, docs/invariant-synthesis.md)

A loop of the family exchanges an item of an array with another one and goes on from there: with its parent, the item
at `(i - 1) / 2` (**sift up**, after a push), or with a child, at `2 * i + 1` or `2 * i + 2`, below a bound (**sift
down**, after a pop). The paths of the body say which one it is. The library states what the exchanges have done
(`ZigLean/Sep/Inv/Sift.lean`: `SiftUp`, `SiftDown`), for any comparison function and any items; the family reads off
the comparison function `lt`, from the test of two items on a path that repeats, and the bound.

The array is a region of bytes where its indices are checked against a literal (a local array, whose items may be
undefined from some index on), else the items of a slice. The comparison is an operation on the items' fields, or a
call whose value a given equation says (`--contract`), or which is its value by unfolding. `fsym` checks the step: that
the tests make the child a least one is its part, by the rules of the library.
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Heap

open Offer (Run norm show')

/-- A place of the array, from the index `i` of the iteration. -/
inductive Place where
  /-- `a * i + b`. -/
  | at (a b : Nat)
  /-- `(i - 1) / 2`. -/
  | parent
  deriving BEq, Inhabited

/-- The place that the word `e` is, from the index `idx`; `none`: another word. -/
partial def place? (r : Run) (idx e : Expr) : MetaM (Option Place) := do
  if e == idx then return some (.at 1 0)
  if let some n ← Swept.bvLit? e then return some (.at 0 n)
  if let some (_, op, a, b) := r.ops.find? (·.1 == e) then
    unless op == `Zig.add do return none
    let (some (.at a b), some (.at c d)) := (← place? r idx a, ← place? r idx b) | return none
    return some (.at (a + c) (b + d))
  let some (_, c) := r.cmds.find? (·.1 == e) | return none
  let args := c.getAppArgs
  let (some x, some y) := (args[2]?, args[3]?) | return none
  if c.isAppOf `Zig.mul then
    let (some (.at a b), some (.at c d)) := (← place? r idx x, ← place? r idx y) | return none
    if a == 0 then return some (.at (b * c) (b * d))
    if c == 0 then return some (.at (a * d) (b * d))
    return none
  if c.isAppOf `Zig.divTrunc then
    let some (_, op, i, one) := r.ops.find? (·.1 == x) | return none
    if op == `Zig.sub && i == idx && (← Swept.bvLit? one) == some 1 && (← Swept.bvLit? y) == some 2 then
      return some .parent
  return none

/-- Whether the path can be: a test for equality of two places at a distance has one outcome. -/
def possible (r : Run) (idx : Expr) : MetaM Bool :=
  r.conds.allM fun (c, o) => do
    unless c.isAppOfArity ``BEq.beq 4 || c.isAppOfArity ``bne 4 do return true
    let o := if c.isAppOf ``bne then !o else o
    let (some (.at a b), some (.at a' b')) := (← place? r idx (c.getArg! 2), ← place? r idx (c.getArg! 3)) | return true
    if a == a' && b == b' then return o
    -- (`a * i + b < a' * i + b'` for every `i`)
    if (a ≤ a' && b < b') || (a' ≤ a && b' < b) then return !o
    return true

/-- The exchange of a repeating path: the array, its items' type and encoding, their size and alignment, and the place
of the other item with its word. -/
structure Swap where
  base : Expr
  item : Expr
  size : Nat
  al : Expr
  place : Place
  word : Expr

/-- The items that the path loads from the array `base`: each value, with the word of its index. -/
def loaded (r : Run) (base : Expr) : Array (Expr × Expr) :=
  r.cmds.filterMap fun (x, c) => do
    guard (c.isAppOfArity `Zig.load 4)
    let a ← Value.access? (c.getArg! 3)
    guard (a.base == base)
    return (x, a.k)

/-- The exchange that the path `r` makes from the index `idx`, which goes on to `next`; `none` if it goes on to no
parent or child of it. -/
def swap? (r : Run) (idx next : Expr) : MetaM (Option Swap) := do
  let some place ← place? r idx next | return none
  unless place == .parent || place == .at 2 1 || place == .at 2 2 do return none
  let #[(T, al, p, v), (T', _, q, w)] := r.stores
    | throwError "an iteration with {r.stores.size} stores, not the two of an exchange"
  let (some a, some b) := (Value.access? p, Value.access? q) | throwError "a store to no item of an array"
  unless a.base == b.base && T == T' && a.stride == b.stride do throwError "two stores to different arrays"
  let size ← Value.sizeOf T (← synthInstance (← mkAppM `Zig.Enc #[T]))
  unless a.stride == size && size != 0 do throwError "a store to a part of an item"
  unless a.k == idx && (← place? r idx b.k) == some place do
    throwError "the stores of an iteration are not to the item and then to the one that it goes on from"
  let items := loaded r a.base
  let holds (x : Expr) (at_ : Place) : MetaM Bool := do
    let some (_, k) := items.find? (·.1 == x) | return false
    return (← place? r idx k) == some at_
  unless (← holds v place) && (← holds w (.at 1 0)) do throwError "the stored items are not the two of the exchange"
  return some { base := a.base, item := T, size, al, place, word := next }

/-- The comparison function of the exchange `sw` on the path `r`: the test of the item at the other place against the one
at the index, or against the one at the first child, as a function of the two items. -/
def order? (r : Run) (idx : Expr) (sw : Swap) : MetaM (Option Expr) := do
  let items := loaded r sw.base
  let placeOf (x : Expr) : MetaM (Option Place) := do
    let some (_, k) := items.find? (·.1 == x) | return none
    place? r idx k
  r.conds.findSomeM? fun (c, o) => do
    -- (`!c` that holds is `c` that fails)
    let rec bare (c : Expr) (o : Bool) : Expr × Bool :=
      match c with
      | .app (.const ``not _) c => bare c !o
      | _ => (c, o)
    let (c, o) := bare c o
    let named := items.filter fun (x, _) => Offer.mentions x c
    let mut lo : Option Expr := none
    let mut hi : Option Expr := none
    for (x, _) in named do
      let some p ← placeOf x | return none
      -- (the item that goes up: the one at the index of a sift up, a child of a sift down)
      let up := if sw.place == .parent then p == .at 1 0 else p == sw.place
      if up then lo := some x else hi := some x
    let (some x, some y) := (lo, hi) | return none
    unless named.size == 2 do return none
    withLocalDeclD `a sw.item fun a => withLocalDeclD `b sw.item fun b => do
      let e := c.replace fun e => if e == x then some a else if e == y then some b else none
      -- (a comparison that fails, as the one that holds)
      let e ← if o then pure e
        else if e.isAppOfArity `Zig.ge 4 then mkAppM `Zig.lt (e.getAppArgs.extract 1)
        else if e.isAppOfArity `Zig.le 4 then mkAppM `Zig.gt (e.getAppArgs.extract 1)
        else mkAppM ``not #[e]
      if e.hasExprMVar then return none
      return some (← mkLambdaFVars #[a, b] e).eta

/-- What a loop around the loop `body` reads of it (`Air2Lean/InvGenContents.lean`): its exit, the locals that it leaves
alone and the comparison, `none` if that names a local or a parameter. -/
structure Repair where
  body : Name
  exit : Expr
  pinned : Array Name
  up : Bool
  lt? : Option Expr

/-- The definitions of the loop `body` (its parameters `xs`, its code `code`) with the exit test `again`, checked;
`none` if it does not go on from a parent or a child of its index. `eqs`: the given equations. -/
def define (ns body again : Name) (xs : Array Expr) (code : Expr) (eqs : Array Name) (given : Bool) :
    MetaM (Option (LoopOut × Repair)) := do
  let ty ← inferType code
  unless ty.isAppOfArity `Zig.MM 2 do return none
  let (σ, ε) := (ty.getArg! 0, ty.getArg! 1)
  let some structName := σ.constName? | return none
  let text := show' ns
  withLocalDeclD `s σ fun s => do
  let runs ← try Offer.steps #[] code { locals := s, anyCmd := true } catch _ => return none
  if runs.size > Swept.maxPaths then return none
  let mut used : Array Name := #[]
  let mut paths : Array Run := #[]
  for r in runs do
    let (r, u) ← Value.evaluate ns eqs r
    paths := paths.push r
    used := used ++ u.filter (!used.contains ·)
  let repeats (r : Run) : MetaM Bool := return (← whnf (mkApp (.const again []) r.res)).isConstOf ``Bool.true
  let fields := getStructureFields (← getEnv) structName
  let field (e : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (structName ++ f) []) e)
  -- the index: a local that each repeating path moves to a parent or a child
  let next? (f : Name) : MetaM Bool := do
    let idx ← field s f
    if (bitVecWidth? (← whnfR (← inferType idx))).isNone then return false
    let rep ← paths.filterM fun r => repeats r <&&> possible r idx
    return !rep.isEmpty && (← rep.allM fun r => do
      return match ← place? r idx (← field r.locals f) with
        | some p => p == .parent || p == .at 2 1 || p == .at 2 2
        | none => false)
  let some index ← fields.findM? next? | return none
  if given && used.isEmpty then return none
  -- (from here on the loop is the family's, and a reason is its reason)
  let idx ← field s index
  let some w := bitVecWidth? (← whnfR (← inferType idx)) | return none
  paths ← paths.filterM (possible · idx)
  let rep ← paths.filterM repeats
  let exits ← paths.filterM fun r => return !(← repeats r)
  let swaps ← rep.mapM fun r => do
    let some sw ← swap? r idx (← field r.locals index) | throwError "an iteration that goes on from no parent or child"
    return (r, sw)
  let some (r, sw) := swaps[0]? | return none
  let up := sw.place == .parent
  unless swaps.all fun (_, o) => o.base == sw.base && o.item == sw.item && (o.place == .parent) == up do
    throwError "iterations that exchange items of different arrays, or both up and down"
  let fixed (e : Expr) : Bool := !e.hasExprMVar && !e.containsFVar s.fvarId!
  let pinned ← fields.filterM fun f => paths.allM fun p => return (← field p.locals f) == (← field s f)
  -- the value `e` at the locals `s0` too: it names only locals that the loop keeps
  let kept (e : Expr) : Bool :=
    let rest := e.replace fun x =>
      if x.isApp && x.appArg! == s && pinned.any (fun f => x.getAppFn.isConstOf (structName ++ f)) then
        some (.const ``Unit.unit []) else none
    !rest.hasExprMVar && !rest.containsFVar s.fvarId!
  unless fixed sw.base do throwError "the array `{← text sw.base}` changes in the loop"
  let some lt ← swaps.findSomeM? fun (r, sw) => order? r idx sw
    | throwError "no test of the two items that an iteration exchanges"
  unless kept lt do throwError "the comparison names a value that the loop computes"
  let some e := exits[0]? | throwError "a loop without an exit"
  if exits.any (·.res != e.res) || !fixed e.res then throwError "an exit with a value that is no constant"
  -- the bound of the children
  let bound? ← if up then pure none else do
    let some b ← r.conds.findSomeM? fun (c, o) => do
        -- (the test `l < n` or `l >= n`)
        unless c.isAppOfArity (if o then `Zig.lt else `Zig.ge) 4 && (c.getArg! 1).isConstOf ``Bool.false do return none
        let p ← place? r idx (c.getArg! 2)
        return if p == some (.at 2 1) || p == some (.at 2 2) then some (c.getArg! 3) else none
      | throwError "a child without a test of its index against a bound"
    unless kept b do throwError "the bound `{← text b}` of the children changes in the loop"
    pure (some b)
  -- the length that the indices are checked against
  let checks := r.bounds.map (·.2)
  let size? ← checks.findSomeM? Swept.bvLit?
  let numAt (l : String) (e : Expr) : MetaM String := do
    if let some n ← Swept.bvLit? e then return toString n
    withLocalDeclD (.mkSimple l) σ fun v => do
      text (← mkAppM ``BitVec.toNat #[e.replaceFVar s v])
  let lens ← checks.filterMapM fun n => do
    if (← Swept.bvLit? n).isSome || !fixed n then return none else return some (← numAt "s0" n)
  let lens := lens.foldl (fun a n => if a.contains n then a else a.push n) (#[] : Array String)
  -- the names
  let ghosts := #["A0", "S0", "K0", "h0", "w0"]
  for x in xs do
    let n := (← x.fvarId!.getDecl).userName
    if n.hasMacroScopes || reserved n || ghosts.contains n.toString then throwError "a parameter named {n}"
  let mut binders := ""
  let mut args := ""
  for x in xs do
    let n ← x.fvarId!.getUserName
    binders := s!"{binders}({n} : {← text (← inferType x)}) "
    args := s!"{args}{n} "
  let T := paren (← text sw.item)
  let base := paren (← text sw.base)
  let i0 := s!"s0.{index}.toNat"
  let i := s!"s.{index}.toNat"
  let ltText := paren (← withLocalDeclD `s0 σ fun s0 => text (lt.replaceFVar s s0))
  -- the items that the loop may read: up to the index, or below the bound of the children
  let n0 ← match bound? with | some b => numAt "s0" b | none => pure s!"{i0} + 1"
  let (hidden, atom, items, facts, state) ← match size? with
    | some n =>
      binders := s!"{binders}(A0 S0 : Nat) (K0 : BlockKind) (h0 : Array Byte) "
      args := s!"{args}A0 S0 K0 h0 "
      pure (s!"FAssn.ex fun w0 : Array Byte =>\n  ", s!"up (regionIn {base} A0 S0 K0 {paren (← text sw.al)} w0)",
        fun x => s!"(itemAt {T} {x})",
        #[s!"{n0} ≤ {n}", s!"{sw.size} * {n} ≤ h0.size", s!"HasItems {T} h0 ({n0})"],
        #["w0.size = h0.size", s!"KeepsItems {T} h0 w0"])
    | none =>
      binders := s!"{binders}(h0 : List {T}) "
      args := s!"{args}h0 "
      -- (the bounds are the list's that the loop holds: at the entry its atom says which one it is, and a bound of `h0` would
      -- take any list with the bound)
      pure (s!"FAssn.ex fun w0 : List {T} =>\n  ", s!"up (arr {base} w0)", fun x => s!"(listAt {x})",
        #[s!"{n0} ≤ w0.length"] ++ lens.map (fun l => s!"{n0} ≤ {l}") ++
          (if up then #[] else #[s!"2 * w0.length < 2 ^ {w}"]),
        #["w0.length = h0.length"])
  let (now, done, place, measure, says) ← match bound? with
    | none => pure (s!"SiftUp {ltText} {items "h0"} {i0} {items "w0"} {i}",
        s!"SiftedUp {ltText} {items "h0"} {i0} {items "w0"}", s!"{i} ≤ {i0}", i, "its parent until it is not before it")
    | some b => pure (s!"SiftDown {ltText} {paren n0} {items "h0"} {i0} {items "w0"} {i}",
        s!"SiftedDown {ltText} {paren n0} {items "h0"} {i0} {items "w0"}", s!"{i} ≤ {n0}",
        s!"{← numAt "s" b} - {i}", "a least child until none is before it")
  -- (an order by a given equation is folded there)
  let out ← Swept.output ns body again {
    xs, σ, ε, structName, conc := false, total := true, index, exit := e.res, len := n0, rep, exits, s,
    tick := paths.any (·.tick), binders, tbinders := binders, args, items := "", family := "heap", mode := "unmetered",
    says := s!"a loop that exchanges item `{index}` of `{← text sw.base}` with {says}", hidden, given := facts,
    place := #[place] ++ state ++ #[now], sweep := #[atom], left := hidden, kept := state ++ #[done], swept := #[atom],
    exitPlace := #[], meas := measure, measSays := "how far the index can still go", exitSays := "the item is in its place", frameText := #[], hyps := "",
    uses := used.map fun n => s!"_root_.{n}",
    fails := "the tests of an iteration do not make its exchange one of a sift", imports := #[`ZigLean.Sep.Inv.Sift] }
  return some (out, { body, exit := e.res, pinned, up, lt? := if lt.hasFVar then none else some lt })

/-- The loop `body` as one that repairs the order of a heap, or `none`. -/
def read (ns body again : Name) (contracts : Array (Name × Name)) : MetaM (Option (LoopOut × Repair)) := do
  let some (.defnInfo d) := (← getEnv).find? body | return none
  let eqs ← Value.equations contracts
  lambdaTelescope (nameInsts 0 d.value) fun xs code => define ns body again xs code eqs (!eqs.isEmpty)

end Heap

/-- The loops that repair the order of a binary heap (`Air2Lean/InvGenHeap.lean`). -/
def heapFamily : Family := fun ns body again contracts => return (← Heap.read ns body again contracts).map (·.1)

end Air2Lean.InvGen
