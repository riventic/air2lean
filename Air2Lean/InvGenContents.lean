import Air2Lean.InvGenHeap
import Air2Lean.InvGenSwitch

/-!
# Loops that move items in and out of a structure (P09, docs/invariant-synthesis.md)

A loop of the family pushes items on a structure or pops them: it goes through its input and puts an item in, or takes the
items out one by one. The structure is an array with its length in a local: the items below the length are the contents.
The body's paths say what is done to it. The length goes up by 1 and the item at the old length is stored (a **push**), or
it goes down by 1 (a **pop**, of the last item, or of the first one, whose place the last one takes). An inner loop that
repairs the order of a heap (`Air2Lean/InvGenHeap.lean`) makes the structure a **heap** by its comparison; without one it is
a **stack**.

What the loop computes is said by a **function of the specification** (`--contract`), `f … contents`: the program's result
from here on. Its last parameter is the list of the contents; the others are, by their types, the items of the input that
are left (a list), how many iterations are left (a number), and locals that the iterations move, in order. The invariant
says that the value of `f` has not changed since the entry (`ZigLean/Sep/Inv/Contents.lean`: `Contents`), at every order of
the contents if the structure is a heap, and that the heap has its order. An exit says it of the value returned, or of `f`
without contents where the loop's test has found none. The generator knows no function: it takes the first given one of a
fitting type with which `fsym` checks the step.
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Contents

open Offer (Run norm show')

/-- The value of the local `f` at the locals `e`. -/
def fieldAt (structName : Name) (e : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (structName ++ f) []) e)

/-- The run `r` after the inner loops `inner`: each ends by its exit and leaves the locals that it does not name as they
were; `none` if the path takes another exit. -/
def afterRepairs? (structName : Name) (inner : Array Heap.Repair) (r : Run) : MetaM (Option Run) := do
  let mut r := r
  for i in [0:r.cmds.size] do
    let (x, c) := r.cmds[i]!
    unless x.isAppOfArity ``Prod.mk 4 do continue
    let some l := c.getAppArgs.find? (·.isAppOf `Zig.loop) | continue
    let some m := inner.find? fun m => (l.getAppArgs[5]?.bind (·.getAppFn.constName?)) == some m.body
      | throwError "an inner loop that repairs no heap"
    let (res, after, before) := (x.getArg! 2, x.getArg! 3, c.appArg!)
    unless res.isMVar || res == m.exit do return none
    let kept ← m.pinned.mapM fun f => return (structName ++ f, ← fieldAt structName before f)
    let sub (e : Expr) : Expr := e.replace fun e =>
      if e == res && res.isMVar then some m.exit
      else if e.isApp && e.appArg! == after then (kept.find? fun (f, _) => e.getAppFn.isConstOf f).map (·.2)
      else none
    let locals ← if r.locals != after then pure r.locals else
      mkAppM (getStructureCtor (← getEnv) structName).name
        ((getStructureFields (← getEnv) structName).map fun f => mkApp (.const (structName ++ f) []) after)
    r := { r with
      locals := sub locals, res := sub r.res
      conds := r.conds.map fun (c, o) => (sub c, o)
      ops := r.ops.map fun (x, op, a, b) => (x, op, sub a, sub b)
      stores := r.stores.map fun (T, al, p, v) => (T, al, sub p, sub v)
      cmds := r.cmds.map fun (x, c) => (x, sub c)
      bounds := r.bounds.map fun (i, n) => (sub i, sub n) }
  return some r

/-- By how much the path takes the word `old` to `new`, if by a constant. -/
partial def delta? (r : Run) (old new : Expr) : MetaM (Option Int) := do
  if new == old then return some 0
  let some (_, op, a, b) := r.ops.find? (·.1 == new) | return none
  let some n ← Swept.bvLit? b | return none
  let some d ← delta? r old a | return none
  return some (if op == `Zig.add then d + n else d - n)

/-- The item of an array that the pointer `q` is in, `base[k]` or a field of it. -/
def slot? (q : Expr) : Option Value.Access :=
  Value.access? (if q.isAppOfArity `Zig.Ptr.add 2 then q.getArg! 0 else q)

/-- An access of the path: the pointer, the type and the alignment, and whether it is a store. -/
structure Touch where
  ptr : Expr
  ty : Expr
  al : Expr
  store : Bool

def touches (r : Run) : Array Touch :=
  (Value.loadsOf r).map (fun (_, T, _, al, q) => { ptr := q, ty := T, al, store := false }) ++
    r.stores.map fun (T, al, q, _) => { ptr := q, ty := T, al, store := true }

/-- The structure: the array, its items' size, and the local that is its length. -/
structure Held where
  base : Expr
  size : Nat
  len : Name

/-- The structure that a path pushes on or pops from: it stores at the length and raises it, or it lowers it and loads
there. -/
def held? (structName : Name) (words : Array Name) (s : Expr) (fixed : Expr → Bool) (r : Run) : MetaM (Option Held) :=
  words.findSomeM? fun f => do
    let (old, new) := (← fieldAt structName s f, ← fieldAt structName r.locals f)
    let some d ← delta? r old new | return none
    if d == 0 then return none
    return (touches r).findSome? fun t => do
      guard (t.store == decide (d > 0))
      let a ← slot? t.ptr
      guard (fixed a.base && a.k == (if d > 0 then old else new))
      return { base := a.base, size := a.stride, len := f }

/-- The test `c` (with the outcome `o`) says that the length `len` is 0 (`some true`) or not 0 (`some false`). -/
def saysEmpty? (len : Expr) (c : Expr) (o : Bool) : MetaM (Option Bool) := do
  let args := c.getAppArgs
  unless args.size == 4 && args[2]! == len && (← Swept.bvLit? args[3]!) == some 0 do return none
  if c.isAppOf ``BEq.beq || (c.isAppOf `Zig.le && args[1]!.isConstOf ``Bool.false) then return some o
  if c.isAppOf ``bne || (c.isAppOf `Zig.gt && args[1]!.isConstOf ``Bool.false) then return some !o
  return none

/-- A function of the specification with where its parameters come from: at the locals `e` it is a function of the
contents. -/
structure Reference where
  at_ : (e : Expr) → MetaM Expr
  /-- The type of its values. -/
  ty : Expr
  /-- It reads the list of the input's items. -/
  input : Bool

/-- The function `fn` of the contents. `moved`: the locals that an iteration changes, `left?` the number of iterations
left at the given locals, and `input?` the type of the input's items and the list of those left. -/
def reference (structName : Name) (s : Expr) (moved : Array Name) (left? : Option (Expr → MetaM Expr))
    (input? : Option (Expr × (Expr → MetaM Expr))) (fn : Name) : MetaM Reference := do
  forallTelescope (← getConstInfo fn).type fun ps ty => do
    if ty.hasFVar then throwError "the type of its value depends on its parameters"
    let mut froms : Array (Expr → MetaM Expr) := #[]
    let mut used : Array Name := #[]
    let mut input := false
    for p in ps.pop do
      let t ← inferType p
      if t.isAppOfArity ``List 1 then
        let some (U, l) := input? | throwError "a parameter of the type `{t}`, and the loop reads no input"
        if input || !(← isDefEq t.appArg! U) then throwError "a parameter of the type `{t}`, and the input is one of `{U}`"
        froms := froms.push l
        input := true
      else if t.isConstOf ``Nat then
        let some left := left? | throwError "a parameter of the type `Nat`, and no index counts the iterations"
        froms := froms.push left
      else
        let some f ← moved.findM? fun f => return !used.contains f &&
            (← isDefEq (← inferType (← fieldAt structName s f)) t)
          | throwError "a parameter of the type `{t}`, and the loop changes no other local of it: it changes {moved}"
        used := used.push f
        froms := froms.push (fieldAt structName · f)
    return { ty, input, at_ := fun e => return mkAppN (.const fn []) (← froms.mapM (· e)) }

/-- The loop, as its definitions are written from it. -/
structure Moves where
  ns : Name
  body : Name
  again : Name
  xs : Array Expr
  σ : Expr
  ε : Expr
  structName : Name
  /-- The locals at an iteration's start. -/
  s : Expr
  held : Held
  /-- The iterations that repeat, by how much each changes the length, and the exits. -/
  rep : Array (Run × Int)
  exits : Array Run
  /-- The inner loops, and their generated definitions. -/
  repairs : Array Heap.Repair
  deps : String
  /-- The index of the input with its bound: each iteration that repeats raises it by 1. -/
  index? : Option (Name × Expr)
  /-- The array of the input: its pointer and the type of its items. -/
  input? : Option (Expr × Expr)
  /-- The equations of the calls. -/
  uses : Array Name

/-- The paths of the loop. -/
def Moves.paths (m : Moves) : Array Run := m.rep.map (·.1) ++ m.exits

/-- The place in the structure that the pointer `q` is in, if it is in it. -/
def Moves.place? (m : Moves) (q : Expr) : Option Expr :=
  if q == m.held.base then some (mkConst ``Nat.zero)
  else (slot? q).bind fun a => if a.base == m.held.base then some a.k else none

/-- The definitions of the loop `m` whose structure holds items of the type `T`, for the function `fn`, checked. -/
def output (m : Moves) (T : Expr) (fn : Name) : MetaM LoopOut := do
  let (ns, σ, s) := (m.ns, m.σ, m.s)
  let text := show' ns
  let name := relName ns m.body
  let field := fieldAt m.structName
  let fields := getStructureFields (← getEnv) m.structName
  let some w := bitVecWidth? (← whnfR (← inferType (← field s m.held.len))) | throwError "the length is no word"
  let nat (e : Expr) : MetaM Expr := do
    if let some n ← Swept.bvLit? e then return mkNatLit n
    mkAppM ``BitVec.toNat #[e]
  let num (e : Expr) (f : Name) : MetaM String := do text (← nat (← field e f))
  let all := m.paths
  let pinned ← fields.filterM fun f => all.allM fun r => return (← field r.locals f) == (← field s f)
  let changed := fields.filter fun f => !pinned.contains f
  -- the heap's comparison
  let lt? ← m.repairs[0]?.mapM fun r => do
    let some lt := r.lt? | throwError "the comparison names a local"
    unless m.repairs.all (·.lt? == some lt) do throwError "inner loops with two comparisons"
    text lt
  let R := if lt?.isSome then "List.Perm" else "Eq"
  let resT ← mkAppM ``Prod #[m.ε, σ]
  let inputT ← match m.input? with
    | some (_, U) => mkAppM ``List #[U]
    | none => pure (.const ``Unit [])
  withLocalDeclD `r resT fun r => withLocalDeclD `xs inputT fun xs => do
  let left? := m.index?.map fun (j, n) => fun (e : Expr) => do mkAppM `Zig.leftFrom #[← nat n, ← nat (← field e j)]
  let rest? := match m.input?, m.index? with
    | some (_, U), some (j, _) => some (U, fun (e : Expr) => do mkAppM `Zig.listFrom #[xs, ← nat (← field e j)])
    | _, _ => none
  let F ← withNewMCtxDepth <| reference m.structName s (changed.filter (· != m.held.len)) left? rest? fn
  if m.input?.isSome && !F.input then throwError "it has no parameter for the input that the loop reads"
  if lt?.isSome && (← synthInstance? (← mkAppM `Zig.Respects #[← mkAppOptM ``List.Perm #[T], ← F.at_ s])).isNone then
    throwError "the structure is a heap, and no instance `Respects List.Perm` says that its value does not depend on the \
      order of the contents"
  -- the names
  let ghosts := #["A0", "S0", "Z0", "K0", "r0", "ws"]
  let mut (binders, args) := ("", "")
  for x in m.xs do
    let n := (← x.fvarId!.getDecl).userName
    if n.hasMacroScopes || reserved n || ghosts.contains n.toString then throwError "a parameter named {n}"
    binders := s!"{binders}({n} : {← text (← inferType x)}) "
    args := s!"{args}{n} "
  let (bodyBinders, bodyArgs) := (binders, args)
  let T' := paren (← text T)
  let base := paren (← text m.held.base)
  -- the array: how many items fit, and a region of bytes (a literal bound) or a list
  let own := all.flatMap fun p => (touches p).filterMap fun t => (m.place? t.ptr).map (t, ·)
  let caps := all.flatMap fun p => p.bounds.filterMap fun (i, n) => if own.any (·.2 == i) then some n else none
  let some cap := caps[0]? | throwError "the structure's array is not checked against a length"
  let lit? ← Swept.bvLit? cap
  if cap.hasExprMVar || cap.containsFVar s.fvarId! then throwError "the length `{← text cap}` of the structure's array changes"
  let room := match lit? with | some n => toString n | none => "ws.length"
  let (hidden, atom, items, state) ← match lit? with
    | some n => do
      let als ← own.filterMapM fun (t, _) => return natLit? (← whnf t.al)
      let al := als.foldl max 1
      binders := s!"{binders}(A0 S0 Z0 : Nat) (K0 : BlockKind) "
      args := s!"{args}A0 S0 Z0 K0 "
      pure (s!"FAssn.ex fun ws : Array Byte =>\n  ", s!"up (regionIn {base} A0 S0 K0 {al} ws)", s!"(itemAt {T'} ws)",
        #[s!"{m.held.size} * {n} ≤ ws.size", "ws.size = Z0"])
    | none =>
      let down := m.repairs.any (!·.up)
      pure (s!"FAssn.ex fun ws : List {T'} =>\n  ", s!"up (arr {base} ws)", "(listAt ws)",
        #[s!"{← text (← nat cap)} = ws.length"] ++ if down then #[s!"2 * ws.length < 2 ^ {w}"] else #[])
  let mut atoms := #[atom]
  let mut given := state
  if let some (p, U) := m.input? then
    let some (_, n) := m.index? | throwError "an input's items without an index"
    binders := s!"{binders}(xs : List {paren (← text U)}) "
    args := s!"{args}xs "
    given := given.push s!"{← text (← nat n)} = xs.length"
    atoms := atoms.push s!"up (arr {paren (← text p)} xs)"
  binders := s!"{binders}(r0 : {← text F.ty}) "
  args := s!"{args}r0 "
  if all.any (·.tick) then atoms := atoms.push (if lit?.isSome || m.repairs.size > 0 then "unmetered" else "plain")
  -- the bounds of the length: what the program does not test follows from the iterations left
  let tests (r : Run) : MetaM (Array (Expr × Bool × Option Bool)) := do
    let len ← field s m.held.len
    r.conds.filterMapM fun (c, o) => do
      unless c.getAppArgs.contains len do return none
      return some (c, o, ← saysEmpty? len c o)
  let tested ← all.mapM tests
  let full := tested.any fun ts => ts.any fun (c, o, e) => e.isNone && tested.any (·.any fun (c', o', _) => c' == c && o' != o)
  let pushes := m.rep.any (·.2 == 1)
  let pops ← (m.rep.filter (·.2 == -1)).mapM fun (r, _) => tests r
  let guarded := pops.all (·.any (·.2.2 == some false))
  let place (e : Expr) : MetaM (Array String) := do
    let l ← num e m.held.len
    let some (j, n) := m.index?
      | if pushes && !full then throwError "nothing bounds the pushes: no index counts them, and the length is not tested"
        unless guarded do throwError "a pop from a structure that may be empty"
        return #[s!"{l} ≤ {room}"]
    let (i, n) := (← num e j, ← text (← nat n))
    let below := if pushes && !full then s!"{l} + ({n} - {i}) ≤ {room}" else s!"{l} ≤ {room}"
    return #[s!"{i} ≤ {n}", below] ++ if guarded then #[] else #[s!"{n} - {i} ≤ {l}"]
  let meas ← match m.index? with
    | some (j, n) => pure s!"{← text (← nat n)} - {← num s j}"
    | none =>
      unless m.rep.all (·.2 == -1) do throwError "no index counts the iterations, and not each one takes an item out"
      num s m.held.len
  -- the contents at the locals `e`, and that the function `f` has the value `r0` there
  let holds (e : Expr) : MetaM (Array String) := do
    let l ← num e m.held.len
    return (if lit?.isSome then #[s!"HasItems {T'} ws {l}"] else #[]) ++
      (lt?.map fun lt => s!"HeapOrder {paren lt} {items} {l}").toArray
  let value (f : String) (e : Expr) : MetaM String := return s!"Contents {R} {paren f} {items} {← num e m.held.len} r0"
  -- the locals that an iteration keeps, as one equation of structures (`Air2Lean/InvGenSwept.lean`)
  let new (f : Name) : Name := f.appendAfter "'"
  let pins (at_ : String) : Array String := if pinned.isEmpty then #[] else
    #[s!"{at_} = \{ s0 with {", ".intercalate (changed.map fun f => s!"{f} := {new f}").toList} }"]
  let opened ← changed.mapM fun f => do return s!"FAssn.ex fun {new f} : {← text (← inferType (← field s f))} =>\n  "
  let movedText := if pinned.isEmpty then "" else String.join opened.toList
  let assn (fs : Array String) := s!"{movedText}{hidden}{" ⋆\n    ".intercalate (s!"⟪{" ∧\n      ".intercalate fs.toList}⟫" :: atoms.toList)}"
  let inv := assn (given ++ (← place s) ++ pins "s" ++ (← holds s) ++ #[← value (← text (← F.at_ s)) s])
  -- the exits, by their constructor
  let s' ← mkAppM ``Prod.snd #[r]
  let mut arms : Array (Name × String × Array String) := #[]
  for e in m.exits do
    let some c := e.res.getAppFn.constName? | throwError "an exit that is no known one"
    if arms.any (·.1 == c) then continue
    let short := s!".{c.componentsRev.head!}"
    let same := m.exits.filter (·.res.getAppFn == e.res.getAppFn)
    match e.res.getAppArgs with
    | #[] =>
      let len ← field s m.held.len
      let empty ← same.allM fun r => return (← field r.locals m.held.len) == len && (← tests r).any (·.2.2 == some true)
      let ended ← match m.index? with
        | some (j, n) => do
          let i ← field s j
          let past (r : Run) : Bool := r.conds.any fun (c, o) =>
            c.isAppOfArity `Zig.lt 4 && c.getArg! 2 == i && c.getArg! 3 == n && !o
          same.allM fun r => return (← field r.locals j) == i && past r
        | none => pure false
      let mut says ← holds s'
      if ended then if let some (j, n) := m.index? then says := says.push s!"{← num s' j} = {← text (← nat n)}"
      -- (a structure that the loop has emptied has no contents)
      let f ← F.at_ s'
      if empty then
        says := says ++ #[s!"{← num s' m.held.len} = 0",
          ← value s!"fun _ => {← text (.app f (← mkAppOptM ``List.nil #[T]))}" s']
      else says := says ++ #[s!"{← num s' m.held.len} ≤ {room}", ← value (← text f) s']
      arms := arms.push (c, short, says)
    | #[v] =>
      unless ← isDefEq (← inferType v) F.ty do throwError "an exit with a value of another type"
      arms := arms.push (c, s!"{short} v", #[← value "fun _ => v" s'])
    | _ => throwError "an exit with more than one value"
  let conj (fs : Array String) := " ∧\n      ".intercalate fs.toList
  let exits := match arms with
    | #[(c, pat, says)] => if pat.contains ' ' then #[s!"(match r.1 with\n      | {pat} => {conj says}\n      | _ => False)"]
      else #[s!"r.1 = {relName ns c}"] ++ says
    | _ => #[s!"(match r.1 with\n{String.join (arms.toList.map fun (_, pat, says) => s!"      | {pat} => {conj says}\n")}\
        {"      | _ => False"})"]
  let post := assn (state ++ pins "r.2" ++ exits)
  let loc ← text σ
  let kind := if lt?.isSome then "a heap" else "a stack"
  let does := match pushes, m.rep.any (·.2 == -1) with
    | true, true => "pushes items on and pops items of" | true, false => "pushes items on" | _, _ => "pops the items of"
  let out := s!"/-- The invariant of `{name}`, a loop that {does} {kind} in `{← text m.held.base}`: what `{relName ns fn}` says of \
    its contents is `r0`. `s0` holds the locals at loop entry. -/\n\
    @[fsym_inv] def {name}.inv {binders}(s0 s : {loc}) : FAssn :=\n  {inv}\n\n\
    /-- The exit of `{name}`. -/\n\
    @[fsym_inv] def {name}.post {binders}(s0 : {loc}) (r : {← text m.ε} × {loc}) : FAssn :=\n  {post}\n\n\
    /-- The measure of `{name}`: {if m.index?.isSome then "the iterations left" else "the items that the structure holds"}. -/\n\
    @[fsym_inv] def {name}.meas {bodyBinders}(s : {loc}) : Nat :=\n  {meas}\n"
  -- (a store or a load at the first item goes through the array's own pointer)
  let first ← own.anyM fun (_, k) => return k.isConstOf ``Nat.zero || (← Swept.bvLit? k) == some 0
  let at_ := s!"(T := {← text T}) (p := {← text m.held.base})"
  let firsts := if lit?.isSome && first then #["regionLoadItem0", "regionStore0"].map (s!"_root_.Zig.FTotalTriple.{·} {at_}")
    else #[]
  let uses := m.uses.map (s!"_root_.{·}") ++ firsts
  let q (n : String) := s!"_root_.{ns}.{n}"
  let residuals ← stepResiduals ns s!"{m.deps}{out}\n\
    set_option fsym.report true in\n\
    set_option maxHeartbeats {Swept.stepHeartbeats} in\n\
    theorem {name}.step {binders}(s0 s : {loc}) :\n    \
      FTotalTriple ({q name}.inv {args}s0 s) ((@_root_.{m.body} {bodyArgs}).run s)\n      \
      (fun r => if {q (relName ns m.again)} r.1 then ⟪{q name}.meas {bodyArgs}r.2 < {q name}.meas {bodyArgs}s⟫ ⋆ \
        {q name}.inv {args}s0 r.2 else {q name}.post {args}s0 r) := by\n  \
      unfold {q name} {q name}.inv {q name}.post {q name}.meas\n  \
      fsym [{", ".intercalate uses.toList}]\n"
  if let some res := residuals[0]? then
    let part (k f : String) := ((res.getObjValD k).getObjValAs? String f).toOption.getD ""
    let goal := part "goal" "text"
    let goal := if goal.length ≤ Swept.maxGoal then goal else s!"{goal.take Swept.maxGoal}…"
    throwError "not kept by an iteration: `{goal}` ({part "origin" "reason"})"
  return { family := "contents", text := out, pruned := #[],
                credits := Json.mkObj [("none", "the contracts of the calls state no count of steps")],
                imports := #[`ZigLean.Sep.Inv.Contents] }

/-- The loop `body` (its parameters `xs`, its code `code`) with the exit test `again` as one that moves items, by the first
of the functions `fns` of a list with which its step checks; `none` if it pushes nothing and pops nothing. -/
def define (ns body again : Name) (xs : Array Expr) (code : Expr) (contracts : Array (Name × Name)) (fns : Array Name) :
    MetaM (Option LoopOut) := do
  let ty ← inferType code
  unless ty.isAppOfArity `Zig.MM 2 do return none
  let (σ, ε) := (ty.getArg! 0, ty.getArg! 1)
  let some structName := σ.constName? | return none
  let text := show' ns
  withLocalDeclD `s σ fun s => do
  let runs ← try Offer.steps #[] code { locals := s, anyCmd := true, loops := true } catch _ => return none
  if runs.size > Swept.maxPaths then return none
  let field := fieldAt structName
  let fields := getStructureFields (← getEnv) structName
  let fixed (e : Expr) : Bool := !e.hasExprMVar && !e.containsFVar s.fvarId!
  let words ← fields.filterM fun f => return (bitVecWidth? (← whnfR (← inferType (← field s f)))).isSome
  let mut (deps, repairs) := ("", #[])
  for (b, a) in ← loopApps code do
    let some (o, i) ← Heap.read ns b a contracts | return none
    deps := deps ++ o.text ++ "\n"
    repairs := repairs.push i
  let paths ← runs.filterMapM (afterRepairs? structName repairs)
  let some held ← paths.findSomeM? (held? structName words s fixed) | return none
  -- the functions of a list of the structure's items
  let typed ← fns.filterMapM fun f => do
    let T ← forallTelescope (← getConstInfo f).type fun ps _ => return (← inferType ps.back!).appArg!
    if T.hasFVar then return none
    let some d ← synthInstance? (← mkAppM `Zig.Enc #[T]) | return none
    return if (← Value.sizeOf T d) == held.size then some (f, T) else none
  if typed.isEmpty then return none
  -- (from here on the loop is the family's, and a reason is its reason)
  let repeats (r : Run) : MetaM Bool := return (← whnf (mkApp (.const again []) r.res)).isConstOf ``Bool.true
  let rep ← paths.filterM repeats
  let exits ← paths.filterM fun r => return !(← repeats r)
  if rep.isEmpty then throwError "no path repeats"
  let moves ← rep.mapM fun r => do
    let some d ← delta? r (← field s held.len) (← field r.locals held.len)
      | throwError "the length `{held.len}` of the structure is computed"
    unless d.natAbs ≤ 1 do throwError "an iteration changes the length `{held.len}` by {d}"
    return (r, d)
  let found ← rep.mapM (Swept.indexOf? structName s · held.len)
  let index? := match found[0]? with
    | some (some (j, i, n)) => if found.all (· == some (j, i, n)) && fixed n then some (j, n) else none
    | _ => none
  let m : Moves := { ns, body, again, xs, σ, ε, structName, s, held, rep := moves, exits, repairs, deps, index?,
                     input? := none, uses := ← (← Value.equations contracts).filterM fun rule => do
    forallTelescope (← getConstInfo rule).type fun _ ty => do
      let some (_, lhs, _) := ty.eq? | return false
      return (unlift lhs).getAppFn.constName?.any fun f => (code.find? (·.isConstOf f)).isSome }
  -- the other accesses: loads of the input's items at the index
  let mut input? : Option (Expr × Expr) := none
  for p in paths do
    for t in touches p do
      if (m.place? t.ptr).isSome then continue
      if t.store then throwError "a store to `{← text t.ptr}`, which is not in the structure"
      let some a := Value.access? t.ptr | throwError "a load from `{← text t.ptr}`, which is no item of an array"
      let some (j, _) := index? | throwError "an item of `{← text a.base}` is read, and no index goes through it"
      unless fixed a.base && a.k == (← field s j) do
        throwError "an item is read at another place than the index `{j}` of the iteration's start"
      if input?.any (· != (a.base, t.ty)) then throwError "items of two arrays are read"
      input? := some (a.base, t.ty)
  let m := { m with input? }
  let mut why : Array String := #[]
  for (f, T) in typed do
    let st ← saveState
    try return some (← output m T f)
    catch ex =>
      st.restore
      why := why.push s!"`{f.componentsRev.head!}`: {← reasonOf ex}"
  throwError "{"; ".intercalate why.toList}"

end Contents

/-- The loops that move items in and out of a structure (`Air2Lean/InvGenContents.lean`). -/
def contentsFamily : Family := fun ns body again contracts => do
  let fns ← contracts.filterMapM fun (f, rule) => do
    let info ← getConstInfo rule
    unless f == rule && info.isDefinition do return none
    forallTelescope info.type fun ps ty => do
      if ty.isProp || ty.isConstOf `Zig.FAssn then return none
      let some x := ps.back? | return none
      return if (← inferType x).isAppOfArity ``List 1 then some rule else none
  if fns.isEmpty then return none
  let some (.defnInfo d) := (← getEnv).find? body | return none
  lambdaTelescope (nameInsts 0 d.value) fun xs code => Contents.define ns body again xs code contracts fns

end Air2Lean.InvGen
