import Air2Lean.InvGenValue

/-!
# Loops that fold a value over the items they pass (P09, docs/invariant-synthesis.md)

A loop of the family goes through items and moves locals or cells by a value of themselves and of the items passed: a
checksum, a hash, a digest. It passes the items in one of two ways:

* an **index** goes up by 1 below a bound (`for (xs) |b| state.* = f(state.*, b)`);
* a **slice** in a local gets shorter by `c` items at its front (`while (next.len >= c) next = next[c..]`).

Each changed local and each written cell has a step `f u x`, its new value as a term over the number `u` of the iteration
(or the index), its value `x` before and the items: it is read off the body (`Air2Lean/InvGenValue.lean`), whatever
operations and calls it has. The invariant says `Folded f lo x₀ n x` (`ZigLean/Sep/Inv/Fold.lean`): `x` is `x₀` after the
steps `lo ≤ u < n`. A step that reads another changed value has that one's fold up to `u` in its place. What the fold
is, a client says of the function: `foldUp_items`, `foldUp_vectorFrom`. The generator knows no specification function,
and `fsym` checks the step.

The family is asked after the counted loops (`Air2Lean/InvGen.lean`), whose invariants are sums.
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Digest

open Offer (Run norm show' mentions)
open Value

/-- The least length that the test `t` with the outcome `o` leaves for the length `len`: `len ≥ m`. -/
def atLeast? (len t : Expr) (o : Bool) : MetaM (Option Nat) := do
  if t.isAppOfArity ``BEq.beq 4 || t.isAppOfArity ``bne 4 then
    let (a, b) := (t.getArg! 2, t.getArg! 3)
    let zero := (a == len && (← Swept.bvLit? b) == some 0) || (b == len && (← Swept.bvLit? a) == some 0)
    return if zero && t.isAppOf ``bne == o then some 1 else none
  unless t.getAppNumArgs == 4 && (t.getArg! 1).isConstOf ``Bool.false do return none
  -- (as `a ≤ b` or `a < b`)
  let (f, a, b) := (t.getAppFn.constName?, t.getArg! 2, t.getArg! 3)
  let some (strict, a, b) := (match f with
    | some `Zig.lt => some (true, a, b) | some `Zig.le => some (false, a, b)
    | some `Zig.gt => some (true, b, a) | some `Zig.ge => some (false, b, a) | _ => none) | return none
  -- (`¬ a < b` is `b ≤ a`)
  let (strict, a, b) := if o then (strict, a, b) else (!strict, b, a)
  unless b == len do return none
  return (← Swept.bvLit? a).map fun n => if strict then n + 1 else n

/-- A slice in a local that a repeating path shortens at its front. -/
structure Front where
  field : Name
  /-- The slice at the iteration's start, by its pointer and its length. -/
  ptr : Expr
  len : Expr
  /-- An item's stride, the items passed in an iteration, and the least length at which the loop repeats, with its
  test. -/
  stride : Nat
  items : Nat
  least : Nat
  test : Expr × Bool

/-- The slice that the repeating path `r` shortens. -/
def front? (structName : Name) (s : Expr) (r : Run) : MetaM (Option Front) := do
  let field (e : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (structName ++ f) []) e)
  (getStructureFields (← getEnv) structName).findSomeM? fun f => do
    let v ← field r.locals f
    unless v.isAppOfArity `Zig.Slice.mk 2 do return none
    let old ← field s f
    let (ptr, len) := (mkApp (.const `Zig.Slice.ptr []) old, mkApp (.const `Zig.Slice.len []) old)
    let some a := access? (v.getArg! 0) | return none
    let some c ← Swept.bvLit? a.k | return none
    unless a.base == ptr && c != 0 do return none
    let shorter ← r.ops.anyM fun (x, op, a, b) =>
      return x == v.getArg! 1 && op == `Zig.sub && a == len && (← Swept.bvLit? b) == some c
    unless shorter do return none
    for (t, o) in r.conds do
      if let some m ← atLeast? len t o then
        return some { field := f, ptr, len, stride := a.stride, items := c, least := m, test := (t, o) }
    return none

/-- A value that the loop folds: a local, or a cell. -/
structure Moved where
  /-- The local's name, or the cell's pointer with its alignment. -/
  place : Name ⊕ (Expr × Expr)
  ty : Expr
  /-- The value after the iteration. -/
  new : Expr

instance : Inhabited Moved := ⟨{ place := .inl default, ty := default, new := default }⟩

/-- The number of items of the first list literal in `e` (a table): its text needs so much depth to elaborate. -/
def tableLength (e : Expr) : Nat :=
  let rec items (e : Expr) (n : Nat) : Nat :=
    match e with
    | .app (.app (.app (.const ``List.cons _) _) _) tl => items tl (n + 1)
    | _ => n
  ((e.find? (·.isAppOfArity ``List.cons 3)).map (items · 0)).getD 0

/-- The definitions of the loop `body` (its parameters `xs`, its code `code`) with the exit test `again`, checked;
`none` if it folds no value over the items that it passes. `eqs`: the given equations. -/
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
  let index? ← Swept.indexOf? structName s r
  let front? ← if index?.isSome then pure none else front? structName s r
  let some position := index?.map (·.1) <|> front?.map (·.field) | return none
  let (r, used) ← evaluate ns eqs r
  if given && used.isEmpty then return none
  let fixed (e : Expr) : Bool := !e.hasExprMVar && !e.containsFVar s.fvarId!
  let fields := getStructureFields (← getEnv) structName
  let field (e : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (structName ++ f) []) e)
  let pinned ← fields.filterM fun f => (rep.push r ++ exits).allM fun p => return (← field p.locals f) == (← field s f)
  -- the folded values
  let mut folds : Array Moved := #[]
  for f in fields do
    if f == position || pinned.contains f then continue
    let old ← field s f
    folds := folds.push { place := .inl f, ty := ← inferType old, new := ← field r.locals f }
  for (T, al, p, v) in r.stores do
    unless fixed p do throwError "a store to `{← text p}`, which the loop computes"
    if (access? p).isSome then throwError "a store to `{← text p}`, an item of an array"
    if folds.any (·.place.getRight?.any (·.1 == p)) then
      throwError "two stores to `{← text p}` in an iteration"
    folds := folds.push { place := .inr (p, al), ty := T, new := v }
  if folds.isEmpty then return none
  -- (from here on the loop is the family's, and a reason is its reason)
  if rep.size > 1 then throwError "an iteration that folds its item in {rep.size} ways"
  for e in exits do
    let atTest := match front?, index? with
      | some w, _ => e.conds.contains (w.test.1, !w.test.2)
      | _, some (_, idx, _) => e.conds.any fun (c, o) => !o && c.isAppOfArity `Zig.lt 4 && c.getArg! 2 == idx
      | _, _ => false
    unless atTest do throwError "an exit before the last item (`break`, `return`): the items from `{position}` on are not folded"
  let some e := exits[0]? | throwError "a loop without an exit"
  if exits.any (·.res != e.res) || !fixed e.res then throwError "an exit with a value that is no constant"
  if let some (index, _, bound) := index? then
    unless fixed bound do throwError "the bound `{← text bound}` of the index `{index}` changes in the loop"
  let cell? (q : Expr) : Option Nat := folds.findIdx? fun f => f.place.getRight?.any (·.1 == q)
  -- the items of the slice that gets shorter: item `k` of the ones passed in the iteration
  let passed? (q : Expr) : MetaM (Option Nat) := do
    let some w := front? | return none
    if q == w.ptr then return some 0
    let some a := access? q | return none
    unless a.base == w.ptr do return none
    let some k ← Swept.bvLit? a.k | throwError "a load from `{← text q}`, which is not at a known item"
    unless w.stride != 0 && a.stride * k % w.stride == 0 do throwError "an item of `{← text w.ptr}` at a part of its size"
    return some (a.stride * k / w.stride)
  let mut item? : Option (Expr × Expr) := none
  for (_, T, _, al, q) in loadsOf r do
    unless (← passed? q).isSome do continue
    let (item, _) ← itemOf T
    unless (← sizeOf item (← synthInstance (← mkAppM `Zig.Enc #[item]))) == front?.elim 0 (·.stride) do
      throwError "items of `{← text q}` loaded as another type"
    if let some (item', al') := item? then
      unless item' == item && al' == al do throwError "`{← text q}` is read at two types"
    item? := some (item, al)
  -- what it only reads besides
  let others ← r.cmds.filterM fun (_, c) => do
    unless c.isAppOfArity `Zig.load 4 do return true
    return (cell? (c.getArg! 3)).isNone && (← passed? (c.getArg! 3)).isNone
  let r' := { r with cmds := others }
  let sources ← sourcesOf text r' fixed (fun _ => false) (arrayTypeOf r)
  if front?.isSome then
    if let some q := sources.find? (!·.cell) then
      throwError "an item of `{← text q.base}`, which is not the slice that gets shorter"
  -- the names
  let ghosts := (List.range folds.size).toArray.flatMap (fun j => #[s!"h{j}", s!"w{j}"]) ++
    (List.range (sources.size + 1)).toArray.flatMap (fun j => #[s!"b{j}", s!"v{j}"])
  for x in xs do
    let n := (← x.fvarId!.getDecl).userName
    if n.hasMacroScopes || reserved n || n == `x || ghosts.contains n.toString then throwError "a parameter named {n}"
  let named (l : String) (tys : Array Expr) : Array (Name × (Array Expr → MetaM Expr)) :=
    (tys.zipIdx).map fun (ty, j) => (Name.mkSimple s!"{l}{j}", fun _ => pure ty)
  let itemsTy ← match item? with
    | some (item, _) => pure #[← mkAppM ``List #[item]]
    | none => pure #[]
  withLocalDeclsD (named "v" (sources.map (·.ty) ++ itemsTy)) fun vs => do
  withLocalDeclsD (named "h" (folds.map (·.ty))) fun hs => do
  withLocalDeclsD ((folds.map (·.ty)).map fun ty => (`x, fun _ => pure ty)) fun news => do
  withLocalDeclD `u (.const ``Nat []) fun u => withLocalDeclD `s0 σ fun s0 => do
  let moving := (folds.zip news).filterMap fun (f, x) => f.place.getLeft?.map (·, x)
  let value (e : Expr) : MetaM Expr :=
    valueAt { run := r, s, s0, structName, pinned, moving, index? := index?.map fun (_, idx, _) => (idx, u), fixed, text,
              load := fun nat T q => do
      if let some j := cell? q then
        unless folds[j]!.ty == T do throwError "`{← text q}` is read and written at two types"
        return news[j]!
      if let some k ← passed? q then
        let c := (front?.map (·.items)).getD 1
        let at_ ← if c == 1 then pure u else mkAppM ``HMul.hMul #[mkNatLit c, u]
        let at_ ← if k == 0 then pure at_ else mkAppM ``HAdd.hAdd #[at_, mkNatLit k]
        return ← match (← itemOf T).2 with
          | some n => mkAppM `Zig.vectorFrom #[vs.back!, at_, n]
          | none => total text vs.back! at_ T
      let (base, at_) := match access? q with
        | some a => (a.base, some a)
        | none => (q, none)
      let some j := sources.findIdx? (·.base == base) | throwError "a load from `{← text q}`"
      match at_ with
        | some a => sources[j]!.read text vs[j]! a.stride (← nat a.k) T
        | none => return vs[j]! } 64 e
  -- the steps: one that reads another folded value has that one's fold in its place, so they are read in this order
  let lo ← match index? with
    | some (index, _, _) => mkAppM ``BitVec.toNat #[mkApp (.const (structName ++ index) []) s0]
    | none => pure (mkNatLit 0)
  let start (j : Nat) : Expr := match folds[j]!.place with
    | .inl f => mkApp (.const (structName ++ f) []) s0
    | .inr _ => hs[j]!
  -- (Lean writes a long list literal as nested `have`s of its parts)
  let bodies ← folds.mapM fun f => do
    Core.transform (← value f.new) (pre := fun
      | .letE _ _ v b _ => return .visit (b.instantiate1 v)
      | _ => return .continue)
  let mut steps : Array (Option Expr) := folds.map fun _ => none
  for _ in folds do
    for j in [0:folds.size] do
      if steps[j]!.isSome then continue
      let uses := (List.range folds.size).toArray.filter fun k => k != j && mentions news[k]! bodies[j]!
      unless uses.all (steps[·]!.isSome) do continue
      let upTo ← uses.mapM fun k => mkAppM `Zig.foldUp #[steps[k]!.get!, lo, u, start k]
      steps := steps.set! j (some (← mkLambdaFVars #[u, news[j]!] (bodies[j]!.replaceFVars (uses.map (news[·]!)) upTo)))
  let whats ← folds.mapM fun f => match f.place with
    | .inl f => return s!"`{f}`"
    | .inr (p, _) => return s!"`{← text p}`"
  if steps.any (·.isNone) then
    let open_ := (whats.zip steps).filterMap fun (w, st) => if st.isNone then some w else none
    throwError "{", ".intercalate open_.toList} are computed from each other"
  -- (a table is written out)
  let typedText (e : Expr) : MetaM String :=
    withOptions (fun o => pp.maxSteps.set (pp.deepTerms.set (pp.numericTypes.set o true) true) 1000000) (text e)
  let stepTexts ← steps.mapM fun st => typedText st.get!
  -- the text of the definitions
  let mut binders := ""
  let mut args := ""
  for x in xs do
    let n ← x.fvarId!.getUserName
    binders := s!"{binders}({n} : {← text (← inferType x)}) "
    args := s!"{args}{n} "
  let mut hidden := ""
  let mut facts : Array String := #[]
  let mut atoms : Array String := #[]
  for (f, j) in folds.zipIdx do
    let .inr (p, al) := f.place | continue
    let ty ← text f.ty
    binders := s!"{binders}(h{j} : {ty}) "
    args := s!"{args}h{j} "
    hidden := s!"{hidden}FAssn.ex fun w{j} : {ty} =>\n  "
    -- (at the store's alignment: a store leaves the cell at it)
    atoms := atoms.push s!"up (pts {paren (← text p)} {← text al} w{j})"
  -- where the loop is: the index's range, or what is left of the slice
  let len ← match index? with
    | some (_, _, bound) => match ← Swept.bvLit? bound with
      | some n => pure (toString n)
      | none => text (← mkAppM ``BitVec.toNat #[bound])
    | none => pure s!"s0.{position}.len.toNat"
  let scale (k : Expr) : MetaM (Option Nat) := match index? with
    | some (_, idx, _) => scaleOf r idx k
    | none => return none
  let owned ← sourceText text sources r' scale len
  binders := binders ++ owned.binders
  args := args ++ owned.args
  facts := facts ++ owned.facts
  atoms := atoms ++ owned.atoms
  let gone (l : String) := s!"{len} - {l}.{position}.len.toNat"
  let count (l : String) : String := match front? with
    | some w => if w.items == 1 then paren (gone l) else s!"(({gone l}) / {w.items})"
    | none => s!"{l}.{position}.toNat"
  let place (l : String) : Array String := match front? with
    | some w => #[s!"{l}.{position}.len.toNat ≤ {len}"] ++
      (if w.items == 1 then #[] else #[s!"({gone l}) % {w.items} = 0"]) ++
      #[s!"{l}.{position}.ptr.block = s0.{position}.ptr.block",
        s!"{l}.{position}.ptr.off = s0.{position}.ptr.off + (({if w.stride == 1 then gone l else s!"{w.stride} * ({gone l})"} : Nat) : Int)"]
    | none => #[s!"s0.{position}.toNat ≤ {l}.{position}.toNat", s!"{l}.{position}.toNat ≤ {len}"]
  if item?.isSome then
    let j := sources.size
    binders := s!"{binders}(v{j} : {← text itemsTy[0]!}) "
    args := s!"{args}v{j} "
    facts := facts.push s!"{len} ≤ v{j}.length"
    atoms := atoms.push s!"up (arr s0.{position}.ptr v{j})"
  -- (an index checked against another length than the loop's bound)
  if let some (_, idx, bound) := index? then
    for (i, n) in r.bounds do
      if i == idx && n != bound && fixed n && (← Swept.bvLit? n).isNone then
        let φ := s!"{len} ≤ {← text (← mkAppM ``BitVec.toNat #[n])}"
        unless facts.contains φ do facts := facts.push φ
  let loT := if index?.isSome then s!"s0.{position}.toNat" else "0"
  let state (l n : String) : Array String := (folds.zipIdx).map fun (f, j) =>
    let (old, new) := match f.place with
      | .inl f => (s!"s0.{f}", s!"{l}.{f}")
      | .inr _ => (s!"h{j}", s!"w{j}")
    s!"Folded ({stepTexts[j]!}) {loT} {old} {n} {new}"
  let exitPlace := match front? with
    | some w => #[s!"r.2.{position}.len.toNat < {w.least}"] ++ place "r.2"
    | none => #[s!"r.2.{position}.toNat = {len}"]
  let says := ", ".intercalate whats.toList
  some <$> Swept.output ns body again {
    xs, σ, ε, structName, conc, total := !conc, index := position, exit := e.res, len, rep, exits, s, tick := r.tick,
    exitPlace, meas := if front?.isSome then s!"s.{position}.len.toNat" else s!"{len} - s.{position}.toNat",
    said := folds.filterMap (·.place.getLeft?),
    binders, tbinders := binders, args, items := "", family := "digest", mode := "unmetered",
    says := s!"a loop that folds {says} over the items that `{position}` passes", hidden, given := facts,
    place := place "s" ++ state "s" (count "s"), sweep := atoms,
    left := hidden, kept := facts ++ state "r.2" (if index?.isSome then paren len else count "r.2"), swept := atoms,
    exitSays := "the items passed are folded", frameText := #[], hyps := "",
    uses := used.map fun n => s!"_root_.{n}", depth := 32 * (steps.map fun st => tableLength st.get!).foldl max 0,
    fails := "an iteration does not fold the step", imports := #[`ZigLean.Sep.Inv.Fill] }

end Digest

/-- The loops that fold a value over the items they pass (`Air2Lean/InvGenDigest.lean`). -/
def digestFamily : Family := fun ns body again contracts => do
  let some (.defnInfo d) := (← getEnv).find? body | return none
  lambdaTelescope (nameInsts 0 d.value) fun xs code => do
    Digest.define ns body again xs code (← Value.equations contracts) (!contracts.isEmpty)

end Air2Lean.InvGen
