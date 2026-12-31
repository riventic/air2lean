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

The value of an operation that may fail (a checked product, a flagged float operation) comes from a given equation, whose
premises the generator cannot show: its check of the step assumes them at the locals of the iteration, the invariant's doc
comment lists them, and the walk of a client has to show them. With the rule of a load from a region of bytes given
(`Value.isRegionLoad`), the arrays that the loop only reads are owned as regions with known first items.

The family is asked after the counted loops (`Air2Lean/InvGen.lean`), whose invariants are sums.
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Digest

open Offer (Run norm show' mentions)
open Value

/-- The unsigned comparison `t` with the outcome `o` as `a < b` (`true`) or `a ≤ b`. -/
def order? (t : Expr) (o : Bool) : Option (Bool × Expr × Expr) := do
  guard (t.getAppNumArgs == 4 && (t.getArg! 1).isConstOf ``Bool.false)
  let (a, b) := (t.getArg! 2, t.getArg! 3)
  let (strict, a, b) ← match t.getAppFn.constName? with
    | some `Zig.lt => some (true, a, b) | some `Zig.le => some (false, a, b)
    | some `Zig.gt => some (true, b, a) | some `Zig.ge => some (false, b, a) | _ => none
  -- (`¬ a < b` is `b ≤ a`)
  return if o then (strict, a, b) else (!strict, b, a)

/-- The least length that the test `t` with the outcome `o` leaves for the length `len`: `len ≥ m`. -/
def atLeast? (len t : Expr) (o : Bool) : MetaM (Option Nat) := do
  if t.isAppOfArity ``BEq.beq 4 || t.isAppOfArity ``bne 4 then
    let (a, b) := (t.getArg! 2, t.getArg! 3)
    let zero := (a == len && (← Swept.bvLit? b) == some 0) || (b == len && (← Swept.bvLit? a) == some 0)
    return if zero && t.isAppOf ``bne == o then some 1 else none
  let some (strict, a, b) := order? t o | return none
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

/-- Where the item is that an iteration stores into a region of bytes: at `c * i` bytes for the index `i`, or at
`stride * (a - i)`. -/
inductive Way where
  | up (c : Nat)
  | down (a : Expr)

/-- Where the loop keeps a value that it folds. -/
inductive Place where
  | loc (field : Name)
  | cell (ptr al : Expr)
  /-- The bytes at `base`, into which an iteration stores an item of `size` bytes, of the type `item`, at the index `k` by
  strides of `stride` bytes. -/
  | bytes (base al item : Expr) (size stride : Nat) (k : Expr) (way : Way)

def Place.loc? : Place → Option Name
  | .loc f => some f
  | _ => none

/-- The pointer of a cell, or of the bytes. -/
def Place.ptr? : Place → Option Expr
  | .loc _ => none
  | .cell p _ | .bytes p .. => some p

def Place.isCell : Place → Bool
  | .cell .. => true
  | _ => false

/-- A value that the loop folds. -/
structure Moved where
  place : Place
  ty : Expr
  /-- The value after the iteration; of bytes, the value of the stored item. -/
  new : Expr

instance : Inhabited Moved := ⟨{ place := .loc default, ty := default, new := default }⟩

/-- The number of items of the first list literal in `e` (a table): its text needs so much depth to elaborate. -/
def tableLength (e : Expr) : Nat :=
  let rec items (e : Expr) (n : Nat) : Nat :=
    match e with
    | .app (.app (.app (.const ``List.cons _) _) _) tl => items tl (n + 1)
    | _ => n
  ((e.find? (·.isAppOfArity ``List.cons 3)).map (items · 0)).getD 0

/-- The definitions of the loop `body` (its parameters `xs`, its code `code`) with the exit test `again`, checked;
`none` if it folds no value over the items that it passes. `eqs`: the given equations. `regions`: a rule of a load from a
region of bytes is given (`Value.isRegionLoad`). -/
def define (ns body again : Name) (xs : Array Expr) (code : Expr) (eqs : Array Name) (given regions : Bool) :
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
  let (r, used, premises) ← evaluateGiven ns eqs r
  let regions := regions && (loadsOf r).any fun (_, _, _, _, q) => (access? q).isSome
  if given && used.isEmpty && !regions then return none
  let fixed (e : Expr) : Bool := !e.hasExprMVar && !e.containsFVar s.fvarId!
  let fields := getStructureFields (← getEnv) structName
  let field (e : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (structName ++ f) []) e)
  let pinned ← fields.filterM fun f => (rep.push r ++ exits).allM fun p => return (← field p.locals f) == (← field s f)
  -- the folded values
  let mut folds : Array Moved := #[]
  for f in fields do
    if f == position || pinned.contains f then continue
    let old ← field s f
    folds := folds.push { place := .loc f, ty := ← inferType old, new := ← field r.locals f }
  for (T, al, p, v) in r.stores do
    let (at_, ty) ← match access? p with
      | none => pure (Place.cell p al, T)
      | some a =>
        let some (_, idx, _) := index? | throwError "a store to `{← text p}`, an item of an array"
        let size ← sizeOf T (← synthInstance (← mkAppM `Zig.Enc #[T]))
        let way ← if let some c ← scaleOf r idx a.k then
            unless size ≤ c * a.stride do throwError "a store to `{← text p}`, which overlaps the next one"
            pure (Way.up (c * a.stride))
          else if let some (_, _, top, _) := r.ops.find? (fun (x, op, _, b) => x == a.k && op == `Zig.sub && b == idx) then
            unless size ≤ a.stride do throwError "a store to `{← text p}`, which overlaps the next one"
            pure (Way.down top)
          else throwError "a store to `{← text p}`, at no place that goes up or down with the index"
        pure (Place.bytes a.base al T size a.stride a.k way, ← mkAppM ``Array #[.const `Zig.Byte []])
    let ptr := (access? p).elim p (·.base)
    unless fixed ptr do throwError "a store to `{← text p}`, which the loop computes"
    if folds.any (·.place.ptr? == some ptr) then throwError "two stores to `{← text ptr}` in an iteration"
    folds := folds.push { place := at_, ty, new := v }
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
  let cell? (q : Expr) : Option Nat := folds.findIdx? fun f => f.place.isCell && f.place.ptr? == some q
  let written (q : Expr) : Bool := folds.any fun f => !f.place.isCell && f.place.ptr? == some q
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
  if regions && front?.isSome then throwError "the items of a slice that gets shorter, owned as a region of bytes"
  let sources ← sourcesOf text r' fixed written (arrayTypeOf r) regions
  if front?.isSome then
    if let some q := sources.find? (!·.cell) then
      throwError "an item of `{← text q.base}`, which is not the slice that gets shorter"
  -- the names
  let ghosts := (List.range folds.size).toArray.flatMap (fun j => #[s!"A{j}", s!"S{j}", s!"K{j}", s!"h{j}", s!"w{j}"]) ++
    (List.range (sources.size + 1)).toArray.flatMap (fun j => #[s!"b{j}", s!"v{j}"]) ++
    (if regions then (List.range sources.size).toArray.flatMap (fun j => #[s!"B{j}", s!"Z{j}", s!"L{j}", s!"c{j}"]) else #[]) ++
    (Array.range premises.size).map (s!"hp{·}")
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
  let moving := (folds.zip news).filterMap fun (f, x) => f.place.loc?.map (·, x)
  let rd : Reader := { run := r, s, s0, structName, pinned, moving, fixed, text,
                       index? := index?.map fun (_, idx, _) => (idx, u), load := fun nat T q => do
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
      if written base then throwError "an item of `{← text base}`, into which the loop stores, is read"
      let some j := sources.findIdx? (·.base == base) | throwError "a load from `{← text q}`"
      match at_ with
        | some a => sources[j]!.read text vs[j]! a.stride (← nat a.k) T
        | none => return vs[j]! }
  -- the steps: one that reads another folded value has that one's fold in its place, so they are read in this order
  let lo ← match index? with
    | some (index, _, _) => mkAppM ``BitVec.toNat #[mkApp (.const (structName ++ index) []) s0]
    | none => pure (mkNatLit 0)
  let start (j : Nat) : Expr := match folds[j]!.place with
    | .loc f => mkApp (.const (structName ++ f) []) s0
    | _ => hs[j]!
  let times (c : Nat) (k : Expr) : MetaM Expr := if c == 1 then pure k else mkAppM ``HMul.hMul #[mkNatLit c, k]
  -- (Lean writes a long list literal as nested `have`s of its parts)
  let bodies ← (folds.zip news).mapM fun (f, x) => do
    let v ← Core.transform (← valueAt rd 64 f.new) (pre := fun
      | .letE _ _ v b _ => return .visit (b.instantiate1 v)
      | _ => return .continue)
    let .bytes _ _ _ _ stride k _ := f.place | return v
    mkAppM `Zig.writeBytes #[x, ← times stride (← natAt rd 64 16 k), ← mkAppM `Zig.Enc.encode #[v]]
  let mut steps : Array (Option Expr) := folds.map fun _ => none
  for _ in folds do
    for j in [0:folds.size] do
      if steps[j]!.isSome then continue
      let uses := (List.range folds.size).toArray.filter fun k => k != j && mentions news[k]! bodies[j]!
      unless uses.all (steps[·]!.isSome) do continue
      let upTo ← uses.mapM fun k => mkAppM `Zig.foldUp #[steps[k]!.get!, lo, u, start k]
      steps := steps.set! j (some (← mkLambdaFVars #[u, news[j]!] (bodies[j]!.replaceFVars (uses.map (news[·]!)) upTo)))
  let whats ← folds.mapM fun f => match f.place with
    | .loc f => return s!"`{f}`"
    | .cell p _ | .bytes p .. => return s!"`{← text p}`"
  if steps.any (·.isNone) then
    let open_ := (whats.zip steps).filterMap fun (w, st) => if st.isNone then some w else none
    throwError "{", ".intercalate open_.toList} are computed from each other"
  -- (a table is written out)
  let typedText (e : Expr) : MetaM String :=
    withOptions (fun o => pp.maxSteps.set (pp.deepTerms.set (pp.numericTypes.set o true) true) 1000000) (text e)
  let stepTexts ← steps.mapM fun st => typedText st.get!
  -- the premises of the equations, at every iteration (a closed one is the walk's)
  let premises ← (premises.filter fun φ => φ.hasExprMVar || φ.hasFVar).mapM fun φ => do
    Core.transform (← valueAt rd 64 φ) (post := fun e => do
      -- (the number of the iteration, as a word: it is below the bound, a word)
      if e.isAppOfArity ``BitVec.toNat 2 && e.appArg!.isAppOfArity ``BitVec.ofNat 2 && e.appArg!.appArg! == u then
        return .done u
      return .continue)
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
  -- where the loop is: the index's range, or what is left of the slice
  let len ← match index? with
    | some (_, _, bound) => match ← Swept.bvLit? bound with
      | some n => pure (toString n)
      | none => text (← mkAppM ``BitVec.toNat #[bound])
    | none => pure s!"s0.{position}.len.toNat"
  let mut first := ""
  for (f, j) in folds.zipIdx do
    if f.place matches .loc _ then continue
    let ty ← text f.ty
    hidden := s!"{hidden}FAssn.ex fun w{j} : {ty} =>\n  "
    match f.place with
    | .loc _ => pure ()
    | .cell p al =>
      binders := s!"{binders}(h{j} : {ty}) "
      args := s!"{args}h{j} "
      -- (at the store's alignment: a store leaves the cell at it)
      atoms := atoms.push s!"up (pts {paren (← text p)} {← text al} w{j})"
    | .bytes base al item size stride k way =>
      binders := s!"{binders}(A{j} S{j} : Nat) (K{j} : BlockKind) (h{j} : {ty}) "
      args := s!"{args}A{j} S{j} K{j} h{j} "
      atoms := atoms.push s!"up (regionIn {paren (← text base)} A{j} S{j} K{j} {paren (← text al)} w{j})"
      facts := facts.push s!"w{j}.size = h{j}.size"
      -- (a store of a whole array: its encoding is lawful, but by no instance)
      let T ← whnfR item
      if T.isAppOfArity ``Vector 2 then
        first := s!"{first}have := _root_.Zig.lawfulEnc_vector (α := {← text (T.getArg! 0)}) {← text (T.getArg! 1)}\n  "
      match way with
      | .up c => facts := facts.push s!"{if c == 1 then "" else s!"{c} * "}{len} ≤ h{j}.size"
      | .down top =>
        -- (the first iteration stores the item at the greatest place; without an iteration there is none)
        let n ← natAt rd 64 16 top
        if n.containsFVar u.fvarId! || news.any (fun x => n.containsFVar x.fvarId!) then
          throwError "a store at a distance from `{← text n}`, which the loop changes"
        let last := s!"{← text n} - s0.{position}.toNat"
        let runs := s!"s0.{position}.toNat < {len} → "
        let lit? ← Swept.bvLit? top
        -- (literal bounds that hold say nothing)
        unless len.toNat?.any fun l => lit?.any (l ≤ · + 1) do facts := facts.push s!"{len} ≤ {← text n} + 1"
        facts := facts.push s!"({runs}{if stride == 1 then last else s!"{stride} * ({last})"} + {size} ≤ h{j}.size)"
        for (i, bound) in r.bounds do
          unless i == k && fixed bound do continue
          if (← Swept.bvLit? bound).any fun b => lit?.any (· < b) then continue
          facts := facts.push s!"({runs}{last} < {← text (← natAt rd 64 16 bound)})"
  let scale (k : Expr) : MetaM (Option Nat) := match index? with
    | some (_, idx, _) => scaleOf r idx k
    | none => return none
  let owned ← sourceText text sources r' scale len
  binders := binders ++ owned.binders
  args := args ++ owned.args
  facts := facts ++ owned.facts
  atoms := atoms ++ owned.atoms
  -- (the iteration goes from a struct's pointer to its field, and no atom says that the first one is a place)
  for p in folds.filterMap (·.place.ptr?) ++ sources.map (·.base) do
    unless p.isAppOfArity `Zig.Ptr.add 2 do continue
    let φ := s!"0 ≤ {← text (mkApp (.const `Zig.Ptr.off []) p.appFn!.appArg!)}"
    unless facts.contains φ do facts := facts.push φ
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
      | .loc f => (s!"s0.{f}", s!"{l}.{f}")
      | _ => (s!"h{j}", s!"w{j}")
    s!"Folded ({stepTexts[j]!}) {loT} {old} {n} {new}"
  -- the premises at the locals `s` of an iteration; a cell that one names has any value that is the fold up to there
  let at_ ← match front?, index? with
    | some w, _ =>
      let len (l : Expr) := mkAppM ``BitVec.toNat #[mkApp (.const `Zig.Slice.len []) (mkApp (.const (structName ++ w.field) []) l)]
      let gone ← mkAppM ``HSub.hSub #[← len s0, ← len s]
      if w.items == 1 then pure gone else mkAppM ``HDiv.hDiv #[gone, mkNatLit w.items]
    | _, some (index, _, _) => mkAppM ``BitVec.toNat #[mkApp (.const (structName ++ index) []) s]
    | _, _ => pure u
  let owed ← withLocalDeclsD (named "w" (folds.map (·.ty))) fun cells => premises.mapM fun φ => do
    let hidden := (List.range folds.size).toArray.filter fun j => folds[j]!.place.loc?.isNone && mentions news[j]! φ
    let vals := (folds.zip cells).map fun (f, w) => match f.place with
      | .loc f => mkApp (.const (structName ++ f) []) s
      | _ => w
    let folded := (state "s" (count "s")).zipIdx.filterMap fun (t, j) => if hidden.contains j then some s!"{t} → " else none
    let any ← hidden.mapM fun j => return s!"∀ w{j} : {← text folds[j]!.ty}, "
    return s!"{String.join any.toList}{String.join folded.toList}{← typedText ((φ.replaceFVar u at_).replaceFVars news vals)}"
  let exitPlace := match front? with
    | some w => #[s!"r.2.{position}.len.toNat < {w.least}"] ++ place "r.2"
    | none => #[s!"r.2.{position}.toNat = {len}"]
  let says := ", ".intercalate whats.toList
  some <$> Swept.output ns body again {
    xs, σ, ε, structName, conc, total := !conc, index := position, exit := e.res, len, rep, exits, s, tick := r.tick,
    exitPlace, meas := if front?.isSome then s!"s.{position}.len.toNat" else s!"{len} - s.{position}.toNat",
    said := folds.filterMap (·.place.loc?), first,
    binders, tbinders := binders, args, items := "", family := "digest", mode := "unmetered",
    says := s!"a loop that folds {says} over the items that `{position}` passes", hidden, given := facts,
    place := place "s" ++ state "s" (count "s"), sweep := atoms,
    left := hidden, kept := facts ++ state "r.2" (if index?.isSome then paren len else count "r.2"), swept := atoms,
    exitSays := "the items passed are folded", frameText := #[], hyps := "", owed,
    uses := used.map (s!"_root_.{·}"), depth := 32 * (steps.map fun st => tableLength st.get!).foldl max 0,
    fails := "an iteration does not fold the step", imports := #[`ZigLean.Sep.Inv.Fill] }

end Digest

/-- The loops that fold a value over the items they pass (`Air2Lean/InvGenDigest.lean`). -/
def digestFamily : Family := fun ns body again contracts => do
  let some (.defnInfo d) := (← getEnv).find? body | return none
  lambdaTelescope (nameInsts 0 d.value) fun xs code => do
    let regions ← contracts.anyM fun (f, rule) => if f == rule then Value.isRegionLoad rule else return false
    Digest.define ns body again xs code (← Value.equations contracts) (!contracts.isEmpty) regions

end Air2Lean.InvGen
