import Air2Lean.InvGenOffer

/-!
# The item-swap family of the invariant generator (P09, docs/invariant-synthesis.md)

A loop of the family reverses a range of a slice in place: a local `i` goes up by 1, a local `j` goes down by 1,
and each iteration below the test `i < j` swaps the items `i` and `j`. The generated invariant owns the slice's
items as the library's closed form `Zig.arrFlip` over the entry items (`ZigLean/Sep/Inv/ArrFlip.lean`); its
updates close the step (`arrFlip_upd`, `arrFlip_back_upd`) and turn a client's exit into the reversed list
(`arrFlip_reverse_upd`).

The body is run on expressions (`Offer.steps`, with every command that it does not know opaque: a load's result is
an unknown). A loop is of the family's kind if its one repeating path stores the items of two cells of one slice
in each other's cell; what else it does is refused with the reason.
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Swap

open Offer (Run norm)

/-- The cell `p.ptr.elem size k` of a slice: the slice and the index. -/
def cell? (e : Expr) : Option (Expr × Expr) := do
  guard (e.isAppOfArity `Zig.Ptr.elem 3)
  let p := e.getArg! 0
  guard (p.isAppOfArity `Zig.Slice.ptr 1)
  return (p.appArg!, e.appArg!)

/-- The pointer that the path read the value `v` from. -/
def loadedFrom? (r : Run) (v : Expr) : Option Expr := do
  let (_, c) ← r.cmds.find? (·.1 == v)
  guard (c.isAppOf `Zig.load)
  return c.appArg!

/-- The operands `a < b` of the test `t`. -/
def less? (t : Expr) : Option (Expr × Expr) := do
  guard (t.getAppNumArgs == 4 && (t.getArg! 1).isConstOf ``Bool.false)
  if t.isAppOf `Zig.lt then return (t.getArg! 2, t.getArg! 3)
  guard (t.isAppOf `Zig.gt)
  return (t.getArg! 3, t.getArg! 2)

/-- The candidate of the loop `body` with the exit test `again`, or `none` for a loop that swaps no items. -/
def read (ns body again : Name) : MetaM (Option Cand) := do
  let some (.defnInfo d) := (← getEnv).find? body | return none
  lambdaTelescope (nameInsts 0 d.value) fun xs code => do
  let declTy ← instantiateForall d.type xs
  unless declTy.isAppOfArity `Zig.MM 2 do return none
  let (σ, ε) := (declTy.getArg! 0, declTy.getArg! 1)
  let some structName := σ.constName? | return none
  let fields := getStructureFields (← getEnv) structName
  withLocalDeclD `s σ fun s => do
  let some runs ← try some <$> Offer.steps #[] code { locals := s, anyCmd := true } catch _ => pure none
    | return none
  let #[r] ← runs.filterM fun r => return (← whnf (mkApp (.const again []) r.res)).isConstOf ``Bool.true
    | return none
  let #[(T, _, p, v), (_, _, q, w)] := r.stores | return none
  let (some (a, i), some (b, j)) := (cell? p, cell? q) | return none
  let some k := xs.idxOf? a | return none
  unless a == b && loadedFrom? r v == some q && loadedFrom? r w == some p do return none
  -- The loop swaps items: the two counters, each a local that the path moves by 1.
  let field (at_ : Expr) (f : Name) : MetaM Expr := norm (mkApp (.const (structName ++ f) []) at_)
  let localOf (e : Expr) : MetaM Name := do
    let some f ← fields.findM? fun f => return (← field s f) == e
      | throwError "a swap of the items `{← ppLine i}` and `{← ppLine j}`, whose indices are not two locals"
    return f
  let (f, g) := (← localOf i, ← localOf j)
  let moves (h op : Name) : MetaM Bool := do
    let v ← field r.locals h
    let some (_, o, c, n) := r.ops.find? (·.1 == v) | return false
    return o == op && c == (← field s h) && (← getBitVecValue? n).any (·.2.toNat == 1)
  let (x, y) ←
    if (← moves f `Zig.add) && (← moves g `Zig.sub) then pure (f, g)
    else if (← moves g `Zig.add) && (← moves f `Zig.sub) then pure (g, f)
    else throwError "a swap of the items `{f}` and `{g}`, where not one local goes up by 1 and the other down by 1"
  -- the test, and the one way out: a failed test, with nothing changed
  let isTest (t : Expr) : MetaM Bool := do
    let some (l, h) := less? t | return false
    return l == (← field s x) && h == (← field s y)
  let some (test, true) := r.conds[0]? | throwError "an iteration that swaps items without a test"
  unless ← isTest test do throwError "a swap of items under another test than `{x} < {y}`: `{← ppLine test}`"
  let exits := runs.filter (·.res != r.res)
  for e in exits do
    unless e.conds == #[(test, false)] && e.locals == s && e.stores.isEmpty do
      throwError "a loop that swaps items with another exit than by its test"
  for h in fields do
    unless h == x || h == y || (← field r.locals h) == (← field s h) do
      throwError "a loop that swaps items and changes the local `{h}` too"
  let mut binders := ""
  let mut args := ""
  let list := s!"a{k}"
  for x in xs do
    let decl ← x.fvarId!.getDecl
    let n := decl.userName
    if n.hasMacroScopes || reserved n || n.toString == list then throwError "a parameter named {n}"
    binders := binders ++ s!"({n} : {← ppLine decl.type}) "
    args := args ++ s!"{n} "
  let slice ← ppLine a
  let loc ← ppLine σ
  let at_ (sv : String) (f : Name) := s!"{sv}.{f}.toNat"
  let (X, Y, X0, Y0) := (at_ "s" x, at_ "s" y, at_ "s0" x, at_ "s0" y)
  let pinned (sv : String) := (fields.filter fun h => h != x && h != y).map fun h => s!"{sv}.{h} = s0.{h}"
  let sum (sv : String) := s!"{at_ sv x} + {at_ sv y} = {X0} + {Y0}"
  let items (sv : String) := Owned.atom s!"up (arr {slice}.ptr (arrFlip {list} {X0} {Y0} {at_ sv x}))"
  let facts := pinned "s" ++ #[s!"{X0} ≤ {X}", sum "s", s!"{Y0} < {list}.length", s!"{list}.length = {slice}.len.toNat"]
  let label ← exits.mapM fun e => return s!"r.1 = {← Offer.show' ns e.res}"
  let owned (sv : String) := #[items sv] ++ if r.tick then #[.plain] else #[]
  let name := relName ns body
  return some {
    name, again := relName ns again, binders, tbinders := binders, args, run := s!"@_root_.{body} {args}",
    loc, entry := s!"({list} : List {paren (← ppLine T)}) ", vargs := s!"{list} ", measEntry := "", measArgs := "",
    facts := facts.map ({ text := · }), owned := owned "s", postOwned? := some (owned "r.2"),
    meas := s!"{Y} + 1 - {X}", exit := ← ppLine ε,
    postFacts := #[" ∨ ".intercalate label.toList] ++ pinned "r.2" ++ #[s!"¬ {at_ "r.2" x} < {at_ "r.2" y}", sum "r.2"],
    postCells := #[], fsymArgs := if f == x then " [Zig.arrFlip_upd]" else " [Zig.arrFlip_back_upd]",
    imports := #[`ZigLean.Sep.Inv.ArrFlip], fam? := some "swap",
    doc := s!"/-- The invariant of `{name}`, which swaps items from both ends of a range: `{x}` goes up and `{y}` \
      down by 1\nwhile `{x} < {y}`, and each iteration swaps the items `{x}` and `{y}` of `{slice}`.\n\
      `s0` holds the locals and `{list}` the items at loop entry; `arrFlip` is the items after the swaps so far. -/\n" }

end Swap

/-- The item-swap family (`Air2Lean/InvGenSwap.lean`): a loop that reverses a range of a slice in place. -/
def swapFamily : Family := fun ns body again contracts => do
  unless contracts.isEmpty && (← groupOf? body).isNone do return none
  (← Swap.read ns body again).mapM (finish ns)

end Air2Lean.InvGen
