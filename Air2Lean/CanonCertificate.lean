import Air2Lean.CanonBoolOps
import Air2Lean.CanonChain
import Air2Lean.CanonDebug
import Air2Lean.CanonDupCheck
import Air2Lean.CanonLanes
import Air2Lean.CanonSem
import Air2Lean.RenumberProgram
import Air2Lean.SemCheck
import Air2Lean.SemCopies
import Air2Lean.SemDrop
import Air2Lean.SemSink
import Air2Lean.Memory

/-!
Native evidence for the final debug-definition-ID mapping and for `renumber`. The generic kernel
theorems live in `CanonSem` and `Renumber`; these checks bind actual normalized snapshots to
them under TRU-02. A successful native comparison is not a kernel proof of Raw or normalization.
-/

namespace Air2Lean.CanonCertificate

-- Derive a complete structural comparison, including every operation and Func field.
-- These instances are local implementation details, not imported typeclass defaults
-- (`Global`'s derived `BEq` is the default one, from `Air/Op.lean`).
deriving instance BEq for Op, SwitchCase, Inst, Func
attribute [-instance] instBEqOp instBEqSwitchCase instBEqInst instBEqFunc
attribute [local instance] instBEqOp instBEqSwitchCase instBEqInst instBEqFunc

/-- Complete structural native comparison, without exporting a default Func instance. -/
def sameFunction (before after : Func) : Bool := before == after

/-- Every actual after-function must equal the complete before-function with only debug
definition IDs mapped by the actual offset. This is native binding evidence under TRU-02.
It does not establish that either function has a non-stuck execution in Sem's fragment. -/
def checkBindings (snapshots : Array (Nat × Func × Func)) : Except String Bool := do
  let mut changed := false
  for (offset, before, after) in snapshots do
    let mapped := { before with body := DebugIds.mapDebugArray (fun id => id - offset) before.body }
    unless sameFunction mapped after do
      throw s!"{after.name}: normalized debug-ID snapshots do not match the actual Raw renumber offset"
    changed := changed || !(sameFunction before after)
  return changed

/-- `renumber`'s renaming: each instruction ID of `pre` with the ID at the same place of
`canonical` (`Func.allInsts` visits both bodies in the same order). -/
def renumberPairs (pre canonical : Func) : List (InstId × InstId) :=
  (pre.allInsts.toList.map (·.id)).zip (canonical.allInsts.toList.map (·.id))

/-- Native binding evidence for `Renumber.execFunc_rename` under TRU-02: `canonical` is the
complete `pre` with its instruction IDs renamed by `Renumber.zipRen` of the pairs, and no two
pairs share a target, so that renaming is injective (`Renumber.zipRen_inj`). -/
def renumberBound (pre canonical : Func) : Bool :=
  let pairs := renumberPairs pre canonical
  decide (pairs.map (·.2)).Nodup &&
    sameFunction (Renumber.renFunc (Renumber.zipRen pairs) pre) canonical

/-- The IDs of the instructions of `pre` that `post` does not have. -/
def droppedIds (pre post : Func) : List InstId :=
  let kept : Std.HashSet InstId := post.allInsts.foldl (fun s i => s.insert i.id) {}
  (pre.allInsts.toList.map (·.id)).filter (!kept.contains ·)

/-- The instructions of `pre` that `post` lacks and that go with a value (`Drop.Fold`):

* folded with their `load`: the first `load` of one is an item read in `post`, of a slice
  (`true`) or through a pointer (`false`);
* alone: any other instruction that makes a pointer (`Sem.makesPtr`). -/
def foldedIds (pre post : Func) (gone : List InstId) : Std.HashMap InstId Drop.Fold :=
  let loadOf : Std.HashMap InstId InstId := pre.allInsts.foldl (fun m j => match j.op with
    | .load (.inst y) => m.insertIfNew y j.id
    | _ => m) {}
  let reads : Std.HashMap InstId Bool := post.allInsts.foldl (fun m k => match k.op with
    | .sliceElemVal .. => m.insertIfNew k.id true
    | .ptrElemVal .. => m.insertIfNew k.id false
    | _ => m) {}
  let goes : Std.HashSet InstId := .ofList gone
  pre.allInsts.foldl (init := {}) fun folds i =>
    if !goes.contains i.id then folds
    else match loadOf[i.id]?.bind (reads[·]?) with
      | some slice => folds.insert i.id (.pair slice)
      | none => if Sem.makesPtr pre i.ty i.op then folds.insert i.id .alone else folds

/-- The first static type of each instruction ID of `f` (`Func.allInsts` order): a guess that
the checks of a theorem that reads it (`DupCheck.typedAt` at every instruction) confirm. A
table, not a search: the checks read it at every instruction. -/
def typeTable (f : Func) : Std.HashMap InstId TyId :=
  f.allInsts.foldl (fun m i => m.insertIfNew i.id i.ty) {}

/-- The guessed sets of a drop from `pre` to `post` in the relation `r`: the instructions of
`pre` that go without a value, and those that go with one (`foldedIds`; only for `≼`). -/
def dropSets (r : Sem.Rel) (pre post : Func) :
    Std.HashSet InstId × Std.HashMap InstId Drop.Fold :=
  let gone := droppedIds pre post
  let folds : Std.HashMap InstId Drop.Fold := if r == .ub then foldedIds pre post gone else {}
  (.ofList (gone.filter (!folds.contains ·)), folds)

private def dropBoundWith (r : Sem.Rel) (pre post : Func)
    (dead : Std.HashSet InstId) (folds : Std.HashMap InstId Drop.Fold) : Bool :=
  -- Tables, not searches: the obligation reads `D`, `F` and `T` at every instruction.
  let D : InstId → Bool := dead.contains
  let F : InstId → Option Drop.Fold := (folds[·]?)
  let types := typeTable pre
  let T : InstId → Option TyId := (types[·]?)
  Drop.dropOk r D F T pre && sameFunction (Drop.dropFunc D F pre) post

/-- Native binding evidence for the rewrite theorems of `SemDrop` under TRU-02: `post` is the
complete `pre` after the rewrite (`sameFunction`, every field), and the rewrite meets its
obligation (`Drop.dropOk`) for the relation `r`:

* `.eq`: only debug information goes (`Drop.execFunc_dropDebug`, an equality);
* `.ub`: also item pointers folded with the `load` directly after them, under the fold's static
  side conditions, and pointers that nothing reads (`Drop.execFunc_drop_ub`, the
  relation `≼` that admits illegal behaviour before).

The dropped set, the folded set and the type table (each instruction's own type in `pre`) are
only guesses: a wrong one fails the obligation or the final comparison. -/
def dropBound (r : Sem.Rel) (pre post : Func) : Bool :=
  let (dead, folds) := dropSets r pre post
  dropBoundWith r pre post dead folds

/-- The IDs of the instructions of `pre` that come later in `post`: after an instruction that
they came before (`Func.allInsts` is the order of both). -/
def sunkIds (pre post : Func) : Std.HashSet InstId :=
  let place : Std.HashMap InstId Nat := (pre.allInsts.foldl
    (fun (m, n) i => (m.insertIfNew i.id n, n + 1)) (({}, 0) : Std.HashMap InstId Nat × Nat)).1
  -- `top`: the last place in `pre` of the instructions of `post` so far.
  (post.allInsts.foldl (fun (sunk, top) i =>
    match place[i.id]? with
    | some n => if n < top then (sunk.insert i.id, top) else (sunk, n)
    | none => (sunk, top)) (({}, 0) : Std.HashSet InstId × Nat)).1

/-- Native binding evidence for `Sink.execFunc_sink` under TRU-02: `post` is the complete `pre`
with the instructions that come later in it moved by `Sink.sinkFunc`. The theorem has no
obligation: `Sink.sinkFunc` moves only a pointer formation or a pointer cast (`Sink.makesPtr`), and
only past instructions that it may pass, so a move that the theorem does not cover fails the
comparison. The moved set is only a guess. -/
def sinkBound (pre post : Func) : Bool :=
  sameFunction (Sink.sinkFunc (sunkIds pre post).contains pre) post

/-- `post` is `Walk.func (g S) pre` for `S` the instructions that `post` lacks (only a guess), and
each `alloc` of `pre` keeps its register classification under it (`Walk.keeps`): the native
check of a `Walk.execFunc_walk` instance whose head rewrite `g` drops instructions of `S`. -/
def dropWalkBound (g : (InstId → Bool) → List Inst → List Inst) (pre post : Func) : Bool :=
  let gone : Std.HashSet InstId := .ofList (droppedIds pre post)
  Walk.keeps (g gone.contains) pre && sameFunction (Walk.func (g gone.contains) pre) post

/-- Native binding evidence for `TrueCheck.execFunc_trueCheck` under TRU-02, for a test `T` of
operations that are always true (`TrueCheck.AlwaysTrue`, the theorem's premise): `post` is the
complete `pre` without the instructions whose operation is in `T`, and their checks, among the
instructions that `post` lacks (`TrueCheck.trueFunc` drops nothing else), and each `alloc` of
`pre` keeps its register classification (`Walk.keeps`, the theorem's obligation). The dropped
set is only a guess. -/
def trueCheckBound (T : Op → Bool) (pre post : Func) : Bool :=
  dropWalkBound (TrueCheck.trueHead T) pre post

/-- `trueCheckBound` for `0 <= x` with an unsigned constant (`TrueCheck.execFunc_zeroLe`). -/
def zeroLeBound (pre post : Func) : Bool := trueCheckBound (TrueCheck.zeroLe pre) pre post

/-- Native binding evidence for `DupCheck.execFunc_dupTyped` under TRU-02: every instruction of
`pre` has its type in the table `T` (the theorem's first obligation), `post` is the complete
`pre` without the comparisons that repeat an earlier checked one at its type with only still
instructions between (with an operand that is no pointer at its static type, `DupCheck.noPtr`: any
instruction that binds neither) and the comparisons `x <= x + y` after their `add` at an unsigned
type that `x`'s type in `T` compares at (`DupCheck.addLe`), and their checks, among the
instructions that `post` lacks (`DupCheck.dupTypedFunc` drops nothing else), and each `alloc` of
`pre` keeps its register
classification (`Walk.keeps`, the second obligation). The dropped set and `T` are only
guesses. Where the type table's check fails (an ID bound at two types), the evidence for
`DupCheck.execFunc_dup` (an integer constant operand, no typing obligation) still binds. -/
def dupBound (pre post : Func) : Bool :=
  let types := typeTable pre
  let T : InstId → Option TyId := (types[·]?)
  (Walk.everyBody (DupCheck.typedAt T) pre.body.toList &&
    dropWalkBound (DupCheck.typedHead pre T) pre post) ||
  dropWalkBound DupCheck.dupHead pre post

/-- Native binding evidence for `DupCheck.execFunc_trueChecks` under TRU-02, a function in which
checks of both kinds go: `pre` without the `0 <= x` checks that `post` lacks is bound to `pre` in `⊑`
(`zeroLeBound`), and `post` to that function in `=` (`dupBound`, which holds where the two are the
same). -/
def trueChecksBound (pre post : Func) : Bool :=
  let gone : Std.HashSet InstId := .ofList (droppedIds pre post)
  let mid := TrueCheck.zeroLeFunc gone.contains pre
  zeroLeBound pre mid && dupBound mid post

/-- Native binding evidence for `Copies.execFunc_forward_le` under TRU-02: `post` is the complete
`pre` with the read-only copies whose `alloc` it lacks forwarded (`Copies.fwdFunc`), and the walk
meets its obligation (`Copies.fwdOk`). The theorem forwards only an `alloc` that `Sem` gives no block
(`Sem.copyAlloc`), read by `load`s of it, of its fields or of a slice's length: a rewrite that also folds the
pointer to a slice's item pointer, or an item pointer with its `load`, fails the comparison. The set of copies is
only a guess. -/
def copyBound (pre post : Func) : Bool :=
  let gone : Std.HashSet InstId := .ofList (droppedIds pre post)
  Copies.fwdOk gone.contains pre && sameFunction (Copies.fwdFunc gone.contains pre) post

/-- Native binding evidence for `BoolOps.execFunc_boolOps` under TRU-02: `post` is the complete
`pre` with every `bit_and`/`bit_or` of `bool` or `bool` vector type as `bool_and`/`bool_or`
(`BoolOps.boolFunc`). The theorem is an equality without obligation; a rename at another type is
not its, so it fails the comparison. -/
def boolOpsBound (pre post : Func) : Bool := sameFunction (BoolOps.boolFunc pre) post

/-- Native binding evidence for `Lanes.execFunc_lanes` under TRU-02: `post` is the complete `pre` with
casts to lane pointers as `ptr_elem_ptr` (`Lanes.laneFunc`), and each `alloc` of `pre` keeps its
register classification (`Walk.keeps`, the theorem's obligation). The set of casts (the `elem_ptr`
instructions of `post`) is only a guess. -/
def lanesBound (pre post : Func) : Bool :=
  let casts : Std.HashSet InstId := post.allInsts.foldl (init := {}) fun s i =>
    match i.op with | .elemPtr _ .void => s.insert i.id | _ => s
  Walk.keeps (Lanes.laneHead pre casts.contains) pre && sameFunction (Lanes.laneFunc casts.contains pre) post

/-- `Sem` gives the instruction `i` of `f`, which makes a pointer, a value where its operands have one,
by the static types `T`: its result type is a pointer type of `Sem`, or that of a pointer to the lane
`idx` of the vector that the base points to; a field pointer's field has an offset, or its base is one of
`undefs` (`Sem.undefField`); and an integer constant is Sema's placeholder. -/
def formed (f : Func) (T : InstId → Option TyId) (undefs : Std.HashSet InstId) (i : Inst) : Bool :=
  match i.op with
  | .elemPtr p idx =>
    f.plainPtr i.ty || ((Sem.valTy T p).bind (Sem.lanePtr? f · i.ty)).any fun k => k.all (Sem.laneIdx · idx)
  | .fieldPtr p idx => ((Sem.valTy T p).bind (Sem.fieldPtrOffset? f · idx i.ty)).isSome ||
      (match p with | .inst b => undefs.contains b | _ => false) && (Sem.ptrAlignOf f i.ty).isSome
  | .bitcast _ (.int t n) => Sem.placeholder f i.ty (.int t n)
  | _ => f.plainPtr i.ty

/-- The instructions of `f` whose value in `Sem` is an `undefined` pointer: Sema's placeholders
(`Sem.placeholder`) and the field pointers of one. -/
def undefIds (f : Func) : Std.HashSet InstId :=
  f.allInsts.foldl (init := {}) fun s i => match i.op with
    | .bitcast _ (.int t n) => if f.plainPtr i.ty && Sem.placeholder f i.ty (.int t n) then s.insert i.id else s
    | .fieldPtr (.inst b) _ => if s.contains b then s.insert i.id else s
    | _ => s

/-- `dropBound .ub` where the drop rests on no step that `Sem` leaves stuck on every run that
reaches it (`formed`), so that `≼` says something about those runs. On a stuck step the function
before is outside the fragment (SEM-06), and the relation is vacuous there. -/
def ubDropBound (pre post : Func) : Bool :=
  let (dead, folds) := dropSets .ub pre post
  let types := typeTable pre
  let undefs := undefIds pre
  dropBoundWith .ub pre post dead folds &&
    pre.allInsts.all fun i => !(folds[i.id]? matches some .alone) || formed pre (types[·]?) undefs i

/-- `f` without its debug information, where `Drop.execFunc_noDebug` covers that
(`Drop.noDebugOk`). -/
def noDebug? (f : Func) : Option Func :=
  let debug : Std.HashSet InstId := f.allInsts.foldl (init := {}) fun s i =>
    if Drop.isDebug i.op then s.insert i.id else s
  if Drop.noDebugOk debug.contains f then some (Drop.noDebug debug.contains f) else none

/-- `boundRel` of the two functions as they are, debug information included. -/
private def boundRelAsIs (pre post : Func) : Option Sem.Rel :=
  if renumberBound pre post || boolOpsBound pre post || lanesBound pre post || dupBound pre post then some .eq
  else if trueChecksBound pre post || copyBound pre post then some .le
  else if ubDropBound pre post || sinkBound pre post then some .ub
  else none

/-- The relation in which a fired Canon rewrite's actual decoded input `pre` and output `post` are
natively bound (TRU-02) to a generic theorem, whichever rewrite made `post`
(docs/air-semantics.md §Canonicalization): the strongest that binds the two functions as they are,
else the strongest that binds them without their debug information (`Drop.execFunc_noDebug`: it
then holds between the functions too), as where a source line stands between an item pointer and
its `load`; `none` where no binding holds:

* `.eq`, an equality: `renumberBound` (`Renumber.execFunc_rename`; the identity renaming binds a
  rewrite whose input decodes as its output, as `versionTags`' renames and `argRanks`' ranks
  do), `boolOpsBound`
  (`BoolOps.execFunc_boolOps`), `lanesBound` (`Lanes.execFunc_lanes`) and `dupBound` (`DupCheck.execFunc_dupTyped`, `DupCheck.execFunc_dup`);
* `.le`, the refinement `⊑`, where the function before is stuck only on values that Sema's
  typing excludes: `trueChecksBound` (`DupCheck.execFunc_trueChecks`; stuck at `0 <= x` for an `x`
  that is no integer of the constant's width) and `copyBound` (`Copies.execFunc_forward_le`; stuck
  for a copy stored or loaded at another type than its own);
* `.ub`, the refinement `≼` that admits illegal behaviour before: `ubDropBound`
  (`Drop.execFunc_drop_ub`) and `sinkBound` (`Sink.execFunc_sink`).

Not here: a `≼` drop of a stuck step (`formed`), whose function before is stuck at
every such step that it runs (the relation says nothing about such a run). -/
def boundRel (pre post : Func) : Option Sem.Rel :=
  boundRelAsIs pre post <|> do boundRelAsIs (← noDebug? pre) (← noDebug? post)

/-- The pair is bound in `=` or `⊑` (`boundRel`): the rewrite is on neither report line. -/
def bound (pre post : Func) : Bool := (boundRel pre post).any (· != .ub)

/-- The first static type of each instruction of `f`, as the data of a step (`typeTable`). -/
def typeSteps (f : Func) : Sem.IdTable TyId := .ofList (typeTable f).toList

/-- The steps (`Sem.Step`) of the first binding that holds between the two functions as they are, in the
order of `boundRel`: the same guesses, as data for the chain of a certificate. -/
def stepsAsIs (pre post : Func) : Option (List Sem.Step) :=
  let gone := droppedIds pre post
  let set : Std.HashSet InstId := .ofList gone
  let dup (f : Func) : Option Sem.Step :=
    let types := typeTable f
    let T : InstId → Option TyId := (types[·]?)
    if Walk.everyBody (DupCheck.typedAt T) f.body.toList && dropWalkBound (DupCheck.typedHead f T) f post then
      some (.dupTyped gone (typeSteps f))
    else if dropWalkBound DupCheck.dupHead f post then some (.dup gone)
    else none
  if sameFunction pre post then some []
  else if renumberBound pre post then
    let pairs := (Std.HashMap.ofList (renumberPairs pre post)).toList
    some [.rename (.ofList pairs) (.ofList (pairs.map fun (a, b) => (b, a))) (pairs.foldl (fun n p => max n (p.2 + 1)) 0)]
  else if boolOpsBound pre post then some [.boolOps]
  else if lanesBound pre post then
    some [.lanes (post.allInsts.toList.filterMap fun i => match i.op with | .elemPtr _ .void => some i.id | _ => none)]
  else if let some s := dup pre then some [s]
  else if zeroLeBound pre post then some [.zeroLe gone]
  else if trueChecksBound pre post then
    (dup (TrueCheck.zeroLeFunc set.contains pre)).map ([.zeroLe gone, ·])
  else if copyBound pre post then some [.copies gone]
  else if ubDropBound pre post then
    let (dead, folds) := dropSets .ub pre post
    some [.drop (gone.filter dead.contains) (gone.filterMap fun i => folds[i]?.map (i, ·)) (typeSteps pre)]
  else if sinkBound pre post then
    let sunk := sunkIds pre post
    some [.sink (pre.allInsts.toList.map (·.id) |>.filter sunk.contains)]
  else none

/-- The debug information of `f`, as a step. -/
def debugStep (f : Func) : Sem.Step :=
  .debug (f.allInsts.toList.filterMap fun i => if Drop.isDebug i.op then some i.id else none)

/-- The steps from the function before the fired rewrites `steps` (`normalizeTraced`) to the one after them, or
the name of a rewrite without a binding. From the first rewrite that is bound only without debug information
on, the steps are of the functions without it, and the second list removes it from the last function. -/
def chainSteps (steps : Array (String × Option (Func × Func))) :
    Except String (List Sem.Step × List Sem.Step) := do
  let mut out : List Sem.Step := []
  let mut stripped := false
  let mut last : Option Func := none
  for (name, pair) in steps do
    let some (pre, post) := pair | throw s!"`{name}`, whose input or output does not decode"
    last := some post
    if !stripped then
      if let some s := stepsAsIs pre post then
        out := out ++ s
        continue
    let some s := (do stepsAsIs (← noDebug? pre) (← noDebug? post)) | throw s!"`{name}`, which has no binding"
    out := out ++ (if stripped then s else debugStep pre :: s)
    stripped := true
  return (out, if stripped then (last.map debugStep).toList else [])

/-- The report lines of a certificate (docs/air-semantics.md §Canonicalization) for the fired
rewrites (`normalizeTraced`'s decoded steps), each pair after `fix` (the compilation's error
numbering), from the relation it is bound in (`boundRel`): a rewrite bound in `=` or `⊑` is on
neither line; one bound only in `≼` is on the second, `ub-refined-Canon`, since a claim of no
illegal behaviour about the function after it does not carry over to the function before it; and
one without a binding, or whose pair does not decode (fail closed), is on the first,
`trusted-Canon`. -/
def reportLines (fix : Func → Except String Func) (steps : Array (String × Option (Func × Func))) :
    Array String × Array String :=
  steps.foldl (init := (#[], #[])) fun (trusted, ubRefined) (name, pair) =>
    let rel := match pair with
      | some (pre, post) => match fix pre, fix post with
        | .ok pre, .ok post => boundRel pre post
        | _, _ => none
      | none => none
    match rel with
    | some .eq | some .le => (trusted, ubRefined)
    | some .ub => (trusted, ubRefined.push name)
    | none => (trusted.push name, ubRefined)

/-- Compact native evidence only: no generated data modules or per-function re-proofs.
Main owns the exact original arguments and returns before any output-file writes. -/
def emit (snapshots : Array (Nat × Func × Func)) : Except String String := do
  let changed ← checkBindings snapshots
  return (Lean.Json.mkObj [
    ("kind", Lean.toJson "canon-debug-native-binding"), ("version", Lean.toJson (1 : Nat)),
    ("functions", Lean.toJson snapshots.size), ("changed", Lean.toJson changed)]).compress ++ "\n"

end Air2Lean.CanonCertificate
