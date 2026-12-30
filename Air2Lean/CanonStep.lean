import Air2Lean.CanonBoolOps
import Air2Lean.CanonDebug
import Air2Lean.CanonDupCheck
import Air2Lean.CanonLanes
import Air2Lean.Renumber
import Air2Lean.SemCheck
import Air2Lean.SemCopies
import Air2Lean.SemSink

/-!
# Canon's rewrites as data

A `Step` is one rewrite of a function. `CanonCertificate` finds the steps and prints them; `CanonChain.lean` has their
theorems. `RawCertificate` compares what the functions of two programs keep outside their bodies (`shell`, `callTys`)
before it writes the theorems about it. Definitions only: the translator reaches this module, not `CanonChain`.
-/

namespace Air2Lean.Sem

/-- The relations by strength: `=`, `⊑`, `≼`. -/
def Rel.within : Rel → Rel → Bool
  | .eq, _ | _, .ub | .le, .le => true
  | _, _ => false

/-- A finite map of instruction IDs as a search tree: a certificate evaluates a lookup at every instruction. -/
inductive IdTable (α : Type) where
  | nil
  | node (left : IdTable α) (key : InstId) (value : α) (right : IdTable α)
  deriving Inhabited, Repr

namespace IdTable
variable {α : Type}

def get : IdTable α → InstId → Option α
  | .nil, _ => none
  | .node l k v r, x => if x < k then l.get x else if x = k then some v else r.get x

def all (p : InstId → α → Bool) : IdTable α → Bool
  | .nil => true
  | .node l k v r => l.all p && p k v && r.all p

/-- The tree of `n` entries of a list sorted by ID, and the rest of the list. -/
def build : Nat → List (InstId × α) → IdTable α × List (InstId × α)
  | 0, xs => (.nil, xs)
  | n + 1, xs =>
    match build (n / 2) xs with
    | (l, (k, v) :: xs) => let (r, xs) := build (n - n / 2) xs; (.node l k v r, xs)
    | (l, []) => (l, [])
  termination_by n => n
  decreasing_by all_goals omega

def ofList (xs : List (InstId × α)) : IdTable α :=
  (build xs.length (xs.mergeSort fun a b => a.1 ≤ b.1)).1

/-- The renaming by a table: an ID outside it goes above `bound`. -/
def ren (t : IdTable InstId) (bound : Nat) (x : InstId) : InstId :=
  match t.get x with
  | some y => y
  | none => bound + x

/-- `back` is a left inverse of `t`, whose values are below `bound`. -/
def inverse (t back : IdTable InstId) (bound : Nat) : Bool :=
  t.all fun k v => decide (v < bound) && match back.get v with | some k' => decide (k' = k) | none => false

end IdTable

/-- One rewrite of a function as data, for the theorem named at each. The instruction IDs and tables are the
rewrite's; `Step.ok` checks what the theorem asks of them. -/
inductive Step where
  /-- `Renumber.execFunc_rename`: every instruction ID renamed (`IdTable.ren`), with the inverse. -/
  | rename (to back : IdTable InstId) (bound : Nat)
  /-- `BoolOps.execFunc_boolOps`. -/
  | boolOps
  /-- `Lanes.execFunc_lanes`: the casts to lane pointers. -/
  | lanes (casts : List InstId)
  /-- `DupCheck.execFunc_dup`: repeated checks. -/
  | dup (gone : List InstId)
  /-- `DupCheck.execFunc_dupTyped`: repeated checks, with the static types of the instructions. -/
  | dupTyped (gone : List InstId) (types : IdTable TyId)
  /-- `Drop.execFunc_dropDebug`: debug information. -/
  | debug (gone : List InstId)
  /-- `TrueCheck.execFunc_zeroLe`: checks of `0 <= x`. -/
  | zeroLe (gone : List InstId)
  /-- `Copies.execFunc_forward_le`: read-only copies, by their `alloc`s. -/
  | copies (gone : List InstId)
  /-- `Drop.execFunc_drop_ub`: item pointers folded with their `load`, and pointers that nothing reads. -/
  | drop (gone : List InstId) (folds : List (InstId × Drop.Fold)) (types : IdTable TyId)
  /-- `Sink.execFunc_sink`: pointer formations moved past checks. -/
  | sink (moved : List InstId)
  deriving Inhabited, Repr

namespace Step

/-- The function after the rewrite. -/
def apply : Step → Func → Func
  | .rename to _ bound, f => Renumber.renFunc (to.ren bound) f
  | .boolOps, f => BoolOps.boolFunc f
  | .lanes casts, f => Lanes.laneFunc casts.contains f
  | .dup gone, f => DupCheck.dupFunc gone.contains f
  | .dupTyped gone types, f => DupCheck.dupTypedFunc gone.contains types.get f
  | .debug gone, f => Drop.noDebug gone.contains f
  | .zeroLe gone, f => TrueCheck.zeroLeFunc gone.contains f
  | .copies gone, f => Copies.fwdFunc gone.contains f
  | .drop gone folds _, f => Drop.dropFunc gone.contains (folds.lookup ·) f
  | .sink moved, f => Sink.sinkFunc moved.contains f

/-- The obligation of the rewrite's theorem. -/
def ok : Step → Func → Bool
  | .rename to back bound, _ => to.inverse back bound
  | .boolOps, _ | .sink _, _ => true
  | .lanes casts, f => Walk.keeps (Lanes.laneHead f casts.contains) f
  | .dup gone, f => Walk.keeps (DupCheck.dupHead gone.contains) f
  | .dupTyped gone types, f => Walk.everyBody (DupCheck.typedAt types.get) f.body.toList &&
      Walk.keeps (DupCheck.typedHead f types.get gone.contains) f
  | .debug gone, f => Drop.noDebugOk gone.contains f
  | .zeroLe gone, f => Walk.keeps (TrueCheck.trueHead (TrueCheck.zeroLe f) gone.contains) f
  | .copies gone, f => Copies.fwdOk gone.contains f
  | .drop gone folds types, f => Drop.dropOk .ub gone.contains (folds.lookup ·) types.get f

/-- The relation of the rewrite's theorem. -/
def rel : Step → Rel
  | .rename .. | .boolOps | .lanes _ | .dup _ | .dupTyped .. | .debug _ => .eq
  | .zeroLe _ | .copies _ => .le
  | .drop .. | .sink _ => .ub

/-- The function after the steps, where each meets its obligation and holds within `r`. -/
def chain (r : Rel) : List Step → Func → Option Func
  | [], f => some f
  | s :: rest, f => if s.rel.within r && s.ok f then chain r rest (s.apply f) else none

end Step

/-! ## What a function contributes to its program -/

/-- `f` without its body: what a rewrite of the body keeps. -/
def shell (f : Func) : Func := f.withBody #[] {}

/-- The calls in `f` whose callee has a name by `key`, with their types, in the order of the body. -/
def callTys (key : Func → Val → Option String) (f : Func) : List (String × TyId) :=
  f.allInsts.toList.filterMap fun i => match i.op with
    | .call c _ => (key f c).map (·, i.ty)
    | _ => none

/-- The name of a direct callee that is one of the registry's models `ms`. A rewrite may drop a call of another
function, of a panic handler with its check. -/
def modelKey (ms : Array String) (_ : Func) : Val → Option String
  | .func n .. => if ms.contains n then some n else none
  | _ => none

/-- The function type of a callee that is one of the open types `ts`. -/
def openKey (ts : List String) (f : Func) (c : Val) : Option String := (f.calleeValFnTy? c).filter ts.contains

/-- The function types that a registry opens in the program. -/
def openTys (p : Prog) : List String := p.funcs.toList.flatMap (·.openFnTys.toList)

end Air2Lean.Sem
