import Air2Lean.InvGenSwept
import ZigLean.VecCast

/-!
# What an iteration reads and computes (P09, docs/invariant-synthesis.md)

The families whose invariant states a value that the loop computes read it off the body here: the arrays and cells that
an iteration only reads (`sourcesOf`, with the text that owns them, `sourceText`), and a stored value as a term over the
loop's index, the items read and the values at the iteration's start (`valueAt`). A call has the value that a given
equation says (`--contract`), or that its definition is by unfolding (`evaluate`). Used by the loops that write an array
by index (`Air2Lean/InvGenIndexed.lean`), repair a heap (`Air2Lean/InvGenHeap.lean`) or fold a value
(`Air2Lean/InvGenDigest.lean`).
-/

open Lean Meta

namespace Air2Lean.InvGen

namespace Value

open Offer (Run norm)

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

/-- The command `c` with its value where it is a pure one: a call that an equation of `eqs` says the value of, or one
that unfolds to `pure v`. The equation's name is returned with it. A ≤0.16 cast between an integer and its lanes has the
value that the walks give it (`fsym_norm`, `ZigLean/VecCast.lean`). The premises of the equation come last. -/
def valueOf? (ns : Name) (eqs : Array Name) (c : Expr) : MetaM (Option (Expr × Option Name × Array Expr)) := do
  let some f := c.getAppFn.constName? | return none
  if let some (v, _) ← Zig.reprCastLanes? c then return some (← norm v.appArg!, none, #[])
  for rule in eqs do
    let (ms, _, concl) ← forallMetaTelescope (← getConstInfo rule).type
    let some (_, lhs, rhs) := concl.eq? | continue
    if (unlift lhs).getAppFn.constName? != some f then continue
    unless ← withReducibleAndInstances (isDefEq (unlift lhs) c) do continue
    -- (a premise of the equation gives no value)
    let mut premises := #[]
    for m in ms do
      if ← m.mvarId!.isAssigned then continue
      let ty ← inferType m
      unless ← isProp ty do throwError "the equation `{rule}` names a value that the call does not give"
      premises := premises.push (← norm ty)
    let rhs ← norm rhs
    unless rhs.isAppOfArity ``Pure.pure 4 do throwError "the equation `{rule}` does not say `pure` of a value"
    return some (rhs.appArg!, some rule, premises)
  unless ns.isPrefixOf f do return none
  let ty ← inferType c
  let v ← mkFreshExprMVar ty.appArg!
  let some p ← observing? (mkAppOptM ``Pure.pure #[ty.appFn!, none, none, some v]) | return none
  if ← isDefEq c p then return some (← norm v, none, #[]) else return none

/-- The run `r` with the values of its pure commands (`valueOf?`), the given equations used, and their premises. -/
def evaluateGiven (ns : Name) (eqs : Array Name) (r : Run) : MetaM (Run × Array Name × Array Expr) := do
  let mut r := r
  let mut used := #[]
  let mut premises := #[]
  for i in [0:r.cmds.size] do
    let (x, c) := r.cmds[i]!
    unless x.isMVar do continue
    let some (v, rule, given) ← valueOf? ns eqs c | continue
    r := r.subst x v
    for φ in given do unless premises.contains φ do premises := premises.push φ
    if let some rule := rule then unless used.contains rule do used := used.push rule
  return (r, used, premises)

/-- `evaluateGiven` for a family that states no premise: the walk has to prove each one. -/
def evaluate (ns : Name) (eqs : Array Name) (r : Run) : MetaM (Run × Array Name) := do
  let (r, used, _) ← evaluateGiven ns eqs r
  return (r, used)

/-- The loads of the iteration: the result, its type and encoding, its alignment and its pointer. -/
def loadsOf (r : Run) : Array (Expr × Expr × Expr × Expr × Expr) :=
  r.cmds.filterMap fun (x, c) =>
    if c.isAppOfArity `Zig.load 4 then some (x, c.getArg! 0, c.getArg! 1, c.getArg! 2, c.getArg! 3) else none

/-- The factor `c` of the index `k` of an access, `c * i` for the loop's index `i` (`idx`), if it is of this form. -/
def scaleOf (r : Run) (idx k : Expr) : MetaM (Option Nat) := do
  if k == idx then return some 1
  let some (_, c) := r.cmds.find? (·.1 == k) | return none
  unless c.isAppOf `Zig.mul do return none
  let args := c.getAppArgs
  let (some a, some b) := (args[2]?, args[3]?) | return none
  if b == idx then Swept.bvLit? a else if a == idx then Swept.bvLit? b else return none

/-- `v[k]!`, an item by a total index, of the type `T`. -/
def total (text : Expr → MetaM String) (v k T : Expr) : MetaM Expr := do
  try mkAppM ``getElem! #[v, k] catch _ => throwError "items of the type `{← text T}`, which has no default value"

/-- The type of the single items that a load of the type `T` reads, and how many it reads at once, if several. -/
def itemOf (T : Expr) : MetaM (Expr × Option Expr) := do
  let T' ← whnfR T
  return if T'.isAppOfArity ``Vector 2 then (T'.getArg! 0, some (T'.getArg! 1)) else (T, none)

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
  /-- Whether it is owned as a region of bytes with known first items (`Zig.FirstItems`), its value the function of an
  item's index, and not as an array. -/
  region : Bool := false
  deriving Inhabited

/-- What a load of the type `T` at item `k` by strides of `stride` bytes reads of the array `s`, whose value is `v`. -/
def Source.read (s : Source) (text : Expr → MetaM String) (v : Expr) (stride : Nat) (k T : Expr) : MetaM Expr := do
  let k ← if stride == s.size then pure k else mkAppM ``HMul.hMul #[mkNatLit (stride / s.size), k]
  match (← itemOf T).2 with
  | some n => mkAppM `Zig.vectorFrom #[v, k, n]
  | none => if s.region then return .app v k else total text v k T

/-- `rule` says a load of an item of a region of bytes with known first items (`Zig.FTotalTriple.regionLoadFirst`): given
as a contract, it says that the arrays which a loop only reads are owned as such regions. -/
def isRegionLoad (rule : Name) : MetaM Bool := do
  forallTelescope (← getConstInfo rule).type fun xs concl => do
    let some (pre, cmd, _) := tripleParts? concl | return false
    unless (unlift cmd).isAppOf `Zig.load && (pre.find? (·.isAppOf `Zig.regionIn)).isSome do return false
    xs.anyM fun x => return (← inferType x).isAppOf `Zig.FirstItems

/-- The type of the value of the array whose item, of the type `T`, `r` reads at the index `k`: a pointer's array has as
many items as its index is checked against, if that is a literal, and any other one is a list. -/
def arrayTypeOf (r : Run) (T k : Expr) : MetaM Expr := do
  match ← r.bounds.findSomeM? fun (i, n) => if i == k then Swept.bvLit? n else return none with
  | some n => mkAppM ``Vector #[T, mkNatLit n]
  | none => mkAppM ``List #[T]

/-- The equations among the contracts, which say the value of a call. -/
def equations (contracts : Array (Name × Name)) : MetaM (Array Name) :=
  contracts.filterMapM fun (f, rule) => do
    unless f == rule do return none
    forallTelescope (← getConstInfo rule).type fun _ ty => return if ty.isAppOf ``Eq then some rule else none

/-- What the iteration `r` only reads, through pointers that are `fixed`: arrays at an index, and cells. `written`: the
arrays and cells that it writes. `arrayTy`: the type of an array's value, given an item's and the index of the access.
`regions`: an array of any length is owned as a region of bytes. -/
def sourcesOf (text : Expr → MetaM String) (r : Run) (fixed written : Expr → Bool)
    (arrayTy : Expr → Expr → MetaM Expr) (regions := false) : MetaM (Array Source) := do
  let mut sources : Array Source := #[]
  for (_, T, d, al, q) in loadsOf r do
    let some a := access? q
      | unless fixed q do throwError "a load from `{← text q}`, which the loop computes"
        if written q then throwError "`{← text q}` is read as a cell and written as an array"
        if let some s := sources.find? (·.base == q) then
          unless s.cell && s.ty == T do throwError "`{← text q}` is read at two types"
        else sources := sources.push { base := q, ty := T, item := T, size := ← sizeOf T d, al, cell := true }
        continue
    unless fixed a.base do throwError "a load from `{← text a.base}`, which the loop computes"
    if written a.base then continue
    -- (`n` items at once are `n` single items)
    let (item, several) ← itemOf T
    let ty ← if several.isSome then mkAppM ``List #[item] else arrayTy T a.k
    let region := regions && ty.isAppOfArity ``List 1
    if region && several.isSome then throwError "several items of `{← text a.base}` loaded at once from a region of bytes"
    let ty ← if region then mkArrow (.const ``Nat []) item else pure ty
    let size ← sizeOf item (← synthInstance (← mkAppM `Zig.Enc #[item]))
    unless size != 0 && a.stride % size == 0 do throwError "an item of `{← text a.base}` at a part of its size"
    match sources.find? (·.base == a.base) with
    | some s => unless s.ty == ty && s.al == al do throwError "`{← text a.base}` is read at two types"
    | none => sources := sources.push { base := a.base, ty, item, size, al, region }
  return sources

/-- What a part of an invariant names: its binders with the arguments, its facts and its atoms. -/
structure Owned where
  binders : String := ""
  args : String := ""
  facts : Array String := #[]
  atoms : Array String := #[]

/-- The text that owns the read-only arrays and cells `sources` at the values `v0`, `v1`, …; `len` is the bound of the
index, whose factor in an access `scale` gives. -/
def sourceText (text : Expr → MetaM String) (sources : Array Source) (r : Run) (scale : Expr → MetaM (Option Nat))
    (len : String) : MetaM Owned := do
  let mut o : Owned := {}
  for (s, j) in sources.zipIdx do
    let ty ← text s.ty
    let base ← text s.base
    if s.region || (!s.cell && s.ty.isAppOfArity ``List 1) then
      -- (`c` items an iteration, and a load of `n` of them at once)
      let mut (c, n) := (1, 1)
      for (_, T, _, _, q) in loadsOf r do
        let some a := access? q | continue
        unless a.base == s.base do continue
        if let some k ← scale a.k then c := max c (a.stride * k / s.size)
        if let some m := (← itemOf T).2 then n := max n ((natLit? m).getD 1)
      let k := if c == 1 then "" else s!"{c} * "
      let more := if n ≤ c then "" else s!" + {n - c}"
      if s.region then
        -- (the alignment that the load needs, as for a region that the loop writes)
        let count := paren s!"{k}{len}"
        o := { binders := s!"{o.binders}(B{j} Z{j} : Nat) (L{j} : BlockKind) (c{j} : Array Byte) (v{j} : {ty}) ",
               args := s!"{o.args}B{j} Z{j} L{j} c{j} v{j} ",
               facts := o.facts ++ #[s!"FirstItems v{j} c{j} {count}", s!"{s.size} * {count} ≤ c{j}.size"],
               atoms := o.atoms.push s!"up (regionIn {paren base} B{j} Z{j} L{j} {← text s.al} c{j})" }
        continue
      o := { binders := s!"{o.binders}(v{j} : {ty}) ", args := s!"{o.args}v{j} ",
             facts := o.facts.push s!"{k}{len}{more} ≤ v{j}.length",
             atoms := o.atoms.push s!"up (arr {paren base} v{j})" }
    else
      o := { binders := s!"{o.binders}(b{j} : Nat) (v{j} : {ty}) ", args := s!"{o.args}b{j} v{j} ",
             facts := o.facts.push s!"{← text s.al} ∣ b{j}",
             atoms := o.atoms.push s!"up (pts {paren base} b{j} v{j})" }
  return o

/-- What the values of an iteration are read by (`valueAt`). -/
structure Reader where
  run : Run
  /-- The locals at the iteration's start and at the loop's entry, and the ones that no iteration changes. -/
  s : Expr
  s0 : Expr
  structName : Name
  pinned : Array Name
  /-- The loop's index, with the number that it is. -/
  index? : Option (Expr × Expr) := none
  /-- The changed locals whose value at the iteration's start is known. -/
  moving : Array (Name × Expr) := #[]
  /-- The expression does not change in the loop. -/
  fixed : Expr → Bool
  /-- What a load of the type `T` through the pointer `q` read, given the numbers that words are. -/
  load : (nat : Expr → MetaM Expr) → (T q : Expr) → MetaM Expr
  text : Expr → MetaM String

/-- The number `u` that the word `e` is, if it is the loop's index. -/
def Reader.isIndex (rd : Reader) (e : Expr) : Option Expr :=
  rd.index?.bind fun (idx, u) => if e == idx then some u else none

mutual

/-- The number that the word `e` is, through at most `depth` additions, subtractions and products. -/
partial def natAt (rd : Reader) (fuel depth : Nat) (e : Expr) : MetaM Expr := do
  if let some u := rd.isIndex e then return u
  if let some n ← Swept.bvLit? e then return mkNatLit n
  if let .succ depth := depth then
    if let some (_, op, a, b) := rd.run.ops.find? (·.1 == e) then
      return ← mkAppM (if op == `Zig.add then ``HAdd.hAdd else ``HSub.hSub) #[← natAt rd fuel depth a, ← natAt rd fuel depth b]
    if let some (_, c) := rd.run.cmds.find? (·.1 == e) then
      if c.isAppOf `Zig.mul then
        -- (a literal factor first, however the program orders them: one text for `4 * i` and `i * 4`)
        let (a, b) := (c.getArg! 2, c.getArg! 3)
        let (a, b) := if (← Swept.bvLit? b).isSome then (b, a) else (a, b)
        return ← mkAppM ``HMul.hMul #[← natAt rd fuel depth a, ← natAt rd fuel depth b]
      if c.isAppOf `Zig.intCast then return ← natAt rd fuel depth (c.getArg! 4)
  mkAppM ``BitVec.toNat #[← valueAt rd fuel e]

/-- The value `e` that the iteration computes, over what `rd` names; it has at most `fuel` operations on a path. -/
partial def valueAt (rd : Reader) (fuel : Nat) (e : Expr) : MetaM Expr := do
  let .succ fuel := fuel | throwError "a value of too many operations"
  let r := rd.run
  let nat := natAt rd fuel
  let word (e : Expr) : MetaM Expr := do
    let some w := bitVecWidth? (← whnfR (← inferType e)) | throwError "a number that is no word: `{← rd.text e}`"
    return mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (← nat 16 e)
  let out ← Core.transform (← instantiateMVars e) (pre := fun e => do
    if (rd.isIndex e).isSome then return .done (← word e)
    if e == rd.s then throwError "the stored value names the locals as a whole"
    -- (the amount of a call's equation, `x.rotateRight (7#32).toNat`: the walk reads the number)
    if e.isAppOfArity ``BitVec.toNat 2 then
      if let some n ← Swept.bvLit? e.appArg! then return .done (mkNatLit n)
    if e.isApp && e.appArg! == rd.s then
      let some f := e.getAppFn.constName? | return .continue
      let f := f.replacePrefix rd.structName .anonymous
      if let some (_, v) := rd.moving.find? (·.1 == f) then return .done v
      unless rd.pinned.contains f do throwError "the stored value names the local `{f}`, which an iteration changes"
      return .done (.app e.appFn! rd.s0)
    unless e.isMVar do return .continue
    if r.ops.any (·.1 == e) then return .done (← word e)
    let some (_, c) := r.cmds.find? (·.1 == e) | throwError "the stored value names a value that the loop computes"
    if c.isAppOf `Zig.mul || c.isAppOf `Zig.intCast then return .done (← word e)
    if (c.isAppOf `Zig.vindex || c.isAppOf `Zig.vindexOf) && rd.fixed c.appFn!.appArg! then
      return .done (← total rd.text c.appFn!.appArg! (← nat 16 c.appArg!) (← inferType e))
    unless c.isAppOfArity `Zig.load 4 do
      throwError "the stored value names what `{← rd.text c.getAppFn}` returns (a `--contract` may say it by an equation)"
    return .done (← rd.load (nat 16) (c.getArg! 0) (c.getArg! 3)))
  if out.hasExprMVar then throwError "the stored value names a value that the loop computes"
  return out

end

end Value

end Air2Lean.InvGen
