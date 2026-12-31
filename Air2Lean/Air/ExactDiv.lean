import Air2Lean.Memory

/-!
# The float `@divExact` with safety on

Sema lowers `@divExact(a, b)` of floats, or of vectors of them, with safety on to `r = div_trunc(a, b)` and an
`exactDivisionRemainder` check of `r == @floor(r)`. The instruction alone does not say that an inexact quotient is
illegal behaviour, so `Normalize` reads the division under that check as an operation of its own
(`markExactDivs`, `DivOp.divExactSafe`), as it does the cast of an expanded checked `@enumFromInt`
(`checkExpandedEnumCasts`). The emitter, the interpreter and the certificates then give the instruction one meaning,
`Zig.Float.divExactTrunc`.
-/

namespace Air2Lean

/-- What the condition of an `exactDivisionRemainder` safety check compares
(`Sema.zirDivExact`). -/
inductive ExactDivisionCheck where
  /-- `r == floor(r)` of the `div_trunc` `r`: a float `@divExact`. Only a `floor` of a float
  reaches this shape, so `r` is a float division. -/
  | float (quotient : InstId)
  /-- Any other `cmp_eq`, of `a` with something. An integer `@divExact` compares its `rem` with
  zero, and its check is all there is to it. -/
  | compare (a : Val)
  /-- Not a comparison for equality. -/
  | unknown

/-- The `exactDivisionRemainder` safety checks of a function (`Inst.safetyCheck?`), each as
its handler call and what its condition compares: `ok = cmp_eq(…)`, for a vector the
`reduce(And)` of a `cmp_vector` `eq`. -/
def exactDivisionChecks (insts : Array Inst) : Array (InstId × ExactDivisionCheck) :=
  let byId : Std.HashMap InstId Inst := insts.foldl (fun m i => m.insert i.id i) {}
  let opOf (v : Val) : Option Op := match v with
    | .inst id => byId[id]?.map (·.op)
    | _ => none
  let isFloorOf (f : Val) (r : InstId) : Bool := match opOf f with
    | some (.floatRound .floor (.inst r')) => r' == r
    | _ => false
  -- A flagged comparison too: the program is then rejected for its strict operands (`FastMath`).
  let kind (cmp : Val) : ExactDivisionCheck := match (opOf cmp).map Op.strictTwin with
    | some (.cmp .eq a f) => match a, opOf a with
      -- The truncated quotient compared with its own floor.
      | .inst r, some (.div .divTrunc ..) | .inst r, some (.div .divExactSafe ..) =>
        if isFloorOf f r then .float r else .compare a
      | _, _ => .compare a
    | _ => .unknown
  (safetyChecks "exactDivisionRemainder" insts).map fun check =>
    (check.call, kind <| match opOf check.ok with
      | some (.reduce .and v) => v
      | _ => check.ok)

/-- The `div_trunc`s that lower a float `@divExact` with safety on (`exactDivisionChecks`). -/
def exactFloatDivs (insts : Array Inst) : Array InstId :=
  (exactDivisionChecks insts).filterMap fun
    | (_, .float r) => some r
    | _ => none

/-- `body` (nested bodies included) with the divisions `ids` as `DivOp.divExactSafe`. -/
partial def withExactDivs (ids : Array InstId) (body : Array Inst) : Array Inst :=
  body.map fun i =>
    let i := i.mapBodies (withExactDivs ids)
    match i.op with
    | .div .divTrunc a b => if ids.contains i.id then { i with op := .div .divExactSafe a b } else i
    | _ => i

/-- `body` with the quotient of each float `@divExact` with safety on (`exactFloatDivs`) as
`DivOp.divExactSafe`: Sema's check of it only catches a NaN quotient, and the language makes every other
inexact one illegal behaviour too (`docs/illegal-behavior.md`, row 11). The checker rejects a call of
the handler that is not a check of a known kind (`CheckCtx.checkExactDivisionCall`), so no float
`@divExact` is translated as an ordinary `div_trunc`. -/
def markExactDivs (body : Array Inst) : Array Inst :=
  let ids := exactFloatDivs (body.foldl flattenInst #[])
  if ids.isEmpty then body else withExactDivs ids body

end Air2Lean
