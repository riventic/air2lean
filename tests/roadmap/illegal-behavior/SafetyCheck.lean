import Air2Lean
import Air2Lean.Emit
open Air2Lean

/-! The one recognizer of a Sema safety check (`Inst.safetyCheck?`, docs/illegal-behavior.md
§Safety checks) and the three rules that ask it: the shape Sema emits is recognized, and each
other shape is not, for the float `@divExact` (`exactFloatDivs`, rows 10 and 11), the sentinel
slicing (`sentinelCheckedSlices`, row 24) and the shift count (row 14; its place in the
instruction list is `ShiftCases.lean`'s). A call of the `exactDivisionRemainder` handler in
another shape is rejected (`CheckCtx.checkExactDivisionCall`).

    lake env lean --run tests/roadmap/illegal-behavior/SafetyCheck.lean -/

private def require (test : Bool) (why : String) : IO Unit :=
  unless test do throw (IO.userError s!"safety check: {why}")

private def handler (member : String) : String :=
  s!"debug.FullPanic((function 'defaultPanic')).{member}"

/-- The panic call of the check `id`. -/
private def callOf (id : InstId) : InstId := id + 3

/-- Sema's check of `ok` with the handler `member`, as the block `id`. `inBlock` are more
instructions of the block and `inElse` of the false branch, before the check's own. -/
private def check (id : InstId) (ok : Val) (member : String) (noreturn : Bool := true)
    (inBlock inElse : Array Inst := #[]) (callee : Option Val := none) : Inst :=
  ⟨id, 0, .block (inBlock ++ #[⟨id + 1, 0, .condBr ok #[⟨id + 2, 0, .br id (.int 0 0)⟩]
    (inElse ++ #[⟨callOf id, 0, .call (callee.getD (.func (handler member) noreturn)) #[]⟩,
      ⟨id + 4, 0, .unreach⟩])⟩])⟩

private def flat (insts : Array Inst) : Array Inst := insts.foldl flattenInst #[]

private def line : Inst := ⟨90, 0, .line 7⟩
private def other : Inst := ⟨91, 0, .cmp .lt (.inst 0) (.inst 1)⟩

/-- The variants of the check `id` that are not Sema's shape: `(what, instructions)`. The
`cond_br` without its block is the false branch's content in another place. -/
private def notChecks (id : InstId) (ok : Val) (member : String) : Array (String × Array Inst) :=
  let bare := match (check id ok member).op with | .block body => body | _ => #[]
  #[("the handler is not marked noreturn", #[check id ok member (noreturn := false)]),
    ("the block has another instruction", #[check id ok member (inBlock := #[other])]),
    ("the false branch has another instruction", #[check id ok member (inElse := #[other])]),
    ("the callee is not a function", #[check id ok member (callee := some (.inst 0))]),
    ("another handler", #[check id ok "outOfBounds"]),
    ("an instance suffix on a handler that is not generic (`genericPanics`)",
      #[check id ok "shiftRhsTooBig__anon_12"]),
    ("a function that is no panic handler", #[check id ok "" (callee := some (.func member true))]),
    ("the branch is not in a block of its own", bare)]

def main : IO Unit := do
  -- The shape itself, with and without debug instructions.
  for (what, member, c) in #[("plain", "shiftRhsTooBig", check 10 (.inst 5) "shiftRhsTooBig"),
      ("with debug instructions", "shiftRhsTooBig",
        check 10 (.inst 5) "shiftRhsTooBig" (inBlock := #[line]) (inElse := #[line])),
      ("an instance of a generic handler", "sentinelMismatch",
        check 10 (.inst 5) "sentinelMismatch__anon_12")] do
    match c.safetyCheck? with
    | some found =>
      require (found.ok == .inst 5 && found.member == member && found.call == callOf 10)
        s!"{what}: wrong condition, handler or call"
    | none => throw (IO.userError s!"safety check: {what}: not recognized")
  for (what, insts) in notChecks 10 (.inst 5) "shiftRhsTooBig" do
    require (safetyChecks "shiftRhsTooBig" (flat insts)).isEmpty
      s!"{what}: recognized as a `shiftRhsTooBig` check"

  -- Float `@divExact`: r = div_trunc(a, b), f = floor(r), ok = cmp_eq(r, f), the check of ok.
  -- Types: 0 = f64, 1 = u32, 2 = bool.
  let quotient (ty : TyId) : Inst := ⟨2, ty, .div .divTrunc (.inst 0) (.inst 1)⟩
  let floor : Inst := ⟨3, 0, .floatRound .floor (.inst 2)⟩
  let division : Array Inst := #[quotient 0, floor, ⟨4, 2, .cmp .eq (.inst 2) (.inst 3)⟩]
  let exact := "exactDivisionRemainder"
  require (exactFloatDivs (flat (division.push (check 10 (.inst 4) exact))) == #[2])
    "the float `@divExact` is not found"
  let rejected (insts : Array Inst) : Bool :=
    let insts := flat insts
    let cx : CheckCtx := { fnName := "probe.f", types := #[.float 64, .int false 32, .bool],
                           layouts := #[], instTys := insts.map fun i => (i.id, i.ty),
                           places := #[], exactDivisionChecks := exactDivisionChecks insts }
    insts.any fun i => (cx.checkExactDivisionCall 0 i).toOption.isNone
  require (!rejected (division.push (check 10 (.inst 4) exact))) "Sema's `@divExact` check is rejected"
  -- An integer `@divExact`: rem = rem(a, b), ok = cmp_eq(rem, 0). Its check is all of it.
  let integer : Array Inst := #[⟨2, 1, .div .rem (.inst 0) (.inst 1)⟩,
    ⟨4, 2, .cmp .eq (.inst 2) (.int 1 0)⟩, check 10 (.inst 4) exact]
  require ((exactFloatDivs (flat integer)).isEmpty && !rejected integer)
    "the integer `@divExact` check is not accepted as it is"
  -- A check of the handler that compares floats in any other way is not a known kind: the
  -- division would be translated as an ordinary one.
  for (what, condition) in #[
      ("the floor on the left", (.cmp .eq (.inst 3) (.inst 2) : Op)),
      ("a comparison with another value", .cmp .eq (.inst 2) (.inst 0)),
      ("no comparison for equality", .cmp .le (.inst 2) (.inst 3))] do
    let insts := #[quotient 0, floor, ⟨4, 2, condition⟩, check 10 (.inst 4) exact]
    require ((exactFloatDivs (flat insts)).isEmpty && rejected insts)
      s!"float `@divExact`, {what}: not rejected"
  for (what, insts) in notChecks 10 (.inst 4) exact do
    let insts := division ++ insts
    require ((exactFloatDivs (flat insts)).isEmpty) s!"{what}: found as a float `@divExact`"
    -- A division that is not found must not be translated: the handler's call is rejected,
    -- unless no call of the handler is left.
    let calls := (flat insts).any fun i => match i.op with
      | .call (.func name ..) _ => panicMember? name == some exact
      | _ => false
    require (rejected insts == calls) s!"{what}: the call of the handler is not rejected"

  -- Sentinel slicing: item = slice_elem_val(s, len), ok = cmp_eq(item, sentinel), the check of ok.
  let slicing : Array Inst := #[⟨2, 0, .sliceElemVal (.inst 0) (.inst 1)⟩,
    ⟨4, 0, .cmp .eq (.inst 2) (.int 0 0)⟩]
  let mismatch := "sentinelMismatch"
  require (sentinelCheckedSlices (flat (slicing.push (check 10 (.inst 4) mismatch))) == #[0])
    "the checked sentinel slice is not found"
  for (what, insts) in notChecks 10 (.inst 4) mismatch do
    require ((sentinelCheckedSlices (flat (slicing ++ insts))).isEmpty)
      s!"{what}: the sentinel slice counts as checked"
  IO.println "safety check: recognizer cases passed"
