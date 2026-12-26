import Air2Lean.CanonCertificate
import Air2Lean.Air.Normalize

/-!
The native bindings of Canon's Zig 0.17.1 tag rewrites (V02, `Air2Lean/Air/Canon.lean` item 0),
through the certificate path (`normalizeTraced`, `CanonCertificate.reportLines`):

* `versionTags` renames the 0.17.1 tags to their 0.16.0 spelling. It is decoding:
  `normalizeCanonical` reads a 0.17.1 function through the same renames, so the function before
  the rename decodes as the function after it, and the identity renaming binds the pair to
  `Renumber.execFunc_rename` (`CanonCertificate.renumberBound`). A 0.17.1 spelling in a 0.16.0
  file is rejected before any rewrite (`Raw.checkTags`) and does not decode.
* `boolOps` renames a `bit_and`/`bit_or` of `bool` or `bool` vector type to `bool_and`/`bool_or`,
  bound to the equality `BoolOps.execFunc_boolOps` (`CanonCertificate.boolOpsBound`). A rename of
  an integer or integer vector `bit_and` is rejected. `vec_and`: on `bool` vectors both operations
  have the lane-wise value, so the equality is not one of two stuck runs.
* `argRanks` ranks each `arg`'s source index (which counts `comptime` parameters) to its runtime
  slot (which keeps one-possible-value parameters). It is decoding too: `normalizeCanonical`
  ranks (`Raw.decodeRaw`), a ranked function ranks to itself (`Raw.decodesAsItself`, which
  `Raw.canonicalizeTraced` requires of every canonical function), so the identity renaming binds
  the pair. A swapped ranking does not bind, and an `arg` missing for a runtime parameter is
  rejected and does not decode.
* `errTraces` writes the hidden trace parameter and the uses of the current error return trace in
  ordinary AIR. It is decoding as well, bound in the same way. What it writes is a read-only copy of
  the trace, and `forwardReadOnlyCopies` binds to its own theorem (`Copies.execFunc_forward_le`). A
  function that passes another value than its trace does not bind.

`main` (`lean --run`) prints one line per check and fails on a wrong outcome.
-/

namespace CanonTags

open Air2Lean Air2Lean.Raw

def tU8 : TyId := 0
def tU64 : TyId := 1
def tBool : TyId := 2
def tVoid : TyId := 3
def tNoret : TyId := 4
def tBoolVec : TyId := 5

def tIntVec : TyId := 6

def tPtr : TyId := 7

def tOptPtr : TyId := 8

def types : Array Ty :=
  #[.int false 8, .int false 64, .bool, .void, .noreturn, .vector 2 tBool, .vector 2 tU8,
    .ptr "one" false tU8, .optional tPtr]

def layouts : Array Layout := #[
  { size := some 1, align := some 1 }, { size := some 8, align := some 8 },
  { size := some 1, align := some 1 }, { size := some 0, align := some 1 }, {},
  { size := some 1, align := some 1 }, { size := some 2, align := some 2 },
  { size := some 8, align := some 8, ptrAlign := some 1 }, { size := some 8, align := some 8 }]

/-- `%2 = op` of two vectors `<true, true>` and `<true, false>`. -/
def vecValue (op : Op) : Option (Except Zig.Error Sem.Value) :=
  let f : Func :=
    { dialect := .ofVersion .v0_17_1, name := "canon.f", params := #[], ret := tVoid, body := #[],
      types, layouts, globals := #[] }
  let env : Sem.Env := fun
    | 0 => some (tBoolVec, .ofList [.bool true, .bool true])
    | 1 => some (tBoolVec, .ofList [.bool true, .bool false])
    | _ => none
  (((Sem.evalMem f env ⟨2, tBoolVec, op⟩).run {}).run).map (·.map (·.1))

theorem vec_and : vecValue (.bit .and (.inst 0) (.inst 1)) = some (.ok (.ofList [.bool true, .bool false])) ∧
    vecValue (.boolAnd (.inst 0) (.inst 1)) = some (.ok (.ofList [.bool true, .bool false])) :=
  ⟨rfl, rfl⟩

def inst (id : InstId) (tag : String) (ty : TyId) (args : Array Val := #[]) : RawInst :=
  { id, tag, ty := some ty, args, body := #[], thenBody := #[], elseBody := #[], cases := #[],
    target := none, param := none, callee := none, index := none, name := none, line := none,
    order := none, rmwOp := none, successOrder := none, failureOrder := none, op := none,
    mask := #[], asm := none, unsupported := false }

def fn (version : ZigVersion) (params : Array TyId) (ret : TyId) (body : Array RawInst) : RawFunc :=
  { schema := 12, version? := some version,
    profile := { name := "abi64-le-v1", schema := 12, zigVersion := version.toString },
    name := "canon.f", params, ret, body, types, layouts, globals := #[] }

def arg (id : InstId) (ty : TyId) (param : Nat) : RawInst := { inst id "arg" ty with param := some param }

/-- `@as(u64, x)` as Zig `version` writes it. -/
def widen (version : ZigVersion) (tag : String) : RawFunc :=
  fn version #[tU8] tU64 #[arg 0 tU8 0, inst 1 tag tU64 #[.inst 0], inst 2 "ret" tNoret #[.inst 1]]

/-- `a & b` (`tag`) at the type `t`, as Zig 0.17.1 writes it. -/
def binop (tag : String) (t : TyId) : RawFunc :=
  fn .v0_17_1 #[t, t] t
    #[arg 0 t 0, arg 1 t 1, inst 2 tag t #[.inst 0, .inst 1], inst 3 "ret" tNoret #[.inst 2]]

/-- `f(a: u8, comptime T: type, v: void, b: u8) u8`, returning `a -% b`, with the `arg`s'
indices `params`: AIR counts the `comptime` parameter in each `arg`'s source index (0 and 3)
and keeps the `void` slot (slots 0 and 2). -/
def generic (params : Nat × Nat := (0, 3)) : RawFunc :=
  fn .v0_16_0 #[tU8, tVoid, tU8] tU8
    #[arg 0 tU8 params.1, arg 1 tU8 params.2, inst 2 "sub_wrap" tU8 #[.inst 0, .inst 1],
      inst 3 "ret" tNoret #[.inst 2]]

/-- `f(p: *u8, t: *u8) u8` with the hidden trace parameter, returning `g()`, which takes the trace
too: the function's own, or `t` once it is `set`. -/
def traced (set : Bool) : RawFunc :=
  let body := #[arg 0 tPtr 0, arg 1 tPtr 1] ++
    (if set then #[inst 2 "set_err_return_trace" tVoid #[.inst 1]] else #[]) ++
    #[{ inst 3 "call" tU8 with callee := some (.func "canon.g" false), errTrace := some (some tOptPtr) },
      inst 4 "ret" tNoret #[.inst 3]]
  { fn .v0_16_0 #[tPtr, tPtr] tU8 body with errTrace := some (some tOptPtr) }

/-- `generic` without `b`'s `arg`: a runtime slot that no index ranks to. -/
def missing : RawFunc :=
  fn .v0_16_0 #[tU8, tVoid, tU8] tU8 #[arg 0 tU8 0, inst 1 "ret" tNoret #[.inst 0]]

/-- The rewrites that fired on `raw` (`renumber` aside) and those of them that a certificate
trusts. -/
def firedTrusted (raw : RawFunc) : Except String (List String × List String) := do
  let (_, steps) ← normalizeTraced raw (track := true)
  let names := steps.toList.map (·.1) |>.filter (· != "renumber")
  let (trusted, ubRefined) := CanonCertificate.reportLines pure steps
  unless ubRefined.isEmpty do
    throw s!"{raw.name}: unexpected ub-refined-Canon entries {ubRefined}"
  pure (names, trusted.toList.filter (· != "renumber"))

end CanonTags

open Air2Lean CanonTags

def main : IO Unit := do
  let expect (label : String) (want got : Bool) : IO Unit :=
    if want == got then IO.println s!"native-tags-binding: {label}"
    else throw (IO.userError s!"native tags binding: {label}: expected {want}")
  let firing (label : String) (raw : Raw.RawFunc) (fired trusted : List String) : IO Unit := do
    let got ← IO.ofExcept (firedTrusted raw)
    if got == (fired, trusted) then IO.println s!"native-tags-binding: {label}"
    else throw (IO.userError s!"native tags binding: {label}: fired and trusted {got}, expected {(fired, trusted)}")
  -- `versionTags`: decoding, bound by the identity renaming.
  firing "int_cast renamed and bound" (widen .v0_17_1 "int_cast") ["versionTags"] []
  let pre ← IO.ofExcept (normalizeCanonical (widen .v0_17_1 "int_cast"))
  let post ← IO.ofExcept (normalizeCanonical (Raw.versionTags (widen .v0_17_1 "int_cast")))
  expect "int_cast decodes as intcast" true (CanonCertificate.sameFunction pre post)
  expect "int_cast's rename bound to execFunc_rename" true (CanonCertificate.renumberBound pre post)
  -- `normalizeCanonical` renames an already renamed body again: that is a no-op only because no
  -- alias target is an alias key.
  expect "the renaming is idempotent" true
    (Raw.tagAliases017.all fun (_, tag) => (Raw.tagAliases017.lookup tag).isNone)
  expect "a 0.17.1 tag in a 0.16.0 file rejected before any rewrite" true
    (Raw.canonicalizeTraced (widen .v0_16_0 "int_cast") true matches .error _)
  expect "a 0.17.1 tag in a 0.16.0 file does not decode" true
    (normalizeCanonical (widen .v0_16_0 "int_cast") matches .error _)
  expect "a 0.16.0 tag in a 0.17.1 file rejected before any rewrite" true
    (Raw.canonicalizeTraced (widen .v0_17_1 "intcast") true matches .error _)
  -- `boolOps`: an equality for a `bool` result.
  firing "bit_and of bool renamed and bound" (binop "bit_and" tBool) ["boolOps"] []
  firing "bit_or of bool renamed and bound" (binop "bit_or" tBool) ["boolOps"] []
  firing "bit_and of u8 not renamed" (binop "bit_and" tU8) [] []
  firing "bit_and of a bool vector renamed and bound" (binop "bit_and" tBoolVec) ["boolOps"] []
  firing "bit_or of a bool vector renamed and bound" (binop "bit_or" tBoolVec) ["boolOps"] []
  firing "bit_and of a u8 vector not renamed" (binop "bit_and" tIntVec) [] []
  let pre ← IO.ofExcept (normalizeCanonical (binop "bit_and" tIntVec))
  let post ← IO.ofExcept (normalizeCanonical (binop "bool_and" tIntVec))
  expect "bit_and of a u8 vector as bool_and not bound" false (CanonCertificate.bound pre post)
  let pre ← IO.ofExcept (normalizeCanonical (binop "bit_and" tBoolVec))
  let post ← IO.ofExcept (normalizeCanonical (binop "bool_or" tBoolVec))
  expect "bit_and of a bool vector as bool_or not bound" false (CanonCertificate.bound pre post)
  let pre ← IO.ofExcept (normalizeCanonical (binop "bit_and" tU8))
  let post ← IO.ofExcept (normalizeCanonical (binop "bool_and" tU8))
  expect "bit_and of u8 as bool_and rejected" false (CanonCertificate.boolOpsBound pre post)
  expect "bit_and of u8 as bool_and not bound" false (CanonCertificate.bound pre post)
  let pre ← IO.ofExcept (normalizeCanonical (binop "bit_and" tBool))
  let post ← IO.ofExcept (normalizeCanonical (binop "bool_or" tBool))
  expect "bit_and of bool as bool_or rejected" false (CanonCertificate.boolOpsBound pre post)
  expect "the other direction rejected" false
    (CanonCertificate.boolOpsBound (← IO.ofExcept (normalizeCanonical (binop "bool_and" tBool)))
      (← IO.ofExcept (normalizeCanonical (binop "bit_and" tBool))))
  -- `argRanks`: decoding, bound by the identity renaming.
  firing "comptime and void parameters ranked and bound" (generic) ["argRanks"] []
  firing "ranked parameters not ranked again" (generic (0, 2)) [] []
  let pre ← IO.ofExcept (normalizeCanonical (generic))
  let post ← IO.ofExcept (normalizeCanonical (generic (0, 2)))
  expect "source index 3 decodes as slot 2" true (CanonCertificate.sameFunction pre post)
  expect "the ranks bound to execFunc_rename" true (CanonCertificate.renumberBound pre post)
  expect "a canonical function decodes as itself" true (Raw.decodesAsItself (generic (0, 2)))
  -- Negative controls: a swapped ranking is another function, and an index that ranks to no slot
  -- (a runtime parameter without its `arg`) is rejected before any rewrite and does not decode.
  let swapped ← IO.ofExcept (normalizeCanonical (generic (2, 0)))
  expect "swapped slots not bound" false (CanonCertificate.bound pre swapped)
  expect "an unranked function does not decode as itself" false (Raw.decodesAsItself (generic))
  -- `errTraces`: decoding too, and the copy that it writes is forwarded by the bound rewrite.
  firing "the trace parameter resolved, forwarded and bound" (traced false)
    ["errTraces", "forwardReadOnlyCopies"] []
  firing "a set trace resolved, forwarded and bound" (traced true) ["errTraces", "forwardReadOnlyCopies"] []
  let pre ← IO.ofExcept (normalizeCanonical (traced false))
  let post ← IO.ofExcept (normalizeCanonical (← IO.ofExcept (Raw.errTraces (traced false))))
  expect "a traced function decodes as its data flow" true (CanonCertificate.sameFunction pre post)
  -- Negative control: the call passes `t`, a pointer of the same type, for the function's own trace.
  let other ← IO.ofExcept (normalizeCanonical (traced true))
  expect "another trace not bound" false (CanonCertificate.bound pre other)
  expect "a function with a trace does not decode as itself" false (Raw.decodesAsItself (traced false))
  expect "a missing arg rejected" true (Raw.canonicalizeTraced missing true matches .error _)
  expect "a missing arg does not decode" true (normalizeCanonical missing matches .error _)
