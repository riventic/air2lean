import Air2Lean.CanonCertificate
import Air2Lean.SemSink
import Air2Lean.Air.Normalize

/-!
The boundaries of the sink theorem of `Air2Lean/SemSink.lean` (V02, Canon `sinkPastChecks`) and
the causal controls of its native binding (`CanonCertificate.sinkBound`).

Kernel-checked, for every program and call oracle:

* `sink_not_refined`: moving a pointer formation past a safety check is no refinement in `⊑`,
  so no equality either. For a base outside its block and a failing check, the function before
  the move is `.illegal` at the formation (`sink_before`) and the function after panics at the
  check (`sink_after`). What holds is `≼` (`sink_ub`, an instance of `Sink.execFunc_sink`).
* `cast_not_refined`, `cast_ub`: the same for a pointer cast. The cast of a null C pointer to a plain
  pointer is `.illegal` before the null check, which panics after the move.
* `call_not_ub`: moving a pointer formation past a call is not even `≼` for every oracle. `Sem`
  forms a pointer on the memory at that point (`Zig.ptrProject` reads the base's block), and an
  oracle is any memory step: after one that takes the block away, the formation that had a
  value before the move is illegal after it. So `Raw.sinkPastChecks` moves a formation only
  past instructions that leave the memory alone (`Raw.sinkPassable`), as `Sink.sinkFunc` does
  (`Sink.passable`), and the binding rejects a move past a call (controls in `main`).

These are statements about `Sem`, not native miscompilations: the compiler generates the same
code for a formation before and after a call that does not use it.

`main` (`lean --run`) binds the actual output of `Raw.sinkPastChecks` to the theorem and checks
that every other move stays unbound.
-/

namespace CanonSink

open Air2Lean Air2Lean.Sem

/-- Type 3 is `[*]u8`, type 6 is `[*c]u8`. -/
def types : Array Ty := #[
  .void, .noreturn, .int false 8, .ptr "many" false 2, .int false 64, .bool, .ptr "c" false 2]

def ptrLayout : Layout := { size := some 8, align := some 8, ptrAlign := some 1 }

def layouts : Array Layout := #[
  { size := some 0, align := some 1 }, {}, { size := some 1, align := some 1 }, ptrLayout,
  { size := some 8, align := some 8 }, { size := some 1, align := some 1 }, ptrLayout]

/-- The raw functions' profile (`rawFn`); the decoder records its libm key in every function. -/
def profile : BuildProfile :=
  { name := "abi64-le-v1", schema := 12, zigVersion := ZigVersion.v0_15_2.toString }

def fn (params : Array TyId) (body : Array Inst) : Func :=
  { dialect := .ofVersion .v0_15_2, name := "canon.f", params, ret := 3, body, types, layouts,
    globals := #[], libmKey := profile.libmKey }

/-- The safety check `%5` of the condition `%4`: `block { cond_br(%4) { br(%5) } else { trap } }`. (A bare `unreach`
is illegal when it runs, so it is no failing check.) -/
def check : Inst :=
  ⟨5, 0, .block #[⟨6, 1, .condBr (.inst 4) #[⟨7, 1, .br 5 .void⟩] #[⟨8, 1, .trap⟩]⟩]⟩

/-- `%3 = ptr_add(%0, %1)` of the type `t`. -/
def formed (t : TyId) : Inst := ⟨3, t, .ptrAdd false (.inst 0) (.inst 1)⟩

/-- `p[a..]` with the bounds check `a <= len`, as Sema emits it: the pointer `%3` is formed
before the check. `t` is the type of the base and of the formed pointer. -/
def sinkBeforeAt (t : TyId) : Func :=
  fn #[t, 4, 4] #[⟨0, t, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨2, 4, .arg 2⟩, formed t,
    ⟨4, 5, .cmp .le (.inst 1) (.inst 2)⟩, check, ⟨9, 1, .ret (.inst 3)⟩]

/-- `sinkBeforeAt t` with `%3` after the check. -/
def sinkAfterAt (t : TyId) : Func :=
  fn #[t, 4, 4] #[⟨0, t, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨2, 4, .arg 2⟩,
    ⟨4, 5, .cmp .le (.inst 1) (.inst 2)⟩, check, formed t, ⟨9, 1, .ret (.inst 3)⟩]

def moved : InstId → Bool := (· == 3)

theorem sinkAt_moves (t : TyId) : Sink.sinkFunc moved (sinkBeforeAt t) = sinkAfterAt t := by
  simp [Sink.sinkFunc, Walk.func, Walk.body, Walk.inst, Func.withBody, Sink.sinkHead,
    Sink.passable, Sink.passOp, makesPtr, quiet, formation, checkBody, panicHead, freeBody,
    freeInst, freeOp, opVals, freeVal, sinkBeforeAt, sinkAfterAt, formed, check, fn, moved]

/-- What holds for the move is `≼`, whatever the pointer's type is: the function before is stuck,
illegal, or has the outcome of the function after, for every program, oracle, argument list and
memory. -/
theorem sinkAt_ub (t : TyId) (prog : Prog) (o : Oracle) (args : List Value) :
    UbM (execFunc prog o (sinkBeforeAt t) args) (execFunc prog o (sinkAfterAt t) args) :=
  sinkAt_moves t ▸ Sink.execFunc_sink moved prog o (sinkBeforeAt t) args

/-- The fixture on a plain pointer `[*]u8`, which `Sem` gives a value. -/
def sinkBefore : Func := sinkBeforeAt 3

def sinkAfter : Func := sinkAfterAt 3

/-- A pointer one byte before block 0, the start 5 and the length 3: the base is outside its
block, and the check fails. -/
def sinkArgs : List Value := [.ptr ⟨some 0, -1⟩, .int false 64 5, .int false 64 3]

/-- One live block of four defined bytes. -/
def mem : Zig.Mem :=
  { blocks := #[{ bytes := #[.int 7, .int 7, .int 7, .int 7], align := 1, kind := .heap, live := true,
                  addr := 4096 }] }

/-- What `x` does on the memory `m`: stuck (`none`), an error, or a value (`some none`). -/
def outcome {α : Type} (x : Zig.MemM α) (m : Zig.Mem) : Option (Option Zig.Error) :=
  match (x.run m).run with
  | none => none
  | some (.error e) => some (some e)
  | some (.ok _) => some none

theorem outcome_ub {α : Type} {x y : Zig.MemM α} (h : UbM x y) (m : Zig.Mem) :
    outcome x m = none ∨ outcome x m = some (some .illegal) ∨ outcome x m = outcome y m := by
  rcases ubM_memM.mp h m with h | h | h
  · exact .inl (by simp only [outcome, h])
  · exact .inr (.inl (by simp only [outcome, h]))
  · exact .inr (.inr (by simp only [outcome, h]))

theorem sink_before (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o sinkBefore sinkArgs) mem = some (some .illegal) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, sinkBefore, sinkBeforeAt, formed, check, sinkArgs, fn, types, layouts, ptrLayout, argsOk, ht,
      hf, air_sem] <;> decide +kernel

theorem sink_after (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o sinkAfter sinkArgs) mem = some (some .panic) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, sinkAfter, sinkAfterAt, formed, check, sinkArgs, fn, types, layouts, ptrLayout, argsOk, ht,
      hf, air_sem] <;> decide +kernel

open Lean.Order in
/-- A function that is illegal where another panics is not `⊑` it. -/
theorem not_refined {α : Type} {x y : Zig.MemM α} (hb : outcome x mem = some (some .illegal))
    (ha : outcome y mem = some (some .panic)) : ¬ (x ⊑ y) := by
  intro h
  have hle : x.run mem ⊑ y.run mem := h mem
  have heq := Result.eq_of_le hle fun hs => by simp only [outcome, hs] at hb; cases hb
  simp only [outcome, heq] at hb
  simp only [outcome] at ha
  rw [ha] at hb
  cases hb

open Lean.Order in
/-- Moving the formation past the check is no refinement: before the move the function is
illegal at the formation, after it the function panics at the check. -/
theorem sink_not_refined (prog : Prog) (o : Oracle) :
    ¬ (execFunc prog o sinkBefore sinkArgs ⊑ execFunc prog o sinkAfter sinkArgs) :=
  not_refined (sink_before prog o) (sink_after prog o)

/-- What holds is `≼` (`sinkAt_ub`). -/
theorem sink_ub (prog : Prog) (o : Oracle) (args : List Value) :
    UbM (execFunc prog o sinkBefore args) (execFunc prog o sinkAfter args) :=
  sinkAt_ub 3 prog o args

/-! ## A pointer cast -/

/-- `c[0..n]` of a C pointer `c` as a pointer to an array: the cast `%3` of `%0` to a plain pointer,
then the null check on `%4`. -/
def castBefore : Func :=
  fn #[6, 5] #[⟨0, 6, .arg 0⟩, ⟨4, 5, .arg 1⟩, ⟨3, 3, .bitcast false (.inst 0)⟩, check, ⟨9, 1, .ret (.inst 3)⟩]

/-- `castBefore` with the cast after the check. -/
def castAfter : Func :=
  fn #[6, 5] #[⟨0, 6, .arg 0⟩, ⟨4, 5, .arg 1⟩, check, ⟨3, 3, .bitcast false (.inst 0)⟩, ⟨9, 1, .ret (.inst 3)⟩]

theorem cast_moves : Sink.sinkFunc moved castBefore = castAfter := by
  simp [Sink.sinkFunc, Walk.func, Walk.body, Walk.inst, Func.withBody, Sink.sinkHead,
    Sink.passable, Sink.passOp, makesPtr, ptrCast, Val.isUndef, Func.ptrTy, Func.plainPtr, Func.nullPtr,
    plainPtrOf, Layout.isLanePtr, quiet, formation, checkBody, panicHead, freeBody, freeInst, freeOp, opVals, freeVal,
    castBefore, castAfter, check, fn, moved, types, layouts, ptrLayout]

/-- The move of a cast is `≼` too. -/
theorem cast_ub (prog : Prog) (o : Oracle) (args : List Value) :
    UbM (execFunc prog o castBefore args) (execFunc prog o castAfter args) :=
  cast_moves ▸ Sink.execFunc_sink moved prog o castBefore args

/-- The null pointer, and the failing null check. -/
def castArgs : List Value := [.ptr Zig.Ptr.null, .bool false]

theorem cast_before (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o castBefore castArgs) mem = some (some .illegal) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, castBefore, check, castArgs, fn, types, layouts, ptrLayout, argsOk, ht, hf, air_sem] <;>
    decide +kernel

theorem cast_after (prog : Prog) (o : Oracle) :
    outcome (execFunc prog o castAfter castArgs) mem = some (some .panic) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, castAfter, check, castArgs, fn, types, layouts, ptrLayout, argsOk, ht, hf, air_sem] <;>
    decide +kernel

open Lean.Order in
/-- ... and no refinement: the cast of a null pointer is illegal, and the null check panics. -/
theorem cast_not_refined (prog : Prog) (o : Oracle) :
    ¬ (execFunc prog o castBefore castArgs ⊑ execFunc prog o castAfter castArgs) :=
  not_refined (cast_before prog o) (cast_after prog o)

/-! ## Past a call: not `≼` for every oracle -/

/-- `%2 = ptr_add(%0, %1)`, a call of `g`, the check of `%4`, then `ret(%2)`: what
`Raw.sinkPastChecks` moves `%2` past is the call and the check. -/
def callBefore : Func :=
  fn #[3, 4, 5] #[⟨0, 3, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨4, 5, .arg 2⟩,
    ⟨2, 3, .ptrAdd false (.inst 0) (.inst 1)⟩, ⟨3, 0, .call (.func "g" false) #[]⟩, check,
    ⟨9, 1, .ret (.inst 2)⟩]

def callAfter : Func :=
  fn #[3, 4, 5] #[⟨0, 3, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨4, 5, .arg 2⟩,
    ⟨3, 0, .call (.func "g" false) #[]⟩, check, ⟨2, 3, .ptrAdd false (.inst 0) (.inst 1)⟩,
    ⟨9, 1, .ret (.inst 2)⟩]

/-- `g` is no bound concurrent call: `callValue_call` rewrites a call of it. `(rfl)`: as `bound_<k>` of a
certificate. -/
theorem g_unbound : boundStdFn? "g" .std = none := (rfl)

/-- An oracle whose every call leaves a memory without blocks. -/
def wipe : Oracle := fun _ _ => do
  set ({ blocks := #[] } : Zig.Mem)
  pure .void

/-- The start of block 0, the count 1, and a true condition. -/
def callArgs : List Value := [.ptr ⟨some 0, 0⟩, .int false 64 1, .bool true]

theorem call_before (prog : Prog) :
    outcome (execFunc prog wipe callBefore callArgs) mem = some none := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, callBefore, check, callArgs, fn, types, layouts, ptrLayout, argsOk, ht, hf, g_unbound,
      air_sem] <;>
    decide +kernel

theorem call_after (prog : Prog) :
    outcome (execFunc prog wipe callAfter callArgs) mem = some (some .illegal) := by
  cases ht : prog.entryTicked "canon.f" <;> cases hf : prog.framed "canon.f" <;>
    simp only [outcome, execFunc, callAfter, check, callArgs, fn, types, layouts, ptrLayout, argsOk, ht, hf, g_unbound,
      air_sem] <;>
    decide +kernel

/-- Moving a pointer formation past a call is not `≼` for every oracle: the function before
returns the pointer, and the function after is illegal at the formation. -/
theorem call_not_ub (prog : Prog) :
    ¬ UbM (execFunc prog wipe callBefore callArgs) (execFunc prog wipe callAfter callArgs) := by
  intro h
  have hb := call_before prog
  rcases outcome_ub h mem with h | h | h
  · rw [hb] at h; cases h
  · rw [hb] at h; cases h
  · rw [hb, call_after prog] at h; cases h

/-! ## The native binding -/

open Air2Lean.Raw

def inst (id : InstId) (tag : String) (ty : TyId) (args : Array Val := #[]) : RawInst :=
  { id, tag, ty := some ty, args, body := #[], thenBody := #[], elseBody := #[], cases := #[],
    target := none, param := none, callee := none, index := none, name := none, line := none,
    order := none, rmwOp := none, successOrder := none, failureOrder := none, op := none,
    mask := #[], asm := none, unsupported := false }

def rawFn (params : Array TyId) (body : Array RawInst) : RawFunc :=
  { schema := 12, version? := some .v0_15_2,
    profile, name := "canon.f", params, ret := 3, body, types, layouts, globals := #[] }

def rawCheck : RawInst :=
  { inst 5 "block" 0 with body := #[{ inst 6 "cond_br" 1 #[.inst 4] with
      thenBody := #[{ inst 7 "br" 1 #[.void] with target := some 5 }],
      elseBody := #[inst 8 "trap" 1] }] }

/-- `sinkBeforeAt 6` as raw AIR: the base is a C pointer, which `Raw.sinkPastChecks` moves. -/
def rawSink : RawFunc :=
  rawFn #[6, 4, 4] #[{ inst 0 "arg" 6 with param := some 0 }, { inst 1 "arg" 4 with param := some 1 },
    { inst 2 "arg" 4 with param := some 2 }, inst 3 "ptr_add" 6 #[.inst 0, .inst 1],
    inst 4 "cmp_lte" 5 #[.inst 1, .inst 2], rawCheck, inst 9 "ret" 1 #[.inst 3]]

/-- `rawSink` with `before` between the formation `%3` and the comparison, and `after` between
the check and the `ret`. -/
def rawSinkWith (before after : Array RawInst) : RawFunc :=
  { rawSink with body := rawSink.body.extract 0 4 ++ before ++ rawSink.body.extract 4 6 ++ after ++
      rawSink.body.extract 6 7 }

/-- `c[0..n]` of a C pointer as Sema emits it (`slicelen.cPrefixPtr`): `%3 = ptr_add(%0, 0)`, its cast
`%10` to a plain pointer, then `between` and the null check. -/
def rawCast (between : Array RawInst := #[]) : RawFunc :=
  rawFn #[6, 5] (#[{ inst 0 "arg" 6 with param := some 0 }, { inst 4 "arg" 5 with param := some 1 },
    inst 3 "ptr_add" 6 #[.inst 0, .int 4 0], inst 10 "bitcast" 3 #[.inst 3]] ++ between ++
    #[rawCheck, inst 9 "ret" 1 #[.inst 10]])

def rawCall : RawInst := { inst 10 "call" 0 with callee := some (.func "canon.g" false) }

def decoded (rewrite : RawFunc → RawFunc) (raw : RawFunc) : Except String (Func × Func) := do
  let pre ← normalizeCanonical raw
  let post ← normalizeCanonical (rewrite raw)
  if CanonCertificate.sameFunction pre post then throw s!"{raw.name}: the rewrite did not fire"
  pure (pre, post)

end CanonSink

open Air2Lean CanonSink

def main : IO Unit := do
  let expect (label : String) (want got : Bool) : IO Unit :=
    if want == got then IO.println s!"native-sink-binding: {label}"
    else throw (IO.userError s!"native sink binding: {label}: expected {want}")
  let (pre, post) ← IO.ofExcept (decoded Raw.sinkPastChecks rawSink)
  expect "formation past a check bound to ≼" true (CanonCertificate.sinkBound pre post)
  expect "formation past a check is the kernel-checked instance" true
    (CanonCertificate.sameFunction pre (sinkBeforeAt 6) &&
      CanonCertificate.sameFunction post (sinkAfterAt 6))
  expect "the plain-typed instance bound" true (CanonCertificate.sinkBound sinkBefore sinkAfter)
  expect "no move bound" true (CanonCertificate.sinkBound sinkBefore sinkBefore)
  expect "changed function metadata rejected" false
    (CanonCertificate.sinkBound sinkBefore { sinkAfter with ret := 1 })
  expect "changed operand rejected" false
    (CanonCertificate.sinkBound sinkBefore
      { sinkAfter with body := sinkAfter.body.modify 6 fun i => { i with op := .ret (.inst 0) } })
  -- The move in the other direction is not the theorem's.
  expect "formation moved earlier rejected" false (CanonCertificate.sinkBound sinkAfter sinkBefore)
  -- The theorem does not hold for a move past a call (`call_not_ub`), and `Raw.sinkPastChecks`
  -- does not make one: a formation stays before a call, a `load` or a store, and stops at one
  -- that follows the checks it passed.
  expect "formation past a call rejected" false (CanonCertificate.sinkBound callBefore callAfter)
  for (label, between) in [("call", rawCall), ("load", inst 10 "load" 2 #[.inst 0]),
      ("store", inst 10 "store" 0 #[.inst 0, .int 2 1])] do
    let raw := rawSinkWith #[between] #[]
    expect s!"the rewrite keeps a formation before a {label}" true (Raw.sinkPastChecks raw == raw)
  -- The tags that the rewrite passes are the decoded tags whose operation the theorem passes
  -- (debug information aside, which the rewrite passes by `isDbgTag`); a `load` is none.
  let passes (tag : String) : Bool :=
    match normalizeOp "canon.f" { inst 10 tag 0 #[.inst 0, .inst 1] with index := some 0 } with
    | .ok op => Sink.passOp op
    | .error _ => false
  expect s!"the rewrite's {Raw.sinkPassTags.size} passed tags are the quiet operations" true
    (Raw.sinkPassTags.all passes && !passes "load" &&
      decodedTags.all fun t => !passes t || Raw.sinkPassTags.contains t || Raw.isDbgTag t)
  let (pre, post) ← IO.ofExcept (decoded Raw.sinkPastChecks (rawSinkWith #[] #[rawCall]))
  expect "the rewrite stops a formation at a call after the check, bound to ≼" true
    (CanonCertificate.sinkBound pre post &&
      post.body.map (·.id) == #[0, 1, 2, 4, 5, 3, 10, 9])
  let body (is : Array Inst) : Func := fn #[3, 4, 5] (#[⟨0, 3, .arg 0⟩, ⟨1, 4, .arg 1⟩, ⟨4, 5, .arg 2⟩] ++ is)
  let form : Inst := ⟨2, 3, .ptrAdd false (.inst 0) (.inst 1)⟩
  let ret : Inst := ⟨9, 1, .ret (.inst 2)⟩
  let past (label : String) (want : Bool) (between : Array Inst) : IO Unit :=
    expect label want (CanonCertificate.sinkBound (body (#[form] ++ between ++ #[check, ret]))
      (body (between ++ #[check, form, ret])))
  past "formation past a comparison and a check bound" true #[⟨10, 5, .cmp .lt (.inst 1) (.inst 1)⟩]
  past "formation past another formation bound" true #[⟨10, 3, .ptrAdd false (.inst 0) (.inst 1)⟩]
  past "formation past debug information bound" true #[⟨10, 0, .line 7⟩]
  past "formation past a store rejected" false #[⟨10, 0, .store (.inst 0) (.int 2 1)⟩]
  past "formation past a load rejected" false #[⟨10, 2, .load (.inst 0)⟩]
  past "formation past an alloc rejected" false #[⟨10, 3, .alloc⟩]
  past "formation past a loop rejected" false #[⟨10, 1, .loop #[⟨11, 1, .«repeat» 10⟩]⟩]
  past "formation past its reader rejected" false #[⟨10, 5, .cmp .eq (.inst 2) (.inst 0)⟩]
  past "formation past a nested reader rejected" false
    #[⟨10, 0, .block #[⟨11, 1, .br 10 (.inst 2)⟩]⟩]
  -- A block that is no safety check: its `else` body returns.
  past "formation past a block that is no check rejected" false
    #[⟨10, 0, .block #[⟨11, 1, .condBr (.inst 4) #[⟨12, 1, .br 10 .void⟩] #[⟨13, 1, .ret (.inst 0)⟩]⟩]⟩]
  -- A safety check whose `else` body calls a panic handler, as Sema emits it; a call of
  -- anything else there makes the block no check.
  let checkBy (callee : String) : Inst := ⟨5, 0, .block #[⟨6, 1, .condBr (.inst 4) #[⟨7, 1, .br 5 .void⟩]
    #[⟨8, 1, .call (.func callee true) #[.inst 1, .inst 1]⟩, ⟨11, 1, .unreach⟩]⟩]⟩
  let pastBy (callee : String) : Bool :=
    CanonCertificate.sinkBound (body #[form, checkBy callee, ret]) (body #[checkBy callee, form, ret])
  expect "formation past a check that calls a panic handler bound" true
    (pastBy "debug.FullPanic((function 'defaultPanic')).outOfBounds")
  expect "formation past a block that calls another function rejected" false (pastBy "canon.g")
  -- A pointer cast moves as a formation does, alone and behind the formation that it casts.
  let (pre, post) ← IO.ofExcept (decoded Raw.sinkPastChecks rawCast)
  expect "formation and its cast past a null check bound to ≼" true
    (CanonCertificate.sinkBound pre post && post.body.map (·.id) == #[0, 4, 5, 3, 10, 9])
  expect "the certificate's relation of the two is ≼" true
    (CanonCertificate.boundRel pre post matches some .ub)
  expect "the kernel-checked cast bound" true (CanonCertificate.sinkBound castBefore castAfter)
  expect "cast moved earlier rejected" false (CanonCertificate.sinkBound castAfter castBefore)
  expect "the rewrite keeps a formation and its cast before a call" true
    (Raw.sinkPastChecks (rawCast #[{ rawCall with id := 11 }]) == rawCast #[{ rawCall with id := 11 }])
  let castTo (t : TyId) : Inst := ⟨2, t, .bitcast false (.inst 0)⟩
  let pastCast (label : String) (want : Bool) (between : Array Inst) (before after : Inst) : IO Unit :=
    expect label want (CanonCertificate.sinkBound (body (#[before] ++ between ++ #[check, ret]))
      (body (between ++ #[check, after, ret])))
  pastCast "cast past a check bound" true #[] (castTo 3) (castTo 3)
  pastCast "cast to an integer past a check rejected" false #[] (castTo 4) (castTo 4)
  pastCast "cast moved and retyped rejected" false #[] (castTo 3) (castTo 6)
  pastCast "cast past a store rejected" false #[⟨10, 0, .store (.inst 0) (.int 2 1)⟩] (castTo 3) (castTo 3)
  pastCast "cast past a call rejected" false #[⟨10, 0, .call (.func "g" false) #[]⟩] (castTo 3) (castTo 3)
  pastCast "cast past its reader rejected" false #[⟨10, 5, .cmp .eq (.inst 2) (.inst 0)⟩] (castTo 3) (castTo 3)
  -- Nothing else moves.
  expect "load moved past a check rejected" false
    (CanonCertificate.sinkBound (body #[⟨2, 2, .load (.inst 0)⟩, check, ⟨9, 1, .ret (.inst 2)⟩])
      (body #[check, ⟨2, 2, .load (.inst 0)⟩, ⟨9, 1, .ret (.inst 2)⟩]))
  -- A formation that binds an operand of the moved one may not be passed.
  expect "formation past the instruction that binds its operand rejected" false
    (CanonCertificate.sinkBound
      (fn #[3, 4, 5] #[⟨0, 3, .arg 0⟩, ⟨4, 5, .arg 2⟩, form, ⟨1, 4, .arg 1⟩, check, ret])
      (fn #[3, 4, 5] #[⟨0, 3, .arg 0⟩, ⟨4, 5, .arg 2⟩, ⟨1, 4, .arg 1⟩, check, form, ret]))
  -- In a nested body.
  let nest (is : Array Inst) : Func :=
    body #[⟨20, 1, .loop #[⟨21, 1, .condBr (.inst 4) is #[⟨22, 1, .«repeat» 20⟩]⟩]⟩]
  expect "formation past a check in a nested body bound" true
    (CanonCertificate.sinkBound (nest #[form, check, ret]) (nest #[check, form, ret]))
