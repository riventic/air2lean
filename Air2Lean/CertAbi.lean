import Air2Lean.CertIndirect

/-!
# Certificates of calls with C-ABI conversions

The generated call converts each differing argument before the call and the result after it, one
`Zig.abiPtr` or `Zig.abiPtrOpt` each (`Emit.abiConvExpr`), and so does `Sem.callFn`, by the caller's row for
the callee (`Func.abiCall?`). A certificate states the row of each call as a fact that the kernel evaluates
(`abiFacts`), so `callFn` unfolds to the row's conversions. The rules here turn them into the generated
terms.
-/

namespace Air2Lean

namespace Sem

/-- The pointer of an optional one, as a value. -/
theorem ptrOfOptional_value (x : Option Zig.Ptr) :
    (Zig.ptrOfOptional <$> (Value.ofOpt Value.ptr x).asOptPtr : Zig.Result Zig.Ptr) = pure (Zig.ptrOfOptional x) := by
  cases x <;> rfl

theorem asOptPtr_optNone : Value.optNone.asOptPtr = pure none := rfl

theorem asOptPtr_optSome (p : Zig.Ptr) : (Value.optSome (.ptr p)).asOptPtr = pure (some p) := rfl

theorem nonNull_eq (c : AbiPtrConv) : c.nonNull = (c.dst == .plain && !(c.src == .plain)) := rfl

theorem form_plain_plain : (AbiPtrForm.plain == .plain) = true := rfl
theorem form_plain_nullable : (AbiPtrForm.plain == .nullable) = false := rfl
theorem form_plain_optional : (AbiPtrForm.plain == .optional) = false := rfl
theorem form_nullable_plain : (AbiPtrForm.nullable == .plain) = false := rfl
theorem form_nullable_nullable : (AbiPtrForm.nullable == .nullable) = true := rfl
theorem form_nullable_optional : (AbiPtrForm.nullable == .optional) = false := rfl
theorem form_optional_plain : (AbiPtrForm.optional == .plain) = false := rfl
theorem form_optional_nullable : (AbiPtrForm.optional == .nullable) = false := rfl
theorem form_optional_optional : (AbiPtrForm.optional == .optional) = true := rfl

attribute [air_sem] callFn ptrOfOptional_value asOptPtr_optNone asOptPtr_optSome abiArgs abiConv? abiConv AbiCall.param? nonNull_eq
  form_plain_plain form_plain_nullable form_plain_optional form_nullable_plain form_nullable_nullable
  form_nullable_optional form_optional_plain form_optional_nullable form_optional_optional
  Option.join_some Option.map_some Option.map_none Option.isNone_some Option.isNone_none

end Sem

namespace Certificate

/-- Per call of `f`, a function with conversions, the row that converts it, if any (`Sem.callFn`): the direct
calls of `callees`, and the calls through a pointer of each called type. `air`: the AIR of `f` in the
certificate. -/
def abiFacts (program : Program) (f : Func) (callees : Array String) (air : String) : Array String := Id.run do
  if f.abiCalls.isEmpty then return #[]
  let mut out := #[]
  let mut names := []
  let row (name : String) (via : Option String) : String := match f.abiCall? name via with
    | some c => s!"some ({(repr c).pretty (width := 1000000)})"
    | none => "none"
  let quote (via : Option String) : String := match via with
    | some tn => s!"(some {tn.quote})"
    | none => "none"
  let mut calls := callees.toList.map fun n => (n, none)
  for (_, t) in indirectTys f do
    let (some tn, some (rows, _)) := (fnPtrTyName? f.types t, program.fnRowsAt f t) | continue
    out := out.push s!"theorem {air}_via{t} : {air}.viaTy? (some {t}) = some {tn.quote} := by decide +kernel"
    names := s!"{air}_via{t}" :: names
    calls := calls ++ rows.filterMap fun (_, name) => name.map (·, some tn)
  for ((name, via), k) in calls.eraseDups.zipIdx do
    out := out.push s!"theorem {air}_abi{k} : {air}.abiCall? {name.quote} {quote via} =\n    {row name via} := by rfl"
    names := s!"{air}_abi{k}" :: names
  return out ++ #[s!"attribute [local air_sem] {" ".intercalate names.reverse}", ""]

end Air2Lean.Certificate
