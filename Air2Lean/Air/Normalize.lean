import Air2Lean.Air.Canon

/-!
# Per-version normalizer

`normalize : Raw.RawFunc → Except String Func` turns the raw, tag-agnostic JSON mirror
(`Air2Lean/Air/Json.lean`) into the version-independent IR (`Air2Lean/Air/Op.lean`). The AIR
tag table lives here; every other version or target fact is the function's `Dialect`
(`Air2Lean/Air/Dialect.lean`), derived from its profile. `Check.lean` and `Emit.lean` never see
a `Raw.RawFunc` or a tag string.

One tag table serves every supported version: no subset tag differs between 0.14.1, 0.15.2 and
0.16.0 (`zig-patch/<version>/TAGS.md`). Zig 0.17.1's renamed and split tags are mapped back to
the 0.16.0 spelling by `Canon.lean`'s `versionTags` (which `normalizeCanonical` also
applies, so either spelling decodes alike; no alias target is an alias key, so a second
application changes nothing: `CanonTags.lean` checks it) after `Raw.checkTags` has
rejected a tag that the file's version does not have. Likewise `normalizeCanonical` ranks the
`arg` indices (`Raw.argRanks`; both through `Raw.decodeRaw`, and a canonical function decodes as
itself, `Raw.decodesAsItself`). The table below reads the result, plus
`div_ceil` and `array_to_vector`,
which only 0.17.1 has (`union_from_enum` and `spirv_runtime_array_len` stay rejected). To add a
Zig version: add it to `ZigVersion` (`Air2Lean/Air/Dialect.lean`); if a subset tag differs, add a
version case to `normalizeOp` (`PLAN.md` §Zig version support).
-/

namespace Air2Lean

def arg1 (fnName : String) (raw : Raw.RawInst) (strict : Bool := false) : Except String Val := do
  if strict && raw.args.size != 1 then
    throw s!"{fnName}: inst {raw.id}: tag '{raw.tag}' needs exactly 1 arg"
  match raw.args[0]? with
  | some v => pure v
  | none => throw s!"{fnName}: inst {raw.id}: tag '{raw.tag}' needs 1 arg"

def arg2 (fnName : String) (raw : Raw.RawInst) (strict : Bool := false) : Except String (Val × Val) := do
  if strict && raw.args.size != 2 then
    throw s!"{fnName}: inst {raw.id}: tag '{raw.tag}' needs exactly 2 args"
  match raw.args[0]?, raw.args[1]? with
  | some a, some b => pure (a, b)
  | _, _ => throw s!"{fnName}: inst {raw.id}: tag '{raw.tag}' needs 2 args"

def arg3 (fnName : String) (raw : Raw.RawInst) : Except String (Val × Val × Val) :=
  match raw.args[0]?, raw.args[1]?, raw.args[2]? with
  | some a, some b, some c => pure (a, b, c)
  | _, _, _ => throw s!"{fnName}: inst {raw.id}: tag '{raw.tag}' needs 3 args"

/-- `std.builtin.AtomicOrder` field name → `AtomicOrder`. -/
def parseOrder (fnName : String) (raw : Raw.RawInst) (field : String) (s : String) :
    Except String AtomicOrder :=
  match s with
  | "unordered" => pure .unordered
  | "monotonic" => pure .monotonic
  | "acquire" => pure .acquire
  | "release" => pure .release
  | "acq_rel" => pure .acqRel
  | "seq_cst" => pure .seqCst
  | _ => throw s!"{fnName}: inst {raw.id}: unknown '{field}' value '{s}'"

/-- `std.builtin.AtomicRmwOp` field name → `RmwOp`. -/
def parseRmwOp (fnName : String) (raw : Raw.RawInst) (s : String) : Except String RmwOp :=
  match s with
  | "Xchg" => pure .xchg
  | "Add" => pure .add
  | "Sub" => pure .sub
  | "And" => pure .and
  | "Nand" => pure .nand
  | "Or" => pure .or
  | "Xor" => pure .xor
  | "Max" => pure .max
  | "Min" => pure .min
  | _ => throw s!"{fnName}: inst {raw.id}: unknown 'op' value '{s}'"

/-- Known compiler-state/effect tags that remain rejected, with their reasons. This classifies
reasons, not support or compiler-version membership; the inventory selects actual enum members. -/
def runtimeTagReasons : Array (Array String × String) := #[
  (#["inferred_alloc", "inferred_alloc_comptime"],
    "unresolved inferred allocation is outside analyzed-AIR translation; inspect the compiler/export stage rather than treating it as alloc"),
  (#["legalize_vec_store_elem", "legalize_vec_elem_val", "legalize_compiler_rt_call"],
    "compiler legalization tags are outside the analyzed-AIR export contract; inspect the exporter hook and profile.export_stage"),
  (#["runtime_nav_ptr"],
    "runtime TLS/extern navigation pointers require identity and lifetime semantics outside the model; constant global pointers are not a substitute"),
  (#["spirv_runtime_array_len"],
    "SPIR-V runtime arrays exist only on SPIR-V targets, outside the x86_64-linux/aarch64-macos model"),
  (#["union_from_enum"],
    "Zig 0.17.1's enum-to-tagged-union coercion is outside the subset; the union model has no tag-only conversion")]

/-- The reason for a tag in `runtimeTagReasons`. -/
def runtimeTagReason? (tag : String) : Option String :=
  (runtimeTagReasons.find? (·.1.contains tag)).map (·.2)

/-- The marker of every fast-math tag (`add_optimized`, `int_from_float_optimized_safe`). -/
def fastMathMarker : String := "_optimized"

/-- `tag` is an operation under `@setFloatMode(.optimized)`. -/
def isFlaggedTag (tag : String) : Bool := (tag.splitOn fastMathMarker).length > 1

/-- The tag of the same operation without the flag. -/
def strictTag (tag : String) : String := "".intercalate (tag.splitOn fastMathMarker)

/-- What the translation of flagged operations rests on (`docs/research/F03.md`). -/
def optimizedFloatPremise : String :=
  "a flagged float operation is translated under premise MTH-09, which covers a region that no computed \
    float enters from outside, compiled by the LLVM backend for x86_64-linux or aarch64-macos"

/-- Reason and guidance for a flagged operation that is not translated. -/
def optimizedFloatGuidance : String :=
  "fast-math permits reassociation and value changes: " ++ optimizedFloatPremise ++
    "; remove @setFloatMode(.optimized) from the function, or make its float operations one region"

/-- Reason and guidance (`reason; guidance`) for tags the exporter marks `unsupported`.
`scripts/coverage.py` requires a reason for every such tag of every supported compiler. -/
def exporterTagReasons : Array (Array String × String) := #[
  (#["assembly"],
    "0.14.1 inline-assembly AIR uses a layout the exporter does not decode; translate assembly wrappers with Zig 0.15.2 or 0.16.0 (docs/generated-code.md, Inline asm)"),
  (#["breakpoint"],
    "@breakpoint debugger traps have no modelled effect; remove @breakpoint from translated functions or guard it behind a comptime flag"),
  (#["frame_addr"],
    "@frameAddress exposes machine stack addresses outside the memory model; pass any needed identity as an explicit argument"),
  (#["error_set_has_value"],
    "the @errorCast safety check needs the finalized compiler error set beyond analyzed-AIR export; cast to a superset error set or switch on the error explicitly"),
  (#["prefetch"],
    "@prefetch cache hints have no modelled effect; remove @prefetch from translated functions"),
  (#["wasm_memory_size", "wasm_memory_grow"],
    "WebAssembly linear-memory builtins are outside the qualified targets; keep them out of translated functions"),
  (#["addrspace_cast"],
    "@addrSpaceCast between non-generic address spaces is outside the memory model; use generic address-space pointers in translated functions"),
  (#["c_va_arg", "c_va_copy", "c_va_end", "c_va_start"],
    "C variadic argument state is outside the calling-convention model; export fixed-arity functions instead"),
  (#["work_item_id", "work_group_size", "work_group_id"],
    "GPU work-item builtins are outside the qualified targets; keep them out of translated functions")]

/-- The reason for a tag in `exporterTagReasons`. -/
def exporterTagReason? (tag : String) : Option String :=
  (exporterTagReasons.find? (·.1.contains tag)).map (·.2)

/-- Message suffix for a marked tag: its reviewed reason and guidance, if any. -/
def markedTagGuidance (tag : String) : String :=
  if isFlaggedTag tag then s!": {optimizedFloatGuidance}"
  else match exporterTagReason? tag with
    | some reason => s!": {reason}"
    | none => ""

/-- A `runtime_nav_ptr` that names its global (the current exporter): `Check.lean` admits it
for a `threadlocal` global only (`docs/generated-code.md` §Thread-local storage). Without the
global, or with the exporter's unsupported marker, it keeps its rejection. -/
def runtimeNavGlobal? (raw : Raw.RawInst) : Option Nat :=
  if raw.tag == "runtime_nav_ptr" && !raw.unsupported then raw.global else none

/-- The reason for an error-return-trace tag that reaches `normalizeOp`: `Canon.errTraces`
resolves every one that has a current trace. -/
def errTraceTagReason : String :=
  "an error-return-trace operation outside a function with an error return trace (a hidden \
    `err_trace` parameter or an earlier `set_err_return_trace`), or an older exporter's \
    `unsupported` marker; export with error tracing by a patched compiler built from this tree \
    (docs/air-json.md §Error return trace)"

/-- The reason a tag that reaches `normalizeOp` is rejected before decoding, if any. -/
def stateTagReason? (tag : String) : Option String :=
  (runtimeTagReason? tag).orElse fun _ =>
    if (Raw.errTraceTags.lookup tag).isSome then some errTraceTagReason else none

/-- An unmarked `ret_addr` that reaches `normalizeOp` is the oracle op of
`--allocator-model translated` (`Raw.admitRetAddr`; `Canon.errTraces` leaves it there and
resolves every other unmarked one). A marked one keeps the error-return-trace reason. -/
def oracleRetAddr (raw : Raw.RawInst) : Bool :=
  raw.tag == "ret_addr" && !raw.unsupported

private def rejectRuntimeTag (fnName : String) (raw : Raw.RawInst) : Except String Unit := do
  if (runtimeNavGlobal? raw).isSome || oracleRetAddr raw then return
  if let some reason := stateTagReason? raw.tag then
    throw s!"{fnName}: inst {raw.id}: tag '{raw.tag}': {reason}"

mutual

/-- The AIR tag table, shared by every supported version. -/
partial def normalizeOp (fnName : String) (raw : Raw.RawInst) : Except String Op := do
  -- Fast-math tags, first: the operation of the strict tag, flagged (`Op.flagged?`).
  if isFlaggedTag raw.tag then
    if raw.unsupported then
      throw s!"{fnName}: inst {raw.id}: the export has no operands of '{raw.tag}'; export the function \
        again with the current exporter"
    let strict ← normalizeOp fnName { raw with tag := strictTag raw.tag }
    let some op := strict.flagged?
      | throw s!"{fnName}: inst {raw.id}: unknown AIR tag '{raw.tag}' (no flagged operation)"
    return op
  rejectRuntimeTag fnName raw
  if raw.unsupported then
    throw s!"{fnName}: inst {raw.id}: tag '{raw.tag}' is unsupported by the exporter{markedTagGuidance raw.tag}"
  match raw.tag with
  -- Reached only under `--allocator-model translated` (`Raw.admitRetAddr`); std mode keeps the
  -- exporter's `unsupported` marker and rejects above.
  | "ret_addr" => return .retAddr
  | "arg" =>
    let some p := raw.param
      | throw s!"{fnName}: inst {raw.id}: 'arg' needs 'param'"
    return .arg p
  | "add" => let (a, b) ← arg2 fnName raw; return .arith .add .unchecked a b
  | "add_safe" => let (a, b) ← arg2 fnName raw; return .arith .add .checked a b
  | "add_wrap" => let (a, b) ← arg2 fnName raw; return .arith .add .wrap a b
  | "add_sat" => let (a, b) ← arg2 fnName raw; return .arith .add .sat a b
  | "sub" => let (a, b) ← arg2 fnName raw; return .arith .sub .unchecked a b
  | "sub_safe" => let (a, b) ← arg2 fnName raw; return .arith .sub .checked a b
  | "sub_wrap" => let (a, b) ← arg2 fnName raw; return .arith .sub .wrap a b
  | "sub_sat" => let (a, b) ← arg2 fnName raw; return .arith .sub .sat a b
  | "mul" => let (a, b) ← arg2 fnName raw; return .arith .mul .unchecked a b
  | "mul_safe" => let (a, b) ← arg2 fnName raw; return .arith .mul .checked a b
  | "mul_wrap" => let (a, b) ← arg2 fnName raw; return .arith .mul .wrap a b
  | "mul_sat" => let (a, b) ← arg2 fnName raw; return .arith .mul .sat a b
  | "div_trunc" => let (a, b) ← arg2 fnName raw; return .div .divTrunc a b
  | "div_floor" => let (a, b) ← arg2 fnName raw; return .div .divFloor a b
  | "div_exact" => let (a, b) ← arg2 fnName raw; return .div .divExact a b
  | "div_ceil" => let (a, b) ← arg2 fnName raw true; return .div .divCeil a b
  | "div_float" => let (a, b) ← arg2 fnName raw; return .divFloat a b
  | "rem" => let (a, b) ← arg2 fnName raw; return .div .rem a b
  | "mod" => let (a, b) ← arg2 fnName raw; return .div .mod a b
  | "min" => let (a, b) ← arg2 fnName raw; return .minMax false a b
  | "max" => let (a, b) ← arg2 fnName raw; return .minMax true a b
  | "add_with_overflow" => let (a, b) ← arg2 fnName raw; return .withOverflow .add a b
  | "sub_with_overflow" => let (a, b) ← arg2 fnName raw; return .withOverflow .sub a b
  | "mul_with_overflow" => let (a, b) ← arg2 fnName raw; return .withOverflow .mul a b
  | "shl_with_overflow" => let (a, b) ← arg2 fnName raw true; return .shlWithOverflow a b
  | "clz" => let a ← arg1 fnName raw true; return .countBits .clz a
  | "ctz" => let a ← arg1 fnName raw true; return .countBits .ctz a
  | "popcount" => let a ← arg1 fnName raw true; return .countBits .popcount a
  | "byte_swap" => let a ← arg1 fnName raw true; return .permuteBits .byteSwap a
  | "bit_reverse" => let a ← arg1 fnName raw true; return .permuteBits .bitReverse a
  | "bit_and" => let (a, b) ← arg2 fnName raw; return .bit .and a b
  | "bit_or" => let (a, b) ← arg2 fnName raw; return .bit .or a b
  | "xor" => let (a, b) ← arg2 fnName raw; return .bit .xor a b
  | "not" => let a ← arg1 fnName raw; return .not a
  | "neg" => let a ← arg1 fnName raw; return .neg a
  | "abs" => let a ← arg1 fnName raw; return .abs a
  | "sqrt" => let a ← arg1 fnName raw; return .sqrt a
  | "floor" => let a ← arg1 fnName raw; return .floatRound .floor a
  | "ceil" => let a ← arg1 fnName raw; return .floatRound .ceil a
  | "trunc_float" => let a ← arg1 fnName raw; return .floatRound .trunc a
  | "round" => let a ← arg1 fnName raw; return .floatRound .round a
  | "sin" => let a ← arg1 fnName raw; return .libm .sin a
  | "cos" => let a ← arg1 fnName raw; return .libm .cos a
  | "tan" => let a ← arg1 fnName raw; return .libm .tan a
  | "exp" => let a ← arg1 fnName raw; return .libm .exp a
  | "exp2" => let a ← arg1 fnName raw; return .libm .exp2 a
  | "log" => let a ← arg1 fnName raw; return .libm .log a
  | "log2" => let a ← arg1 fnName raw; return .libm .log2 a
  | "log10" => let a ← arg1 fnName raw; return .libm .log10 a
  | "mul_add" => let (a, b, c) ← arg3 fnName raw; return .mulAdd a b c
  | "fptrunc" | "fpext" => let a ← arg1 fnName raw; return .floatConv a
  | "float_from_int" => let a ← arg1 fnName raw; return .floatFromInt a
  | "int_from_float" => let a ← arg1 fnName raw; return .intFromFloat false a
  | "int_from_float_safe" => let a ← arg1 fnName raw; return .intFromFloat true a
  | "shl" => let (a, b) ← arg2 fnName raw; return .shift .shl a b
  | "shl_exact" => let (a, b) ← arg2 fnName raw; return .shift .shlExact a b
  | "shl_sat" => let (a, b) ← arg2 fnName raw; return .shift .shlSat a b
  | "shr" => let (a, b) ← arg2 fnName raw; return .shift .shr a b
  | "shr_exact" => let (a, b) ← arg2 fnName raw; return .shift .shrExact a b
  | "cmp_lt" => let (a, b) ← arg2 fnName raw; return .cmp .lt a b
  | "cmp_lte" => let (a, b) ← arg2 fnName raw; return .cmp .le a b
  | "cmp_eq" => let (a, b) ← arg2 fnName raw; return .cmp .eq a b
  | "cmp_neq" => let (a, b) ← arg2 fnName raw; return .cmp .ne a b
  | "cmp_gte" => let (a, b) ← arg2 fnName raw; return .cmp .ge a b
  | "cmp_gt" => let (a, b) ← arg2 fnName raw; return .cmp .gt a b
  | "cmp_vector" =>
    let (a, b) ← arg2 fnName raw
    let some opName := raw.op
      | throw s!"{fnName}: inst {raw.id}: 'cmp_vector' needs 'op'"
    let op ← match opName with
      | "lt" => pure .lt | "lte" => pure .le | "eq" => pure .eq
      | "gte" => pure .ge | "gt" => pure .gt | "neq" => pure .ne
      | other => throw s!"{fnName}: inst {raw.id}: unknown compare op '{other}'"
    return .cmp op a b
  | "splat" => let a ← arg1 fnName raw; return .splat a
  | "select" =>
    let (a, b, pred) ← arg3 fnName raw
    return .select pred a b
  | "reduce" =>
    let a ← arg1 fnName raw
    let some opName := raw.op
      | throw s!"{fnName}: inst {raw.id}: 'reduce' needs 'op'"
    let op ← match opName with
      | "And" => pure .and | "Or" => pure .or | "Xor" => pure .xor
      | "Min" => pure .min | "Max" => pure .max | "Add" => pure .add | "Mul" => pure .mul
      | other => throw s!"{fnName}: inst {raw.id}: unknown reduce op '{other}'"
    return .reduce op a
  | "shuffle_one" | "shuffle_two" | "shuffle" =>
    let some a := raw.args[0]?
      | throw s!"{fnName}: inst {raw.id}: '{raw.tag}' needs at least 1 arg"
    return .shuffle a raw.args[1]? raw.mask
  -- Zig 0.17.1 only (`Canon.tagsOnly017` rejects it in another version's file).
  | "array_to_vector" => let a ← arg1 fnName raw true; return .arrayToVector a
  | "bool_and" => let (a, b) ← arg2 fnName raw; return .boolAnd a b
  | "bool_or" => let (a, b) ← arg2 fnName raw; return .boolOr a b
  | "intcast" => let a ← arg1 fnName raw; return .intCast false a
  | "intcast_safe" => let a ← arg1 fnName raw; return .intCast true a
  | "trunc" => let a ← arg1 fnName raw; return .trunc a
  | "bitcast" => let a ← arg1 fnName raw; return .bitcast false a
  -- 0.17.1's `bit_cast_safe` (Canon keeps it apart from `bit_cast`, `Canon.tagAliases017`).
  | "bitcast_safe" => let a ← arg1 fnName raw; return .bitcast true a
  | "is_null" => let a ← arg1 fnName raw; return .isNull a
  | "is_non_null" => let a ← arg1 fnName raw; return .isNonNull a
  | "optional_payload" => let a ← arg1 fnName raw; return .optPayload a
  | "wrap_optional" => let a ← arg1 fnName raw; return .wrapOptional a
  | "is_null_ptr" => let a ← arg1 fnName raw; return .isNullPtr true a
  | "is_non_null_ptr" => let a ← arg1 fnName raw; return .isNullPtr false a
  | "optional_payload_ptr" => let a ← arg1 fnName raw; return .optPayloadPtr false a
  | "optional_payload_ptr_set" => let a ← arg1 fnName raw; return .optPayloadPtr true a
  | "is_err_ptr" => let a ← arg1 fnName raw; return .isErrPtr true a
  | "is_non_err_ptr" => let a ← arg1 fnName raw; return .isErrPtr false a
  | "unwrap_errunion_payload_ptr" => let a ← arg1 fnName raw; return .errPayloadPtr false a
  | "errunion_payload_ptr_set" => let a ← arg1 fnName raw; return .errPayloadPtr true a
  | "unwrap_errunion_err_ptr" => let a ← arg1 fnName raw; return .errCodePtr a
  | "is_err" => let a ← arg1 fnName raw; return .isErr a
  | "is_non_err" => let a ← arg1 fnName raw; return .isNonErr a
  | "unwrap_errunion_payload" => let a ← arg1 fnName raw; return .errPayload a
  | "unwrap_errunion_err" => let a ← arg1 fnName raw; return .errCode a
  | "wrap_errunion_payload" => let a ← arg1 fnName raw; return .wrapErrPayload a
  | "wrap_errunion_err" => let a ← arg1 fnName raw; return .wrapErr a
  | "is_named_enum_value" => let a ← arg1 fnName raw; return .isNamedEnum a
  | "get_union_tag" => let a ← arg1 fnName raw; return .unionTag a
  | "union_init" =>
    let a ← arg1 fnName raw
    let some idx := raw.index
      | throw s!"{fnName}: inst {raw.id}: 'union_init' needs 'index'"
    return .unionInit idx a
  | "alloc" | "ret_ptr" => return .alloc
  | "runtime_nav_ptr" =>
    let some g := runtimeNavGlobal? raw
      | throw s!"{fnName}: inst {raw.id}: 'runtime_nav_ptr' needs 'global'"
    unless raw.args.isEmpty do
      throw s!"{fnName}: inst {raw.id}: 'runtime_nav_ptr' has no args"
    return .runtimeNavPtr g
  | "struct_field_ptr" =>
    let a ← arg1 fnName raw
    let some idx := raw.index
      | throw s!"{fnName}: inst {raw.id}: 'struct_field_ptr' needs 'index'"
    return .fieldPtr a idx
  | "struct_field_ptr_index_0" => let a ← arg1 fnName raw; return .fieldPtr a 0
  | "struct_field_ptr_index_1" => let a ← arg1 fnName raw; return .fieldPtr a 1
  | "struct_field_ptr_index_2" => let a ← arg1 fnName raw; return .fieldPtr a 2
  | "struct_field_ptr_index_3" => let a ← arg1 fnName raw; return .fieldPtr a 3
  | "field_parent_ptr" =>
    let a ← arg1 fnName raw
    let some idx := raw.index
      | throw s!"{fnName}: inst {raw.id}: 'field_parent_ptr' needs 'index'"
    return .fieldParentPtr a idx
  | "set_union_tag" => let (a, b) ← arg2 fnName raw; return .setUnionTag a b
  | "ret_load" => let a ← arg1 fnName raw; return .retLoad a
  | "load" => let a ← arg1 fnName raw; return .load a
  | "store" | "store_safe" => let (a, b) ← arg2 fnName raw; return .store a b
  | "atomic_load" =>
    let a ← arg1 fnName raw
    let some orderS := raw.order
      | throw s!"{fnName}: inst {raw.id}: 'atomic_load' needs 'order'"
    let order ← parseOrder fnName raw "order" orderS
    return .atomicLoad a order
  | "atomic_store_unordered" | "atomic_store_monotonic" | "atomic_store_release"
  | "atomic_store_seq_cst" =>
    let (a, b) ← arg2 fnName raw
    let order ← parseOrder fnName raw "order" ((raw.tag.splitOn "atomic_store_").getLastD "")
    return .atomicStore a b order
  | "atomic_rmw" =>
    let (a, b) ← arg2 fnName raw
    let some rmwOpS := raw.rmwOp
      | throw s!"{fnName}: inst {raw.id}: 'atomic_rmw' needs 'op'"
    let some orderS := raw.order
      | throw s!"{fnName}: inst {raw.id}: 'atomic_rmw' needs 'order'"
    let op ← parseRmwOp fnName raw rmwOpS
    let order ← parseOrder fnName raw "order" orderS
    return .atomicRmw op order a b
  | "cmpxchg_weak" | "cmpxchg_strong" =>
    let (ptr, expected, new) ← arg3 fnName raw
    let some succS := raw.successOrder
      | throw s!"{fnName}: inst {raw.id}: '{raw.tag}' needs 'success_order'"
    let some failS := raw.failureOrder
      | throw s!"{fnName}: inst {raw.id}: '{raw.tag}' needs 'failure_order'"
    let succ ← parseOrder fnName raw "success_order" succS
    let fail ← parseOrder fnName raw "failure_order" failS
    return .cmpxchg (raw.tag == "cmpxchg_weak") ptr expected new succ fail
  | "slice_len" => let a ← arg1 fnName raw; return .sliceLen a
  | "slice_elem_val" => let (a, b) ← arg2 fnName raw; return .sliceElemVal a b
  | "ptr_add" => let (a, b) ← arg2 fnName raw; return .ptrAdd false a b
  | "ptr_sub" => let (a, b) ← arg2 fnName raw; return .ptrAdd true a b
  | "ptr_elem_ptr" | "slice_elem_ptr" => let (a, b) ← arg2 fnName raw; return .elemPtr a b
  | "ptr_elem_val" => let (a, b) ← arg2 fnName raw; return .ptrElemVal a b
  | "array_elem_val" => let (a, b) ← arg2 fnName raw; return .arrayElemVal a b
  | "slice" => let (a, b) ← arg2 fnName raw; return .slice a b
  | "slice_ptr" => let a ← arg1 fnName raw; return .slicePtr a
  | "array_to_slice" => let a ← arg1 fnName raw; return .arrayToSlice a
  | "ptr_slice_len_ptr" => let a ← arg1 fnName raw; return .sliceFieldPtr true a
  | "ptr_slice_ptr_ptr" => let a ← arg1 fnName raw; return .sliceFieldPtr false a
  | "memset" | "memset_safe" => let (a, b) ← arg2 fnName raw; return .memset a b
  | "memcpy" => let (a, b) ← arg2 fnName raw; return .memcpy false a b
  | "memmove" => let (a, b) ← arg2 fnName raw; return .memcpy true a b
  | "tag_name" => let a ← arg1 fnName raw; return .tagName a
  | "error_name" => let a ← arg1 fnName raw; return .errorName a
  | "cmp_lt_errors_len" | "cmp_lte_errors_len" => let a ← arg1 fnName raw; return .errorsLenLe a
  | "vector_store_elem" =>
    let [p, i, v] := raw.args.toList
      | throw s!"{fnName}: inst {raw.id}: 'vector_store_elem' needs 3 args"
    return .vectorStoreElem p i v
  | "struct_field_val" =>
    let a ← arg1 fnName raw
    let some idx := raw.index
      | throw s!"{fnName}: inst {raw.id}: 'struct_field_val' needs 'index'"
    return .structFieldVal a idx
  | "aggregate_init" => return .aggregateInit raw.args
  | "block" | "dbg_inline_block" =>
    let body ← raw.body.mapM (normalizeInst fnName)
    return .block body
  | "loop" =>
    let body ← raw.body.mapM (normalizeInst fnName)
    return .loop body
  | "br" =>
    let some target := raw.target
      | throw s!"{fnName}: inst {raw.id}: 'br' needs 'target'"
    let v ← arg1 fnName raw
    return .br target v
  | "repeat" =>
    let some target := raw.target
      | throw s!"{fnName}: inst {raw.id}: 'repeat' needs 'target'"
    return .repeat target
  | "cond_br" =>
    let c ← arg1 fnName raw
    let thenBody ← raw.thenBody.mapM (normalizeInst fnName)
    let elseBody ← raw.elseBody.mapM (normalizeInst fnName)
    return .condBr c thenBody elseBody
  | "switch_br" | "loop_switch_br" =>
    if raw.tag == "loop_switch_br" && raw.args.size != 1 then
      throw s!"{fnName}: inst {raw.id}: loop_switch_br needs exactly 1 arg"
    let v ← arg1 fnName raw
    let cases ← raw.cases.mapM (normalizeCase fnName)
    let elseBody ← raw.elseBody.mapM (normalizeInst fnName)
    return if raw.tag == "loop_switch_br" then .loopSwitchBr v cases elseBody
      else .switchBr v cases elseBody
  | "switch_dispatch" =>
    unless raw.args.size == 1 do
      throw s!"{fnName}: inst {raw.id}: switch_dispatch needs exactly 1 arg"
    let some target := raw.target
      | throw s!"{fnName}: inst {raw.id}: 'switch_dispatch' needs 'target'"
    let v ← arg1 fnName raw
    return .switchDispatch target v
  | "try" | "try_cold" =>
    let v ← arg1 fnName raw
    let errBody ← raw.body.mapM (normalizeInst fnName)
    return .«try» v errBody
  | "try_ptr" | "try_ptr_cold" =>
    unless raw.args.size == 1 do
      throw s!"{fnName}: inst {raw.id}: tag '{raw.tag}' needs exactly 1 arg"
    let p ← arg1 fnName raw
    let errBody ← raw.body.mapM (normalizeInst fnName)
    return .tryPtr p errBody
  | "ret" | "ret_safe" => let v ← arg1 fnName raw; return .ret v
  | "unreach" => return .unreach
  | "trap" => return .trap
  | "dbg_stmt" =>
    let some line := raw.line
      | throw s!"{fnName}: inst {raw.id}: 'dbg_stmt' needs 'line'"
    return .line line
  | "dbg_var_ptr" | "dbg_var_val" | "dbg_arg_inline" | "dbg_empty_stmt" =>
    return .dbg raw.name raw.args[0]?
  | "assembly" =>
    let some a := raw.asm
      | throw s!"{fnName}: inst {raw.id}: 'assembly' needs asm data (schema ≥ 8)"
    let toOperand (o : Raw.RawAsmOperand) : AsmOperand :=
      { constraint := o.constraint, name := o.name, ref := o.ref }
    return .asm a.source a.isVolatile a.clobbers (a.outputs.map toOperand) (a.inputs.map toOperand)
  -- The four call tags differ only in tail-call and inlining hints. Any other `call*` tag
  -- is unknown: a future tag with other semantics fails closed.
  | "call" | "call_always_tail" | "call_never_tail" | "call_never_inline" =>
    let some callee := raw.callee
      | throw s!"{fnName}: inst {raw.id}: '{raw.tag}' needs 'callee'"
    return .call callee raw.args
  -- Fail closed: a tag is decoded only by an explicit arm above (and listed in `decodedTags`).
  | tag => throw s!"{fnName}: inst {raw.id}: unknown AIR tag '{tag}' (not in the tag table)"

partial def normalizeInst (fnName : String) (raw : Raw.RawInst) : Except String Inst := do
  -- The exporter deliberately omits ty for temporary inferred allocations. Preserve
  -- every other missing-ty error while giving these two tags their semantic reason.
  if raw.ty.isNone && (raw.tag == "inferred_alloc" || raw.tag == "inferred_alloc_comptime") then
    rejectRuntimeTag fnName raw
  let some ty := raw.ty
    | throw s!"{fnName}: inst {raw.id}: missing 'ty'"
  let op ← normalizeOp fnName raw
  return { id := raw.id, ty, op }

partial def normalizeCase (fnName : String) (raw : Raw.RawCase) :
    Except String SwitchCase := do
  let body ← raw.body.mapM (normalizeInst fnName)
  return { items := raw.items, ranges := raw.ranges, body }

end

/-- Every tag that `normalizeOp` decodes, in its arm order. `air2lean --print-op-table`
probes each; `tests/roadmap/op-effects` checks this list against `normalizeOp`'s arms. -/
def decodedTags : Array String := #[
  "ret_addr", "arg", "add", "add_safe", "add_wrap", "add_sat", "sub", "sub_safe", "sub_wrap", "sub_sat",
  "mul", "mul_safe", "mul_wrap", "mul_sat", "div_trunc", "div_floor", "div_exact", "div_ceil", "div_float",
  "rem", "mod", "min", "max", "add_with_overflow", "sub_with_overflow", "mul_with_overflow",
  "shl_with_overflow", "clz", "ctz", "popcount", "byte_swap", "bit_reverse", "bit_and", "bit_or",
  "xor", "not", "neg", "abs", "sqrt", "floor", "ceil", "trunc_float", "round", "sin", "cos",
  "tan", "exp", "exp2", "log", "log2", "log10", "mul_add", "fptrunc", "fpext", "float_from_int",
  "int_from_float", "int_from_float_safe", "shl", "shl_exact", "shl_sat", "shr", "shr_exact",
  "cmp_lt", "cmp_lte", "cmp_eq", "cmp_neq", "cmp_gte", "cmp_gt", "cmp_vector", "splat", "select",
  "reduce", "shuffle_one", "shuffle_two", "shuffle", "array_to_vector", "bool_and", "bool_or",
  "intcast", "intcast_safe", "trunc", "bitcast", "bitcast_safe", "is_null", "is_non_null", "optional_payload",
  "wrap_optional", "is_null_ptr", "is_non_null_ptr", "optional_payload_ptr",
  "optional_payload_ptr_set", "is_err_ptr", "is_non_err_ptr", "unwrap_errunion_payload_ptr",
  "errunion_payload_ptr_set", "unwrap_errunion_err_ptr", "is_err", "is_non_err",
  "unwrap_errunion_payload", "unwrap_errunion_err", "wrap_errunion_payload", "wrap_errunion_err",
  "is_named_enum_value", "get_union_tag", "union_init", "alloc", "ret_ptr", "runtime_nav_ptr",
  "struct_field_ptr",
  "struct_field_ptr_index_0", "struct_field_ptr_index_1", "struct_field_ptr_index_2",
  "struct_field_ptr_index_3", "field_parent_ptr", "set_union_tag", "ret_load", "load", "store",
  "store_safe", "atomic_load", "atomic_store_unordered", "atomic_store_monotonic",
  "atomic_store_release", "atomic_store_seq_cst", "atomic_rmw", "cmpxchg_weak", "cmpxchg_strong",
  "slice_len", "slice_elem_val", "ptr_add", "ptr_sub", "ptr_elem_ptr", "slice_elem_ptr",
  "ptr_elem_val", "array_elem_val", "slice", "slice_ptr", "array_to_slice", "ptr_slice_len_ptr",
  "ptr_slice_ptr_ptr", "memset", "memset_safe", "memcpy", "memmove", "tag_name", "error_name", "cmp_lt_errors_len", "cmp_lte_errors_len",
  "vector_store_elem",
  "struct_field_val", "aggregate_init", "block", "dbg_inline_block", "loop", "br", "repeat",
  "cond_br", "switch_br", "loop_switch_br", "switch_dispatch", "try", "try_cold", "try_ptr",
  "try_ptr_cold", "ret", "ret_safe", "unreach", "trap", "dbg_stmt", "dbg_var_ptr", "dbg_var_val",
  "dbg_arg_inline", "dbg_empty_stmt", "assembly", "call", "call_always_tail", "call_never_tail",
  "call_never_inline"]


/-- The supported `zig_version` spellings, newest first (`ZigVersion.all`). -/
def supportedVersions : List String := ZigVersion.all.map toString

/-- The layout of a lane pointer `*align(a:0:n:i) T` (`&v[i]` of `@Vector(n, T)`, `T` an integer,
a float or `bool` of `w` bits) as the bit-pointer that `Zig.loadLane`/`Zig.storeLane` take: the
vector's address, with the vector's integer of `n * w` bits as its host (`⌈n * w / 8⌉` bytes,
LLVM's store size) and the lane at bit `i * w`. `packedLanes` marks it. This is every lane
pointer type, of every lane width: up to 0.16.0 only lanes that are not a power-of-two number of
whole bytes have one (`&v[i]` of a `u32` lane is a plain `*u32` there), Zig 0.17.1 types every
`&v[i]` so. Any other lane pointer keeps its layout, which the checker rejects.

On a big-endian target (`endian`) lane 0 is the integer's most significant lane, so lane `i` is at
bit `(n - 1 - i) * w` (`Zig.laneBitOf`, `ZigLean/Endian.lean`; `tests/roadmap/big-endian`'s
`vector_lanes.zig` on s390x and mips64). -/
def lanePtrLayout (endian : Endian) (types : Array Ty) (child : TyId) (l : Layout) : Layout :=
  match l.vectorIndex, types[child]? with
  | some lane, some t =>
    let w := (laneBits? t).getD 0
    if w == 0 || l.bitOffset != 0 || lane ≥ l.hostSize then l
    else
      let bitOffset := match endian with
        | .little => lane * w
        | .big => (l.hostSize - 1 - lane) * w
      { l with hostSize := (l.hostSize * w + 7) / 8, bitOffset, packedLanes := true }
  | _, _ => l

/-- The layout of a lane pointer `*align(a:0:n:i) T` into an element-stride vector
(`Dialect.laneStridePtrs`). An integer or float lane: the vector's address with the lane's cell at
byte `i * @sizeOf(T)` (`Layout.laneStridePtr`; `hostSize`, the exporter's lane count `n`, cleared:
the access is not a bit-pointer's). A `bool` lane: the bit-pointer of `lanePtrLayout` (the
backend bit-packs a `bool` vector, `Zig.Vec.x86BoolEnc`). Any other lane pointer (a lane past `n`,
a vector field of a packed struct) keeps its layout, which the checker rejects. -/
def laneStrideLayout (endian : Endian) (types : Array Ty) (child : TyId) (l : Layout) : Layout :=
  match l.vectorIndex, types[child]? with
  | some _, some .bool => lanePtrLayout endian types child l
  | some lane, some t =>
    if (laneBits? t).isNone || l.bitOffset != 0 || lane ≥ l.hostSize then l
    else { l with hostSize := 0, stridedLanes := true }
  | _, _ => l

/-- E02: the address of an `extern fn` (`&ext_visit`, a named `extern` global of function type)
is a code address at the symbol's linker identity. It becomes the function block of the extern
callee `extern:<symbol>` (`externSymbol?`), so it enters the callable-address table (`fnRefs`)
like `&f` of a translated function, and `resolveExterns` binds it as it binds a direct extern
call: to the program's `export fn` of that symbol or to a registry model, else the program is
rejected (CALLEE_EXTERN_UNBOUND). A `noreturn` extern stays an extern global (rejected). -/
def externCodeGlobal (types : Array Ty) (g : Global) : Global :=
  match g.name, types[g.ty]? with
  | some n, some (.other tn) =>
    if g.isExtern && g.init.isNone && !g.threadlocal && tn.startsWith "fn (" &&
        !tn.endsWith " noreturn" && (externSymbol? n).isNone then
      let callee := "extern:" ++ n
      { g with name := some callee, isExtern := false, isConst := true,
               init := some (.func callee false) }
    else g
  | _, _ => g

/-- `body` with each flagged operation on integers as its strict twin. Sema flags every operation of an
optimized scope (a loop's counter too), and the backends read the flag only for floats
(`FuncGen.airAdd`, `cmp`). `mayBeFloat`: the operand's type is a float, float lanes, or not known. -/
partial def dropIntegerFlags (mayBeFloat : Val → Bool) (body : Array Inst) : Array Inst :=
  body.map fun i =>
    let i := i.mapBodies (dropIntegerFlags mayBeFloat)
    let operands : Array Val := match i.op with
      | .fastBin _ a b => #[a, b]
      | .fastUn _ a => #[a]
      | _ => #[]
    if operands.all mayBeFloat then i else { i with op := i.op.strictTwin }

/-- Tag interpretation after successful canonicalization. Shared by the ordinary
translator and diagnostic path so the rewrites are applied exactly once. -/
def normalizeCanonical (raw : Raw.RawFunc) : Except String Func := do
  let some version := raw.version?
    | throw s!"{raw.name}: {ZigVersion.unsupported raw.profile.zigVersion}"
  let dialect := Dialect.ofProfile version raw.profile
  -- A Zig 0.17.1 tag reads as its 0.16.0 spelling, and an `arg` reads the runtime slot of its
  -- source index's rank (`Raw.decodeRaw`), so a snapshot of `Raw.canonicalizeTraced` from
  -- before `versionTags` or `argRanks` decodes as after it. A canonical function decodes as
  -- itself (`Raw.decodesAsItself`, checked there).
  let decoded ← Raw.decodeRaw raw
  let tys : Std.HashMap InstId TyId := (Raw.flatten decoded.body).foldl (init := {}) fun m i =>
    match i.ty with | some ty => m.insert i.id ty | none => m
  let body := dropIntegerFlags (body := ← decoded.body.mapM (normalizeInst raw.name)) fun v =>
    !(v matches .bool _ | .void | .func ..) &&
      (match v with | .inst id => tys[id]? | v => v.constTy?).all (floatLanes raw.types)
  -- Sema's expanded `@enumFromInt` (Zig 0.14.1, self-hosted x86_64): its unchecked cast is
  -- checked by the instructions right after it (`Dialect.enumFromIntExpanded`).
  let body := if dialect.enumFromIntExpanded then checkExpandedEnumCasts raw.types body else body
  let body := unreachNoreturnPayloads raw.types body
  -- A lane pointer into a bit-packed vector (`tests/roadmap/vector-layouts/lanes.zig`) becomes
  -- a bit-pointer into the vector's integer, as LLVM lays it out (`Dialect.lanePtrBitPtrs`).
  let packedLanes := dialect.packedVectorLanes
  let stridedLanes := dialect.stridedVectorLanes
  let arrayLanes := dialect.arrayVectorLanes
  let unprobedLanes := dialect.vectorLayoutUnprobed
  let laneBitPtrs := dialect.lanePtrBitPtrs
  let laneStridePtrs := dialect.laneStridePtrs
  let f80Array := if packedLanes then dialect.llvmF80ArrayLanes else some false
  let laneArray := fun c : TyId =>
    if raw.types[c]? matches some (.float 80) then f80Array else some false
  -- The target's alignment caps (`Layout.alignCap`): an integer's (a packed struct's or packed
  -- union's backing integer's), a float's, a vector's; and an `f80`'s words in memory
  -- (`Layout.floatWords`).
  let intCap := dialect.intAlignCap
  let f80Words := dialect.f80Words
  let vecCap := dialect.vecAlignCap
  let layouts := raw.layouts.mapIdx fun i l =>
    let l := { l with ptrBytes := dialect.ptrBytes }
    match raw.types[i]? with
    | some (.int ..) | some (.struct _ "packed" _) | some (.union _ "packed" none _) =>
      { l with alignCap := intCap }
    | some (.float bits) =>
      let l := { l with alignCap := dialect.floatAlignCap bits }
      if bits == 80 then { l with floatWords := f80Words } else l
    | some (.vector _ c) =>
      let rule := laneArray c
      let packedLanes := packedLanes && rule == some false
      let stridedLanes := stridedLanes || rule == some true
      let arrayLanes := arrayLanes || rule == some true
      let unprobedLanes := unprobedLanes || rule.isNone
      { l with packedLanes, stridedLanes, arrayLanes, unprobedLanes, alignCap := vecCap,
               x86Avx := stridedLanes && dialect.x86VecAvx,
               x86BoolAvx := stridedLanes && dialect.x86VecBoolAvx,
               x86Avx512f := stridedLanes && dialect.x86VecAvx512f }
    | some (.ptr "one" _ c) =>
      let rule := laneArray c
      if laneBitPtrs && rule == some false then lanePtrLayout dialect.endian raw.types c l
      else if laneStridePtrs || (laneBitPtrs && rule == some true) then laneStrideLayout dialect.endian raw.types c l
      else l
    | _ => l
  return { dialect, name := raw.name, params := raw.params, ret := raw.ret,
           body, types := raw.types, layouts,
           globals := raw.globals.map (externCodeGlobal raw.types),
           identities := raw.identities, externs := raw.externs, exportDecl := raw.exportDecl,
           noalias := raw.noalias, uncheckedIb := raw.uncheckedIb,
           projections := raw.projections, fnTypes := raw.fnTypes,
           allocatorModel := raw.allocatorModel, ioModel := raw.ioModel, targetOs := BuildProfile.tripleOs raw.profile.targetTriple,
           libmKey := raw.profile.libmKey }

/-- `normalize`, with the Canon rewrites that fired when `track` (`Raw.CanonTrace.steps`), in
pipeline order, each with its actual input and output decoded (`none` if either does not decode:
the rewrite then stays trusted). -/
def normalizeTraced (raw : Raw.RawFunc) (track : Bool) :
    Except String (Func × Array (String × Option (Func × Func))) := do
  let trace ← Raw.canonicalizeTraced raw track
  let f ← normalizeCanonical trace.afterDebug
  let some (_, first, _) := trace.steps[0]? | return (f, #[])
  -- A rewrite that does not fire returns its input, so each fired rewrite's input is the output
  -- of the one before it: each snapshot decodes once.
  let decode (g : Raw.RawFunc) : Option Func := (normalizeCanonical g).toOption
  let steps := (trace.steps.foldl (init := (#[], decode first)) fun (acc, pre) (name, _, post) =>
    let post := decode post
    (acc.push (name, do pure (← pre, ← post)), post)).1
  return (f, steps)

/-- `RawFunc → Func`. Rejects a `zig_version` outside `ZigVersion.all`. -/
def normalize (raw : Raw.RawFunc) : Except String Func :=
  (·.1) <$> normalizeTraced raw false

/-- Actual normalized inputs and outputs of canonicalization's final debug-definition
rewrite. The ordinary path decodes only the final snapshot; certificate emission retains both. -/
def normalizeDebugTrace (raw : Raw.RawFunc) : Except String (Nat × Func × Func) := do
  let trace ← Raw.canonicalizeTraced raw false
  return (trace.offset, ← normalizeCanonical trace.beforeDebug, ← normalizeCanonical trace.afterDebug)

/-- The exporter's error numbering beside the AIR files (`error-table.air2lean`, L10), if any.
Read by the translator and by `--diagnostics-json` alike. -/
def readErrorTable (dir : System.FilePath) : IO (Option Raw.ErrorTableFile) := do
  let path := dir / Raw.errorTableFileName
  unless ← path.pathExists do return none
  match Raw.parseErrorTable (← StrictJson.readFile path) with
  | .ok t => pure (some t)
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- `f` with the compilation's numbering, which must be of its Zig version and error width. -/
def withErrorTable (f : Func) : Option Raw.ErrorTableFile → Except String Func
  | none => pure f
  | some t => do
    unless t.zigVersion == toString f.dialect.version && t.errorSetBits == f.dialect.errorSetBits do
      throw s!"{f.name}: {Raw.errorTableFileName} is of Zig {t.zigVersion} with {t.errorSetBits}-bit \
        errors, the AIR file of Zig {f.dialect.version} with {f.dialect.errorSetBits}-bit errors"
    pure { f with errorTable := some t.names }

/-- The text of the exporter's export records beside the AIR files (`export-table.air2lean`),
if any. Read by the translator and by `--diagnostics-json` alike, and renumbered with the AIR
files (`Anon.renumberAllWithTable`) before `parseExportTableOf`. -/
def readExportTableText (dir : System.FilePath) : IO (Option String) := do
  let path := dir / Raw.exportTableFileName
  unless ← path.pathExists do return none
  some <$> StrictJson.readFile path

/-- The export records of `dir`'s table, from its renumbered text. -/
def parseExportTableOf (dir : System.FilePath) : Option String → IO (Option Raw.ExportTableFile)
  | none => pure none
  | some text => match Raw.parseExportTable text with
    | .ok t => pure (some t)
    | .error e => throw (IO.userError s!"{dir / Raw.exportTableFileName}: {e}")

/-- The table's records for the program `funcs`, which must be of its Zig version. -/
def exportRecordsFor (funcs : Array Func) : Option Raw.ExportTableFile → Except String (Array ExportRecord)
  | none => pure #[]
  | some t => do
    if let some f := funcs.find? (toString ·.dialect.version != t.zigVersion) then
      throw s!"{f.name}: {Raw.exportTableFileName} is of Zig {t.zigVersion}, the AIR file of Zig \
        {f.dialect.version}"
    pure t.records

end Air2Lean
