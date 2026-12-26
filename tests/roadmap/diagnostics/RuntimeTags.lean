import Air2Lean.Diagnose

/-! Synthetic diagnostic routing regressions. ROOT runs this with pinned Lean;
these checks are not compiler-generated fixture or semantics qualification. -/
open Lean Air2Lean Air2Lean.Diagnostics

private def require (b : Bool) (message : String) : IO Unit :=
  unless b do throw (IO.userError message)
private def obj (fields : List (String × Json)) : Json := Json.mkObj fields
private def num (n : Nat) : Json := toJson n
private def instruction (tag : String) (typed : Bool := true)
    (marked : Bool := true) : Json :=
  obj ([("id", num 42), ("tag", .str tag), ("unsupported", .bool marked)] ++
    if typed then [("ty", num 0)] else [])
private def file (body : Array Json) (version : String := "0.16.0") : Json :=
  obj [("schema", num 11), ("zig_version", .str version), ("name", .str "routing"),
    ("types", .arr #[obj [("k", .str "void")]]), ("params", .arr #[]),
    ("ret", num 0), ("body", .arr body)]
private def process (j : Json) : Except String Func := do
  normalizeCanonical (← Raw.parseFunc j)
private def has (s fragment : String) : Bool := decide ((s.splitOn fragment).length > 1)
private def rejectedWith (j : Json) (fragment : String) : IO Unit :=
  match process j with
  | .error e => require (has e fragment) s!"wrong rejection: {e}"
  | .ok _ => throw (IO.userError "accepted a rejected compiler/runtime tag")

def main : IO Unit := do
  let families := #[
    ("inferred_alloc", "unresolved inferred allocation", "0.16.0"),
    ("inferred_alloc_comptime", "unresolved inferred allocation", "0.16.0"),
    ("legalize_vec_store_elem", "compiler legalization", "0.16.0"),
    ("legalize_vec_elem_val", "compiler legalization", "0.16.0"),
    ("legalize_compiler_rt_call", "compiler legalization", "0.16.0"),
    ("runtime_nav_ptr", "identity and lifetime", "0.16.0"),
    ("err_return_trace", "error-return-trace operation", "0.16.0"),
    ("set_err_return_trace", "error-return-trace operation", "0.16.0"),
    ("save_err_return_trace_index", "error-return-trace operation", "0.16.0")]
  -- `vector_store_elem` (L09) and `cmp_lt(e)_errors_len` (L10) are translated ops now; their
  -- fixtures are in tests/roadmap/lang-long-tail and tests/roadmap/runtime-tags.
  for (tag, reason, version) in families do
    for marked in [false, true] do
      let j := file #[instruction tag true marked] version
      -- An unmarked set is decoded (`Raw.errTraces`), which names what is wrong with it.
      let decoded := tag == "set_err_return_trace" && !marked
      unless decoded do rejectedWith j reason
      rejectedWith j <| if decoded then "routing: inst 42: `set_err_return_trace` needs an instruction's value"
        else s!"routing: inst 42: tag '{tag}'"
      -- Recursive normalization preserves the nested instruction context.
      let nested := file #[obj [("id", num 7), ("tag", .str "block"),
        ("ty", num 0), ("body", .arr #[instruction tag true marked])]] version
      rejectedWith nested <| if decoded then "routing: inst 42: `set_err_return_trace` outside the top-level body"
        else s!"routing: inst 42: tag '{tag}'"
    let (_, log) := inspect "runtime-tags.json" (file #[instruction tag] version).compress {}
    require (log.items.any (fun d => d.code == .exporterUnsupported &&
      d.anchor.instruction == some 42 && has d.message reason))
      "structured exporter marker must retain the shared reason and exported id"
  -- `ret_addr` (docs/air-json.md §Error return trace): an older exporter's marker keeps the
  -- error-return-trace reason; an unmarked one normalizes to `Op.retAddr`, which the check admits
  -- by the allocator model (test_cli.py here and in tests/roadmap/error-tracing).
  let retAddr := file #[instruction "ret_addr"]
  rejectedWith retAddr "error-return-trace operation"
  rejectedWith retAddr "routing: inst 42: tag 'ret_addr'"
  rejectedWith (file #[obj [("id", num 7), ("tag", .str "block"), ("ty", num 0),
    ("body", .arr #[instruction "ret_addr"])]]) "routing: inst 42: tag 'ret_addr'"
  let (_, log) := inspect "runtime-tags.json" retAddr.compress {}
  require (log.items.any (fun d => d.code == .exporterUnsupported &&
    d.anchor.instruction == some 42 && has d.message "error-return-trace operation"))
    "structured exporter marker of ret_addr must retain the error-return-trace reason"
  require (process (file #[instruction "ret_addr" true false])).toOption.isSome
    "an unmarked ret_addr must normalize"
  for tag in ["inferred_alloc", "inferred_alloc_comptime"] do
    for version in ["0.14.1", "0.15.2", "0.16.0"] do
      rejectedWith (file #[instruction tag false] version) "unresolved inferred allocation"
  for tag in ["unknown_plain", "runtime_nav_ptr", "err_return_trace"] do
    rejectedWith (file #[instruction tag false false]) "routing: inst 42: missing 'ty'"
  rejectedWith (file #[instruction "unknown_plain" true false]) "unknown AIR tag 'unknown_plain'"
  rejectedWith (file #[instruction "unknown_plain"]) "unsupported by the exporter"
  rejectedWith (file #[instruction "add" true false]) "needs 2 args"
  rejectedWith (file #[instruction "add_optimized"]) "optimized float mode"
  -- L14: exporter-marked and fast-math tags carry their reviewed reason and guidance in
  -- both the normalizer error and the structured exporter-marker diagnostic.
  let marked := #[
    ("add_optimized", "remove @setFloatMode(.optimized)", "0.16.0"),
    ("reduce_optimized", "remove @setFloatMode(.optimized)", "0.16.0"),
    ("int_from_float_optimized_safe", "remove @setFloatMode(.optimized)", "0.16.0"),
    ("assembly", "Zig 0.15.2 or 0.16.0", "0.14.1"),
    ("breakpoint", "remove @breakpoint", "0.16.0"),
    ("frame_addr", "explicit argument", "0.16.0"),
    ("error_set_has_value", "superset error set", "0.16.0"),
    ("prefetch", "remove @prefetch", "0.16.0"),
    ("wasm_memory_size", "WebAssembly linear-memory", "0.16.0"),
    ("wasm_memory_grow", "WebAssembly linear-memory", "0.16.0"),
    ("addrspace_cast", "generic address-space pointers", "0.16.0"),
    ("c_va_arg", "fixed-arity functions", "0.16.0"),
    ("c_va_copy", "fixed-arity functions", "0.16.0"),
    ("c_va_end", "fixed-arity functions", "0.16.0"),
    ("c_va_start", "fixed-arity functions", "0.16.0"),
    ("work_item_id", "GPU work-item builtins", "0.16.0"),
    ("work_group_size", "GPU work-item builtins", "0.16.0"),
    ("work_group_id", "GPU work-item builtins", "0.16.0")]
  for (tag, guidance, version) in marked do
    rejectedWith (file #[instruction tag] version) guidance
    rejectedWith (file #[instruction tag] version) s!"routing: inst 42:"
    let (_, log) := inspect "marked-tags.json" (file #[instruction tag] version).compress {}
    require (log.items.any (fun d => d.anchor.instruction == some 42 &&
      (d.code == .exporterUnsupported || d.code == .optimizedUnsupported) &&
      has d.message tag && has d.message guidance))
      s!"structured marker for {tag} must carry its reviewed guidance"
  -- A marked tag without a reviewed reason keeps the generic message (coverage.py forbids it).
  let .error generic := process (file #[instruction "unknown_plain"])
    | throw (IO.userError "accepted an exporter-marked tag")
  require (generic.endsWith "is unsupported by the exporter") s!"unexpected guidance: {generic}"
  rejectedWith (file #[instruction "legalize_vec_elem_val"] "0.99.0") "unsupported zig_version"
  let malformed := file #[obj [("id", num 42), ("tag", .str "runtime_nav_ptr"),
    ("ty", num 0), ("args", .bool false)]]
  rejectedWith malformed "'args' must be an array"
  -- Existing admitted normalizer control, without claiming whole-function validation.
  let accepted := file #[obj [("id", num 0), ("tag", .str "dbg_empty_stmt"), ("ty", num 0)]]
  require (process accepted).toOption.isSome "ordinary admitted operation must remain admitted"
