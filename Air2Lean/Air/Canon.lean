import Std.Data.HashMap
import Std.Data.HashSet
import Air2Lean.Air.Json
import Air2Lean.StdModels

/-!
# Canonical AIR

Eight rewrites of the raw JSON (`Raw.RawFunc`), the same for every Zig version, before
`Normalize.lean` reads the tags. After them, the same Zig code gives the same `Func` in every
supported version, so one translation (and the proofs over it) serves all versions.

0. The Zig 0.17.1 tags, in three rewrites after one check. The canonical tag vocabulary is
   0.16.0's. Before any rewrite, a tag that the file's `zig_version` does not have is rejected
   (`checkTags`, `airTagReason?`), so no rename can make a misplaced tag look canonical.
   * `laneElemPtrs`: a `ptr_cast` of a vector pointer to one of its lane pointers becomes
     0.16.0's `ptr_elem_ptr` (see `laneElemPtrs`). It is decoding, like `versionTags`: the AIR
     semantics has no lane pointers that are bit-pointers, so the cast has no other meaning.
   * `versionTags`: Zig 0.17.0 renamed `intcast`, `intcast_safe` and `struct_field_val`
     (`int_cast`, `int_cast_safe`, `agg_field_val`) and split the overloaded `bitcast` by
     operand kind (`bit_cast`, `bit_cast_safe`, `ptr_cast`, `ptr_from_int`, `int_from_ptr`,
     `error_cast`, `error_from_int`, `int_from_error`); 0.16.0 lowered every one of these
     through `bitcast`, and `Check.lean`/`Emit.lean` dispatch a `bitcast` on its operand and
     result types. `bit_cast_safe` adds only the invalid-tag check for an exhaustive-enum
     destination; it becomes the canonical-only tag `bitcast_safe` (`Op.bitcast true`), so that
     check (`.panic`) stays apart from the unchecked `bit_cast`, whose unnamed tag is `.illegal`.
     The pass renames them back (`renameTags017`), so the rewrites below match one vocabulary.
     It is decoding: `normalizeCanonical` reads a Zig 0.17.1 function through the same renames,
     so the function before the pass decodes as the function after it.
   * `boolOps`: 0.17.0 also dropped `bool_and`/`bool_or`: Sema's safety checks combine their
     conditions with `bit_and`/`bit_or` on `bool` (or `bool` vector) operands, which the pass
     renames to `bool_and`/`bool_or`. Both evaluate both operands, so the meaning is the same
     (`BoolOps.execFunc_boolOps`, an equality in `Sem`).

1. `forwardReadOnlyCopies`. Sema lowers `&v` of a constant value `v` (a parameter, a union
   payload) to a read-only stack copy: `alloc`, one `store` of `v`, and `bitcast`s to a const
   pointer after the store in the store's own body. Only this shape is rewritten: a `bitcast`
   outside that body, a second store, or a `bitcast` that is no plain view of the copy (a stricter
   alignment, a bit-pointer, `volatile`, `allowzero`, a C pointer) keeps the `alloc`. Zig 0.16.0 reads a field, the
   length or an element of a struct, union or slice value through such a copy
   (`struct_field_ptr_index_N`, `ptr_slice_len_ptr`, `slice_elem_ptr`, then `load`), where 0.15.2
   reads the value (`struct_field_val`, `slice_len`, `slice_elem_val`). Nothing writes the copy,
   so a read through it equals the read of the value. The pass changes each such pointer
   projection to the value read, and drops the copy, the `bitcast`s and the `load`s. A slice's
   elements remain memory: only an adjacent, single projection/load chain that reads a part of one
   (`s[i].f`, `s[i].len`) is changed here, to a read of the item and of that part of its value. An
   item that is read as a whole is `itemReads`'.
2. `itemReads`. A read of one item through a pointer is `ptr_elem_val` in 0.15.2, and
   `ptr_elem_ptr` then `load` in 0.16.0. Some reads of one item of an array (`a[i]` of a local,
   `p.*[i]`) are a `load` of the whole array then `array_elem_val` in 0.14.1 and 0.15.2, and the
   same `ptr_elem_ptr` and `load` in 0.16.0.
   The pass changes the first pair to one `ptr_elem_val`, and the second one only for an array in a
   local that no other thread can reach (`localPlaces`). The whole-array load reads every item, so
   it races with another thread's write of any item, which the read of one item does not
   (docs/architecture-audit/2026-12-24-narrowed-reads.md). Every other whole-array load stays, and
   the model reads the whole array, as the AIR says. A pair is changed only if its first instruction
   has no other use and is not a lane pointer (`vector_index`), which stays a bit-pointer; a load of
   a vector whose lanes are not power-of-two bytes (`bool`, `u3`, `u24`, `f80`) is not folded either.
   A `slice_elem_ptr`/`load` pair similarly becomes `slice_elem_val` at the load's position.
   An item pointer is folded only at the alignment that the item read loads with
   (`itemPtrAligned`): item 0 of an `align(4)` array of bytes has an `align(4)` pointer, and its
   `load` stays. `forwardReadOnlyCopies` has the same condition for a slice's item pointer.
   An item pointer's `load` must come directly after it in its body (debug instructions aside): the
   pointer's bounds check is not moved past anything that could end the run first.
   A whole-array `load` and its `array_elem_val` may have instructions between them, as the bounds
   checks of the index: the item read takes the place of the `array_elem_val`, where the index is
   known. The two are in one body, the `array_elem_val` is the load's only reader, and everything
   between them only reads (`readPassable`), so the item has the bytes that the `load` read. After a
   store, a call or anything else that is not in that class, the pair stays.
3. `dropTrueChecks`. For `s[a..b]`, 0.15.2 checks `a <= b` a second time, after the check
   that panics when it is false, and for `s[0..b]` it checks `0 <= b`; 0.16.0 does neither. The
   pass drops a safety check (`checkCond?`) that is always true, and its comparison: `0 <= x`,
   `x <= x + y` after the `add` (it does not wrap), for unsigned `x` and `y`, or a comparison
   with the same tag and operands as an earlier check's comparison in the same body. For
   `s[a..][0..n]`, 0.15.2 checks `a <= a + n`. A duplicate of integers has the value of the
   first wherever it is: its operands are instruction IDs and constants, and on operands of an
   integer type `Sem`'s comparison reads no state (a pointer value bound at an integer type, an
   oracle's result say, is stuck: `Sem.ptrOperand` checks the bound type). A duplicate of
   pointers is dropped only if both
   comparisons are in this body with nothing but `sinkPassable` instructions between the two
   COMPARISONS (where the checks are does not matter: in `cmp; call; check` the comparison ran
   before the call). `Sem` compares pointers by their addresses (`Zig.ptrAddr`), which it reads
   from one component of the state, the memory (the blocks' addresses); a pointer's block and
   offset are its value, bound once in the environment; the call oracle is asked only at a call.
   A `sinkPassable` instruction leaves the memory unchanged where the run goes on
   (`Sem.evalMem_still` for the operations of `sinkPassTags`, which
   `tests/roadmap/air-semantics/CanonSink.lean` decodes to `Sem.quiet`; a debug instruction does
   nothing; a check's `else` body ends the run), so the two comparisons read one memory, for
   every oracle. Past any other instruction (a call, a load, a store, an `alloc`, a block) a
   pointer comparison is not taken to repeat: a call's oracle may move a block
   (`CanonCheck.dup_not_ub`, `order_not_ub`; docs/architecture-audit/canon-true-checks.md
   finding 3).
4. `argRanks`. An `arg`'s `param` is the source index of the parameter, and it counts the
   `comptime` parameters of a generic instance (`dupeSentinel(allocator, comptime T, m)` reads
   `m` as `param 2`). The pass ranks these indices against runtime parameter slots that have
   AIR args, preserving slots for one-possible-value parameters (such as `void` and `u0`).
   It is decoding, like `versionTags`: `normalizeCanonical` ranks every function it reads
   (`decodeRaw`), so the function before the pass decodes as the function after it.
   `canonicalizeTraced` rejects a canonical function that a second ranking would change
   (`decodesAsItself`).
5. `dropDeadAllocPlaceholders`. When Sema resolves a local's value at compile time (a
   `const` whose address is taken, `const u: U = .{ .b = 0 }; _ = &u;`), it puts the value in
   a constant global, points every live use at it, and rewrites the local's now-dead `alloc` and
   stores to `bitcast` of the integer 0 to the `alloc`'s pointer type (0.15.2, 0.16.0;
   0.14.1 uses an ordinary `u8` identity cast of 0, which we keep). Liveness marks these and
   their field/element pointers unused, so no code is generated for them. The pass drops
   them when nothing but other such
   pointers and debug instructions reads them; a read one is rejected by `Check.lean`. It is
   decoding, like `versionTags` (`decodeRaw`): a dead placeholder has no meaning of its own.
6. `dropDeadRuntimeLanePtrs`. For `v[i] = x` with a runtime index into a vector whose lanes are
   bit-packed, 0.14.1 and 0.15.2 make a lane pointer with `vector_index: "runtime"` that nothing
   reads, then store with `vector_store_elem` through the vector pointer (L09). The pass drops
   the unread lane pointer; a read one stays and is rejected. For a bit-pointer, as Zig exports it, it
   is decoding too (`decodeRaw`).
7. `sinkPastChecks`. Sema forms a pointer before the safety checks that guard it: `p[a..b]`
   is `ptr_add(p, a)`, then the bounds checks (`startGreaterThanEnd`, `outOfBounds`) and, for a
   C pointer, the null check (`unwrapNull`), then `slice`. LLVM's `getelementptr inbounds` out of
   its allocation is poison, illegal behaviour only when used, so the native program panics at
   the check; the model's checked formation (`Zig.ptrProject`) is `.illegal` at once. The pass
   moves a pointer formation (`ptr_add`, `ptr_sub`, `ptr_elem_ptr`, a struct field pointer, a
   pointer `bitcast`) from a C/allowzero base past the safety checks (`checkCond?`) that come
   before its first use in its body, towards that use; chains (`ptr_add` then `bitcast`)
   move together. It moves only past instructions that leave the memory alone (`sinkPassable`:
   the checks, their comparisons and other operations that only compute a value, debug
   information) and stops before the first other one (a call, a `load`, a store, an `alloc`,
   another block, any tag outside `sinkPassTags`): a formation is checked against the memory,
   so after an instruction that changes it the formation need not have the value it had before.
   A pointer formation has no effect but its `.illegal`, and a check does not read it, so a run
   that passes the checks is unchanged. The same holds for every base (`s[a..b]` with `a` past
   the allocation panics natively); the pass is limited to nullable bases until the committed
   proofs that walk the current order (`Proofs/Slices` `subZ_start`/`subZ_oob`,
   `Proofs/Atomics/Stack`) are re-walked.
8. `renumber`. Instruction IDs name generated definitions (`<fn>.loop<id>`, `.br<id>`), and the
   debug instructions that a version adds shift them. The pass gives the non-debug instructions
   the IDs `0, 1, …` in body order, then the debug instructions the IDs after them.
9. `errTraces` (it runs after `argRanks`). A build with error return tracing passes the trace in a
   hidden parameter and names it by operations of its own. The pass writes them in ordinary AIR:
   the trace is a constant local, which `forwardReadOnlyCopies` then forwards. It is decoding, like
   `argRanks`: `normalizeCanonical` reads every function through it (`decodeRaw`).
-/

namespace Air2Lean.Raw

/-- Zig 0.17.1 AIR tags renamed to their 0.16.0 spelling (`versionTags`, module doc). -/
def tagAliases017 : List (String × String) :=
  [("int_cast", "intcast"), ("int_cast_safe", "intcast_safe"), ("agg_field_val", "struct_field_val"),
   ("bit_cast", "bitcast"), ("bit_cast_safe", "bitcast_safe"), ("ptr_cast", "bitcast"),
   ("ptr_from_int", "bitcast"), ("int_from_ptr", "bitcast"), ("error_cast", "bitcast"),
   ("error_from_int", "bitcast"), ("int_from_error", "bitcast")]

/-- Canonical tags that no Zig version writes: a 0.17.1 tag with no 0.16.0 spelling that `Normalize`
must still tell apart (`bit_cast_safe`, which checks an enum result's tag in the op; soundness
audit 2026-10-14 S3). An AIR file with one of these is rejected (`airTagReason?`). -/
def canonicalOnlyTags : List String := ["bitcast_safe"]

/-- Zig 0.17.1 AIR tags without a 0.16.0 spelling. -/
def tagsOnly017 : List String :=
  ["div_ceil", "div_ceil_optimized", "array_to_vector", "union_from_enum", "spirv_runtime_array_len"] ++
    tagAliases017.map (·.1)

/-- 0.16.0 AIR tags that Zig 0.17.0 removed or renamed (0.17.1 writes `bool_and`/`bool_or` as
`bit_and`/`bit_or` on `bool` operands). -/
def tagsRemoved017 : List String :=
  ["bitcast", "intcast", "intcast_safe", "struct_field_val", "bool_and", "bool_or"]

/-- The tag spelling of a `zig_version`. A version outside the registry, which `normalize`
rejects later, reads as the 0.16.0 spelling. -/
def airTagsOf (version? : Option ZigVersion) : ZigVersion.AirTags :=
  (version?.map (·.airTags)).getD .base

/-- Why `tag` cannot occur in an AIR file of the tag spelling `tags`, if it cannot. -/
def airTagReason? (tags : ZigVersion.AirTags) (zigVersion tag : String) : Option String :=
  if canonicalOnlyTags.contains tag then
    some s!"is not an AIR tag of any Zig version (the translator's canonical spelling only)"
  else if tags == .v017 then
    if tagsRemoved017.contains tag then
      some s!"is not a Zig 0.17.1 AIR tag (removed or renamed in 0.17.0)"
    else none
  else if tagsOnly017.contains tag then
    some s!"is not a Zig {zigVersion} AIR tag (introduced in 0.17.0)"
  else none

/-- Every instruction of `body`, nested bodies included, in body order. -/
partial def flatten (body : Array RawInst) : Array RawInst :=
  body.foldl (init := #[]) fun acc i =>
    let acc := acc.push i ++ flatten i.body ++ flatten i.thenBody ++ flatten i.elseBody
    i.cases.foldl (fun acc c => acc ++ flatten c.body) acc

/-- `body` with `g` applied to each instruction, nested bodies included. `g` returns `none` to
drop the instruction. -/
partial def rewriteBody (g : RawInst → Option RawInst) (body : Array RawInst) : Array RawInst :=
  body.filterMap fun i => (g i).map fun i =>
    { i with
      body := rewriteBody g i.body, thenBody := rewriteBody g i.thenBody,
      elseBody := rewriteBody g i.elseBody,
      cases := i.cases.map fun c => { c with body := rewriteBody g c.body } }

/-- The layout of a lane pointer type that is a bit-pointer, as every supported version exports one. The
AIR semantics (`Air2Lean.Sem`) has no value of such a type, so an instruction that makes one has no
meaning of its own: decoding states it (`decodeRaw`). A lane pointer of a plain pointer type has one. -/
def laneBits (l : Layout) : Bool := l.isLanePtr && l.hostSize != 0

/-- Zig 0.17.1 writes `&v[i]` as a `ptr_cast` of the vector pointer to a lane pointer
(`Layout.vectorIndex`) for every lane type. 0.16.0 wrote `ptr_elem_ptr` of the vector pointer and
the lane index, typed as the lane pointer for a lane that is not a power-of-two number of whole
bytes (`u9`, `u24`, `bool`, `f80`) and as a plain element pointer `*T` for the others (`u8`,
`u32`, `f64`). This gives every 0.17.1 `&v[i]` the 0.16.0 form of the first case: `ptr_elem_ptr`
of the vector pointer and the lane index (adding the `usize` type if the table lacks it), keeping
the lane pointer type (`Check.lean`'s `CheckCtx.lanePtr` then compares the type's lane with the
index). The type decides the model: a lane pointer type, whatever its lane, is the vector's
address with the lane in the type (`lanePtrLayout`), as natively (`@intFromPtr(&v[1])` is
`@intFromPtr(v)` in 0.17.1, `lang-long-tail/lane_values.zig`); a plain `*T` is the element's
address. A `ptr_cast` to a lane pointer from anything else than a pointer to its vector stays a
cast. With `bits`, only a cast to a bit-pointer changes (`laneBits`). -/
def laneElemPtrs (f : RawFunc) (bits : Bool := false) : RawFunc := Id.run do
  let producers : Std.HashMap InstId TyId := (flatten f.body).foldl (init := {}) fun m i =>
    match i.ty with | some t => m.insert i.id t | none => m
  let mut repl : Std.HashMap InstId Nat := {}
  for i in flatten f.body do
    let (true, #[.inst p], some ty) := (i.tag == "ptr_cast", i.args, i.ty) | continue
    let some (.ptr "one" _ lane) := f.types[ty]? | continue
    let some k := (f.layouts[ty]?).bind (·.vectorIndex) | continue
    if bits && !(f.layouts[ty]?).any laneBits then continue
    let some (.ptr "one" _ vec) := (producers[p]?).bind (f.types[·]?) | continue
    let some (.vector n child) := f.types[vec]? | continue
    if child == lane && k < n then repl := repl.insert i.id k
  if repl.isEmpty then return f
  let mut types := f.types
  let mut layouts := f.layouts
  let usize : Layout := { size := some 8, align := some 8 }
  let u := match (types.zip layouts).findIdx? (· == (.int false 64, usize)) with
    | some u => u
    | none => types.size
  if u == types.size then
    types := types.push (.int false 64)
    layouts := layouts.push usize
  let body := rewriteBody (body := f.body) fun i =>
    some <| match repl[i.id]? with
      | some k => { i with tag := "ptr_elem_ptr", args := #[i.args[0]!, .int u k] }
      | none => i
  return { f with body, types, layouts }

/-- The tag check that comes before every rewrite (module doc, 0): a tag that the file's
`zig_version` does not have is rejected. -/
def checkTags (f : RawFunc) : Except String Unit := do
  let tags := airTagsOf f.version?
  for i in flatten f.body do
    if let some reason := airTagReason? tags f.profile.zigVersion i.tag then
      throw s!"{f.name}: inst {i.id}: tag '{i.tag}' {reason}"

/-- `body` with Zig 0.17.1's renamed and split tags in their 0.16.0 spelling (`tagAliases017`),
nested bodies included. Decoding: `Normalize.normalizeCanonical` reads a Zig 0.17.1 function
through it too. -/
def renameTags017 (body : Array RawInst) : Array RawInst :=
  rewriteBody (body := body) fun i =>
    some (match tagAliases017.lookup i.tag with | some tag => { i with tag } | none => i)

/-- `versionTags` (module doc, 0): the renames of a Zig 0.17.1 function. -/
def versionTags (f : RawFunc) : RawFunc :=
  if airTagsOf f.version? == .v017 then { f with body := renameTags017 f.body } else f

/-- `boolOps` (module doc, 0): a Zig 0.17.1 `bit_and`/`bit_or` of `bool` (or `bool` vector)
type as `bool_and`/`bool_or`. -/
def boolOps (f : RawFunc) : RawFunc :=
  if airTagsOf f.version? != .v017 then f else
  let boolTyped (ty : Option TyId) : Bool :=
    match ty.bind (f.types[·]?) with
    | some .bool => true
    | some (.vector _ c) => f.types[c]? == some .bool
    | _ => false
  let rename (i : RawInst) : RawInst :=
    match i.tag with
    | "bit_and" => if boolTyped i.ty then { i with tag := "bool_and" } else i
    | "bit_or" => if boolTyped i.ty then { i with tag := "bool_or" } else i
    | _ => i
  { f with body := rewriteBody (body := f.body) fun i => some (rename i) }

/-- `i` with `f` applied to each value operand (not to nested bodies), asm operands included. -/
def RawInst.mapVals (f : Val → Val) (i : RawInst) : RawInst :=
  let op (o : RawAsmOperand) : RawAsmOperand := { o with ref := o.ref.map f }
  { i with
    args := i.args.map f, callee := i.callee.map f,
    asm := i.asm.map fun a => { a with outputs := a.outputs.map op, inputs := a.inputs.map op },
    cases := i.cases.map fun c =>
      { c with items := c.items.map f, ranges := c.ranges.map fun (a, b) => (f a, f b) } }

/-- The instructions that `i` reads as operands. -/
def RawInst.uses (i : RawInst) : Array InstId :=
  let ids (v : Val) : Array InstId := match v with | .inst id => #[id] | _ => #[]
  i.args.flatMap ids ++ (i.callee.map ids).getD #[] ++
    i.cases.flatMap (fun c => c.items.flatMap ids ++ c.ranges.flatMap fun (a, b) => ids a ++ ids b) ++
    (i.asm.map fun a => (a.outputs ++ a.inputs).flatMap fun o => (o.ref.map ids).getD #[]).getD #[]

/-- Instruction references inside a value, constants included. -/
partial def valRefs (v : Val) : Array InstId :=
  match v with
  | .inst id => #[id]
  | .agg _ vs => vs.flatMap valRefs
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => valRefs v
  | .sliceConst _ p n => valRefs p ++ valRefs n
  | _ => #[]

/-- One malformed-input finding, anchored at an exported instruction when it has one. -/
structure Violation where
  inst : Option InstId
  message : String

/-- Branch targets must be enclosing blocks; repeats must name an enclosing loop; dispatches
must name an enclosing loop-switch (including an outer one across nested control flow). -/
private partial def targetViolations (fnName : String) (ids : Std.HashSet InstId) (body : Array RawInst)
    (blocks loops dispatches : Array InstId) (available : Std.HashSet InstId)
    (acc : Array Violation) : Array Violation := Id.run do
  let mut acc := acc
  let mut available := available
  for i in body do
    -- An unknown reference was already reported; only a known one can be out of scope.
    for r in i.uses do
      unless available.contains r || !ids.contains r do
        acc := acc.push ⟨some i.id, s!"{fnName}: inst {i.id}: instruction ref {r} is not available in this scope"⟩
    if i.tag == "br" || i.tag == "repeat" || i.tag == "switch_dispatch" then
      let (targetKind, allowed) := match i.tag with
        | "repeat" => ("loop", loops)
        | "switch_dispatch" => ("loop-switch", dispatches)
        | _ => ("block", blocks)
      match i.target with
      | none => acc := acc.push ⟨some i.id, s!"{fnName}: inst {i.id}: missing target"⟩
      | some t =>
        unless allowed.contains t do
          acc := acc.push ⟨some i.id, s!"{fnName}: inst {i.id}: target {t} is not an enclosing {targetKind}"⟩
    let nestedBlocks := if i.tag == "block" || i.tag == "dbg_inline_block" || i.tag == "loop"
      then blocks.push i.id else blocks
    let nestedLoops := if i.tag == "loop" then loops.push i.id else loops
    let nestedDispatches := if i.tag == "loop_switch_br" then dispatches.push i.id else dispatches
    for b in #[i.body, i.thenBody, i.elseBody] ++ i.cases.map (·.body) do
      acc := targetViolations fnName ids b nestedBlocks nestedLoops nestedDispatches available acc
    available := available.insert i.id
  return acc

/-- Every invalid reference, in the order `validateRefs` meets them. A check that depends on
an already reported finding of the same operand is skipped; independent findings are not. -/
def refViolations (f : RawFunc) : Array Violation := Id.run do
  let all := flatten f.body
  let mut acc : Array Violation := #[]
  let mut ids : Std.HashSet InstId := {}
  for i in all do
    if ids.contains i.id then acc := acc.push ⟨some i.id, s!"{f.name}: duplicate instruction id {i.id}"⟩
    ids := ids.insert i.id
  for i in all do
    let values := i.args ++ i.callee.toArray ++
      i.cases.flatMap (fun c => c.items ++ c.ranges.flatMap fun (a, b) => #[a, b]) ++
      (i.asm.map fun a => (a.outputs ++ a.inputs).flatMap fun o =>
        o.ref.toArray).getD #[]
    for v in values do
      let refs := valRefs v
      -- Exported constants contain constants, never SSA references. Renumbering and use
      -- analysis operate on instruction operands; reject a hidden dynamic operand before
      -- those passes can lose its use or leave its original ID embedded in a constant.
      if let .inst _ := v then
        for r in refs do
          unless ids.contains r do acc := acc.push ⟨some i.id, s!"{f.name}: inst {i.id}: unknown instruction ref {r}"⟩
      else if let some r := refs[0]? then
        acc := acc.push ⟨some i.id, s!"{f.name}: inst {i.id}: nested instruction ref {r} inside a constant is outside the subset"⟩
    -- Shuffle masks are comptime values; an SSA lane would need use tracking and ID
    -- rewriting, and cannot occur in an ordinary compiler export.
    for lane in i.mask do
      if let .value v := lane then
        if let some r := (valRefs v)[0]? then
          acc := acc.push ⟨some i.id, s!"{f.name}: inst {i.id}: instruction ref {r} inside a shuffle mask is outside the subset"⟩
  for g in f.globals do
    if let some v := g.init then
      if let some r := (valRefs v)[0]? then
        acc := acc.push ⟨none, s!"{f.name}: instruction ref {r} inside a global initializer is outside the subset"⟩
  return targetViolations f.name ids f.body #[] #[] #[] {} acc

/-- Reject invalid references before renumbering can turn an absent old ID into a fresh ID:
the first of `refViolations`. -/
def validateRefs (f : RawFunc) : Except String Unit :=
  match (refViolations f)[0]? with
  | some v => throw v.message
  | none => pure ()

def isDbgTag (tag : String) : Bool :=
  tag == "dbg_stmt" || tag == "dbg_empty_stmt" || tag == "dbg_var_ptr" || tag == "dbg_var_val" ||
    tag == "dbg_arg_inline"

/-- Each body's next non-debug instruction, including every nested body. -/
def nextNonDebug (body : Array RawInst) : Std.HashMap InstId InstId := Id.run do
  let all := flatten body
  let bodies := #[body] ++ all.flatMap fun i =>
    #[i.body, i.thenBody, i.elseBody] ++ i.cases.map (·.body)
  let mut next : Std.HashMap InstId InstId := {}
  for b in bodies do
    let ids := (b.filter (!isDbgTag ·.tag)).map (·.id)
    for (a, c) in ids.zip (ids.extract 1 ids.size) do next := next.insert a c
  return next

/-- For a pointer projection: the value read that a `load` through it equals, and the field
index for a struct field. `slice_elem_ptr` takes the slice value itself, not a pointer. -/
def projection? (i : RawInst) : Option (String × Option Nat) :=
  match i.tag with
  | "struct_field_ptr" => some ("struct_field_val", i.index)
  | "struct_field_ptr_index_0" => some ("struct_field_val", some 0)
  | "struct_field_ptr_index_1" => some ("struct_field_val", some 1)
  | "struct_field_ptr_index_2" => some ("struct_field_val", some 2)
  | "struct_field_ptr_index_3" => some ("struct_field_val", some 3)
  | "ptr_slice_len_ptr" => some ("slice_len", none)
  | "slice_elem_ptr" => some ("slice_elem_val", none)
  | _ => none

/-- For each instruction (nested bodies included): its position as a chain of (body number,
index in that body), from the function's own body (number 0) down to the body that holds it.
Bodies are numbered in order. -/
partial def positions (body : Array RawInst) : Std.HashMap InstId (Array (Nat × Nat)) :=
  let rec go (body : Array RawInst) (bid : Nat) (chain : Array (Nat × Nat))
      (st : Nat × Std.HashMap InstId (Array (Nat × Nat))) :
      Nat × Std.HashMap InstId (Array (Nat × Nat)) :=
    (body.mapIdx fun k i => (k, i)).foldl (init := st) fun (next, m) (k, i) =>
      let c := chain.push (bid, k)
      let nested := #[i.body, i.thenBody, i.elseBody] ++ i.cases.map (·.body)
      nested.foldl (init := (next, m.insert i.id c)) fun (next, m) b =>
        go b (next + 1) c (next + 1, m)
  (go body 0 #[] (0, {})).2

/-- `u` runs after `s` on every path that reaches `u` from `s`'s body: it is later in `s`'s body,
or nested in an instruction that is. -/
def runsAfter (pos : Std.HashMap InstId (Array (Nat × Nat))) (s u : InstId) : Bool :=
  match (pos.getD s #[]).back? with
  | some (b, k) => (pos.getD u #[]).any fun (b', k') => b' == b && k' > k
  | none => false

/-- The type of an operand of `f`. -/
def operandTypes (f : RawFunc) : Val → Option TyId :=
  let tys : Std.HashMap InstId TyId := (flatten f.body).foldl (init := {}) fun m i =>
    match i.ty with | some t => m.insert i.id t | none => m
  fun v => match v with | .inst id => tys[id]? | v => v.constTy?

/-- The item pointer `i` (`ptr_elem_ptr`, `slice_elem_ptr`) has the alignment that the item read in
its place loads with (`itemPtrAligned`). `tyOf`: the type of an operand. -/
def itemAligned (f : RawFunc) (tyOf : Val → Option TyId) (i : RawInst) : Bool :=
  let item := match i.ty.bind (f.types[·]?) with | some (.ptr _ _ c) => some c | _ => none
  itemPtrAligned (((i.args[0]?).bind tyOf).bind (f.layouts[·]?)) (i.ty.bind (f.layouts[·]?))
    (item.bind (f.layouts[·]?))

/-- `forwardReadOnlyCopies` (module doc). A copy is forwarded only if every use of every pointer
derived from it is a `load`, another such projection, or a debug instruction; otherwise the
function keeps its pointers, and `Check.lean` decides. -/
def forwardReadOnlyCopies (f : RawFunc) : RawFunc := Id.run do
  let all := flatten f.body
  let mut users : Std.HashMap InstId (Array RawInst) := {}
  for i in all do
    for u in i.uses do
      users := users.insert u ((users.getD u #[]).push i)
  let isConstPtr (ty : Option TyId) : Bool :=
    match ty.bind (f.types[·]?) with | some (.ptr _ c _) => c | _ => false
  -- The alignment of a plain pointer type (`plainPtrOf`, the test of the AIR semantics).
  let plainAlign? (ty : Option TyId) : Option Nat :=
    let t := ty.bind (f.types[·]?)
    let l := ty.bind (f.layouts[·]?)
    if plainPtrOf t l then l.bind (·.ptrAlign) else none
  -- A cast of the plain pointer type `s` to `t` that reads the same place with no further
  -- condition: at a stricter alignment a misaligned address is illegal, which a value has not.
  let plainView (s t : Option TyId) : Bool :=
    match plainAlign? s, plainAlign? t with | some a, some b => b ≤ a | _, _ => false
  -- A volatile read is an observable device effect (L13), never a forwardable copy read.
  let isVolatilePtr (ty : Option TyId) : Bool :=
    ((ty.bind (f.layouts[·]?)).map (·.isVolatile)).getD false
  let pos := positions f.body
  -- Adjacent projection/load chains have no intervening write or call. This retains the
  -- value form for pure slice reads, while delayed or repeated reads stay at each load.
  let next := nextNonDebug f.body
  let rec adjacentRead (p : InstId) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
    match (users.getD p #[]).filter (!isDbgTag ·.tag) with
    | #[u] =>
      next[p]? == some u.id && u.args[0]? == some (.inst p) &&
        !isVolatilePtr u.ty &&
        (u.tag == "load" || (u.tag != "slice_elem_ptr" && (projection? u).isSome &&
          adjacentRead u.id fuel))
    | _ => false
  -- Copies: an `alloc` whose uses are one `store` of a value into it, and `bitcast`s to a const
  -- pointer after that store in the store's own body (`runsAfter`). So the store runs before
  -- every read on every path, and the stored value (an SSA value) never changes.
  let mut copyVal : Std.HashMap InstId Val := {}
  for a in all do
    if a.tag != "alloc" then continue
    let us := users.getD a.id #[]
    let stores := us.filter fun u =>
      (u.tag == "store" || u.tag == "store_safe") && u.args[0]? == some (.inst a.id) &&
        u.args[1]? != some (.inst a.id)
    let rest := us.filter fun u => !(stores.any (·.id == u.id))
    if let #[s] := stores then
      if let some v := s.args[1]? then
        if (match v with | .undef _ => false | _ => true) && (plainAlign? a.ty).isSome &&
            rest.all (fun u => u.tag == "bitcast" && isConstPtr u.ty && plainView a.ty u.ty &&
              (a.ty.bind fun sourceTy => u.ty.map (samePointee f.types sourceTy)).getD false &&
              runsAfter pos s.id u.id) then
          copyVal := copyVal.insert a.id v
  -- Read-only pointers into the copy itself. Slice elements live in separate, mutable memory;
  -- their loads must stay at the load's position even if the slice value is immutable.
  -- A field pointer's alignment follows from its item pointer's, so the item pointer's decides.
  let tyOf := operandTypes f
  let mut ptrs : Std.HashSet InstId := {}
  for i in all do
    match i.tag, (i.args[0]? : Option Val) with
    | "bitcast", some (.inst a) => if copyVal.contains a then ptrs := ptrs.insert i.id
    | "slice_elem_ptr", _ =>
      -- An item read as a whole is `itemReads`' (whose relation is bound); here only a part of one.
      if (users.getD i.id #[]).all (·.tag != "load") &&
          !isVolatilePtr i.ty && itemAligned f tyOf i && adjacentRead i.id all.size then
        ptrs := ptrs.insert i.id
    | _, some (.inst p) =>
      if i.tag != "slice_elem_ptr" && (projection? i).isSome && ptrs.contains p then
        ptrs := ptrs.insert i.id
    | _, _ => pure ()
  -- Keep only pointers read by `load`, by a kept projection, or by a debug instruction, and
  -- projections of a kept pointer.
  let byId : Std.HashMap InstId RawInst := all.foldl (fun m i => m.insert i.id i) {}
  let mut changed := true
  while changed do
    changed := false
    for p in ptrs.toArray do
      let baseOk := match byId[p]? with
        | some i => i.tag == "bitcast" || i.tag == "slice_elem_ptr" ||
          match (i.args[0]? : Option Val) with | some (.inst b) => ptrs.contains b | _ => false
        | none => false
      let ok := baseOk && (users.getD p #[]).all fun u =>
        isDbgTag u.tag || (u.tag == "load" && u.args[0]? == some (.inst p)) ||
          ((projection? u).isSome && u.tag != "slice_elem_ptr" && u.args[0]? == some (.inst p) &&
            ptrs.contains u.id)
      if !ok then ptrs := ptrs.erase p; changed := true
  -- A copy is dropped only if every `bitcast` of it is kept.
  let copies := copyVal.toArray.filterMap fun (a, _) =>
    if (users.getD a #[]).all (fun u => u.tag != "bitcast" || ptrs.contains u.id) then some a
    else none
  -- The value that replaces each dropped `bitcast` and `load`, in body order.
  let mut subst : Std.HashMap InstId Val := {}
  let sv (subst : Std.HashMap InstId Val) (v : Val) : Val :=
    match v with | .inst id => subst.getD id v | _ => v
  for i in all do
    match i.tag, (i.args[0]? : Option Val) with
    | "bitcast", some (.inst a) =>
      if ptrs.contains i.id then
        if let some v := copyVal[a]? then subst := subst.insert i.id (sv subst v)
    | "load", some (.inst p) =>
      if ptrs.contains p then subst := subst.insert i.id (sv subst (.inst p))
    | _, _ => pure ()
  let dropped (i : RawInst) : Bool :=
    (i.tag == "alloc" && copies.contains i.id) ||
    ((i.tag == "store" || i.tag == "store_safe") &&
      match (i.args[0]? : Option Val) with | some (.inst a) => copies.contains a | _ => false) ||
    subst.contains i.id ||
    (isDbgTag i.tag && i.uses.any fun u => subst.contains u || copies.contains u)
  let body := rewriteBody (body := f.body) fun i =>
    if dropped i then none
    else
      let i := i.mapVals (sv subst)
      match projection? i with
      | some (tag, index) =>
        if ptrs.contains i.id then
          let child := match i.ty.bind (f.types[·]?) with | some (.ptr _ _ c) => some c | _ => i.ty
          some { i with tag, index := index.orElse fun _ => i.index, ty := child }
        else some i
      | none => some i
  return { f with body }

/-- A safety check: `block { cond_br c then { br } else { … unreach } }`, whose `then` body only
leaves the block and whose `else` body cannot branch out. After it, `c` is true. The condition
`c`, if the block is one. -/
def checkCond? (b : RawInst) : Option InstId :=
  match b.tag, b.body with
  | "block", #[cb] =>
    match cb.tag, (cb.args[0]? : Option Val), cb.thenBody, cb.elseBody.back? with
    | "cond_br", some (.inst c), #[br], some last =>
      if br.tag == "br" && br.target == some b.id && br.args == #[.void] &&
          (last.tag == "unreach" || last.tag == "trap") &&
          !(flatten cb.elseBody).any (·.tag == "br")
      then some c else none
    | _, _, _, _ => none
  | _, _ => none

/-- The tags of the operations that only compute a value from their operands and leave the
memory alone: the raw tags of `Sem.quiet` (`tests/roadmap/air-semantics/CanonSink.lean` decodes
every tag and checks that these are they). An allow-list: a value-only tag that is not here (a
pointer `bitcast`, `slice_len`, a shift, an overflow-flag or float operation) is not passed
either. -/
def sinkPassTags : Array String := #[
  "cmp_lt", "cmp_lte", "cmp_eq", "cmp_neq", "cmp_gte", "cmp_gt",
  "add", "add_safe", "add_wrap", "add_sat", "sub", "sub_safe", "sub_wrap", "sub_sat",
  "mul", "mul_safe", "mul_wrap", "mul_sat", "div_trunc", "div_floor", "div_exact", "div_ceil",
  "rem", "mod", "min", "max", "bit_and", "bit_or", "xor", "not", "bool_and", "bool_or",
  "intcast", "intcast_safe", "trunc", "is_null", "is_non_null", "optional_payload",
  "wrap_optional", "is_err", "is_non_err", "unwrap_errunion_payload", "unwrap_errunion_err",
  "wrap_errunion_payload", "wrap_errunion_err", "ptr_add", "ptr_sub", "ptr_elem_ptr",
  "slice_elem_ptr", "struct_field_ptr", "struct_field_ptr_index_0", "struct_field_ptr_index_1",
  "struct_field_ptr_index_2", "struct_field_ptr_index_3"]

/-- An instruction that leaves the memory alone: debug information, a safety check, or an
operation of `sinkPassTags`. `sinkPastChecks` moves a pointer formation only past these, and
`dropTrueChecks` takes a pointer comparison to repeat an earlier one only if nothing else lies
between the two comparisons (module doc;
docs/architecture-audit/canon-sink-rewrite.md, canon-true-checks.md). Where `sinkPastChecks`
does not move a formation, the model is `.illegal` at it where the native program panics at the
check: a conservative over-approximation. -/
def sinkPassable (i : RawInst) : Bool :=
  isDbgTag i.tag || (checkCond? i).isSome || sinkPassTags.contains i.tag

/-- The number of the stretch of `pass` instructions that each instruction is in, nested bodies
included. Two instructions have one number only if they are in one body and everything from the first
up to the second is `pass`. -/
def stretches (pass : RawInst → Bool) (body : Array RawInst) : Std.HashMap InstId Nat := Id.run do
  let bodies := #[body] ++ (flatten body).flatMap fun i =>
    #[i.body, i.thenBody, i.elseBody] ++ i.cases.map (·.body)
  let mut n : Nat := 0
  let mut stretch : Std.HashMap InstId Nat := {}
  for b in bodies do
    for i in b do
      stretch := stretch.insert i.id n
      unless pass i do n := n + 1
    n := n + 1
  return stretch

/-- `dropTrueChecks` (module doc). -/
partial def dropTrueChecks (f : RawFunc) : RawFunc := Id.run do
  let all := flatten f.body
  let mut users : Std.HashMap InstId (Array RawInst) := {}
  for i in all do
    for u in i.uses do
      users := users.insert u ((users.getD u #[]).push i)
  let byId : Std.HashMap InstId RawInst := all.foldl (fun m i => m.insert i.id i) {}
  let key (c : InstId) : Option (String × Array Val) :=
    (byId[c]?).bind fun i => if i.tag.startsWith "cmp_" then some (i.tag, i.args) else none
  let isInt (t : Option TyId) : Bool :=
    match t.bind (f.types[·]?) with | some (.int ..) => true | _ => false
  -- An operand of an integer type: a constant, or an instruction's result.
  let intVal : Val → Bool
    | .int t _ => isInt (some t)
    | .inst y => isInt ((byId[y]?).bind (·.ty))
    | _ => false
  -- A pointer comparison repeats an earlier one only in the same stretch (module doc).
  let epochs := stretches sinkPassable f.body
  let mut gone : Std.HashSet InstId := {}
  let bodies := #[f.body] ++ all.flatMap fun i =>
    #[i.body, i.thenBody, i.elseBody] ++ i.cases.map (·.body)
  for b in bodies do
    let mut known : Array ((String × Array Val) × Option Nat) := #[]
    for i in b do
      let some c := checkCond? i | continue
      unless (i.ty.bind (f.types[·]?)) == some .void && (users.getD i.id #[]).isEmpty do continue
      let some k := key c | continue
      let unsigned (t : Option TyId) : Bool :=
        match t.bind (f.types[·]?) with | some (.int false _) => true | _ => false
      -- `0 <= x` and `x <= x + y` (an `add` does not wrap) for unsigned `x`, `y`.
      let alwaysLe := match k with
        | ("cmp_lte", #[.int t 0, _]) => unsigned (some t)
        | ("cmp_lte", #[x, .inst y]) => match byId[y]? with
          | some a => (a.tag == "add" || a.tag == "add_safe") && a.args[0]? == some x && unsigned a.ty
          | none => false
        | _ => false
      -- The condition has no use but this check, and it is always true.
      let ep := epochs[c]?
      let repeats := known.any fun (k', ep') =>
        k' == k && (k.2.all intVal || (ep.isSome && ep' == ep))
      if (alwaysLe || repeats) &&
          (users.getD c #[]).all (fun u => some u.id == (i.body[0]?.map (·.id))) then
        gone := (gone.insert c).insert i.id
      else known := known.push (k, ep)
  let body := rewriteBody (body := f.body) fun i =>
    if gone.contains i.id || (isDbgTag i.tag && i.uses.any gone.contains) then none else some i
  return { f with body }

/-- The field and item pointers: operand 0 is the pointer to the object that has the field or item. -/
def allocAddressTags : List String :=
  ["struct_field_ptr", "struct_field_ptr_index_0", "struct_field_ptr_index_1",
   "struct_field_ptr_index_2", "struct_field_ptr_index_3", "ptr_elem_ptr"]

/-- The `alloc`s whose address does not escape: no other thread, callee or caller has it or can get
it. An address is the `alloc` or a value formed from an address: a field or item pointer, pointer
arithmetic, or a `bitcast` (to a type of any kind). It is used only as the pointer of a plain `load`
or store, as the base of another address, or by a debug instruction. Every other use is an escape:
a stored or returned address, a call argument, integer arithmetic, an atomic operation, a slice, and
every tag that is not listed here.

It admits a cast to another pointee, because it is a fact about who has the address.
`usesEscapingAllocs` (`Air2Lean/Memory.lean`) asks another question, on the decoded function: which
`alloc` must be a memory block because a `Locals` field cannot hold it. -/
def unsharedAllocs (f : RawFunc) : Std.HashSet InstId := Id.run do
  let all := flatten f.body
  let formsAddress (tag : String) : Bool :=
    allocAddressTags.contains tag || tag == "ptr_add" || tag == "ptr_sub" || tag == "bitcast"
  -- Each address, with the `alloc` that it comes from.
  let mut root : Std.HashMap InstId InstId := {}
  let mut unshared : Std.HashSet InstId := {}
  for i in all do
    if i.tag == "alloc" then
      root := root.insert i.id i.id
      unshared := unshared.insert i.id
    else if formsAddress i.tag then
      if let some (.inst b) := (i.args[0]? : Option Val) then
        if let some r := root[b]? then root := root.insert i.id r
  for i in all do
    for p in i.uses do
      let some r := root[p]? | continue
      -- `p` is the pointer operand and nothing else: `store(p, p)` stores the address.
      let asPointer := i.args[0]? == some (.inst p) && (i.uses.filter (· == p)).size == 1
      let access := i.tag == "load" || i.tag == "store" || i.tag == "store_safe"
      unless isDbgTag i.tag || (asPointer && (access || root.contains i.id)) do
        unshared := unshared.erase r
  return unshared

/-- The pointers to a whole object in an `alloc` that no other thread can reach
(`unsharedAllocs`), each with its pointee type: the `alloc`, and the field and item pointers of such
an object. A `load` of the pointee type through one is in bounds, aligned and in no data race. A
cast or pointer arithmetic can point past the object, a bit-pointer names bits of a host integer,
and a volatile read is a device effect of every item (`plainPtrOf`), so none of them is here. -/
def localPlaces (f : RawFunc) : Std.HashMap InstId TyId := Id.run do
  let unshared := unsharedAllocs f
  let mut places : Std.HashMap InstId TyId := {}
  for i in flatten f.body do
    let t := i.ty.bind (f.types[·]?)
    let l := i.ty.bind (f.layouts[·]?)
    let some (.ptr _ _ child) := t | continue
    unless plainPtrOf t l do continue
    let inObject := match (i.args[0]? : Option Val) with
      | some (.inst b) => allocAddressTags.contains i.tag && places.contains b
      | _ => false
    if unshared.contains i.id || inObject then places := places.insert i.id child
  return places

/-- The tags of the operations, besides those of `sinkPassTags`, that change no memory: a value
computed from the operands, a pointer cast or a slice formation. With `sinkPassTags` they are the
raw tags of `DupCheck.stillOp` and of `bitcast` (`tests/roadmap/air-semantics/CanonItemReads.lean`
decodes every tag and checks it, and proves that each keeps the memory's blocks). An allow-list. -/
def valueTags : Array String := #[
  "div_float", "add_with_overflow", "sub_with_overflow", "mul_with_overflow", "shl_with_overflow",
  "clz", "ctz", "popcount", "byte_swap", "bit_reverse", "neg", "abs", "sqrt", "floor", "ceil",
  "trunc_float", "round", "sin", "cos", "tan", "exp", "exp2", "log", "log2", "log10", "mul_add",
  "fptrunc", "fpext", "float_from_int", "int_from_float", "int_from_float_safe", "shl", "shl_exact",
  "shl_sat", "shr", "shr_exact", "cmp_vector", "splat", "select", "reduce", "shuffle_one",
  "shuffle_two", "shuffle", "array_to_vector", "bitcast", "bitcast_safe", "is_named_enum_value",
  "get_union_tag", "union_init", "runtime_nav_ptr", "slice_len", "slice", "slice_ptr",
  "array_to_slice", "tag_name", "error_name", "cmp_lt_errors_len", "cmp_lte_errors_len",
  "struct_field_val", "aggregate_init", "array_elem_val"]

/-- The tags of the plain reads. They change no memory but the record of accesses. -/
def readTags : Array String := #["load", "ptr_elem_val", "slice_elem_val"]

/-- The tags of the control flow inside one body: a block or a branch, and what leaves one. -/
def controlTags : Array String := #[
  "block", "dbg_inline_block", "cond_br", "switch_br", "br", "repeat", "ret", "ret_safe", "unreach", "trap"]

/-- An instruction after which every block of the memory has the bytes that it had before, if the
run goes on after it: debug information, a safety check (`checkCond?`: its failing side ends the
run), an operation that changes no memory, a plain read, or a block or branch of only such
instructions. A `volatile` read is a device effect and an atomic one synchronises: neither is here,
nor is any tag that is not listed. `tyOf`: the type of an operand. -/
partial def readPassable (f : RawFunc) (tyOf : Val → Option TyId) (i : RawInst) : Bool :=
  let plainRead := readTags.contains i.tag &&
    (((i.args[0]?).bind tyOf).bind (f.layouts[·]?)).any (!·.isVolatile)
  let nested := #[i.body, i.thenBody, i.elseBody] ++ i.cases.map (·.body)
  sinkPassable i || valueTags.contains i.tag || plainRead ||
    (controlTags.contains i.tag && nested.all (·.all (readPassable f tyOf)))

/-- `itemReads` (module doc). -/
def itemReads (f : RawFunc) : RawFunc := Id.run do
  let all := flatten f.body
  let mut users : Std.HashMap InstId (Array RawInst) := {}
  for i in all do
    for u in i.uses do
      users := users.insert u ((users.getD u #[]).push i)
  let only (x : InstId) : Option RawInst :=
    match (users.getD x #[]).filter (!isDbgTag ·.tag) with
    | #[u] => some u
    | _ => none
  -- The non-debug instruction after each one in the same body.
  let next := nextNonDebug f.body
  let places := localPlaces f
  let tyOf := operandTypes f
  let stretch := stretches (readPassable f tyOf) f.body
  -- The item read that replaces each instruction, and the instructions that go.
  let mut repl : Std.HashMap InstId (String × Val × Val) := {}
  let mut gone : Std.HashSet InstId := {}
  for x in all do
    match x.tag, x.args[0]?, x.args[1]?, only x.id with
    | "slice_elem_ptr", some s, some idx, some u =>
      -- The `load` comes directly after its item pointer: the pointer's bounds check
      -- (`Sem.itemBase`) stays where it was, with nothing between that could end the run first.
      if itemAligned f tyOf x && u.tag == "load" && u.args[0]? == some (.inst x.id) && next[x.id]? == some u.id then
        repl := repl.insert u.id ("slice_elem_val", s, idx); gone := gone.insert x.id
    | "ptr_elem_ptr", some p, some i, some u =>
      -- A lane pointer (`&v[i]` of a bit-packed vector) is a bit-pointer, not an item.
      let lane := ((x.ty.bind (f.layouts[·]?)).map (·.isLanePtr)).getD false
      if !lane && itemAligned f tyOf x && u.tag == "load" && u.args[0]? == some (.inst x.id) &&
          next[x.id]? == some u.id then
        repl := repl.insert u.id ("ptr_elem_val", p, i); gone := gone.insert x.id
    | "load", some p, _, some u =>
      -- A lane of a bit-packed vector (`bool`, `u3`, `u24`, `f80`) is not an item at a byte
      -- stride: the whole-vector load and `array_elem_val` stay.
      let packed := match x.ty.bind (f.types[·]?) with
        | some (.vector _ c) => match f.types[c]? with
          | some (.int _ bits) | some (.float bits) => bits < 8 || bits &&& (bits - 1) != 0
          | _ => true
        | _ => false
      -- A `load` that is itself folded with its item pointer stays as that item read: folding it
      -- again would name the pointer that goes.
      let folded := repl.contains x.id
      -- The load reads every item, the item read one: another thread must not reach the others.
      let isLocal := match p with
        | .inst b => (places[b]?).any (some · == x.ty)
        | _ => false
      -- Nothing from the load up to the item changes the memory, so the item is still there.
      if isLocal && !packed && !folded && u.tag == "array_elem_val" &&
          u.args[0]? == some (.inst x.id) && stretch[x.id]? == stretch[u.id]? then
        if let some i := u.args[1]? then
          repl := repl.insert u.id ("ptr_elem_val", p, i); gone := gone.insert x.id
    | _, _, _, _ => pure ()
  let body := rewriteBody (body := f.body) fun i =>
    if gone.contains i.id || (isDbgTag i.tag && i.uses.any gone.contains) then none
    else match repl[i.id]? with
      | some (tag, p, idx) => some { i with tag, args := #[p, idx] }
      | none => some i
  return { f with body }

/-- The side-effect-free pointer projections that Sema maps from a comptime-known `alloc` to its
constant (`resolveComptimeKnownAllocPtr`); operand 0 is the parent pointer. Sema rewrites the
writing ones (`optional_payload_ptr_set`, `errunion_payload_ptr_set`) to placeholders itself, so
one that reads a placeholder is not dropped. -/
def allocProjectionTags : List String :=
  allocAddressTags ++ ["ptr_slice_ptr_ptr", "ptr_slice_len_ptr", "bitcast"]

/-- `dropDeadAllocPlaceholders` (module doc). A placeholder is a `bitcast` of the integer 0 to a
non-`allowzero`, non-C pointer: Sema's rewrite of the `alloc` and the stores of a comptime-known
local (`finishResolveComptimeKnownAllocPtr`, 0.15.2 and 0.16.0), whose live uses it redirects to
a constant pointer into a global. Source code cannot make it: `@ptrFromInt(0)` to such a pointer
is a compile error. The placeholders and their projections go, with their debug uses, only if
nothing else reads them; otherwise they stay and `Check.lean` rejects the placeholder. -/
def dropDeadAllocPlaceholders (f : RawFunc) : RawFunc := Id.run do
  let all := flatten f.body
  let placeholder (i : RawInst) : Bool :=
    i.tag == "bitcast" && i.args.size == 1 &&
      (match (i.args[0]? : Option Val) with | some (.int _ 0) => true | _ => false) &&
      match i.ty with
      | some t => (match f.types[t]? with | some (.ptr size _ _) => size != "slice" | _ => false) &&
          !nullablePtrTy f.types f.layouts t
      | none => false
  -- 0.14.1 finishResolveComptimeKnownAllocPtr uses bitcast(u8, zero_u8)
  -- as a no-op. It is a valid integer, so keep it and all its ordinary uses.
  -- Only unread address formations based on it can be dropped (Sem.formation).
  let mut zeros : Std.HashSet InstId := {}
  if f.version? == some .v0_14_1 then
    for i in all do
      if i.tag == "bitcast" && i.args.size == 1 then
        if let (some t, some (.int s 0)) := (i.ty, (i.args[0]? : Option Val)) then
          if t == s && f.types[t]? == some (.int false 8) then zeros := zeros.insert i.id
  if zeros.isEmpty && !all.any placeholder then return f
  -- Pointer placeholders are stuck, so projections through a bitcast are
  -- stuck too. A byte identity is a value. Its projections must stay within
  -- the silent address formations covered by Drop.aloneOk.
  let mut dead : Std.HashSet InstId := {}
  for i in all do
    if placeholder i then dead := dead.insert i.id
  let mut addresses : Std.HashSet InstId := zeros
  let mut changed := true
  while changed do
    changed := false
    for i in all do
      if !dead.contains i.id && allocProjectionTags.contains i.tag then
        if let some (.inst p) := (i.args[0]? : Option Val) then
          if addresses.contains p then
            if allocAddressTags.contains i.tag then
              addresses := addresses.insert i.id
              dead := dead.insert i.id
              changed := true
          else if dead.contains p then
            dead := dead.insert i.id
            changed := true
  if dead.isEmpty then return f
  -- Every non-debug reader must itself go.
  let read := all.any fun i => !isDbgTag i.tag && !dead.contains i.id && i.uses.any dead.contains
  if read then return f
  let body := rewriteBody (body := f.body) fun i =>
    if dead.contains i.id || (isDbgTag i.tag && i.uses.any dead.contains) then none else some i
  return { f with body }

/-- `dropDeadRuntimeLanePtrs` (module doc). For `v[i] = x` with a runtime index, Zig 0.14.1 and
0.15.2 first make the lane pointer `&v[i]` (`ptr_elem_ptr`, a pointer type with
`vector_index: "runtime"`) and then store with `vector_store_elem` through the vector pointer;
Liveness marks the lane pointer unused, so no code is generated for it. The pass drops such a
`ptr_elem_ptr` and its debug uses only if nothing else reads it; a read one stays, and
`Check.lean` rejects its type. -/
def dropDeadRuntimeLanePtrs (f : RawFunc) (bits : Bool := false) : RawFunc := Id.run do
  -- Only 0.14.1/0.15.2 exports have a runtime lane pointer type.
  unless f.layouts.any (·.runtimeLane) do return f
  let all := flatten f.body
  let read : Std.HashSet InstId := all.foldl (init := {}) fun s i =>
    if isDbgTag i.tag then s else i.uses.foldl (·.insert ·) s
  let dead : Std.HashSet InstId := all.foldl (init := {}) fun d i =>
    if i.tag == "ptr_elem_ptr" && !read.contains i.id &&
        (i.ty.bind (f.layouts[·]?)).any (fun l => l.runtimeLane && (!bits || laneBits l))
    then d.insert i.id else d
  if dead.isEmpty then return f
  let body := rewriteBody (body := f.body) fun i =>
    if dead.contains i.id || (isDbgTag i.tag && i.uses.any dead.contains) then none else some i
  return { f with body }

/-- The two actual snapshots around the debug-definition part of `renumber`.
The live instruction IDs, operands and branch targets already have their final names in
`beforeDebug`; only debug definitions still have fresh temporary IDs. -/
structure RenumberTrace where
  offset : Nat
  beforeDebug : RawFunc
  afterDebug : RawFunc

/-- Give only debug definitions their final IDs. This is the last part of `renumber`;
operands, branch targets and live definitions are unchanged. -/
def numberDebugDefs (offset : Nat) (f : RawFunc) : RawFunc :=
  let body := rewriteBody (body := f.body) fun i =>
    some (if isDbgTag i.tag then { i with id := i.id - offset } else i)
  { f with body }

/-- `renumber` (module doc), exposing its final debug-definition rewrite. Temporary debug
IDs are above every final ID, separating debug definitions from live definitions. -/
def renumberTraced (f : RawFunc) : RenumberTrace :=
  let all := flatten f.body
  let order := all.filter (!isDbgTag ·.tag) ++ all.filter (isDbgTag ·.tag)
  let ids : Std.HashMap InstId InstId :=
    (order.mapIdx fun k i => (i.id, k)).foldl (fun m (a, b) => m.insert a b) {}
  let r (id : InstId) : InstId := ids.getD id id
  let rv (v : Val) : Val := match v with | .inst id => .inst (r id) | _ => v
  let body := rewriteBody (body := f.body) fun i =>
    some { (i.mapVals rv) with
      id := r i.id + (if isDbgTag i.tag then all.size else 0), target := i.target.map r }
  let beforeDebug := { f with body }
  { offset := all.size, beforeDebug, afterDebug := numberDebugDefs all.size beforeDebug }

/-- `renumber` with the same final IDs as the traced path. -/
def renumber (f : RawFunc) : RawFunc := (renumberTraced f).afterDebug

/-- Types whose parameter has no AIR `arg`: Zig still keeps their slot in the runtime
function signature. Comptime parameters, in contrast, have no slot in `params`. This follows
Zig's `Type.onePossibleValue` (0.14.1 to 0.17.1), which is null for every error set and error
union: a one-name `error{A}` still has a runtime error code (L10), so its parameter has an `arg`.
An enum has one value exactly when its integer tag has none (`u0`): a one-field `enum(u8)` does
not. -/
partial def onePossibleValue (types : Array Ty) (id : TyId) (seen : Array TyId := #[]) : Bool :=
  if seen.contains id then false else
  let recur := fun t => onePossibleValue types t (seen.push id)
  match types[id]? with
  | some .void | some (.int _ 0) => true
  | some (.enum _ tag _ _) => recur tag
  -- `[0:s]T` holds its sentinel: Zig counts `len + 1` items.
  | some (.array len c sentinel) => (len == 0 && !sentinel) || recur c
  | some (.vector len c) => len == 0 || recur c
  | some (.struct _ _ fields) => fields.all (recur ·.2)
  | some (.tuple fields) => fields.all recur
  -- Zig requires the tag to have one value too: `union(enum(u8)) { a: void }` has a runtime tag.
  | some (.union _ _ tag fields) => fields.size == 1 && tag.all recur && fields.all (recur ·.2)
  | some (.optional c) => types[c]? == some .noreturn
  | _ => false

/-- Collect the argument instructions once for ranking and validation. -/
private def argRanking (f : RawFunc) : Array Nat × Array Nat × Array Violation := Id.run do
  let args := (flatten f.body).filter (·.tag == "arg")
  let ps := args.filterMap (·.param)
  let ranks := (ps.qsort (· < ·)).toList.eraseDups.toArray
  let slots := (Array.range f.params.size).filter fun k => !onePossibleValue f.types f.params[k]!
  unless ranks.size == slots.size do
    return (ranks, slots, #[⟨none, s!"{f.name}: AIR args do not match non-OPV runtime parameters ({ranks.size} args, {slots.size} slots)"⟩])
  let rank (p : Nat) : Nat := slots[(ranks.idxOf? p).getD slots.size]!
  let mut acc : Array Violation := #[]
  for i in args do
    match i.param with
    | none => acc := acc.push ⟨some i.id, s!"{f.name}: inst {i.id}: 'arg' needs 'param'"⟩
    | some p =>
      unless i.ty == some f.params[rank p]! do
        acc := acc.push ⟨some i.id, s!"{f.name}: inst {i.id}: arg type does not match its runtime parameter"⟩
  return (ranks, slots, acc)

/-- Every `arg` that cannot be ranked. A count mismatch makes every rank meaningless, so it
is reported alone; otherwise each malformed `arg` is reported. -/
def argViolations (f : RawFunc) : Array Violation := (argRanking f).2.2

/-- Rank source indexes against non-OPV runtime slots, preserving omitted OPV parameters. -/
def argRanks (f : RawFunc) : Except String RawFunc := do
  let (ranks, slots, violations) := argRanking f
  if let some v := violations[0]? then throw v.message
  if ranks == slots then return f
  let rank (p : Nat) : Nat := slots[(ranks.idxOf? p).getD slots.size]!
  let body := rewriteBody (body := f.body) fun i =>
    some (if i.tag == "arg" then { i with param := i.param.map rank } else i)
  pure { f with body }

/-- The AIR tags of error return tracing that `errTraces` resolves before `normalizeOp`, each with
the canonical tags it becomes (`scripts/coverage.py` reads this table). -/
def errTraceTags : List (String × List String) :=
  [("err_return_trace", ["load", "wrap_optional"]),
   ("set_err_return_trace", ["alloc", "store", "bitcast"]),
   ("save_err_return_trace_index", ["load", "optional_payload", "struct_field_ptr"])]

/-- `errTraces`: the meaning of error return tracing, in the operations of ordinary AIR
(docs/air-json.md §Error return trace). A backend holds the *current trace* in one register, which
is defined once and only read after that. Here it is a constant local, `const trace = v;`, in
Sema's form of a read-only copy (`alloc`, one `store`, a `bitcast` to a const pointer):

* a function that the backends give the hidden trace parameter (`RawFunc.errTrace`: `cc == .auto`
  in a build with error tracing) has it as a last parameter, and `v` is its value;
* in a function with a `set_err_return_trace v`, `v` is that operand instead, from there on. Sema
  writes at most one, in the top-level body and before every use of the trace
  (`Sema.setupErrorReturnTrace`); any other shape is rejected;
* `err_return_trace` is a `load` of the local, wrapped in an optional when `v` is a pointer;
* `save_err_return_trace_index` loads its field through the trace's pointer;
* a call whose callee takes the trace passes a `load` of the local as a last argument.

Each instruction is replaced on its own, and every value is read from the local: no reference is
substituted here. `forwardReadOnlyCopies` forwards the copy, as any other one, and its theorem
(`Copies.execFunc_forward_le`) covers that. This pass is decoding, like `argRanks`: `decodeRaw`
reads every function through it, since the four operations have no other meaning in `Sem`. The
function without trace operations that it gives decodes as itself. -/
partial def errTraces (f : RawFunc) : Except String RawFunc := do
  let all := flatten f.body
  let isSet (i : RawInst) := !i.unsupported && i.tag == "set_err_return_trace"
  let reads (i : RawInst) := !i.unsupported &&
    (i.tag == "err_return_trace" || i.tag == "save_err_return_trace_index" || i.errTrace.isSome)
  if f.errTrace.isNone && !all.any (fun i => isSet i || reads i) then return f
  if f.errTrace == some none || all.any (·.errTrace == some none) then
    throw s!"{f.name}: the exporter could not resolve `std.builtin.StackTrace` for the \
      error return trace; re-export after a function that uses it is analysed, or without error tracing"
  let mk (id : InstId) (tag : String) (ty : TyId) (args : Array Val := #[])
      (index param : Option Nat := none) : RawInst :=
    { id, tag, ty := some ty, args, body := #[], thenBody := #[], elseBody := #[], cases := #[],
      target := none, param, callee := none, index, name := none, line := none, order := none,
      rmwOp := none, successOrder := none, failureOrder := none, op := none, mask := #[], asm := none,
      unsupported := false }
  let start := (all.foldl (fun m i => max m i.id) 0) + 1
  let (hidden, place, stored, view, next) := (start, start + 1, start + 2, start + 3, start + 4)
  let (params, arg) := match f.errTrace with
    | some (some t) => (f.params.push t, #[mk hidden "arg" t (param := some f.params.size)])
    | _ => (f.params, #[])
  let isPtr (t : TyId) : Bool := f.types[t]? matches some (.ptr "one" ..)
  -- The trace's value and its type.
  let trace ← match all.find? isSet with
    | some s =>
      if let some n := all.find? fun i => isSet i && !f.body.any (·.id == i.id) then
        throw s!"{f.name}: inst {n.id}: `set_err_return_trace` outside the top-level body"
      if (all.takeWhile (·.id != s.id)).any reads || (all.filter isSet).size != 1 then
        throw s!"{f.name}: inst {s.id}: the error return trace is set twice or after a use of it"
      let v? : Option Val := s.args[0]?
      match v?, v?.bind (operandTypes f) with
      | some (.inst p), some t =>
        unless isPtr t do throw s!"{f.name}: inst {s.id}: `set_err_return_trace` of a non-pointer"
        pure (some (Val.inst p, t))
      | _, _ => throw s!"{f.name}: inst {s.id}: `set_err_return_trace` needs an instruction's value"
    | none => pure <| match f.errTrace with
      | some (some t) => some (.inst hidden, t)
      | _ => none
  let some (value, ty) := trace
    | if let some i := all.find? fun i => !i.unsupported && i.errTrace.isSome then
        throw s!"{f.name}: inst {i.id}: a call that passes the error return trace without an error \
          return trace (a function that neither receives one nor sets one)"
      -- The operations stay for `normalizeOp` to reject with its reason.
      return f
  let payload? := match f.types[ty]? with | some (.optional c) => some c | _ => none
  unless isPtr (payload?.getD ty) do
    throw s!"{f.name}: the error return trace of type {ty} is not a pointer to one `StackTrace`"
  -- The local's pointer types, to a pointer (so of its size and alignment), and `void`.
  let ptrLayout : Layout := match f.layouts[ty]? with
    | some l => { size := l.size, align := l.align, ptrAlign := l.align }
    | none => {}
  let (placeTy, viewTy, voidTy) := (f.types.size, f.types.size + 1, f.types.size + 2)
  let copy := if !all.any reads then #[] else
    #[mk place "alloc" placeTy, mk stored "store" voidTy #[.inst place, value],
      mk view "bitcast" viewTy #[.inst place]]
  let fresh : StateT InstId (Except String) InstId := modifyGet fun n => (n, n + 1)
  -- The current trace as a value of the type `want`, in the instruction `id`.
  let read (id : InstId) (want : TyId) : StateT InstId (Except String) (Array RawInst) := do
    if want == ty then return #[mk id "load" ty #[.inst view]]
    unless f.types[want]? == some (.optional ty) do
      throw s!"{f.name}: inst {id}: the error return trace has the type {ty}, not {want} or its payload"
    let v ← fresh
    return #[mk v "load" ty #[.inst view], mk id "wrap_optional" want #[.inst v]]
  let rec expand (body : Array RawInst) : StateT InstId (Except String) (Array RawInst) :=
    body.flatMapM fun i => do
      let i := { i with
        body := ← expand i.body, thenBody := ← expand i.thenBody, elseBody := ← expand i.elseBody,
        cases := ← i.cases.mapM fun c => return { c with body := ← expand c.body } }
      if isSet i then return copy
      unless reads i do return #[i]
      match i.tag, i.errTrace with
      | "err_return_trace", _ =>
        let some want := i.ty | throw s!"{f.name}: inst {i.id}: `err_return_trace` without a type"
        read i.id want
      | "save_err_return_trace_index", _ =>
        let (some ptrTy, some idx, some fieldTy) := (i.ptrTy, i.index, i.ty)
          | throw s!"{f.name}: inst {i.id}: `save_err_return_trace_index` needs `index` and `ptr_ty`"
        let v ← fresh
        let field ← fresh
        let p ← fresh
        let (unwrap, base) := match payload? with
          | some c => (#[mk p "optional_payload" c #[.inst v]], p)
          | none => (#[], v)
        return #[mk v "load" ty #[.inst view]] ++ unwrap ++
          #[mk field "struct_field_ptr" ptrTy #[.inst base] (some idx),
            mk i.id "load" fieldTy #[.inst field]]
      | _, want? =>
        if let some (.func name ..) := i.callee then
          if (threadFn? name f.ioModel).isSome || (rejectedThreadFn? name f.ioModel).isSome then
            throw s!"{f.name}: inst {i.id}: a call of the std model `{name}` with error return tracing \
              is outside the subset; export without error tracing (`-fno-error-tracing`)"
        let v ← fresh
        return (← read v (want?.join.getD ty)).push { i with args := i.args.push (.inst v), errTrace := none }
  let (body, _) ← (expand f.body).run next
  let atEntry := if all.any isSet then arg else arg ++ copy
  return { f with
    params, body := atEntry ++ body, errTrace := none,
    types := f.types ++ #[.ptr "one" false ty, .ptr "one" true ty, .void],
    layouts := f.layouts ++ #[ptrLayout, ptrLayout, { size := some 0, align := some 1 }] }

/-- The raw part of decoding: `Normalize.normalizeCanonical` reads every function through the tag
renames of `versionTags` (0), the ranks of `argRanks` (4) and the current error return trace of
`errTraces` (9), so a snapshot of `canonicalizeTraced` from before any of them decodes as after it.

Three more passes are decoding where the instruction that they replace or drop has no meaning of its own
in the AIR semantics (premise SEM-06), which leaves it stuck: 0.17.1's cast to a lane pointer reads as
0.16.0's item pointer (`laneElemPtrs`, for a bit-pointer, `laneBits`), and what no code is generated for
reads as nothing: Sema's dead placeholders (`dropDeadAllocPlaceholders`) and an unread runtime lane
pointer (`dropDeadRuntimeLanePtrs`, for a bit-pointer). -/
def decodeRaw (f : RawFunc) : Except String RawFunc := do
  let f ← errTraces (← argRanks (laneElemPtrs f (bits := true)))
  return dropDeadRuntimeLanePtrs (dropDeadAllocPlaceholders (versionTags f)) (bits := true)

/-- `f` decodes as itself: `decodeRaw` succeeds and changes nothing. `canonicalizeTraced` requires
it of every canonical function, so that decoding reads the parameter slots `argRanks` chose. It
holds there: ranked indices rank to themselves (their sorted distinct values are the slots), and
no alias target of `versionTags` is an alias key (`CanonTags.lean`), and `errTraces` leaves no trace
operation. A lane cast or a dead placeholder or lane pointer is left only where a later rewrite made it
dead, which fails closed. -/
def decodesAsItself (f : RawFunc) : Bool :=
  -- Beside the body, `decodeRaw` changes only what `errTraces` resolves: the trace itself, and the
  -- parameter and the types that it appends.
  match decodeRaw f with
  | .ok g => g.body == f.body && g.errTrace == f.errTrace && g.params == f.params &&
      g.types.size == f.types.size
  | .error _ => false

/-- `sinkPastChecks` (module doc): a pointer formation from a C/allowzero base, which may be
moved past a safety check. `tyOf`: the type of an operand. -/
def nullableFormation (f : RawFunc) (tyOf : Val → Option TyId) (i : RawInst) : Bool :=
  let formation := i.tag == "ptr_add" || i.tag == "ptr_sub" || i.tag == "ptr_elem_ptr" ||
    (projection? i).any (·.1 == "struct_field_val") ||
    (i.tag == "bitcast" && match i.ty.bind (f.types[·]?) with | some (.ptr ..) => true | _ => false)
  formation && ((i.args[0]?).bind tyOf).any (nullablePtrTy f.types f.layouts)

/-- The instruction ids that `i` reads, nested bodies and constant aggregates included. -/
def deepUses (i : RawInst) : Array InstId :=
  (flatten #[i]).flatMap fun j => j.uses ++ j.args.flatMap valRefs

/-- `sinkPastChecks` (module doc), in `body` and its nested bodies. -/
partial def sinkBody (movable : RawInst → Bool) (body : Array RawInst) : Array RawInst := Id.run do
  let sink := sinkBody movable
  let mut b := body.map fun i =>
    { i with body := sink i.body, thenBody := sink i.thenBody, elseBody := sink i.elseBody,
             cases := i.cases.map fun c => { c with body := sink c.body } }
  for id in (body.filter movable).reverse.map (·.id) do
    let some p := b.findIdx? (·.id == id) | continue
    let some moved := b[p]? | continue
    -- Debug instructions do not use a value; those of `id` move with it.
    let usesId (j : RawInst) := !isDbgTag j.tag && (deepUses j).contains id
    let some q := (b.extract (p + 1) b.size).findIdx? usesId | continue
    -- Up to the first use, and no further than the instructions that it may pass.
    let between := (b.extract (p + 1) (p + 1 + q)).takeWhile sinkPassable
    unless between.any (checkCond? · |>.isSome) do continue
    let dbg := between.filter fun j => isDbgTag j.tag && j.uses.contains id
    let rest := between.filter fun j => !(isDbgTag j.tag && j.uses.contains id)
    b := b.extract 0 p ++ rest ++ #[moved] ++ dbg ++ b.extract (p + 1 + between.size) b.size
  return b

/-- `sinkPastChecks` (module doc). -/
def sinkPastChecks (f : RawFunc) : RawFunc :=
  { f with body := sinkBody (nullableFormation f (operandTypes f)) f.body }

/-- `canonicalize`'s run on one function: the final debug step's snapshots, and the rewrites
that fired. The certificate report names them as trusted (`trusted-Canon`, docs/air-semantics.md
§Canonicalization). -/
structure CanonTrace extends RenumberTrace where
  /-- With `track`, the rewrites (module doc) whose output differs from their input in any
  `RawFunc` field, `renumber` included: each by its function name, in pipeline order, with its
  actual input and output. The certificate path binds a pair to a generic theorem where it can
  (`CanonCertificate.bound`). -/
  steps : Array (String × RawFunc × RawFunc)

/-- The rewrites before `renumber` (module doc), in pipeline order, with the names
`CanonTrace.steps` reports (`tests/roadmap/air-semantics/test_cli.py` `CANON_PASSES` lists the
same order). The tags are checked (`checkTags`) and the references validated before the first
and again before `renumber`. -/
def rewrites : Array (String × (RawFunc → Except String RawFunc)) := #[
  ("laneElemPtrs", pure ∘ laneElemPtrs), ("versionTags", pure ∘ versionTags),
  ("boolOps", pure ∘ boolOps), ("argRanks", argRanks), ("errTraces", errTraces),
  ("dropDeadAllocPlaceholders", pure ∘ dropDeadAllocPlaceholders),
  ("dropDeadRuntimeLanePtrs", pure ∘ dropDeadRuntimeLanePtrs),
  ("forwardReadOnlyCopies", pure ∘ forwardReadOnlyCopies), ("itemReads", pure ∘ itemReads),
  ("dropTrueChecks", pure ∘ dropTrueChecks), ("sinkPastChecks", pure ∘ sinkPastChecks)]

/-- The rewrites (module doc), retaining the actual snapshots of the final debug step and, with
`track`, the rewrites that fired. A rewrite is compared as a whole `RawFunc`, so any change it
makes counts; without `track` (the ordinary path) nothing is compared and `steps` is empty. -/
def canonicalizeTraced (f : RawFunc) (track : Bool) : Except String CanonTrace := do
  let step (s : RawFunc × Array (String × RawFunc × RawFunc))
      (r : String × (RawFunc → Except String RawFunc)) :
      Except String (RawFunc × Array (String × RawFunc × RawFunc)) := do
    let g ← r.2 s.1
    pure (g, if track && g != s.1 then s.2.push (r.1, s.1, g) else s.2)
  checkTags f
  validateRefs f
  let (f, steps) ← rewrites.foldlM step (f, #[])
  validateRefs f
  -- Decoding renames and ranks again (`decodeRaw`): fail closed where that would change it.
  unless decodesAsItself f do
    throw s!"{f.name}: the canonical function does not decode as itself (`Raw.decodeRaw` would \
      rename its tags or rank its parameters again)"
  let trace := renumberTraced f
  pure { toRenumberTrace := trace,
         steps := if track && trace.afterDebug != f then steps.push ("renumber", f, trace.afterDebug)
           else steps }

/-- The ordinary and certificate paths share the complete canonicalization pipeline. -/
def canonicalize (f : RawFunc) : Except String RawFunc := do
  return (← canonicalizeTraced f (track := false)).afterDebug

end Air2Lean.Raw
