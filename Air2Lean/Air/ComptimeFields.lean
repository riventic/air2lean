import Lean.Data.Json
import Std.Data.HashMap

/-!
# Comptime fields

A `comptime` field of a tuple or an `auto` struct has no runtime storage: every backend skips it
in the layout and in an `aggregate_init` (`structFieldValueComptime`), and Sema folds each read of
it to its value, so no AIR instruction reads or addresses one (Zig 0.14.1 to 0.17.1; before 0.16 a
tuple field whose type has one value is a comptime field too). The model's value of such a type is
the value of its runtime fields.

`erase` runs before the file is decoded and gives the file over the runtime fields alone: the
fields marked `"comptime": true` leave the type table, their items leave the `aggregate_init`
instructions and `elems` constants of the type, and every field index counts runtime fields. The
decoder, the checker, the emitter and the semantics (`Sem.lean`) therefore know no comptime field.
An instruction that reads or addresses one is not an export of the compilers above and is rejected.
-/

namespace Air2Lean.ComptimeFields

open Lean (Json)

/-- Per type id, which fields are comptime; empty for a type without a comptime field. -/
abbrev Marks := Array (Array Bool)

def fieldMarks (entry : Json) : Array Bool :=
  let marks := match entry.getObjVal? "fields" with
    | .ok (.arr fields) => fields.map fun f => (f.getObjVal? "comptime").toOption == some (.bool true)
    | _ => #[]
  if marks.any id then marks else #[]

/-- The key `erase` leaves on a type entry whose comptime fields it dropped (`Layout.comptimeFields`);
no key of an AIR file (`Schema.lean`). -/
def erasedKey : String := "comptime_fields_erased"

def Marks.of (marks : Marks) (ty : Option Nat) : Array Bool :=
  (ty.bind (marks[·]?)).getD #[]

/-- The items of the runtime fields. A list of another length is left to the decoder, which
rejects it by its count. -/
def dropItems (marks : Array Bool) (items : Array Json) : Array Json :=
  if marks.size == items.size then (items.zip marks).filterMap fun (i, c) => if c then none else some i
  else items

/-- Field `idx` of the declared fields as a runtime field; an index past the fields stays past
them. -/
def runtimeIndex (what : String) (marks : Array Bool) (idx : Nat) : Except String Nat := do
  if marks[idx]?.getD false then
    throw s!"{what}: field {idx} is a comptime field, which has no runtime storage to read or address"
  return idx - ((marks.extract 0 idx).filter id).size

private def nat? (j : Json) (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption
private def str? (j : Json) (k : String) : Option String := (j.getObjValAs? String k).toOption

/-- The result type of every instruction, at any depth. -/
private partial def instTypes (j : Json) (acc : Std.HashMap Nat Nat) : Std.HashMap Nat Nat :=
  match j with
  | .arr vs => vs.foldl (fun acc v => instTypes v acc) acc
  | .obj fields =>
    let acc := match nat? j "id", str? j "tag", nat? j "ty" with
      | some id, some _, some ty => acc.insert id ty
      | _, _, _ => acc
    fields.foldl (fun acc _ v => instTypes v acc) acc
  | _ => acc

/-- The tags of a field pointer with the index in the tag. -/
private def indexedFieldPtr (tag : String) : Option Nat :=
  ["struct_field_ptr_index_0", "struct_field_ptr_index_1", "struct_field_ptr_index_2",
    "struct_field_ptr_index_3"].idxOf? tag

private structure Ctx where
  types : Array Json
  marks : Marks
  insts : Std.HashMap Nat Nat

/-- The type of an instruction's first operand. -/
private def Ctx.operandTy (cx : Ctx) (inst : Json) : Option Nat := do
  let .ok (.arr args) := inst.getObjVal? "args" | none
  let arg ← args[0]?
  match nat? arg "inst" with
  | some id => cx.insts[id]?
  | none => nat? arg "ty"

private def Ctx.child (cx : Ctx) (ptr : Option Nat) : Option Nat := do
  nat? (← cx.types[← ptr]?) "child"

/-- An instruction over the runtime fields of the type it builds, reads or addresses. -/
private def Ctx.inst (cx : Ctx) (tag : String) (j : Json) : Except String Json := do
  let reindex (ty : Option Nat) : Except String Json := do
    let some idx := nat? j "index" | return j
    return j.setObjVal! "index" (.num (← runtimeIndex tag (cx.marks.of ty) idx))
  match tag with
  | "aggregate_init" =>
    let marks := cx.marks.of (nat? j "ty")
    if marks.isEmpty then return j
    let .ok (.arr args) := j.getObjVal? "args" | return j
    return j.setObjVal! "args" (.arr (dropItems marks args))
  | "struct_field_val" | "agg_field_val" => reindex (cx.operandTy j)
  | "struct_field_ptr" => reindex (cx.child (cx.operandTy j))
  | "field_parent_ptr" => reindex (cx.child (nat? j "ty"))
  | _ =>
    let some idx := indexedFieldPtr tag | return j
    let idx ← runtimeIndex tag (cx.marks.of (cx.child (cx.operandTy j))) idx
    return j.setObjVal! "tag" (.str s!"struct_field_ptr_index_{idx}")

/-- Every instruction and constant at any depth. -/
private partial def Ctx.rewrite (cx : Ctx) (j : Json) : Except String Json := do
  match j with
  | .arr vs => .arr <$> vs.mapM cx.rewrite
  | .obj fields =>
    let mut out := j
    for (k, v) in fields.toArray do
      match v with
      | .arr _ | .obj _ => out := out.setObjVal! k (← cx.rewrite v)
      | _ => pure ()
    match str? out "tag", out.getObjVal? "elems" with
    | some tag, _ => cx.inst tag out
    | none, .ok (.arr elems) =>
      let marks := cx.marks.of (nat? out "ty")
      return if marks.isEmpty then out else out.setObjVal! "elems" (.arr (dropItems marks elems))
    | _, _ => return out
  | j => return j

/-- A projection step (`docs/air-json.md` §Projections) over the runtime fields of its type. -/
private def step (marks : Marks) (j : Json) : Except String Json := do
  let some idx := nat? j "field" | return j
  return j.setObjVal! "field" (.num (← runtimeIndex "projections" (marks.of (nat? j "ty")) idx))

/-- The file over the runtime fields of its types. -/
def erase (j : Json) : Except String Json := do
  let .ok (.arr types) := j.getObjVal? "types" | return j
  let marks : Marks := types.map fieldMarks
  if marks.all (·.isEmpty) then return j
  let kept := (types.zip marks).map fun (t, m) => match t.getObjVal? "fields" with
    | .ok (.arr fields) => if m.isEmpty then t
      else (t.setObjVal! "fields" (.arr (dropItems m fields))).setObjVal! erasedKey (.bool true)
    | _ => t
  let body := (j.getObjVal? "body").toOption.getD (.arr #[])
  let cx : Ctx := { types, marks, insts := instTypes body {} }
  let mut out := j.setObjVal! "types" (.arr kept)
  for k in ["types", "globals", "body"] do
    if let .ok v := out.getObjVal? k then out := out.setObjVal! k (← cx.rewrite v)
  if let .ok (.arr ps) := out.getObjVal? "projections" then
    let ps ← ps.mapM fun p => do
      let .ok (.arr path) := p.getObjVal? "path" | return p
      return p.setObjVal! "path" (.arr (← path.mapM (step marks)))
    out := out.setObjVal! "projections" (.arr ps)
  return out

end Air2Lean.ComptimeFields
