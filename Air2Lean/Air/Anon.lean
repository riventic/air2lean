import Std.Data.HashMap
import Std.Data.HashSet
import Lean.Data.Json
import Air2Lean.Air.StrictJson
import Air2Lean.Air.Identity
import Air2Lean.Air.Json
import Air2Lean.Air.Dialect

/-!
# Stable names of generic instances

The compiler names each instance of a generic function `<name>__anon_<n>`
(`mem.Allocator.dupeZ__anon_16959`). `n` depends on how much code the compiler analysed before,
so it differs between Zig versions, host OSes and runs. The translator uses the name for the
Lean definition, so `renumberAnon` gives each instance a new number by first use, before
parsing:

- The functions without `__anon_` in their name come first, by name. Then the instances, in
  the order the scan finds them.
- The scan reads each function's JSON text in order. Each `<name>__anon_<n>` that it has not
  seen gets the next number of `<name>`: the first instance of `mem.Allocator.dupeZ` is
  `mem.Allocator.dupeZ__anon_1`. If it names a function of the program, that function is
  scanned after the current queue.
- A function that no scan reaches comes last, by name.

The number counts per name, so an instance of one function does not change the number of
another. After this, the same program gives the same names in every version and on every host,
if the compiler exports the same functions. The golden files of one example can come from two
compiles (a per-version file replaces a shared one), so one function can have two numbers `n`
there; with one instance per name, both still get `1`.

A type without a name (`os.linux.timespec__struct_2872`, a `__enum_`, `__union_` or `__opaque_`)
has such a number too, and the translator can use it as a Lean name; each of these markers gets
the same renumbering, after the functions (`renumberAll`).

The compilation's export table (`export-table.air2lean`) names the exported functions, so it
is renumbered with them (`renumberAllWithTable`): it is scanned after every function, and a
record of a function outside the program gets the next number of its name.

**Content-addressed instances.** An instance with an `instance_key` (`docs/air-json.md`
§Instances) needs no number: it is renamed `<name>__anon_<the key's first 12 hex digits>`
(`Identity.instanceSuffix`), the same in every program that uses it, whatever the scan order.
Only the instances without a key (a legacy export, or an argument without a stable identity)
are numbered as above; a legacy export translates as before. A program with a keyed instance
emits its functions in the order of these names, not of the compiler's names (`Main.lean`).
-/

namespace Air2Lean.Anon

/-- An instance name: the name before `__anon_` (back to the last `"` in the JSON text) and the
number `n` after it. -/
abbrev Inst := String × String

/-- Each `<name><marker><n>` in `s`, in text order. -/
def anonInsts (s : String) (marker : String := "__anon_") : Array Inst := Id.run do
  let parts := s.splitOn marker
  let mut out := #[]
  for (p, prev) in (parts.drop 1).zip parts do
    let digits := p.takeWhile Char.isDigit
    let base := ((prev.splitOn "\"").getLast!)
    if !digits.isEmpty then out := out.push (base, digits.toString)
  out

/-- `s` with each `<name><marker><n>` changed to `<name><marker><map (name, n)>` (unchanged if
it has no entry). -/
def rename (map : Std.HashMap Inst String) (s : String) (marker : String := "__anon_") : String :=
  Id.run do
  let parts := s.splitOn marker
  let mut out := parts.head!
  for (p, prev) in (parts.drop 1).zip parts do
    let digits := (p.takeWhile Char.isDigit).toString
    let rest := (p.drop digits.length).toString
    match map[(((prev.splitOn "\"").getLast!), digits)]? with
    | some k => out := out ++ marker ++ k ++ rest
    | none => out := out ++ marker ++ p
  out

/-- The function name (the top-level `name`) of a JSON text; `""` if it has none. -/
def fnName (text : String) : String :=
  ((StrictJson.parse text).toOption.bind fun j => (j.getObjValAs? String "name").toOption).getD ""

/-- The file's tables whose entries are named by a compiler identity (`docs/air-json.md`
§Identity): the `name` of a type and of a global. A global that holds a function has that
function's name, which a reference spells under `func`, so both are renamed alike. -/
def identityTable (key : String) : Bool := key == "types" || key == "globals"

/-- Where an object sits in a document (an AIR file or the export table,
`docs/air-json.md` §Export table), as far as its `name` is concerned. -/
inductive Scope where
  /-- The document's root object: its `name` is the function's. -/
  | root
  /-- An object whose `name` is a compiler identity: an entry of an `identityTable`, and the
  `function` of an export record. -/
  | named
  /-- A record of the export table's `exports`: its `name` is the linker symbol, which is not
  renamed; its `function` is the exported function's identity. -/
  | exportRecord
  | other
  deriving BEq

/-- The scope of the value under key `k` of an object in scope `s`. -/
def Scope.child (s : Scope) (k : String) : Scope :=
  match s with
  | .root => if identityTable k then .named else if k == "exports" then .exportRecord else .other
  | .exportRecord => if k == "function" then .named else .other
  | .named | .other => .other

/-- The scope of the items of an array in scope `s`: the array's, but no item is the root. -/
def Scope.item (s : Scope) : Scope := if s == .root then .other else s

/-- The key `k` of an object in scope `s` holds a compiler identity: a function reference
anywhere, and the `name` of the root object and of a `Scope.named` object. -/
def identityKey (s : Scope) (k : String) : Bool :=
  k == "func" || k == "comptime_fn" || (k == "name" && (s == .root || s == .named))

/-- Only compiler identities are renamed. Field/error names and asm/string data can contain
the same markers, but their spelling is observable (for example through `@tagName`). -/
partial def identityNamesAux (acc : Array String) (j : Lean.Json) (s : Scope) : Array String :=
  match j with
  | .arr vs => vs.foldl (fun acc v => identityNamesAux acc v s.item) acc
  | .obj fields => fields.foldl (init := acc) fun acc k v =>
    if identityKey s k then
      match v.getStr? with
      | .ok name => acc.push name
      | .error _ => acc
    else identityNamesAux acc v (s.child k)
  | _ => acc

/-- The strings under compiler-identity keys, in document order. -/
def identityNames (j : Lean.Json) : Array String :=
  identityNamesAux #[] j .root

/-- `j` with `f` applied to each compiler identity string (`identityNames`). -/
partial def mapIdentities (f : String → String) (j : Lean.Json) (s : Scope := .root) : Lean.Json :=
  match j with
  | .arr vs => .arr (vs.map fun v => mapIdentities f v s.item)
  | .obj fields => Lean.Json.mkObj (fields.foldl (init := []) fun acc k v =>
    let v := if identityKey s k then
        match v with
        | .str s => .str (f s)
        | v => v
      else mapIdentities f v (s.child k)
    (k, v) :: acc)
  | j => j

def renameIdentities (map : Std.HashMap Inst String) (marker : String) (j : Lean.Json) : Lean.Json :=
  mapIdentities (rename map · marker) j

/-- Zig 0.17.1 names a generic function instance `<name>__func_<n>` where 0.16.0 and older
write `<name>__anon_<n>` (`InternPool.zig`'s instance naming). A 0.17.1 file's instance names
are read in the older spelling, so the renumbering below, the std models and the panic table
see one spelling in every version. -/
def funcInstances017 (j : Lean.Json) : Lean.Json :=
  let version := (j.getObjValAs? String "zig_version").toOption.bind ZigVersion.ofString?
  if !version.any (·.funcInstanceNames) then j else
  mapIdentities (fun s => Id.run do
    let parts := s.splitOn "__func_"
    let mut out := parts.head!
    for p in parts.drop 1 do
      let digits := p.takeWhile Char.isDigit
      out := out ++ (if digits.isEmpty then "__func_" else "__anon_") ++ p
    out) j

/-- The keyed instances of one AIR file: each `<name>__anon_<n>` with an instance key (the
function's own `name` and `instance_key`, a reference's `func` and `instance_key` or
`comptime_fn` and `comptime_fn_instance_key`), mapped to the key's digits. A name keeps its first
key; `Identity.rewrite` rejects a different second one. -/
partial def instanceKeys (j : Lean.Json) (acc : Std.HashMap Inst String) (root : Bool := true) :
    Std.HashMap Inst String :=
  match j with
  | .arr vs => vs.foldl (fun acc v => instanceKeys v acc false) acc
  | .obj fields =>
    let field (k : String) := (j.getObjValAs? String k).toOption
    let add (acc : Std.HashMap Inst String) (nameField keyField : String) :=
      match field nameField, field keyField with
      | some name, some key =>
        match (anonInsts ("\"" ++ name)).back? with
        | some n => if acc.contains n then acc else
            acc.insert n (key.take Identity.instanceDigits).toString
        | none => acc
      | _, _ => acc
    let acc := if root then add acc "name" "instance_key" else acc
    let acc := add (add acc "func" "instance_key") "comptime_fn" "comptime_fn_instance_key"
    fields.foldl (fun acc _ v => instanceKeys v acc false) acc
  | _ => acc

/-- The keyed instances of a program (`instanceKeys`). -/
def programInstanceKeys (parsed : Array (Option Lean.Json)) : Std.HashMap Inst String :=
  parsed.foldl (fun acc j => (j.map (instanceKeys · acc)).getD acc) {}

/-- `texts`: the JSON text of each function. The same functions, with the numbers after `marker`
renamed (a keyed instance, `keyed`, to its key's digits, any other to its next number), and for
each whether any identity of it contains a `marker` instance (otherwise its JSON is returned
unchanged, without being rebuilt).

`table` is the compilation's export table, renamed by the same map. It is scanned after every
function, so it never changes a function's number, and a record of a function outside the
program gets the next number of its name: never the number that a function of the program
has, which would make the record name that function. -/
def renumberParsedChanged (texts : Array String) (parsed : Array (Option Lean.Json))
    (marker : String) (keyed : Std.HashMap Inst String := {}) (table : Option Lean.Json := none) :
    Array (Option Lean.Json) × Array Bool × Option Lean.Json := Id.run do
  let names := parsed.map fun j => (j.bind fun j => (j.getObjValAs? String "name").toOption).getD ""
  let identities := parsed.map fun j =>
    let ns := (j.map identityNames).getD #[]
    (ns.flatMap fun n => anonInsts ("\"" ++ n) marker).foldl (fun s n => s.insert n)
      ({} : Std.HashSet Inst)
  let byInst : Std.HashMap Inst Nat := names.zipIdx.foldl (init := {}) fun m (name, i) =>
    match (anonInsts ("\"" ++ name) marker).back? with
    | some n => m.insert n i
    | none => m
  let sorted (xs : Array Nat) := xs.qsort (fun a b => names[a]! < names[b]!)
  let isInst (i : Nat) := !(anonInsts names[i]! marker).isEmpty
  let roots := sorted ((Array.range texts.size).filter (!isInst ·))
  let rest := sorted ((Array.range texts.size).filter isInst)
  let mut map : Std.HashMap Inst String := {}
  let mut count : Std.HashMap String Nat := {}
  let mut seen : Std.HashSet Nat := {}
  let mut queue := roots
  let mut qi := 0
  for i in roots do seen := seen.insert i
  -- A function that no scan reaches is scanned after the queue (`rest`, by name).
  for extra in #[none] ++ rest.map some do
    if let some i := extra then
      if !seen.contains i then
        seen := seen.insert i
        queue := queue.push i
    while h : qi < queue.size do
      let i := queue[qi]
      qi := qi + 1
      -- No identity of this function contains the marker: the filter below drops every hit.
      if identities[i]!.isEmpty then continue
      for n in anonInsts texts[i]! marker do
        unless identities[i]!.contains n do continue
        if !map.contains n then
          (map, count) := number keyed map count n
          if let some j := byInst[n]? then
            if !seen.contains j then
              seen := seen.insert j
              queue := queue.push j
  let tableInsts := ((table.map identityNames).getD #[]).flatMap fun name =>
    anonInsts ("\"" ++ name) marker
  for n in tableInsts do
    if !map.contains n then (map, count) := number keyed map count n
  let changed := identities.map (!·.isEmpty)
  return (parsed.zipIdx.map fun (j, i) =>
    if changed[i]! then j.map (renameIdentities map marker ·) else j, changed,
    if tableInsts.isEmpty then table else table.map (renameIdentities map marker ·))
where
  /-- The instance `n`, seen first: its key's digits, or the next number of its name. -/
  number (keyed map : Std.HashMap Inst String) (count : Std.HashMap String Nat) (n : Inst) :
      Std.HashMap Inst String × Std.HashMap String Nat :=
    match keyed[n]? with
    | some digits => (map.insert n digits, count)
    | none =>
      let k := count.getD n.1 0 + 1
      (map.insert n (toString k), count.insert n.1 k)

/-- `texts`: the JSON text of each function. The same texts, with the numbers after `marker`
renamed: a keyed instance (`keyed`) to its key's digits, any other to its next number. -/
def renumberParsed (texts : Array String) (parsed : Array (Option Lean.Json))
    (marker : String) (keyed : Std.HashMap Inst String := {}) : Array (Option Lean.Json) :=
  (renumberParsedChanged texts parsed marker keyed).1

def compressParsed (texts : Array String) (parsed : Array (Option Lean.Json)) : Array String :=
  (texts.zip parsed).map fun (text, j) => (j.map (·.compress)).getD text

def renumberAnon (texts : Array String) (marker : String := "__anon_") : Array String :=
  let parsed := texts.map fun text => (StrictJson.parse text).toOption
  let keyed := if marker == "__anon_" then programInstanceKeys parsed else {}
  compressParsed texts (renumberParsed texts parsed marker keyed)

private def renumberAllParsed (texts : Array String)
    (initialParsed : Array (Option Lean.Json)) (initialTable : Option Lean.Json) :
    Array String × Option Lean.Json := Id.run do
  let keyed := programInstanceKeys initialParsed
  let mut parsed := initialParsed
  let mut table := initialTable
  let mut current := texts
  let mut first := true
  for marker in ["__anon_", "__struct_", "__enum_", "__union_", "__opaque_"] do
    let (next, changed, nextTable) :=
      renumberParsedChanged current parsed marker (if marker == "__anon_" then keyed else {}) table
    parsed := next
    table := nextTable
    -- The first pass compresses every text. After that a text equals the compressed form of
    -- its JSON, so only a function whose JSON changed needs compressing again.
    current := if first then compressParsed current parsed else
      (current.zip (parsed.zip changed)).map fun (text, j, c) =>
        if c then (j.map (·.compress)).getD text else text
    first := false
  return (current, table)

/-- Each text parsed, with 0.17.1 instance names in the older spelling (`funcInstances017`);
a text with a `__func_` marker is re-serialized so the marker scan reads the same names. -/
private def parseInstances (texts : Array String) : Array String × Array (Option Lean.Json) :=
  let pairs := texts.map fun text =>
    let j := (StrictJson.parse text).toOption
    if (text.splitOn "__func_").length == 1 then (text, j) else
    let k := j.map funcInstances017
    ((k.map (·.compress)).getD text, k)
  (pairs.map (·.1), pairs.map (·.2))

/-- The pipeline: the original full names (module-qualified keys, `Identity.fileKey`, captured
before any identity marker is renumbered), all rewritten texts, and the text of the
compilation's export table (`export-table.air2lean`), if any, with the function of each record
renamed as the functions are (`Scope.exportRecord`): a record then names its function as the
function's own file does. A table that is not JSON is returned as it is, for its parser to
reject. -/
def renumberAllWithTable (texts : Array String) (table : Option String) :
    Array String × Array String × Option String :=
  let (texts, parsed) := parseInstances texts
  let names := parsed.map fun j => (j.map Identity.fileKey).getD ""
  let tableJson := (parseInstances table.toArray).2[0]?.join
  let (renamed, tableJson) := renumberAllParsed texts parsed tableJson
  (names, renamed, (tableJson.map (·.compress)).orElse fun _ => table)

/-- Internal pipeline result: original full names (module-qualified keys, `Identity.fileKey`)
and all rewritten texts, sharing the initial parse. Names are captured before any identity
marker is renumbered. -/
def renumberAllWithNames (texts : Array String) : Array String × Array String :=
  let (names, renamed, _) := renumberAllWithTable texts none
  (names, renamed)

/-- `renumberAnon` for the generic instances, then for each kind of type without a name. -/
def renumberAll (texts : Array String) : Array String :=
  (renumberAllWithTable texts none).2.1

/-- Parse the AIR files of one program as the CLI does: generic instances numbered first
(`renumberAll`), so that a reference's `instance_key` names its instance. -/
def parseProgram (texts : Array String) : Except String (Array Raw.RawFunc) :=
  (renumberAll texts).mapM Raw.parseFile

end Air2Lean.Anon
