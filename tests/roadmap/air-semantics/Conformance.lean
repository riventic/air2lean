import Air2Lean.Air.Anon
import Air2Lean.Air.Effects
import Air2Lean.Air.Normalize
import Air2Lean.Census
import Air2Lean.Check
import Air2Lean.SemAsmIsa
import Air2Lean.SemConc
import Air2Lean.SemUndefPtr
import Air2Lean.UndefFlow
import Lean.Data.Json

/-!
Conformance of the AIR interpreter on the differential corpus (V01 stage 7,
docs/air-semantics.md §Conformance): the interpreter's side.

For each example of the manifest this decodes the example's AIR files as the translator does
(`Anon.renumberAllWithNames`, `decode`), and for each corpus function
(`tests/diff/<ex>/inputs/<fn>.jsonl`) either runs `Sem.run` on every input line or records why
the function is outside the interpreter's coverage:

* an instruction that `Sem.unsupported` gives a reason for: its constructor has no arm, or its
  arm does not take the value kinds of its type and operands, or it is a call that is not a
  call of a function of the program or of a panic handler (the interpreter owns these
  reasons, `Air2Lean/Sem.lean` §Coverage);
* a parameter or result of a value kind that has no `Sem.Value` (`Sem.kindReason`).

The reasons cover the function and every function it can reach by calls, through a pointer those of its type. Nothing is
dropped: a function without a reason runs on every input, and a run that is stuck all the same
is written as `{"stuck":true}`, which `conformance.py` reports as a gap of this classifier.

An input is the harness's (`tests/diff/Diff.lean`): a JSON array of arguments, or
`{"bufs":[…],"args":[…]}` for a function that uses memory, where a pointer is
`{"buf":i,"off":o}` and a slice has a `"len"` too. A slice argument of the array form (the
generated model takes the items) becomes a buffer here. The memory starts as the interpreter's
memory at program start (`Sem.withGlobals`, under the harness's placement `.fresh`, as
`Diff.lean` runs the model from `mem0 .fresh`): its `g` global blocks, then input buffer `i` as
block `g + i`. A result is written relative to the first buffer, and a pointer into a global as
its bytes, as `Diff.lean` writes them. A program whose initial memory the interpreter cannot build
starts empty, and its pointer constants have no value (`Sem.globalReason`).

A concurrent function (`Program.concFuncs`) runs as a whole program under the scheduler, its threads by the
interpreter too (`Sem.dispatch` over the targets `Target`), at the schedule and in the
environment of the model's outcome for that input: the choices that `Diff.lean`'s search recorded
(`search.prefix` of the `.outcomes` line).

The output lines have `Diff.lean`'s wire format (`{"ok":…}`, `{"fail":"Zig.Error.…"}`), with
`Outcome.lean`'s kind next to each.

This is the executable `air-semantics-conformance` of the fixture package
(tests/roadmap/lakefile.toml), compiled: Lean's interpreter runs the corpus about fifty times
slower. `conformance.py` builds it, writes its manifest and compares its output.
-/

open Lean (Json)
open Air2Lean Air2Lean.Sem

namespace Conformance

/-! ## Coverage -/

/-- Every instruction of `f`, nested bodies included. -/
def insts (f : Func) : Array Inst := Certificate.allInsts f.body

/-- A result of the type `t` holds an array, a tuple or an `extern` or `packed` union, at any depth
of optionals, error unions and struct fields: `valueStr` has no rendering for it (nor has
`common.zig`'s `renderPayload`). -/
def unrendered (f : Func) : Nat → TyId → Bool
  | 0, _ => false
  | n + 1, t =>
    match f.types[t]? with
    | some (.array ..) | some (.tuple _) => true
    -- An `extern` or `packed` union: `renderPayload` renders a union by its tag.
    | some (.union _ _ none _) => true
    | some (.optional c) | some (.errorUnion _ c) => unrendered f n c
    | some (.struct _ _ fields) | some (.union _ _ _ fields) => fields.any fun ft => unrendered f n ft.2
    | _ => false

/-- The reasons of `f` alone: the interpreter's (`Census.semReasons`), and those of this harness. Only
the corpus function's own result (`top`) is rendered; a callee's result is not. -/
def funcReasons (p : Program) (f : Func) (top : Bool) : List String :=
  -- An error set as the result, or inside an optional result, has no rendering (`valueStr`).
  let isErrorSet (t : TyId) : Bool := f.types[t]? matches some (.errorSet _)
  let bare : Bool := isErrorSet f.ret || (match f.types[f.ret]? with
    | some (.optional c) => isErrorSet c
    | _ => false)
  let harness := if !top then []
    else if bare then ["result: harness: a bare error has no rendering"]
    else if (carriedTy? f f.ret).isSome then ["result: harness: a value carried as bytes has no rendering"]
    else if unrendered f (f.types.size + 1) f.ret then
      ["result: harness: an array, a tuple or an untagged union has no rendering"]
    else []
  harness ++ Census.semReasons p none f

/-- The functions of `p` that `f` reaches by calls and spawns, `f` first; a call through a pointer
reaches every function of its type whose address the program has. -/
def reach (p : Program) (f : Func) : Array Func := Id.run do
  let refs := fnRefs p.funcs
  let mut seen : Array Func := #[f]
  let mut k := 0
  -- Each pass handles one reached function; a function is added once.
  for _ in [:p.funcs.size + 1] do
    let some g := seen[k]? | break
    k := k + 1
    let mut names := g.indirectCallees refs
    for i in insts g do
      if let .call (.func callee _ worker) _ := i.op then names := names.push callee ++ worker.toArray
    for name in names do
      if let some h := p.lookup name then
        unless seen.any (·.name == h.name) do seen := seen.push h
  return seen

/-- The coverage reasons of the corpus function `f`: `(function holding the instructions,
reason, instruction count)`. -/
def reasons (p : Program) (f : Func) : Array (String × String × Nat) :=
  (reach p f).flatMap fun g =>
    let rs := funcReasons p g (g.name == f.name)
    rs.eraseDups.toArray.map fun r => (g.name, r, rs.count r)

/-! ## Inputs -/

def field (j : Json) (k : String) : Except String Json := j.getObjVal? k

def intOf (j : Json) : Except String Int :=
  match j with
  | .str s => match s.toInt? with
    | some n => pure n
    | none => throw s!"not an integer: {s}"
  | j => j.getInt?

/-- A pointer `{"buf":i,"off":o}` into the input buffers (block `g + i`, after `g` globals). -/
def ptrOf (g : Nat) (j : Json) : Except String Zig.Ptr := do
  let buf ← intOf (← field j "buf")
  if buf < 0 then throw "a negative buffer index"
  pure ⟨some (g + buf.toNat), ← intOf (← field j "off")⟩

/-- The bit size of a field type of a packed struct: an integer, `bool`, an enum (its tag) or a
packed struct of these; `none` for any other type. -/
def packedBits (f : Func) : Nat → TyId → Option Nat
  | 0, _ => none
  | n + 1, t =>
    match f.types[t]? with
    | some (.int _ w) => some w
    | some .bool => some 1
    | some (.enum _ tag _ _) => packedBits f n tag
    | some (.struct _ layout fields) =>
      if layout == "packed" then (fields.toList.mapM fun ft => packedBits f n ft.2).map List.sum
      else none
    | _ => none

/-- The value of the packable type `t` whose bits are `b` (`b < 2 ^ bits`): a packed struct field
by field, field 0 in the lowest bits, as the harnesses build an argument from its backing integer
(`harness.zig`'s and `Diff.lean`'s `flagsOf`; on purpose not through `Sem`'s `Zig.Packed.ofBits`,
whose result the conformance run checks). -/
def packedArg (f : Func) : Nat → TyId → Nat → Except String Value
  | 0, _, _ => throw "a packed struct argument nested too deep"
  | n + 1, t, b =>
    match f.types[t]? with
    | some (.int s w) => pure (.int s w (BitVec.ofNat w b))
    | some .bool => pure (.bool (b % 2 == 1))
    | some (.enum _ tag _ _) => packedArg f n tag b
    | some (.struct _ layout fields) => do
      unless layout == "packed" do throw "a packed field of a struct that is not packed"
      let mut off := 0
      let mut vs := #[]
      for (_, ft) in fields do
        let some w := packedBits f n ft | throw "a packed struct field without a bit size"
        vs := vs.push (← packedArg f n ft (b / 2 ^ off % 2 ^ w))
        off := off + w
      pure (.ofList vs.toList)
    | _ => throw "a packed struct field of a type outside the coverage"

/-- The argument `j` of the AIR type `t`, with `g` global blocks before the input buffers. -/
def argOf (f : Func) (g : Nat) : Nat → TyId → Json → Except String Value
  | 0, _, _ => throw "an argument type nested too deep"
  | n + 1, t, j =>
    match f.types[t]? with
    | some (.int s w) => do pure (.int s w (BitVec.ofInt w (← intOf j)))
    -- A float is `"0x"` + the hex of its bits (`Diff.lean`'s `getFloat`), a NaN's payload kept.
    | some (.float n) => do
      let some fmt := floatFmt? n | throw s!"a float of {n} bits"
      let bits ← Raw.parseHexNat "conformance" fmt.width (← j.getStr?)
      pure (.float fmt (Zig.Float.ofBits (BitVec.ofNat fmt.width bits)))
    | some .bool =>
      match j with
      | .bool b => pure (.bool b)
      | j => do pure (.bool ((← intOf j) != 0))
    | some .void => pure .void
    | some (.ptr ..) =>
      if f.plainSlice t then do
        pure (.slice ⟨← ptrOf g j, BitVec.ofInt 64 (← intOf (← field j "len"))⟩)
      else if (field j "len").isOk then throw "a slice argument for a pointer parameter"
      else do pure (.ptr (← ptrOf g j))
    | some (.optional c) => if j.isNull then pure .optNone else do pure (.optSome (← argOf f g n c j))
    -- An enum is its tag value (`common.zig`'s `parseArg`), a value of its tag type.
    | some (.enum _ tag _ _) => argOf f g n tag j
    -- A packed struct given as an integer is its backing integer (the harnesses' `flagsOf`).
    | some (.struct _ layout fields) =>
      match layout == "packed", intOf j with
      | true, .ok b => do
        let some w := packedBits f n t | throw "a packed struct argument without a bit size"
        unless decide (0 ≤ b ∧ b < (2 : Int) ^ w) do throw "a packed struct argument outside its backing integer"
        packedArg f n t b.toNat
      -- A struct is `{"<field>":<value>,…}` (`common.zig`'s `parseArg`).
      | _, _ => do
        pure (.ofList (← fields.toList.mapM fun (name, ft) => do argOf f g n ft (← field j name)))
    -- A vector is a JSON array of its lanes, lane 0 first (`common.zig`'s `vectorFromJson`).
    | some (.vector len c) => match j with
      | .arr xs =>
        if xs.size != len then throw "a vector argument with another number of lanes" else do
          pure (.ofList (← xs.toList.mapM (argOf f g n c)))
      | _ => throw "a vector argument that is no array"
    -- A tagged union is `{"<active field>":<payload>}` (`common.zig`'s `parseArg`, `null` for a
    -- `void` payload): the tag of the field's name in the tag enum, then the payload. Read from the
    -- type table, on purpose not through `Sem.unionTagVal?`, whose tags the conformance run checks.
    | some (.union _ _ (some tag) fields) => do
      let .obj kvs := j | throw "a union argument that is no object"
      let [(name, pj)] := kvs.toList | throw "a union argument without exactly one field"
      let some (_, ft) := fields.find? (·.1 == name) | throw s!"a union argument of no field: {name}"
      let some (.enum _ tagInt _ tagFields) := f.types[tag]? | throw "a union tag that is no enum"
      let some (_, v) := tagFields.find? (·.1 == name) | throw s!"a union field without a tag: {name}"
      let some (.int s w) := f.types[tagInt]? | throw "a union tag that is no integer"
      pure (.ofList [.int s w (BitVec.ofInt w v), ← argOf f g n ft pj])
    | _ => throw "an argument of a type outside the coverage"

/-- One input line: the buffers to make, the arguments, and whether the outcome lists the
buffers (the `bufs` form). A buffer is its bytes, or the items of a slice argument given by
value: `(item type, items)`. -/
structure Input where
  bufs : Array (Sum (Array (BitVec 8)) (TyId × Array Json))
  args : Array Json
  showBufs : Bool

/-- Is `t` `std.Io`? A line has no value for such a parameter: the harness gives its own `Io`, and the model has one. -/
def isIo (f : Func) (t : TyId) : Bool := f.types[t]? matches some .io

/-- The parameters that a line has values for. -/
def givenParams (f : Func) : Array TyId := f.params.filter (!isIo f ·)

/-- The arguments of the parameters `ts`: the values `vs` of a line, and `std.Io` at its places. -/
def withIo (f : Func) : List TyId → List Value → List Value
  | [], vs => vs
  | t :: ts, vs =>
    if isIo f t then .handle .io :: withIo f ts vs
    else match vs with
      | v :: vs => v :: withIo f ts vs
      | [] => []

def parseInput (f : Func) (j : Json) : Except String Input := do
  match j with
  | .arr items =>
    -- Arguments by value: a slice is its items, which go to a buffer of their own.
    let mut bufs := #[]
    let mut args := #[]
    for (t, a) in (givenParams f).zip items do
      match f.plainSlice t, pointee? f t, a with
      | true, some c, .arr xs =>
        args := args.push (Json.mkObj [("buf", bufs.size), ("off", (0 : Nat)), ("len", xs.size)])
        bufs := bufs.push (.inr (c, xs))
      | _, _, a => args := args.push a
    unless items.size == (givenParams f).size do throw "the argument count is not the parameter count"
    pure ⟨bufs, args, false⟩
  | j =>
    let bufs ← (← (← field j "bufs").getArr?).mapM fun b => do
      pure (.inl (← (← b.getArr?).mapM fun x => do pure (BitVec.ofInt 8 (← intOf x))))
    let args ← (← field j "args").getArr?
    let .obj kvs := j | throw "an input that is neither an array nor an object"
    unless kvs.toList.all (fun (k, _) => k == "bufs" || k == "args") do
      throw "an input field other than bufs and args"
    unless args.size == (givenParams f).size do throw "the argument count is not the parameter count"
    pure ⟨bufs, args, true⟩

/-- Make the input buffers, 16-byte aligned stack blocks after the `g` global blocks, as
`Diff.lean`'s `memOf` makes them. -/
def makeBufs (f : Func) (g : Nat) (bufs : Array (Sum (Array (BitVec 8)) (TyId × Array Json))) :
    Except String (Zig.MemM Unit) := do
  let acts ← bufs.mapM fun
    | .inl bytes => pure (do
        let p ← Zig.alloc .stack bytes.size 16
        Zig.storeBytes p 1 (bytes.map .int))
    | .inr (c, xs) => do
      let some (size, _) := layoutOf f c | throw "a slice item without a layout"
      match f.types[c]? with
      | some (.int _ w) => do
        let items ← xs.mapM intOf
        pure (do
          let p ← Zig.alloc .stack (size * items.size) 16
          for k in [:items.size] do
            Zig.store 1 (p.elem size (BitVec.ofNat 64 k)) (BitVec.ofInt w items[k]!))
      -- Float items are the native bytes of their bits, a NaN's too (the model's `Array` holds
      -- them as they are; `Enc (Float fmt)` would make a NaN's bytes undefined).
      | some (.float n) => do
        let some fmt := floatFmt? n | throw s!"a float of {n} bits"
        let items ← xs.mapM fun x => do Raw.parseHexNat "conformance" fmt.width (← x.getStr?)
        pure (do
          let p ← Zig.alloc .stack (size * items.size) 16
          for k in [:items.size] do
            Zig.store 1 (p.elem size (BitVec.ofNat 64 k)) (BitVec.ofNat fmt.width items[k]!))
      | _ => do
        -- Items of another kind go through the memory dictionary of their type.
        let some e := encFor f c | throw "a slice argument by value of items without a memory dictionary"
        let items ← xs.mapM (argOf f g (f.types.size + 1) c)
        pure (do
          let p ← Zig.alloc .stack (size * items.size) 16
          for k in [:items.size] do
            @Zig.store Value e 1 (p.elem size (BitVec.ofNat 64 k)) items[k]!)
  pure (acts.forM id)

/-! ## Outcomes (the wire format of `tests/diff/Diff.lean`) -/

def hexDigit (d : Nat) : Char :=
  if d < 10 then Char.ofNat (d + '0'.toNat) else Char.ofNat (d - 10 + 'a'.toNat)

def hex2 (n : Nat) : String := String.ofList [hexDigit (n / 16 % 16), hexDigit (n % 16)]

/-- `Diff.lean`'s `byteStr`. -/
def byteStr (b : Zig.Byte) : String :=
  match b with
  | .ptrFrag .. => "pp"
  | _ =>
    let (d, x) := b.defBits.getD (0, 0)
    let nib (v : BitVec 8) (k : Nat) := (v.toNat >>> k) % 16
    let digit (k : Nat) := if nib d k = 15 then String.singleton (hexDigit (nib x k)) else "?"
    if [0, 15].contains (nib d 4) && [0, 15].contains (nib d 0) then digit 4 ++ digit 0
    else "(" ++ hex2 d.toNat ++ ":" ++ hex2 x.toNat ++ ")"

/-- `Diff.lean`'s `ptrStr`, after `g` global blocks. -/
def ptrStr (g : Nat) (m : Zig.Mem) (p : Zig.Ptr) (size : Nat) (len : Option Nat := none) : String :=
  let lenStr := match len with | some n => s!",\"len\":{n}" | none => ""
  match p.block with
  | some b =>
    if g ≤ b && (m.blocks[b]?.map (·.kind != .heap)).getD true then
      s!"\{\"buf\":{b - g},\"off\":{p.off}{lenStr}}"
    else
      let bytes := (m.blocks[b]?.map (·.bytes)).getD #[]
      let o := p.off.toNat
      "{\"bytes\":\"" ++ String.join ((bytes.extract o (o + size)).toList.map byteStr) ++ "\"}"
  | none => if size = 0 then "{\"bytes\":\"\"}" else "\"outside the buffers\""

/-- `Diff.lean`'s `renderedNaN`: the harness tests a float for NaN with `v != v`, which on an
aarch64 host reads an `f80` NaN only off the maximum exponent (compiler_rt's `__nexf2`). -/
def renderedNaN {fmt : Zig.FloatFmt} (v : Zig.Float fmt) : Bool :=
  match fmt with
  | .f80 =>
    if System.Platform.target.startsWith "arm64" || System.Platform.target.startsWith "aarch64" then
      let n := v.bits.toNat
      (n >>> 64) % 2 ^ 15 == 2 ^ 15 - 1 && n % 2 ^ 64 != 2 ^ 63
    else v.isNaN
  | _ => v.isNaN

/-- `Diff.lean`'s `floatStr`: `"nan"`, or `"0x"` + the zero-padded lowercase hex of the bits. -/
def floatStr {fmt : Zig.FloatFmt} (v : Zig.Float fmt) : String :=
  if renderedNaN v then "\"nan\""
  else
    let digits := fmt.width / 4
    let hex := (Nat.toDigits 16 v.bits.toNat).asString
    "\"0x" ++ "".pushn '0' (digits - hex.length) ++ hex ++ "\""

/-- A returned value of the AIR type `t` (`none`: a value without a rendering), and whether it
holds a returned error; `g` global blocks before the input buffers. -/
partial def valueStr (f : Func) (g : Nat) (m : Zig.Mem) : TyId → Value → Option (String × Bool)
  | _, .int s w v =>
    let n := if s then toString v.toInt else toString v.toNat
    some (if w ≥ 64 then "\"" ++ n ++ "\"" else n, false)
  | _, .float _ x => some (floatStr x, false)
  | _, .bool b => some (if b then "1" else "0", false)
  | _, .void => some ("null", false)
  | t, .ptr p => ((pointee? f t).bind (layoutOf f)).map fun (size, _) => (ptrStr g m p size, false)
  | t, .slice s => ((pointee? f t).bind (layoutOf f)).map fun (size, _) =>
      (ptrStr g m s.ptr (size * s.len.toNat) (some s.len.toNat), false)
  | _, .optNone => some ("null", false)
  | t, .optSome v => match f.types[t]? with
    | some (.optional c) => valueStr f g m c v
    | _ => none
  | t, .errOk v => match f.types[t]? with
    | some (.errorUnion _ c) => valueStr f g m c v
    | _ => none
  | _, .errErr name => some ("{\"err\":\"" ++ name ++ "\"}", true)
  | _, .errName _ | _, .cell .. => none
  -- A struct is `{"<field>":<value>,…}` in field order and a vector `[<lane>,…]` lane 0 first
  -- (`common.zig`'s `renderPayload`); an array or a tuple as a result has no rendering there.
  | t, w => match f.types[t]?, w.items? with
    | some (.struct _ _ fields), some vs =>
      if fields.size != vs.length then none else do
        let parts ← (fields.toList.zip vs).mapM fun ((name, ft), v) => do
          pure ("\"" ++ name ++ "\":" ++ (← valueStr f g m ft v).1)
        pure ("{" ++ ",".intercalate parts ++ "}", false)
    | some (.vector len c), some vs =>
      if len != vs.length then none else do
        let parts ← vs.mapM fun v => do pure (← valueStr f g m c v).1
        pure ("[" ++ ",".intercalate parts ++ "]", false)
    -- A tagged union is `{"<active field>":<payload>}` (`renderPayload`; `null` for `void`).
    | some (.union _ _ (some tag) fields), some [.int _ _ x, p] => do
      let some (.enum _ _ _ tagFields) := f.types[tag]? | none
      let (name, _) ← tagFields.find? fun (_, v) => BitVec.ofInt _ v == x
      let (_, ft) ← fields.find? (·.1 == name)
      let (s, _) ← valueStr f g m ft p
      pure ("{\"" ++ name ++ "\":" ++ s ++ "}", false)

    | _, _ => none

/-- `Outcome.lean`'s kind of a model error. -/
def errorKind : Zig.Error → String
  | .illegal => "illegal"
  | .unspecified => "unspecified"
  | .unsupportedTimer => "unspecified_timer"
  | .deadlock => "deadlock"
  | .trap => "trap"
  | .stackOverflow => "stack_overflow"
  | .overflow | .outOfBounds | .divByZero | .unreachable | .panic => "model_panic"

/-- One input line as the interpreter takes it: the arguments and the memory holding the
buffers after the memory at program start `start` (its blocks are the globals). An error is a
reason of the function (the harness cannot hand the input over). -/
def prepare (f : Func) (start : Zig.Mem) (line : String) :
    Except String (Input × List Value × Zig.Mem) := do
  let g := start.blocks.size
  let input ← parseInput f (← Json.parse line)
  let args ← ((givenParams f).zip input.args).toList.mapM fun (t, a) => argOf f g 4 t a
  let setup ← makeBufs f g input.bufs
  let some (.ok ((), m0)) := (setup.run start).run | throw "the input buffers cannot be made"
  pure (input, withIo f f.params.toList args, m0)

/-- Every function on every argument list is a spawn target, its own task, alone or in a group. The spawn
policy is that of the examples' translation, the OS environment that of `tests/diff/Concurrent.lean`. -/
abbrev Target := Option Zig.Ptr × String × List Value

instance : SpawnTargets Target := .ofTask .available (some ·.2) (fun name args => some (none, name, args)) (·.1)
  (fun g name args => some (g, name, args)) (some Zig.Os.Env.example)

/-- The turns of one run, as `Diff.lean`'s `scheduleFuel`. -/
def scheduleFuel : Nat := 100000

/-- A run of `f`: over memory, or with a `schedule` the whole concurrent program at its choices, in the
environment of `tests/diff/Concurrent.lean`. A program with a registry model has no oracle here. -/
def execute (p : Program) (f : Func) (schedule : Option (Array Nat)) (args : List Value) (m0 : Zig.Mem) :
    Zig.Result (Value × Zig.Mem) :=
  if h : p.models.isEmpty then
  letI : Models p := .empty (Array.isEmpty_iff.1 h)
  -- Nor has an open interface an environment.
  letI : Environment Target p := ⟨fun _ _ => Zig.ConcM.liftMem (StateT.lift stuck)⟩
  match schedule with
  | none => (run p f.name args).run m0
  | some choices =>
    let names := p.funcs.toList.map (·.name)
    let conc := p.concFuncs.toList
    Zig.Sched.run ⟨.any, .available⟩ (dispatch p names conc) scheduleFuel (choices.getD · 0)
      (runConc Target p names conc f.name args) m0
  else stuck

/-- Run `f` on a prepared input, after `g` global blocks: the outcome line and its kind (`none`:
a returned value without a rendering, which the result's reason should have excluded). -/
def runLine (p : Program) (f : Func) (g : Nat) (schedule : Option (Array Nat)) (input : Input)
    (args : List Value) (m0 : Zig.Mem) : Option (String × String) :=
  match (execute p f schedule args m0).run with
  | none => some ("{\"stuck\":true}", "stuck")
  | some (.error e) => some ("{\"fail\":\"" ++ reprStr e ++ "\"}", errorKind e)
  | some (.ok (v, m)) => do
    let (s, isErr) ← valueStr f g m f.ret v
    let bufs := if input.showBufs then
        let bs := (m.blocks.extract g (g + input.bufs.size)).toList.map fun blk =>
          "\"" ++ String.join (blk.bytes.toList.map byteStr) ++ "\""
        ",\"bufs\":[" ++ ",".intercalate bs ++ "]"
      else ""
    pure ("{\"ok\":" ++ s ++ bufs ++ "}", if isErr then "error_return" else "value")

/-! ## Driver -/

def str (s : String) : Json := .str s

/-- One AIR file as the translator reads it: parsed, normalized, its dialect given the example's
translation options (`Dialect.withOptions`, as `Air2Lean/Main.lean` applies them), checked
(`Air2Lean.processOne`, whose module declares the translator's `main`). -/
def decode (floatSemantics : FloatSemantics) (noLibc : Bool) (contents : String) :
    Except String Func := do
  let f ← normalize (← Raw.parseFile contents)
  let f := { f with dialect := f.dialect.withOptions noLibc floatSemantics }
  check f
  pure f

def skipRecord (ex fn : String) (rs : Array (String × String × Nat)) : Json :=
  Json.mkObj [("example", str ex), ("fn", str fn), ("status", str "skip"),
    ("reasons", Json.arr (rs.map fun (w, r, n) =>
      Json.mkObj [("where", str w), ("reason", str r), ("insts", n)]))]

/-- The choices of the model's outcome in one `.outcomes` line of a concurrent function. -/
def scheduleOf (line : String) : Except String (Array Nat) := do
  (← (← Json.parse line).getObjVal? "search").getObjValAs? (Array Nat) "prefix"

/-- One corpus function: its record for `conformance.py`. `model`: the directory of the model's outcomes,
to run the function on its inputs (else only its coverage is recorded). An input that the harness cannot
hand to the interpreter is a reason of its own, never a dropped line. `start`: the memory at program
start; `none` for a program with an `extern` global, whose value no input gives. -/
def runFunction (p : Program) (start : Option Zig.Mem) (ex fn : String) (inputs : System.FilePath)
    (model : Option System.FilePath) : IO Json := do
  let some f := p.lookup s!"{ex}.{fn}"
    | return skipRecord ex fn
        #[(s!"{ex}.{fn}", "harness: the corpus function is not an AIR function of the example", 0)]
  let rs := reasons p f
  unless rs.isEmpty do return skipRecord ex fn rs
  let some start := start
    | return skipRecord ex fn #[(f.name, "harness: no input gives the value of an `extern` global", 0)]
  let mut prepared := #[]
  for line in ← IO.FS.lines inputs do
    if line.trimAscii.isEmpty then continue
    match prepare f start line with
    | .ok x => prepared := prepared.push x
    | .error e => return skipRecord ex fn #[(f.name, s!"harness: {e}", 0)]
  let mut out := #[]
  if let some model := model then
    let schedules ← if p.concFuncs.contains f.name then
        (← IO.FS.lines (model / ex / s!"{fn}.jsonl.outcomes")).mapM fun line => some <$> IO.ofExcept (scheduleOf line)
      else pure (Array.replicate prepared.size none)
    unless schedules.size == prepared.size do
      throw (IO.userError s!"{f.name}: the model has {schedules.size} outcomes for {prepared.size} inputs")
    for ((input, args, m0), schedule) in prepared.zip schedules do
      let some (l, kind) := runLine p f start.blocks.size schedule input args m0
        | throw (IO.userError s!"{f.name}: a returned value without a rendering")
      out := out.push (Json.mkObj [("line", str l), ("kind", str kind)])
  return Json.mkObj [("example", str ex), ("fn", str fn), ("status", str "run"),
    ("outcomes", Json.arr out)]

/-- The program with its globals' blocks and its memory at program start. Without them (`withGlobals` fails)
the memory starts empty and every pointer constant is outside the coverage (`globalReason`). The values with
undefined parts are carried as the translator carries them (`carryUndefined`, `carryProgram`), and an `undefined`
pointer reads a word (`undefPtrProgram`); a program that the translator rejects keeps its `undefined` operands, which
are outside the coverage (`undefReason`). -/
def programStart (funcs : Array Func) : Program × Option Zig.Mem :=
  let funcs := (carryUndefined funcs).toOption.getD funcs
  let program : Program := { funcs, asm := .isa }
  match withGlobals program with
  | .ok s => (carryProgram (undefPtrProgram s.prog), s.mem .fresh)
  | .error _ => (carryProgram (undefPtrProgram program), some (Zig.Mem.ofGlobals .fresh []))

def runExample (ex : Json) (model : Option System.FilePath) (out : IO.FS.Handle) : IO Unit := do
  let name ← IO.ofExcept (ex.getObjValAs? String "name")
  let air ← IO.ofExcept (ex.getObjValAs? (Array String) "air")
  let fns ← IO.ofExcept (ex.getObjValAs? (Array String) "functions")
  let inputs ← IO.ofExcept (ex.getObjValAs? String "inputs")
  let some floatSemantics := (ex.getObjValAs? String "float_semantics").toOption.bind
      FloatSemantics.ofName?
    | throw (IO.userError s!"{name}: the manifest has no valid float_semantics")
  let noLibc ← IO.ofExcept (ex.getObjValAs? Bool "no_libc")
  let texts ← air.mapM fun path => IO.FS.readFile (System.FilePath.mk path)
  let (_, texts) := Anon.renumberAllWithNames texts
  let records ← match texts.mapM (decode floatSemantics noLibc) with
    | .ok funcs =>
      let (p, start) := programStart funcs
      fns.mapM fun fn =>
        runFunction p start name fn (System.FilePath.mk inputs / s!"{fn}.jsonl") model
    | .error e => pure (fns.map fun fn =>
        skipRecord name fn #[(name, s!"harness: the example's AIR does not decode: {e}", 0)])
  for record in records do out.putStrLn record.compress
  out.flush

/-! ## Other targets

Runs of a committed AIR export on cases whose native outcome was observed on its target
(`conformance.py --targets`): a case is a function and its arguments as integers in a row (an array's
items one by one, a float's bits), and its outcome the result's integers in a row, or `illegal` (which no
native outcome is: the cases of `extern-abi`, whose outcomes are the generated code's). A case of the assembly
fixtures has a memory (`runMemCase`). -/

def rowArg (f : Func) : Nat → TyId → List Int → Except String (Value × List Int)
  | 0, _, _ => throw "an argument type nested too deep"
  | n + 1, t, xs =>
    match f.types[t]?, xs with
    | some (.int s w), x :: xs => pure (.int s w (BitVec.ofInt w x), xs)
    | some .bool, x :: xs => pure (.bool (x != 0), xs)
    | some (.float w), x :: xs => do
      let some fmt := floatFmt? w | throw s!"a float of {w} bits"
      pure (.float fmt (Zig.Float.ofBits (BitVec.ofInt fmt.width x)), xs)
    | some (.array len c false), _ => do
      let mut vs := #[]
      let mut rest := xs
      for _ in [:len] do
        let (v, xs) ← rowArg f n c rest
        vs := vs.push v
        rest := xs
      pure (.ofList vs.toList, rest)
    | _, _ => throw "an argument that is no row of integers"

def rowOf : Nat → Value → Except String (List Int)
  | 0, _ => throw "a result nested too deep"
  | n + 1, v => match v with
    | .int s _ x => pure [Zig.val s x]
    | .bool b => pure [if b then 1 else 0]
    | .float _ x => pure [x.bits.toNat]
    -- A pointer without a block: its address, or the negative offset of an `undefined` one.
    | .ptr ⟨none, off⟩ => pure [off]
    | v => do
      let some vs := v.items? | throw "a result that is no row of integers"
      pure (← vs.mapM (rowOf n)).flatten

/-- The memory of a row of `tests/roadmap/asm-semantics/Rows.lean`: `start` with the bytes `mem`
(hexadecimal) in a block of their own and the environment's answers `words`. -/
def rowMem (start : Zig.Mem) (mem : String) (words : Array Nat) : Except String Zig.Mem := do
  let rec bytes : List Char → Option (List (BitVec 8))
    | [] => some []
    | a :: b :: rest => do
      let digit (c : Char) := "0123456789abcdef".toList.idxOf? c
      return BitVec.ofNat 8 (16 * (← digit a) + (← digit b)) :: (← bytes rest)
    | _ => none
  let some bs := bytes mem.toList | throw s!"no hexadecimal bytes: {mem}"
  let bs := bs.toArray
  let setup : Zig.MemM Unit := do
    let p ← Zig.alloc .stack bs.size 8
    Zig.storeBytes p 1 (bs.map .int)
  let some (.ok ((), m)) := (setup.run start).run | throw "the memory of the row cannot be made"
  pure { m with arbitrary := words.map (BitVec.ofNat 64) }

/-- A case with a memory: an argument is an integer or `&k`, a pointer to byte `k`, and the outcome is
`result | memory after`, or the error's name. -/
def runMemCase (p : Program) (start : Zig.Mem) (f : Func) (mem : String) (case : Json) : Except String String := do
  let m0 ← rowMem start mem (← case.getObjValAs? (Array Nat) "words")
  let args ← (f.params.zip (← case.getObjValAs? (Array String) "args")).toList.mapM fun (t, a) =>
    match a.toList with
    | '&' :: off => do
      let some k := (String.ofList off).toNat? | throw s!"no address: {a}"
      pure (Value.ptr ⟨some start.blocks.size, k⟩)
    | _ => do
      let some x := a.toInt? | throw s!"no integer: {a}"
      pure (← rowArg f 1 t [x]).1
  match (execute p f none args m0).run with
  | none => throw "stuck"
  | some (.error e) => pure (((reprStr e).splitOn ".").getLast! ++ " | ")
  | some (.ok (v, m)) =>
    let result ← match v with
      | .void => pure "null"
      | v => do pure (" ".intercalate ((← rowOf 4 v).map toString))
    let after := ((m.blocks[start.blocks.size]?.map (·.bytes)).getD #[]).toList.map byteStr
    pure s!"{result} | {String.join after}"

/-- The outcome of `case`. With `words`, the oracle's first ones, it ends with the number of words read. -/
def runCase (p : Program) (start : Zig.Mem) (case : Json) : Except String String := do
  let fn ← case.getObjValAs? String "fn"
  let words ← (case.getObjVal? "words").toOption.mapM fun j => (Lean.fromJson? j : Except String (Array Nat))
  let start := { start with arbitrary := (words.getD #[]).map (BitVec.ofNat 64) }
  let some f := p.lookup fn | throw "no function of the export"
  let rs := reasons p f |>.filter fun (_, r, _) => !r.startsWith "result: harness:"
  unless rs.isEmpty do throw s!"outside the coverage: {"; ".intercalate (rs.map (·.2.1)).toList}"
  if let .ok mem := case.getObjValAs? String "mem" then return ← runMemCase p start f mem case
  let args ← case.getObjValAs? (Array Int) "args"
  let mut vs := #[]
  let mut rest := args.toList
  for t in f.params do
    let (v, xs) ← rowArg f 3 t rest
    vs := vs.push v
    rest := xs
  unless rest.isEmpty do throw "more arguments than parameters"
  let result := do
    -- A function with an atomic operation runs in one thread, by the first choice of each step.
    let (v, m) ← execute p f (if p.concFuncs.contains f.name then some #[] else none) vs.toList start
    -- A result that is carried as bytes is read here, as a caller reads it.
    match carriedTy? f f.ret with
    | some t => pure (← settled f t v, m)
    | none => pure (v, m)
  match result.run with
  | none => throw "stuck"
  | some (.error .illegal) => pure "illegal"
  | some (.error e) => throw (reprStr e)
  | some (.ok (.void, _)) => pure "null"
  | some (.ok (v, m)) =>
    pure (" ".intercalate (((← rowOf 4 v) ++ (if words.isSome then [(m.arbitraryNext : Int)] else [])).map toString))

def targetExample (ex : Json) (out : IO.FS.Handle) : IO Unit := do
  let name ← IO.ofExcept (ex.getObjValAs? String "name")
  let air ← IO.ofExcept (ex.getObjValAs? (Array String) "air")
  let cases ← IO.ofExcept (ex.getObjValAs? (Array Json) "cases")
  let texts ← air.mapM fun path => IO.FS.readFile (System.FilePath.mk path)
  -- With `bind` the extern calls are bound to the program's definitions, weak ones too
  -- (`--assume-weak-exports`), and converted (`Func.abiCalls`).
  let bind := (ex.getObjValAs? Bool "bind").toOption.getD false
  let table ← (ex.getObjValAs? String "exports").toOption.mapM fun path => IO.FS.readFile path
  let (_, texts, table) := Anon.renumberAllWithTable texts table
  let funcs ← IO.ofExcept (Except.mapError (s!"{name}: {·}") do
    let funcs ← texts.mapM (decode .ieee false)
    if bind then resolveExterns funcs #[] (← exportRecordsFor funcs (← table.mapM Raw.parseExportTable)) true
    else pure funcs)
  let (p, start) := programStart funcs
  for case in cases do
    let result : Except String String := do
      let some m := start | throw "no memory at program start"
      runCase p m case
    let (key, text) := match result with
      | .ok row => ("row", row)
      | .error e => ("error", e)
    out.putStrLn (Json.mkObj [("example", str name), (key, str text)]).compress
  out.flush

end Conformance

def main (args : List String) : IO UInt32 := do
  let [manifest] := args
    | IO.eprintln "usage: air-semantics-conformance <manifest.json>"; return 2
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile manifest))
  let examples ← IO.ofExcept (j.getObjValAs? (Array Json) "examples")
  let outPath ← IO.ofExcept (j.getObjValAs? String "out")
  let model := (j.getObjValAs? String "model").toOption.map System.FilePath.mk
  let targets := (j.getObjValAs? Bool "targets").toOption.getD false
  IO.FS.withFile outPath .write fun out => do
    for ex in examples do
      if targets then Conformance.targetExample ex out
      else Conformance.runExample ex model out
  return 0
