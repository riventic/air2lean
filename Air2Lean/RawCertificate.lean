import Air2Lean.CanonCertificate
import Air2Lean.CarryPlan
import Air2Lean.Certificate

/-!
# The certificate's theorems about the exported functions

`Certificate.emit` proves its theorems about the canonical functions. `extend` adds to that file, for each
certified function whose rewrites all have a generic theorem, the theorem about the function before every
rewrite (`<f>_raw`):

* `raw_<i>`: the decoded exported function, quoted;
* `raw_steps_<k>`: the steps from it to the canonical `source_<i>`, evaluated (`Sem.Step.chain`), each with its
  theorem's obligation; `raw_bound_<i>`: these theorems composed (`Sem.Step.bound_of_chain`);
* `rawPolicies`: the exported program's step policy, compared with the canonical one's;
* `rawAlike`: the two programs have the same functions behind their pointers and the same registry models
  (`Sem.Alike`), as `rawShells`, the functions without their bodies, shows;
* `rawOpen`: for concurrent functions, they call the same functions of the environment (`Sem.openCall`);
* `raw_run_<r>`, `raw_conc_<r>`: the two programs run in the relation `r` on the functions bound in it
  (`Sem.run_linked`, `Sem.runConc_linked`).

`Sem.carryProgram` is no rewrite: the canonical program is one with its values with undefined parts carried as bytes,
and the run before it is in none of these relations to the run after it. A function that carries such a value, and
every caller of one, has another theorem about its exported form, `<f>_raw_defined`, in the relation
`Sem.Retype.EndsAlike`:

* `before_<i>`, `beforeProgram`: the exported function and program before the pass; `rawProgram` is the one after it;
* `plan_<i>`, `raw_carry_<i>`: the step from the one to the other, evaluated (`Sem.Retype.step`);
* `raw_carried`: the two programs run alike on these functions (`Sem.Retype.run_carried`).

It says nothing of a run that is `.unspecified` before the pass, as one that loads a value with an undefined part is,
nor of one that is stuck or does not terminate.

The steps are hints of the native rewrites. Each is evaluated here first, so that a function whose chain does
not check gets a reason and no theorem, as does every function that calls it.
-/

namespace Air2Lean.RawCertificate

open Certificate (str list opt bool)
open Sem (Rel Step)

/-- A function of the translation before its rewrites, with the steps to the canonical one
(`CanonCertificate.chainSteps`). -/
structure Exported where
  func : Func
  steps : Except String (List Step × List Step)

/-- A function's relation to its canonical form with the steps that prove it. -/
private structure Chain where
  rel : Rel
  steps : List Step
  back : List Step

private def relName : Rel → String
  | .eq => "eq" | .le => "le" | .ub => "ub"

/-- A function has its theorem in a relation that `p` admits. -/
private def bound? (p : Rel → Bool) : Except String Rel → Bool
  | .ok r => p r
  | .error _ => false

private def join (a b : Rel) : Rel := if a.within b then b else a

/-- The steps, evaluated. -/
private def check (raw canon : Func) (steps back : List Step) : Except String Chain := do
  let rel := steps.foldl (fun r s => join r s.rel) .eq
  let some f := Step.chain rel steps raw | throw "a step of its chain without its obligation"
  let some g := Step.chain .eq back canon | throw "debug information that a step reads"
  unless CanonCertificate.sameFunction f g do throw "a chain that does not end in the canonical function"
  return { rel, steps, back }

private def printStep : Step → String
  | .rename to back bound => s!"(.rename {table to} {table back} {bound})"
  | .boolOps => ".boolOps"
  | .lanes ids => s!"(.lanes {ids})"
  | .dup ids => s!"(.dup {ids})"
  | .dupTyped ids types => s!"(.dupTyped {ids} {table types})"
  | .debug ids => s!"(.debug {ids})"
  | .zeroLe ids => s!"(.zeroLe {ids})"
  | .copies ids => s!"(.copies {ids})"
  | .drop ids folds types =>
    let fold : Drop.Fold → String := fun | .pair b => s!".pair {b}" | .alone => ".alone"
    s!"(.drop {ids} {pair fold folds} {table types})"
  | .sink ids => s!"(.sink {ids})"
where
  table : Sem.IdTable Nat → String
    | .nil => ".nil"
    | .node l k v r => s!"(.node {table l} {k} {v} {table r})"
  pair {α : Type} (p : α → String) (xs : List (InstId × α)) : String :=
    list (fun (i, x) => s!"({i}, {p x})") xs.toArray

/-- The exported function: the canonical one with another body, where nothing else differs and the compact
printer has every operation; else quoted whole. -/
private def quote (raw canon : Func) (source : String) : Except String String := do
  if CanonCertificate.sameFunction raw canon then return source
  if CanonCertificate.sameFunction { raw with body := canon.body } canon then
    if let some body := Certificate.printBody raw.body then
      return s!"\{ {source} with body :=\n    {body} }"
  (Reify.func raw).mapError (s!"source-program quotation for {raw.name}: " ++ ·)

/-- How a final theorem of the certificate relates a function's AIR run to the generated definition's. -/
private inductive Form where
  | eq | below
  /-- `Sem.RelR` (`false`) or `Sem.RelLe true`: the memory of a function with a viewed slice. -/
  | view (le : Bool)
  /-- `Sem.RelN`: a caller of such a function. -/
  | near (le : Bool)

/-- A final theorem of the certificate about one function in `Zig.MemM`, over the program's own run. -/
private structure Final where
  /-- The binders of its statement, the memory `m` included. -/
  binders : String
  /-- The encoded arguments of the run. -/
  encArgs : String
  /-- The rewrite of the theorem's run to `run program`, if it is another one. -/
  bridge : Option String
  /-- The theorem, applied. -/
  proof : String
  form : Form
  rhs : String

private def viewRel : String := "(fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)"

/-- The statement about the run `x`. -/
private def Final.stmt (t : Final) (x : String) : String :=
  match t.form with
  | .eq => s!"{x} =\n      {t.rhs}"
  | .below => s!"Lean.Order.PartialOrder.rel ({x})\n      ({t.rhs})"
  | .view le => s!"{if le then "RelLe true" else "RelR"} {viewRel}\n      ({x})\n      ({t.rhs})"
  | .near le => s!"RelN ReadErr {bool le} false ({x})\n      ({t.rhs})"

/-- The statement about a run below the canonical one, and its proof from `h` (the canonical statement) and
`hr` (the run is below the canonical one). -/
private def Final.below (t : Final) (x : String) : String × String :=
  match t.form with
  | .eq => ({ t with form := .below }.stmt x, "h ▸ hr")
  | .below => (t.stmt x, "Lean.Order.PartialOrder.rel_trans hr h")
  | .view le => ({ t with form := .view true }.stmt x, s!"RelLe.of_le hr {if le then "h" else "(relLe_false.2 h)"}")
  | .near _ => ({ t with form := .near true }.stmt x, "RelN.of_le hr h")

private def noFinal : String := "the certificate has no final theorem that this section knows"

/-- The final theorem of the function `f` in `Zig.MemM`. `has`: the certificate has the theorem of that name.
`view`: `f` has a viewed slice. `reaches`: it calls such a function, directly or not. -/
private def final (f : Func) (d gen source : String) (has : String → Bool) (isMem view reaches caller : Bool) :
    Except String Final := do
  let s := Certificate.sig f
  let params := " ".intercalate (s.ps.toList.map fun (i, sc) => s!"(p{i} : {sc.lean})")
  let unions := String.join (s.unionNames.map (" " ++ ·))
  let mem := "(m : Zig.Mem)"
  if view then
    let direct := (Certificate.callsIn f).isEmpty || !(has s!"{d}_run" || has s!"{d}_sound")
    let vs ← Certificate.viewSig f (!direct)
    let names := " ".intercalate (s.ps.toList.map fun (i, _) => s!"p{i}")
    let reads := " ".intercalate (vs.views.toList.map fun v => s!"a{v.idx} m{v.idx} r{v.idx}")
    let rhs := s!"(fun {s.ret.binder} => ({s.ret.enc "v"}, m)) <$> {gen} {vs.genArgs}"
    let name := if direct then s!"{d}_step (run program)" else if has s!"{d}_run" then s!"{d}_run" else s!"{d}_sound"
    return { binders := s!"{vs.params} {mem} (hwf : m.ClockWf)\n    {vs.reads}", encArgs := vs.encArgs, rhs,
             bridge := if direct then some s!"run_of_lookup (show program.lookup {str f.name} = some {source} from rfl)" else none,
             proof := s!"{name} {names} m hwf {reads}", form := .view (!direct && !has s!"{d}_run") }
  let rhs := Certificate.genResult f s.argNames gen isMem
  let bridge := if caller then none else some "← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)"
  if reaches then
    let le := !has s!"{d}_run"
    return { binders := s!"{s.binders} {mem} (hwf : m.ReadsWf)", encArgs := s.encArgs, bridge, rhs, form := .near le,
             proof := s!"{d}_{if le then "sound" else "run"} {s.argNames}{s.hypArgs} m hwf" }
  for name in [s!"{d}_run", s!"{d}_eq"] do
    if has name then
      return { binders := s!"{s.binders} {mem}", encArgs := s.encArgs, bridge, rhs, form := .eq,
               proof := s!"{name} {s.argNames}{s.hypArgs} m" }
  unless has s!"{d}_sound" do throw noFinal
  return { binders := s!"{if caller then s.binders else params ++ s.unionBinders} {mem}", encArgs := s.encArgs, bridge, rhs,
           form := .below, proof := s!"{d}_sound {s.argNames}{if caller then s.hypArgs else unions} m" }

/-- `x` on one line: a line break in it can end a field of a structure instance. -/
private def line {α : Type} [Repr α] (x : α) : String := (repr x).pretty 1000000

/-- `<d>_raw_defined`, the theorem of `f` about its exported form before its values are carried as bytes. `t`: its final
theorem. `bound`: the run after the pass is related to the canonical one. An argument of bytes is that of a value `v<k>`
of its shape. -/
private def definedTheorem (f : Func) (plan : Sem.Retype.Plan) (d : String) (t : Final) (bound : String)
    (canon : String → String) : Except String (Array String) := do
  let below ← match t.form with
    | .eq => pure "rel_of_eq h"
    | .below => pure "h"
    | _ => throw "bytes and a viewed slice"
  let shapes := plan.me.params.zipIdx.filterMap fun (s, k) => s.map (·, k)
  let shape (s : Sem.Shape) : String := s!"({line s} : Shape)"
  let values := String.join (shapes.map fun (s, k) => s!" (v{k} : Value) (o{k} : {shape s}.ok v{k} = true)")
  let bytes := String.join (shapes.map fun (s, k) => s!"  let p{k} : Array Zig.Byte := {shape s}.enc.encode v{k};\n")
  let ps := (Certificate.sig f).ps.toList
  -- Each parameter of bytes is the encoding of its value.
  let drop (binders : String) : String := shapes.foldl (init := binders) fun b (_, k) => b.replace s!"(p{k} : Array Zig.Byte)" ""
  let args := ", ".intercalate <| ps.map fun (k, sc) => if shapes.any (·.2 == k) then s!"v{k}" else sc.enc s!"p{k}"
  let held := (List.range ps.length).foldr (init := ".nil") fun k rest =>
    s!".cons {if shapes.any (·.2 == k) then s!"⟨o{k}, rfl⟩" else "rfl"} ({rest})"
  let ret := match plan.me.ret with
    | some s => s!"(some {shape s})"
    | none => "none"
  return #[s!"/-- `{f.name}`, as exported, for runs whose loaded values have no undefined part (`Sem.Retype.EndsAlike`). -/",
    s!"theorem {d}_raw_defined{values} {drop t.binders} :", s!"{bytes}    Retype.EndsAlike {ret}",
    s!"      ((run beforeProgram {str f.name} [{args}]).run m)", s!"      ({t.rhs}) := by"] ++
    (if shapes.isEmpty then #[] else #["  intro" ++ String.join (shapes.map fun (_, k) => s!" p{k}")]) ++
    #[s!"  have h : {t.stmt (canon t.encArgs)} := by"] ++ (t.bridge.map (s!"    rw [{·}]")).toArray ++
    #[s!"    exact {t.proof}", s!"  exact .of_run (raw_carried (n := {str f.name}) rfl ({held})) ({bound}) ({below})", ""]

/-- A list of functions as a proof of `Linked`. -/
private def linked (indices : Array Nat) : String :=
  indices.foldr (init := "trivial") fun i t =>
    s!"⟨⟨raw_{i}, source_{i}, rfl, rfl, raw_bound_{i}.mono (by decide)⟩, {t}⟩"

/-- A list of functions as a proof of `Calls`, each with whether it calls through a pointer. `side`: `raw` or
`source`. `fact`: the proof of a fact by name. -/
private def called (fact : String → String) (side : String) (functions : Array (Nat × Bool)) : String :=
  functions.foldr (init := "trivial") fun (i, ptrs) t =>
    s!"⟨⟨{side}_{i}, {bool ptrs}, _, rfl, {fact s!"{side}_calls_{i}"}, {if ptrs then ".inr (by decide +kernel)" else ".inl rfl"}, by decide +kernel⟩, {t}⟩"

/-- The section's report, a line per function. -/
private def note (lines : Array String) : String := "\n".intercalate
  (["/-! ## The exported functions", "", "`<f>_raw` is the theorem of `<f>` about the function before every Canon rewrite. By function:", ""] ++
    lines.toList ++ ["-/", ""])

/-- `extend` for the certified functions `frag` of `program`, which is `canonical` with its values with
undefined parts carried as bytes (`Certificate.carriedInput`); an error is one of the whole section. -/
private def withSection (text : String) (canonical program : Program) (frag : Array Func) (exported : Array Exported)
    (ns : String) (parts : EmitParts) : Except String String := do
  let tail := s!"end {ns}.AirCert\n"
  let some body := text.dropSuffix? tail | throw "the certificate has another end"
  let body := body.toString
  -- `Sem.carryProgram` leaves every other function as it is, and so does this section its exported form.
  let carried (i : Nat) : Bool := match canonical.funcs[i]?, program.funcs[i]? with
    | some f, some g => !CanonCertificate.sameFunction f g
    | _, _ => true
  let before := Certificate.withBlocks { program with funcs := exported.map (·.func) } parts.globalIds
  let bytes := (Certificate.carriedInput before #[]).1
  let raw := { before with funcs := before.funcs.mapIdx fun i f => if carried i then bytes.funcs[i]?.getD f else f }
  let registry := !program.models.isEmpty
  -- What `rawAlike` states. The functions of the two programs are compared by name below.
  for f in program.funcs, g in raw.funcs do
    unless CanonCertificate.sameFunction (Sem.shell f) (Sem.shell g) do
      throw s!"the exported `{g.name}` differs from the canonical one outside its body"
  if registry && !Sem.sameCalls (Sem.modelKeyK program.modelNames.toList) raw.funcs.toList program.funcs.toList then
    throw "other calls of the registry's models before the rewrites"
  let opens := Certificate.openTypes program
  let sameOpens := Sem.sameCalls (Sem.openKeyK (Sem.openTys program)) raw.funcs.toList program.funcs.toList
  let callsIn := Certificate.calleesIn program
  let (rawPolicies, policies) := (raw.tickPolicies, program.tickPolicies)
  let index (n : String) : Nat := (program.funcs.findIdx? (·.name == n)).getD 0
  let declNames := parts.declNames
  let leanDecl (n : String) : String := (declNames.find? (·.1 == n)).map (·.2) |>.getD n
  let declOf (n : String) : String :=
    String.ofList ((plainName (leanDecl n)).toList.map fun c => if c.isAlphanum then c else '_')
  let concFuncs := program.concFuncs
  let memFuncs := program.memFuncs ++ concFuncs
  let theorems : Std.HashSet String := .ofList <| (body.splitOn "\ntheorem ").tail.map fun s =>
    String.ofList (s.toList.takeWhile fun c => !c.isWhitespace)
  let has (n : String) := theorems.contains n
  let conc := frag.filter (concFuncs.contains ·.name)
  let views := frag.filter (Certificate.isView · memFuncs)
  let reaching := Certificate.viewCallers callsIn frag memFuncs
  -- A plain function has its fixpoint equation in `table`, a caller in memory its answer to `callGen`.
  let caller (f : Func) := !has s!"{declOf f.name}_fix" || has s!"{declOf f.name}_callee" && has s!"{declOf f.name}_calls"
  let plain := frag.filter fun f => !conc.any (·.name == f.name) && !views.any (·.name == f.name) && !caller f
  -- A function's own final theorem, with the reason that this section cannot state it.
  let stated (f : Func) : Except String Unit := do
    let d := declOf f.name
    if conc.any (·.name == f.name) then
      unless has s!"{d}_run" || has s!"{d}_sound" do throw noFinal
    else
      let isView := views.any (·.name == f.name)
      discard <| final f d "" "" has (memFuncs.contains f.name) isView (reaching.contains f.name) (caller f)
  -- The functions that carry a value as bytes, and their callers: `beforeProgram` is about these.
  let mut bytesIn := frag.filter fun f => carried (index f.name)
  for _ in frag do
    bytesIn := frag.filter fun f => bytesIn.any (·.name == f.name) ||
      (Certificate.usesIn program f).any fun c => bytesIn.any (·.name == c)
  -- The step of each one from its exported form, and of all the functions that they call.
  let sigs := before.funcs.toList.map fun f => (f.name, Sem.Retype.sigOf f)
  let mut plans : Array (Except String Sem.Retype.Plan) := (before.funcs.zip raw.funcs).map fun (f, g) => do
    unless frag.any (·.name == f.name) do throw "a function without a certificate"
    if conc.any (·.name == f.name) then throw "bytes in a concurrent function"
    if reaching.contains f.name || views.any (·.name == f.name) then throw "bytes and a viewed slice"
    if (callsIn f).any program.isModel then throw "bytes and a call of a registry model"
    let plan := Sem.Retype.planOf sigs f
    unless (Sem.Retype.step plan f g.raw).any (CanonCertificate.sameFunction · g) do throw (Sem.Retype.reason plan f)
    return plan
  let planOf (plans : Array (Except String Sem.Retype.Plan)) (n : String) : Option Sem.Retype.Plan := do
    (← plans[← program.funcs.findIdx? (·.name == n)]?).toOption
  for _ in frag do
    for f in frag do
      let bad := (callsIn f).find? fun c => !(Sem.panicOf? c).isSome && (planOf plans c).isNone
      if let (some c, some _) := (bad, planOf plans f.name) then
        plans := plans.set! (index f.name) (.error s!"calls `{c}`")
  -- Each function's chain, then up to the calls: a function runs in the weakest relation of its callees.
  let mut status : Array (Except String Chain) := #[]
  for f in program.funcs, i in [:program.funcs.size] do
    let (some e, some g) := (exported[i]?, raw.funcs[i]?) | throw s!"no exported function of {f.name}"
    unless g.name == f.name do throw s!"the exported function of {f.name} is {g.name}"
    status := status.push (e.steps.bind fun (steps, back) => do
      if bytesIn.any (·.name == f.name) then
        if let .error e := plans[i]! then
          throw s!"values with undefined parts, which `Sem.carryProgram` writes into the AIR without a theorem: {e}"
      unless rawPolicies[i]? == policies[i]? do throw "another step policy before the rewrites"
      if concFuncs.contains f.name then
        unless sameOpens do throw "other calls of the environment before the rewrites"
      else if (callsIn f).any opens.contains then
        throw "a pointer to a function of the environment outside a concurrent function"
      if frag.any (·.name == f.name) then stated f
      check g f steps back)
  let chains := status
  let mut rels : Array (Except String Rel) := chains.map fun c : Except String Chain => c.map (·.rel)
  for _ in frag do
    for f in frag do
      let i := index f.name
      let mut own := rels[i]!
      for c in Certificate.usesIn program f do
        if frag.any (·.name == c) then
          own := match own, rels[index c]! with
            | .ok r, .ok s => .ok (join r s)
            | .ok _, .error _ => .error s!"calls `{c}`"
            | .error e, _ => .error e
      rels := rels.set! i own
  let mems := frag.filter fun f => !conc.any (·.name == f.name)
  let relOf (f : Func) : Except String Rel := rels[index f.name]!
  let has? (f : Func) : Bool := bound? (fun _ => true) (relOf f)
  let within (r : Rel) (fs : Array Func) := fs.filter fun f => bound? (·.within r) (relOf f)
  let names (fs : Array Func) := list (str ·.name) fs
  let links (fs : Array Func) := linked (fs.map (index ·.name))
  let used (r : Rel) (fs : Array Func) := fs.any fun f => bound? (· == r) (relOf f)
  -- A concurrent function of a program with other relations runs over smaller tables: only `⊑` then.
  let whole := (within .ub (plain ++ conc)).size == (plain ++ conc).size
  let concRel : Rel := if !whole then .ub else
    (plain ++ conc).foldl (fun r f => match relOf f with | .ok s => join r s | .error _ => r) .eq
  let concOf (r : Rel) : Rel := if whole && concRel.within r then concRel else join r .le
  -- The functions of `beforeProgram`'s theorem: those that carry bytes, their callers, and all that these call.
  let isBytes (f : Func) : Bool := bytesIn.any (·.name == f.name)
  let mut alike := frag.filter fun f => isBytes f && has? f
  for _ in frag do
    alike := frag.filter fun f => alike.any (·.name == f.name) || alike.any fun g => (callsIn g).contains f.name
  let mut lines : Array String := #[]
  lines := lines.push <| note <| frag.map fun f => s!"* `{f.name}` raw: " ++ match relOf f with
    | .ok r => if isBytes f then "`EndsAlike` (`_raw_defined`), only for runs whose loaded values have no undefined part"
      else match r with
        | .eq => "an equality" | .le => "`⊑`" | .ub => "`≼`, up to illegal behaviour before"
    | .error e => s!"no theorem ({e})"
  if frag.all fun (f : Func) => !has? f then
    return body ++ "\n".intercalate lines.toList ++ "\n" ++ tail
  for g in raw.funcs, i in [:raw.funcs.size] do
    let some f := program.funcs[i]? | continue
    let quoted ← quote g f s!"source_{i}"
    let depth := Certificate.nesting quoted
    let deep := if depth ≤ 200 then "" else s!"set_option maxRecDepth {512 + 8 * depth} in\n"
    let after := if carried i then ", with its values with undefined parts carried as bytes (`Sem.carryProgram`)" else ""
    lines := lines ++ #[s!"/-- `{g.name}` as exported, decoded (`normalizeCanonical`), before every rewrite{after}. -/",
      s!"{deep}def raw_{i} : Func :=\n  {quoted}", ""]
  let sources := (Array.range raw.funcs.size).map fun i => s!"raw_{i}"
  lines := lines ++ #["/-- The exported program. -/",
    s!"def rawProgram : Program := \{ program with funcs := {Certificate.arr id sources} }", "",
    s!"instance : Models rawProgram := {if registry then "⟨models⟩" else ".empty rfl"}", "",
    "/-- The two programs differ in the bodies of their functions only. -/",
    "theorem rawShells : program.funcs.toList.map shell = rawProgram.funcs.toList.map shell := rfl", "",
    s!"theorem rawAlike : Alike rawProgram program :=\n  .of_shells rawShells rfl {if registry then "(.inr ⟨by decide +kernel, rfl⟩)" else "(.inl rfl)"}", ""]
  -- The functions of `beforeProgram`: `raw_<i>` for one that the pass leaves as it is.
  let source (i : Nat) : String := if carried i then s!"before_{i}" else s!"raw_{i}"
  unless alike.isEmpty do
    for b in before.funcs, i in [:before.funcs.size] do
      let (true, some g) := (carried i, raw.funcs[i]?) | continue
      let whole := (Reify.func b).mapError (s!"source-program quotation for {b.name}: " ++ ·)
      let quoted ← if !CanonCertificate.sameFunction { b with body := g.body, params := g.params, ret := g.ret } g then whole
        else match Certificate.printBody b.body with
          | some body => pure (s!"\{ raw_{i} with params := {b.params}, ret := {b.ret}, body :=\n    {body} }")
          | none => whole
      let depth := Certificate.nesting quoted
      let deep := if depth ≤ 200 then "" else s!"set_option maxRecDepth {512 + 8 * depth} in\n"
      lines := lines ++ #[s!"/-- `raw_{i}` before `Sem.carryProgram`: `{b.name}` as exported, decoded. -/",
        s!"{deep}def before_{i} : Func :=\n  {quoted}", ""]
    lines := lines ++ #["/-- The exported program before `Sem.carryProgram`. -/",
      s!"def beforeProgram : Program := \{ program with funcs := {Certificate.arr source (Array.range raw.funcs.size)} }", "",
      "instance : Models beforeProgram := .empty rfl", "",
      "/-- The arguments and the results that are values before and bytes after, by function. -/",
      s!"def rawSigs : List (String × Retype.Sig) := {list (fun f => s!"({str f.name}, {line ((planOf plans f.name).map (·.me) |>.getD ⟨[], none⟩)})") alike}", ""]
  -- The facts that `cbv` evaluates, with the size of their functions. It prepares its equations again for each
  -- proof (about 4 s), so small functions share one; a proof of many large ones takes too much memory.
  let mut groups : Array (Nat × Array (String × String)) := #[]
  let mut bounds : Array (Nat × Rel × Bool) := #[]
  let callsFact (side : String) (f g : Func) : String × String :=
    (s!"{side}_calls_{index f.name}",
      s!"Walk.everyBody (callsTo {Certificate.bool (Certificate.callsIndirect g)} {list str (Certificate.callsIn g).toList.eraseDups.toArray}) {side}_{index f.name}.body.toList = true")
  for f in frag do
    let i := index f.name
    let isMem := mems.any (·.name == f.name)
    let mut size := f.allInsts.size
    let mut facts := if isMem then #[callsFact "source" f f] else #[]
    if let (true, .ok c, some g) := (has? f, chains[i]!, raw.funcs[i]?) then
      size := size + g.allInsts.size
      lines := lines ++ #[s!"/-- The steps from `raw_{i}` to `source_{i}`. -/",
        s!"def rawSteps_{i} : List Step := {list printStep c.steps.toArray}", ""]
      unless c.back.isEmpty do
        lines := lines ++ #["/-- The debug information without which the two agree. -/",
          s!"def rawBack_{i} : List Step := {list printStep c.back.toArray}", ""]
      let back := if c.back.isEmpty then "[]" else s!"rawBack_{i}"
      facts := facts.push (s!"raw_chain_{i}",
        s!"Step.chain .{relName c.rel} rawSteps_{i} raw_{i} = Step.chain .eq {back} source_{i}")
      unless c.back.isEmpty do
        facts := facts.push (s!"raw_end_{i}", s!"(Step.chain .eq {back} source_{i}).isSome = true")
      if isMem then facts := facts.push (callsFact "raw" f g)
      if let (true, some plan, some b) := (alike.any (·.name == f.name), planOf plans f.name, before.funcs[i]?) then
        size := size + 2 * b.allInsts.size
        lines := lines ++ #[s!"/-- The values of `{source i}` that `raw_{i}` has as bytes. -/", s!"def plan_{i} : Retype.Plan :=",
          s!"  \{ ids := {line plan.ids}, ptrs := {line plan.ptrs}, sigs := rawSigs,", s!"    me := {line plan.me} }", ""]
        facts := facts.push (s!"raw_carry_{i}", s!"Retype.step plan_{i} {source i} raw_{i}.raw = some raw_{i}")
        if carried i then facts := facts.push (callsFact "before" f b)
      bounds := bounds.push (i, c.rel, c.back.isEmpty)
    if facts.isEmpty then continue
    groups := match groups.back? with
      | some (n, fs) => if n + size ≤ 200 then groups.pop.push (n + size, fs ++ facts) else groups.push (size, facts)
      | none => #[(size, facts)]
  -- The certificate's facts about the names that functions call: `cbv` takes seconds for a name in a table
  -- (`panicTable?`), and `Retype.ok` reads that of the panic handlers and that of `std`'s bound functions.
  let known := (body.splitOn "\ntheorem ").tail.filterMap fun s => match (s.splitOn "\n").head? with
    | some line =>
      let handler := line.startsWith "callee_" && (line.splitOn " = some ").length == 2
      let name := line.startsWith "callee_" || line.startsWith "bound_" && (line.splitOn " : boundStdFn? ").length == 2
      if handler || name && !alike.isEmpty then (line.splitOn " ").head? else none
    | none => none
  unless known.isEmpty do
    lines := lines ++ #[s!"attribute [local cbv_eval] {" ".intercalate known}", ""]
  let mut proofs : Std.HashMap String String := {}
  for (size, facts) in groups, k in [:groups.size] do
    lines := lines ++ #[s!"set_option maxHeartbeats {400000 + 4000 * size} in",
      s!"set_option cbv.maxSteps {100000 + 10000 * size} in", s!"set_option maxRecDepth {4000 + 50 * size} in",
      "/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/",
      s!"theorem raw_steps_{k} :\n    {" ∧\n    ".intercalate (facts.toList.map (·.2))} := by",
      if facts.size == 1 then "  cbv" else s!"  refine ⟨{", ".intercalate (facts.toList.map fun _ => "?_")}⟩ <;> cbv", ""]
    for (name, _) in facts, n in [:facts.size] do
      proofs := proofs.insert name
        (s!"raw_steps_{k}" ++ String.join (List.replicate n ".2") ++ if n + 1 == facts.size then "" else ".1")
  let fact (name : String) : String := proofs.getD name s!"no fact {name}"
  let calls (side : String) (fs : Array Func) := called fact side <| fs.map fun f =>
    let i := index f.name
    (i, ((if side == "raw" then raw else program).funcs[i]?).any Certificate.callsIndirect)
  -- The registry models that the functions call.
  let modelsOf (fs : Array Func) := ((fs.flatMap callsIn).filter program.isModel).toList.eraseDups
  for (i, rel, whole) in bounds do
    lines := lines ++ #[s!"theorem raw_bound_{i} : Bound .{relName rel} raw_{i} source_{i} :=",
      s!"  Step.bound_of_chain _ _ {fact s!"raw_chain_{i}"} {if whole then "rfl" else fact s!"raw_end_{i}"}", ""]
  lines := lines.push "-- The exported program's step policy." ++ Certificate.policiesCert "rawPolicies" "rawProgram" raw
  let run := "run rawProgram"
  for r in [Rel.eq, .le, .ub] do
    unless used r mems do continue
    let n := relName r
    let fs := within r mems
    let stmt (p : String) := s!"(run {p} n args)"
    let ms := modelsOf fs
    lines := lines ++ #[s!"def rawNames_{n} : Table := {names fs}", "",
      s!"def rawCalled_{n} : Table := rawNames_{n}{if ms.isEmpty then "" else s!" ++ {list str ms.toArray}"}", "",
      s!"theorem raw_run_{n} \{n : String} (hn : n ∈ rawNames_{n}) (args : List Value) :",
      s!"    {if r == .eq then s!"{stmt "rawProgram"} = {stmt "program"}" else s!"RlM .{n} {stmt "rawProgram"} {stmt "program"}"} :=",
      s!"  have h : Linked .{n} rawProgram program rawNames_{n} := {links fs}",
      s!"  run_linked (r := .{n}) (called := rawCalled_{n}) h rawAlike (samePolicy_of_tables rawPolicies policies h (by decide +kernel))",
      s!"    (closed_of_calls {calls "raw" fs})", s!"    (closed_of_calls {calls "source" fs})",
      s!"    {if ms.isEmpty then "(fun _ h => .inl h)" else "(by decide +kernel)"} hn args", ""]
  unless alike.isEmpty do
    let entry (f : Func) (t : String) : String :=
      let i := index f.name
      s!"⟨⟨{source i}, raw_{i}, plan_{i}, rfl, rfl, rfl, rfl, {fact s!"raw_carry_{i}"}⟩, {t}⟩"
    let closed (side : Nat → String) := alike.foldr (init := "trivial") fun f t =>
      let i := index f.name
      s!"⟨⟨{side i}, false, _, rfl, {fact (((side i).replace s!"_{i}" "") ++ s!"_calls_{i}")}, .inl rfl, by decide +kernel⟩, {t}⟩"
    lines := lines ++ #["-- The step policy of the exported program before the pass."] ++
      Certificate.policiesCert "beforePolicies" "beforeProgram" before ++ #[
      "/-- **The exported program and the one with bytes in it** run alike on these functions. -/",
      "theorem raw_carried {n : String} {s : Retype.Sig} (hs : rawSigs.lookup n = some s) {vs ws : List Value}",
      "    (ha : Retype.HeldAll s.params vs ws) : DefM (HeldAs s.ret) (run beforeProgram n vs) (run rawProgram n ws) :=",
      s!"  have h : Retype.Carried beforeProgram rawProgram rawSigs rawSigs := {alike.foldr entry "trivial"}",
      "  Retype.run_carried (called := rawSigs.map (·.1)) h (Retype.sameModels_of_empty rfl rfl)",
      "    (h.samePolicy beforePolicies rawPolicies (by decide +kernel))",
      s!"    (closed_of_calls {closed source})", s!"    (closed_of_calls {closed (s!"raw_{·}")}) (fun _ h => .inl h) hs ha", ""]
  -- The canonical program answers the names of `table` as `table` does, where these are closed under calls.
  if plain.any fun f => has? f then
    let ms := modelsOf plain
    lines := lines ++ #[s!"theorem rawClosedTable : Closed program table (table ++ {list str ms.toArray}) = true :=",
      s!"  closed_of_calls {calls "source" plain}", ""]
  for f in mems do
    let .ok r := relOf f | continue
    let i := index f.name
    let d := declOf f.name
    let gen := s!"{ns}.{leanDecl f.name}"
    let isView := views.any (·.name == f.name)
    let t ← final f d gen s!"source_{i}" has (memFuncs.contains f.name) isView (reaching.contains f.name) (caller f)
    let x := s!"({run} {str f.name} [{t.encArgs}]).run m"
    let canon := s!"(run program {str f.name} [{t.encArgs}]).run m"
    let (belowStmt, belowProof) := t.below x
    let bound := s!"raw_run_{relName r} (n := {str f.name}) (by decide) [{t.encArgs}]"
    if isBytes f then
      let some plan := planOf plans f.name | continue
      let run := s!"raw_run_{relName r} (n := {str f.name}) (by decide) _"
      lines := lines ++ (← definedTheorem f plan d t (bound := if r == .eq then s!"RlM.of_eq (r := .eq) ({run})" else run)
        (canon := fun args => s!"(run program {str f.name} [{args}]).run m"))
      continue
    let (stmt, proof) := match r with
      | .eq => (t.stmt x, #[s!"  rw [{bound}]", "  exact h"])
      | .le => (belowStmt, #[s!"  have hr := RlM.le_at ({bound}) m", s!"  exact {belowProof}"])
      | .ub => (s!"({x}).run = some (.error .illegal) ∨\n      {belowStmt}",
          #[s!"  exact (RlM.ub_at ({bound}) m).imp id fun hr => {belowProof}"])
    lines := lines ++ #[s!"/-- `{f.name}`, as exported. -/", s!"theorem {d}_raw {t.binders} :", s!"    {stmt} := by",
      s!"  have h : {t.stmt canon} := by"] ++ (t.bridge.map (s!"    rw [{·}]")).toArray ++
      #[s!"    exact {t.proof}"] ++ proof ++ [""]
  let T := s!"{ns}.Tgt"
  if conc.any has? then
    let empty := (Sem.openTys program).isEmpty
    lines := lines ++ (if empty then #[] else #[s!"variable [{ns}.Ext]", ""]) ++ #[
      s!"instance : Environment {T} rawProgram := {if empty then ".empty (by decide +kernel)" else "⟨environment⟩"}", "",
      s!"theorem rawOpen : openCall {T} program = openCall {T} rawProgram :=",
      s!"  openCall_of_shells rawShells rfl {if empty then "(.inl (by decide +kernel))" else "(.inr ⟨by decide +kernel, rfl⟩)"}", ""]
  for r in [Rel.eq, .le, .ub] do
    unless conc.any fun f => bound? (concOf · == r) (relOf f) do continue
    let n := relName r
    let full := whole && concRel.within r
    let (ps, cs) := (within r plain, within r conc)
    let (table, concTable) := if full then ("table", "concTable") else (s!"rawTable_{n}", s!"rawConc_{n}")
    unless full do
      lines := lines ++ #[s!"def {table} : Table := {names ps}", "", s!"def {concTable} : Table := {names cs}", ""]
    let stmt (p t c : String) := s!"runConc {T} {p} {t} {c} n args"
    lines := lines ++ #[
      s!"theorem raw_conc_{n} (n : String) (args : List Value) :",
      s!"    RlM .{n} ({stmt "rawProgram" table concTable}) ({stmt "program" "table" "concTable"}) :="] ++
      #[s!"  have h : Linked .{n} rawProgram program {table} := {links ps}",
        s!"  have hc : Linked .{n} rawProgram program {concTable} := {links cs}",
        s!"  have hr := runConc_linked (r := .{n}) {T} h rawAlike (samePolicy_of_tables rawPolicies policies h (by decide +kernel)) rawOpen",
        "    hc (samePolicy_of_tables rawPolicies policies hc (by decide +kernel)) n args"] ++
      (if full then #["  hr", ""] else
        #["  RlM.trans hr (RlM.of_le (by decide) (runConc_names_le (by decide) (by decide) (by decide) n args))", ""])
  for f in conc do
    let .ok own := relOf f | continue
    let r := concOf own
    let full := whole && concRel.within r
    let n := relName r
    let (table, concTable) := if full then ("table", "concTable") else (s!"rawTable_{n}", s!"rawConc_{n}")
    let d := declOf f.name
    let s := Certificate.sig f
    let exact := has s!"{d}_run"
    let unions := String.join (s.unionNames.map (" " ++ ·))
    let binders := if exact then s.binders else
      " ".intercalate (s.ps.toList.map fun (i, sc) => s!"(p{i} : {sc.lean})") ++ s.unionBinders
    let thm := s!"{d}_{if exact then "run" else "sound"} {s.argNames}{if exact then s.hypArgs else unions}"
    let x := s!"runConc {T} rawProgram {table} {concTable} {str f.name} [{s.encArgs}]"
    let rhs := s!"(fun {s.ret.binder} => {s.ret.enc "v"}) <$> {ns}.{leanDecl f.name} {s.argNames}"
    let hr := s!"raw_conc_{n} {str f.name} [{s.encArgs}]"
    let final := if exact then r else join r .le
    let hr := if final == r then hr else s!"(RlM.mono (by decide) ({hr}))"
    let stmt := match final with
      | .eq => s!"{x} =\n      {rhs}"
      | .le => s!"Lean.Order.PartialOrder.rel ({x})\n      ({rhs})"
      | .ub => s!"UbM ({x})\n      ({rhs})"
    lines := lines ++ #[s!"/-- `{f.name}`, as exported. -/", s!"theorem {d}_raw {binders} :", s!"    {stmt} :=",
      s!"  RlM.trans (r := .{relName final}) ({hr})",
      s!"    ({if exact then "RlM.of_eq" else "RlM.of_le (by decide)"} ({thm}))", ""]
  -- The import of the theorems, after the certificate's own first one.
  let import_ := "\nimport Air2Lean.SemLocals"
  let some (head, rest) := (match body.splitOn import_ with
    | head :: rest@(_ :: _) => some (head, import_.intercalate rest)
    | _ => none) | throw "the certificate has other imports"
  let imports := import_ ++ "\nimport Air2Lean.CanonChain" ++ if alike.isEmpty then "" else "\nimport Air2Lean.CarryTheorem"
  return head ++ imports ++ rest ++ "\n".intercalate lines.toList ++ "\n" ++ tail

/-- `text`, the certificate of `program` (`Certificate.emit`), with its theorems about the exported functions
`exported` (`exported[i]` is `program.funcs[i]` before its rewrites). Nothing here costs the certificate: a function
without such a theorem has its reason in the report, and where the section cannot be made at all, each function has
that reason. -/
def extend (text : String) (program : Program) (exported : Except String (Array Exported)) (ns : String)
    (parts : EmitParts) (canonFired : Array (String × Array String × Array String)) : String :=
  let canonical := Certificate.withBlocks program parts.globalIds
  let (program, shapes) := Certificate.carriedInput canonical parts.shapes
  let frag := (Certificate.fragment program { ns, structNames := parts.structNames } parts.spawn shapes canonFired).1
  if frag.isEmpty then text else
  match exported >>= (withSection text canonical program frag · ns parts) with
  | .ok text => text
  | .error e => text ++ "\n" ++ note (frag.map fun f => s!"* `{f.name}` raw: no theorem ({e})")

end Air2Lean.RawCertificate
