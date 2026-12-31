import Air2Lean.Certificate
import Air2Lean.SemUndefPtr

/-!
# Census of the AIR semantics (V01/V02)

What `--semantics-census-json` writes for one accepted translation, per function:

* `outside`: why the formal semantics `Sem` does not cover the function (`semReasons`, the
  interpreter's own coverage: `Sem.unsupported`, `Sem.outside?`, `Sem.kindReason`);
* `certificate`: null, or the reason that `--air-certificate` gives for a function without one;
* `trusted_canon`: the Canon rewrites on the function's `trusted-Canon` line.

Both reasons are of the function alone: a callee outside `Sem` counts at the callee. A certificate
is generated here, not kernel-checked (`certificate_check.py` does that), and only where that needs no
Lean run (`certificates`).
`tests/roadmap/air-semantics/census.py` counts the records of every committed AIR export
(docs/air-semantics.md §Census).
-/

namespace Air2Lean.Census

open Lean (Json toJson)

/-- Why `Sem` does not cover `f` (a function of `p`): its parameter and result types
(`Sem.kindReason` with the fuel of `Sem.argsOk`), then its instructions, nested bodies included
(`Sem.unsupported`), each as `<constructor>: <reason>`. One entry per occurrence. The
program's environment (`ProgramEnv`) decides over the steps that read it. -/
def semReasons (p : Program) (f : Func) : List String :=
  let all := Certificate.allInsts f.body
  let types : Std.HashMap InstId TyId := all.foldl (fun m i => m.insert i.id i.ty) {}
  let byId : Std.HashMap InstId Inst := all.foldl (fun m i => m.insert i.id i) {}
  let kind (what : String) (t : TyId) : Option String :=
    (Sem.kindReason f (f.types.size + 1) t).map (s!"{what}: {·}")
  f.params.toList.filterMap (kind "parameter") ++ (kind "result" f.ret).toList ++
    all.toList.flatMap fun i =>
      (Sem.unsupported f (Sem.noMemPtr f (byId[·]?) (all.size + 1)) (types[·]?) (Sem.callOk p)
          (p.fnTypeReason f) i p.toProgramEnv).map
        (s!"{i.op.ctorName}: {·}")

/-- How far the certificate generator went for a translation: `built` (the whole file, not
kernel-checked), or `selected` (`Certificate.fragment` only: the proofs of a recursive declaration
group need Lean's compiler metadata of the generated module, which a census does not make). With the
reason of each function that gets no certificate. -/
def certificates (program : Program) (ns : String) (parts : EmitParts)
    (canonFired : Array (String × Array String × Array String)) : String × Array (String × String) :=
  let all (reason : String) := program.funcs.map fun f => (f.name, reason)
  let (p, shapes) := Certificate.carriedInput (Certificate.withBlocks program parts.globalIds) parts.shapes
  let out := (Certificate.fragment p { ns, structNames := parts.structNames } parts.spawn parts.device shapes canonFired).2
  if parts.declGroups.any (·.recursive) then ("selected", out)
  else match Certificate.emit program ns parts "Census"
      (Json.mkObj [("fixpoint_groups", .arr #[])]) canonFired with
    | .ok _ => ("built", out)
    | .error e => ("failed", all s!"the certificate generator fails: {e}")

/-- The report of one accepted translation. `files`: each function's AIR file. `canonFired`: as in
`Certificate.emit`. `device`: the declared device contract. -/
def report (program : Program) (device : Option DeviceContract) (files : Array (String × String)) (ns : String) (parts : EmitParts)
    (canonFired : Array (String × Array String × Array String)) : Json :=
  -- The interpreter's program: with its global blocks, else each pointer to a global has a reason.
  -- An `undefined` pointer reads a word (`Sem.undefPtrProgram`), and its values with undefined parts are carried as
  -- bytes (`Sem.carryProgram`).
  let p := Sem.carryProgram (Sem.undefPtrProgram (match Sem.withGlobals program with
    | .ok s => s.prog
    | .error _ => program))
  -- What the generated code is given: `air2lean_device`, and `[Zig.Os.HasEnv]` where a function reads it. The
  -- coverage asks only whether there is an OS environment, not which.
  let p := { p with device, os := if (envFunctions p.funcs).isEmpty then none else some default }
  let (stage, out) := certificates program ns parts canonFired
  let reasonOf : Std.HashMap String String := .ofList out.toList
  let firedOf : Std.HashMap String (Array String × Array String) := .ofList canonFired.toList
  let fileOf : Std.HashMap String String := .ofList files.toList
  Json.mkObj [("format", .str "air2lean-semantics-census-v1"), ("certificates", .str stage),
    ("functions", .arr (p.funcs.map fun f => Json.mkObj [
      ("name", .str f.name), ("file", toJson fileOf[f.name]?),
      ("outside", toJson (semReasons p f).eraseDups),
      ("certificate", (reasonOf[f.name]?.map Json.str).getD .null),
      ("trusted_canon", toJson ((firedOf[f.name]?.map (·.1)).getD #[]))]))]

end Air2Lean.Census
