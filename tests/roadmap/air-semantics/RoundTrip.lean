import Air2Lean.Main
import Air2Lean.Certificate
import Proofs.Asm.AirCert
import Proofs.Atomics.AirCert
import Proofs.Basic.AirCert
import Proofs.Errors.AirCert
import Proofs.Floatconv.AirCert
import Proofs.Floats.AirCert
import Proofs.Iogroup.AirCert
import Proofs.Options.AirCert
import Proofs.Pointers.AirCert
import Proofs.Recursion.AirCert
import Proofs.Slices.AirCert
import Proofs.Threads.AirCert
import Proofs.Variants.AirCert
import Proofs.Vectors.AirCert

/-! The printed `Func` terms of the committed certificates (every one that certifies a function) are
the decoded AIR, with its global blocks and carried values written out as the certificate has them.

`Certificate.printFunc` quotes every constructor and field, including functions outside the
certificate fragment. Compare the complete original program first, then check every selected
name against that program's lookup. The exported program (`rawProgram`) is compared with the AIR files
decoded without a Canon rewrite. Run from the repository root:
`lake env lean tests/roadmap/air-semantics/RoundTrip.lean`.
-/

open Air2Lean Lean Meta

set_option maxRecDepth 8000

/-- `e` over compiled copies, below `pre`, of the certificate's definitions (namespace `ns`), each reference to a
definition `c` being one to `swap c`. A certificate compiles none of its quoted functions, so each is compiled here,
as a definition of its own. -/
partial def compiled (ns pre : Name) (swap : Name → Name) (e : Expr) : MetaM Expr := do
  for c in e.getUsedConstants.map swap do
    if c.getPrefix == ns && !(← getEnv).contains (pre ++ c) then
      let info ← getConstInfoDefn c
      let value ← compiled ns pre swap info.value
      addAndCompile <| .defnDecl { info with name := pre ++ c, value, all := [pre ++ c] }
  return e.replace fun
    | .const c us => if c.getPrefix == ns then some (.const (pre ++ swap c) us) else none
    | _ => none

unsafe def evalProgramUnsafe (name : Name) (pre : Name := `RoundTrip) (swap : Name → Name := id) : MetaM Program := do
  evalExpr Program (.const ``Program []) (← compiled name.getPrefix pre swap (.const name []))

/-- The program that a certificate defines as `name`. -/
@[implemented_by evalProgramUnsafe]
opaque evalProgram (name : Name) (pre : Name := `RoundTrip) (swap : Name → Name := id) : MetaM Program

def bindTable (dir : System.FilePath) (table : Sem.Table) (program : Program) : IO Unit := do
  let entries ← dir.readDir
  let texts ← (entries.filter (·.fileName.endsWith ".json")).mapM (IO.FS.readFile ·.path)
  let (_, texts) := Anon.renumberAllWithNames texts
  let decoded ← texts.mapM fun t => IO.ofExcept (processOne t)
  unless (program.funcs.map (·.name)).toList.eraseDups.length == program.funcs.size &&
      (decoded.map (·.name)).toList.eraseDups.length == decoded.size do
    throw (IO.userError s!"{dir}: duplicate names prevent complete original-program binding")
  unless program.funcs.size == decoded.size do
    throw (IO.userError s!"{dir}: the original program omits or adds AIR functions")
  let source ← program.funcs.mapM fun f => match decoded.find? (·.name == f.name) with
    | some g => pure g
    | none => throw (IO.userError s!"{f.name}: no golden AIR file")
  -- The certificate's program has the blocks of the memory at program start.
  -- Its values with undefined parts are carried as bytes (`Certificate.carriedInput`): that pass is trusted, and
  -- leaves a function without such a value as it is.
  let source ← match Sem.withGlobals { funcs := source, models := program.models } with
    | .ok s => pure (Certificate.carriedInput s.prog #[]).1.funcs
    | .error e => throw (IO.userError s!"{dir}: {e}")
  for f in program.funcs, g in source do
    unless Certificate.printFunc f == Certificate.printFunc g && (Certificate.printFunc g).isSome do
      throw (IO.userError s!"{f.name}: the original program's AIR is not the decoded golden AIR")
  for name in table do
    unless (program.lookup name).isSome do
      throw (IO.userError s!"{name}: certified name is absent from its original program")
  IO.println s!"{dir}: {program.funcs.size} original AIR terms and {table.length} certified names bound"

/-- `raw` is the program of the AIR files, each decoded as exported (`normalizeCanonical`, no rewrite). A function
whose certificate is over values carried as bytes (another type table) has them here too, and no `_raw` theorem. -/
def bindRaw (dir : System.FilePath) (raw : Program) : IO Unit := do
  let entries ← dir.readDir
  let texts ← (entries.filter (·.fileName.endsWith ".json")).mapM (IO.FS.readFile ·.path)
  let (_, texts) := Anon.renumberAllWithNames texts
  let decoded ← texts.mapM fun t => IO.ofExcept (Raw.parseFile t >>= normalizeCanonical)
  unless raw.funcs.size == decoded.size do
    throw (IO.userError s!"{dir}: the exported program omits or adds AIR functions")
  let source ← raw.funcs.mapM fun f => match decoded.find? (·.name == f.name) with
    | some g => pure g
    | none => throw (IO.userError s!"{f.name}: no golden AIR file")
  let source ← match Sem.withGlobals { funcs := source, models := raw.models } with
    | .ok s =>
      let carried := (Certificate.carriedInput s.prog #[]).1.funcs
      pure <| ((s.prog.funcs.zip carried).zip raw.funcs).map fun ((g, c), f) =>
        if f.types.size == g.types.size then g else c
    | .error e => throw (IO.userError s!"{dir}: {e}")
  for f in raw.funcs, g in source do
    unless Certificate.printFunc f == Certificate.printFunc g && (Certificate.printFunc g).isSome do
      throw (IO.userError s!"{f.name}: the exported program's AIR is not the golden AIR before the rewrites")
  IO.println s!"{dir}: {raw.funcs.size} exported AIR terms bound"

def checkTable (dir : System.FilePath) (table : Sem.Table) (name : Name) : MetaM Unit := do
  bindTable dir table (← evalProgram name)

def checkRaw (dir : System.FilePath) (name : Name) : MetaM Unit := do
  bindRaw dir (← evalProgram name)

/-- The functions of a certificate name the definitions of their equal types and layouts (`Reify.quote`): `bindTable`
sees through them, so it rejects the program in which one layout stands for another. -/
def rejectOtherLayout (dir : System.FilePath) (name : Name) : MetaM Unit := do
  let env ← getEnv
  let shared := (Array.range 1000).map fun k => name.getPrefix ++ .mkSimple s!"shared_{k}"
  let layouts := shared.filter fun c => (env.find? c).any (·.type.isConstOf ``Layout)
  let #[a, b] := layouts.extract 0 2 | throwError "{name}: no two shared layouts"
  let program ← evalProgram name `OtherLayout fun c => if c == a then b else c
  let rejected ← try bindTable dir [] program; pure "" catch e => e.toMessageData.toString
  unless rejected.endsWith "the original program's AIR is not the decoded golden AIR" do
    throwError "{name}: with another shared layout: {rejected}"
  IO.println s!"{dir}: another shared layout rejected"

#eval checkTable "tests/golden/asm/air" Asm.AirCert.table ``Asm.AirCert.program
#eval checkTable "tests/golden/atomics/air" Atomics.AirCert.table ``Atomics.AirCert.program
#eval checkTable "tests/golden/atomics/air" Atomics.AirCert.concTable ``Atomics.AirCert.program
#eval checkTable "tests/golden/basic/air" Basic.AirCert.table ``Basic.AirCert.program
#eval checkTable "tests/golden/basic/air" Basic.AirCert.views ``Basic.AirCert.program
#eval checkTable "tests/golden/errors/air" Errors.AirCert.table ``Errors.AirCert.program
#eval checkTable "tests/golden/errors/air" Errors.AirCert.views ``Errors.AirCert.program
#eval checkTable "tests/golden/floatconv/air" Floatconv.AirCert.table ``Floatconv.AirCert.program
#eval checkTable "tests/golden/floats/air" Floats.AirCert.table ``Floats.AirCert.program
#eval checkTable "tests/golden/floats/air" Floats.AirCert.views ``Floats.AirCert.program
#eval checkTable "tests/golden/iogroup/air" Iogroup.AirCert.table ``Iogroup.AirCert.program
#eval checkTable "tests/golden/iogroup/air" Iogroup.AirCert.concTable ``Iogroup.AirCert.program
#eval checkTable "tests/golden/options/air" Options.AirCert.views ``Options.AirCert.program
#eval checkTable "tests/golden/pointers/air" Pointers.AirCert.table ``Pointers.AirCert.program
#eval checkTable "tests/golden/recursion/air" Recursion.AirCert.table ``Recursion.AirCert.program
#eval checkTable "tests/golden/0.17.1/slices/air" Slices.AirCert.table ``Slices.AirCert.program
#eval checkTable "tests/golden/0.17.1/slices/air" Slices.AirCert.views ``Slices.AirCert.program
#eval checkTable "tests/golden/threads/air" Threads.AirCert.table ``Threads.AirCert.program
#eval checkTable "tests/golden/threads/air" Threads.AirCert.concTable ``Threads.AirCert.program
#eval checkTable "tests/golden/variants/air" Variants.AirCert.table ``Variants.AirCert.program
#eval checkTable "tests/golden/variants/air" Variants.AirCert.views ``Variants.AirCert.program
#eval checkTable "tests/golden/vectors/air" Vectors.AirCert.table ``Vectors.AirCert.program

#eval checkRaw "tests/golden/asm/air" ``Asm.AirCert.rawProgram
#eval checkRaw "tests/golden/atomics/air" ``Atomics.AirCert.rawProgram
#eval checkRaw "tests/golden/basic/air" ``Basic.AirCert.rawProgram
#eval checkRaw "tests/golden/errors/air" ``Errors.AirCert.rawProgram
#eval checkRaw "tests/golden/floatconv/air" ``Floatconv.AirCert.rawProgram
#eval checkRaw "tests/golden/floats/air" ``Floats.AirCert.rawProgram
#eval checkRaw "tests/golden/iogroup/air" ``Iogroup.AirCert.rawProgram
#eval checkRaw "tests/golden/options/air" ``Options.AirCert.rawProgram
#eval checkRaw "tests/golden/pointers/air" ``Pointers.AirCert.rawProgram
#eval checkRaw "tests/golden/recursion/air" ``Recursion.AirCert.rawProgram
#eval checkRaw "tests/golden/0.17.1/slices/air" ``Slices.AirCert.rawProgram
#eval checkRaw "tests/golden/threads/air" ``Threads.AirCert.rawProgram
#eval checkRaw "tests/golden/variants/air" ``Variants.AirCert.rawProgram
#eval checkRaw "tests/golden/vectors/air" ``Vectors.AirCert.rawProgram
#eval rejectOtherLayout "tests/golden/basic/air" ``Basic.AirCert.program
