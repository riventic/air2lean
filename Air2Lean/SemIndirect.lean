import ZigLean.Mem
import Air2Lean.Program

/-!
# Calls through a function pointer: which function an address is

The AIR semantics (`Sem.callPtr`) gives a call through a pointer value the meaning of a direct call of
the function whose address the pointer is, wherever the pointer comes from: a parameter, a load, a
vtable's field, a constant. This module is the lookup, from the program alone:

* the address of a function is byte 0 of the block of its global (`Global.block`, `Sem.withGlobals`),
  so the functions that a pointer can be are the initial values of the program's globals (`fnRows`);
* a call through a pointer to the function type `tn` reaches the functions of that type only
  (`fnTable`). An address that is none of them (a function of another signature, data, a function's
  block at another offset, no block) is illegal behaviour, as the last arm of the generated chain is
  (`FCtx.lowerCall`), and so is a function that the export cut at the `std.Io` interface
  (`ioCutFunctions`).

A pointer that a bound extern call converted keeps the function's address, so a function is also behind the
pointers of each type to which one converts it (`AbiCall.via`, as in `fnRefs`); the call then converts its
arguments (`Sem.callFn`).

A type that a model registry opens (`Func.openFnTys`, docs/interfaces.md) has other functions too, the
environment's: at any other address the answer is `Callee.env`, and the call is one of the environment's
functions at this pointer (`Sem.Environment`, EXT-05).
-/

namespace Air2Lean

/-- One function whose address the program has: its function type, its name (`none`: a function that the
export cut at the `std.Io` interface, so a call of it is illegal), and its block (`none` in a program
without the blocks of its globals, `Sem.withGlobals`). -/
abbrev FnRow := String × Option String × Option Nat

/-- The row of the global `g` of `f`, if it is a function. -/
def Program.fnRow? (p : Program) (f : Func) (g : Global) : Option FnRow :=
  match g.init, f.types[g.ty]? with
  | some (.func name ..), some (.other tn) =>
    some (tn, if f.ioModel == .translated && (p.lookup name).isNone then none else some name, g.block)
  | _, _ => none

/-- The conversions of the calls of `name` in `f`, if any: direct ones, or (`via`) through a pointer of that
function type. -/
def Func.abiCall? (f : Func) (name : String) (via : Option String) : Option AbiCall :=
  AbiCall.of? f.abiCalls name via

/-- The function type of a call in `f` through a pointer of the AIR type `ty`. -/
def Func.viaTy? (f : Func) (ty : Option TyId) : Option String := ty.bind (fnPtrTyName? f.types)

/-- The row of the calls `c` through a converted pointer: `c.callee` under the type `via`, at its block
among the rows `taken`. -/
def AbiCall.fnRow? (taken : List FnRow) (c : AbiCall) : Option FnRow :=
  c.via.map fun tn => (tn, some c.callee, (taken.find? (·.2.1 == some c.callee)).bind (·.2.2))

/-- Every function whose address the program has, once: under its own type, and then under each type to
which a bound extern call converts a pointer to it. -/
def Program.fnRows (p : Program) : List FnRow :=
  let taken := p.funcs.toList.flatMap fun f => f.globals.toList.filterMap (p.fnRow? f)
  (taken ++ p.funcs.toList.flatMap fun f => f.abiCalls.toList.filterMap (·.fnRow? taken)).eraseDups

/-- The functions of the type `tn` by their blocks; `none` if one has no block. -/
def Program.fnTable (p : Program) (tn : String) : Option (List (Nat × Option String)) :=
  (p.fnRows.filter (·.1 == tn)).mapM fun (_, name, block) => block.map (·, name)

/-- What a call through a pointer runs: a function of the program, or the function that the environment has at
the pointer, of the open type `tn`. -/
inductive Callee where
  | fn (name : String)
  | env (tn : String)
  deriving DecidableEq, Repr

/-- The name by which a call oracle knows the callee: an open type stands for the environment's functions. -/
def Callee.name : Callee → String
  | .fn name => name
  | .env tn => tn

/-- `tn` names the calls of the environment: a function type that the registry opens. It is no name of a
function or of a registry model, so an oracle cannot take one for the other. -/
def Program.isOpen (p : Program) (tn : String) : Bool :=
  p.funcs.any (·.openFnTys.contains tn) && (p.lookup tn).isNone && !p.isModel tn

/-- The result type of the calls of the open type `tn`, with the function whose type table it is of: the
program's first call through a pointer of the type, as `Ext`'s field has it (`Emit.emitExt`). -/
def Program.openRet? (p : Program) (tn : String) : Option (Func × TyId) :=
  p.funcs.findSome? fun f => f.allInsts.findSome? fun i => match i.op with
    | .call v _ => if f.calleeValFnTy? v == some tn then some (f, i.ty) else none
    | _ => none

/-- What a call in `f` through the pointer `q`, of the AIR type `ty`, runs. -/
def Program.fnAt (p : Program) (f : Func) (ty : Option TyId) (q : Zig.Ptr) : Zig.Result Callee :=
  match (ty.bind (fnPtrTyName? f.types)).bind fun tn => (p.fnTable tn).map (tn, ·) with
  | none => ExceptT.mk none
  | some (tn, table) =>
    match (if q.off == 0 then q.block else none).bind (List.lookup · table) with
    | some (some name) => pure (.fn name)
    | some none => throw .illegal
    | none =>
      if f.openFnTys.contains tn then if p.isOpen tn then pure (.env tn) else ExceptT.mk none
      else throw .illegal

/-- Does a parameter or the result of `f` carry its value as bytes (`Sem.carriedTy?`)? -/
def Func.carries (f : Func) : Bool := (f.params.push f.ret).any (f.types.size < ·)

/-- Is a registry model behind a pointer to the function type `tn` in a function of the translated `std.Io`, where
`fnRow?` takes every name without a body for a function that the export cut? -/
def Program.cutsModel (p : Program) (tn : String) : Bool :=
  p.funcs.any fun f => f.ioModel == .translated && f.globals.any fun g => match g.init, f.types[g.ty]? with
    | some (.func name ..), some (.other t) => t == tn && p.isModel name
    | _, _ => false

/-- Why a call that can run each of `names` has no meaning, or `none`. A registry model takes and gives values, and
one call has one form of each argument. -/
def Program.targetsReason (p : Program) (names : List String) : Option String :=
  let models := names.filter p.isModel
  if names.any fun n => (p.lookup n).isNone && !p.isModel n then
    some "an indirect call that can reach a function outside the program"
  else if models.any fun n => (p.callRet? n).isNone then
    some "an indirect call that can reach a registry model without a direct call and without a result type in the export (`fn_types` has none for the calling convention `auto`, or no type table has the type whole)"
  else if !models.isEmpty && names.any fun n => (p.lookup n).any (·.carries) then
    some "an indirect call that can reach a registry model and a function that carries a value as bytes"
  else none

/-- Why a call in `f` through a pointer of the AIR type `ty` has no meaning, or `none`. -/
def Program.fnTypeReason (p : Program) (f : Func) (ty : TyId) : Option String :=
  match fnPtrTyName? f.types ty with
  | none => some "an indirect call of a value that is no function pointer (no such Zig)"
  | some tn =>
    if f.openFnTys.contains tn && !p.isOpen tn then
      some "an indirect call of an open interface whose function type is a function's name (no such Zig)"
    else match p.fnTable tn with
      | none => some "an indirect call in a program without the blocks of its globals (constants on a cycle; `withGlobals`, not staged)"
      | some table =>
        if p.cutsModel tn then
          some "an indirect call that can reach a registry model in a program of the translated `std.Io` (the lookup takes the model for a cut function)"
        else p.targetsReason (table.filterMap (·.2))

/-- What a body reads of the program besides its tick policy: the functions by type and block, the open
types, and the program's environment. -/
def Program.fnLookup (p : Program) :
    (String → Option (List (Nat × Option String))) × (String → Bool) × ProgramEnv :=
  (p.fnTable, p.isOpen, p.toProgramEnv)

/-- The table reads the functions' globals, types, conversions and names only. -/
theorem Program.fnTable_map (p q : Program) (g : Func → Func) (hq : q.funcs = p.funcs.map g)
    (hname : ∀ f, (g f).name = f.name) (hglobals : ∀ f, (g f).globals = f.globals)
    (htypes : ∀ f, (g f).types = f.types) (habi : ∀ f, (g f).abiCalls = f.abiCalls)
    (hio : ∀ f, (g f).ioModel = f.ioModel) : q.fnTable = p.fnTable := by
  have hl (name : String) : (q.lookup name).isNone = (p.lookup name).isNone := by
    simp only [Program.lookup, hq, Array.find?_map, Function.comp_def, hname, Option.isNone_map]
  have hr (f : Func) : q.fnRow? (g f) = p.fnRow? f := by
    funext x; simp only [Program.fnRow?, htypes, hio, hl]
  have hrows : q.fnRows = p.fnRows := by
    simp only [Program.fnRows, hq, Array.toList_map, List.flatMap_map, hglobals, hr, habi]
  funext tn
  simp only [Program.fnTable, hrows]

/-- The open types are read from the functions' open types and names, and the models. -/
theorem Program.isOpen_map (p q : Program) (g : Func → Func) (hq : q.funcs = p.funcs.map g)
    (hmodels : q.models = p.models) (hname : ∀ f, (g f).name = f.name)
    (hopen : ∀ f, (g f).openFnTys = f.openFnTys) : q.isOpen = p.isOpen := by
  funext tn
  have hl : (q.lookup tn).isNone = (p.lookup tn).isNone := by
    simp only [Program.lookup, hq, Array.find?_map, Function.comp_def, hname, Option.isNone_map]
  simp only [Program.isOpen, Program.isModel, Program.modelNames, hmodels, hl, hq, Array.any_map,
    Function.comp_def, hopen]

/-- The lookup reads the functions' globals, types, conversions, open types and names, the models, and the
program's environment. -/
theorem Program.fnLookup_map (p q : Program) (g : Func → Func) (hq : q.funcs = p.funcs.map g)
    (hmodels : q.models = p.models) (hgiven : q.toProgramEnv = p.toProgramEnv)
    (hname : ∀ f, (g f).name = f.name) (hglobals : ∀ f, (g f).globals = f.globals)
    (htypes : ∀ f, (g f).types = f.types) (habi : ∀ f, (g f).abiCalls = f.abiCalls)
    (hio : ∀ f, (g f).ioModel = f.ioModel) (hopen : ∀ f, (g f).openFnTys = f.openFnTys) :
    q.fnLookup = p.fnLookup :=
  Prod.ext (Program.fnTable_map p q g hq hname hglobals htypes habi hio)
    (Prod.ext (Program.isOpen_map p q g hq hmodels hname hopen) hgiven)

end Air2Lean
