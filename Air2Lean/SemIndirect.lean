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

Without an answer (stuck, `fnTypeReason` says why): a type that a model registry opens (`Func.openFnTys`),
whose other functions are the environment's (EXT-05), and a type to which a bound extern call converts a
function pointer (`AbiCall.via`), whose calls convert their arguments.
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

/-- Every function whose address the program has, once. -/
def Program.fnRows (p : Program) : List FnRow :=
  (p.funcs.toList.flatMap fun f => f.globals.toList.filterMap (p.fnRow? f)).eraseDups

/-- Does a bound extern call convert a function pointer to the function type `tn` (`AbiCall.via`)? -/
def Program.converts (p : Program) (tn : String) : Bool :=
  p.funcs.toList.any fun f => f.abiCalls.toList.any (·.via == some tn)

/-- The functions of the type `tn` by their blocks; `none` if one has no block, or if a pointer of the
type can be a function that is called with converted arguments. -/
def Program.fnTable (p : Program) (tn : String) : Option (List (Nat × Option String)) :=
  if p.converts tn then none else
    (p.fnRows.filter (·.1 == tn)).mapM fun (_, name, block) => block.map (·, name)

/-- The function that a call in `f` through the pointer `q`, of the AIR type `ty`, runs. -/
def Program.fnAt (p : Program) (f : Func) (ty : Option TyId) (q : Zig.Ptr) : Zig.Result String :=
  match (ty.bind (fnPtrTyName? f.types)).bind fun tn => (p.fnTable tn).map (tn, ·) with
  | none => ExceptT.mk none
  | some (tn, table) =>
    match (if q.off == 0 then q.block else none).bind (List.lookup · table) with
    | some (some name) => pure name
    | some none => throw .illegal
    | none => if f.openFnTys.contains tn then ExceptT.mk none else throw .illegal

/-- Why a call in `f` through a pointer of the AIR type `ty` has no meaning, or `none`. -/
def Program.fnTypeReason (p : Program) (f : Func) (ty : TyId) : Option String :=
  match fnPtrTyName? f.types ty with
  | none => some "an indirect call of a value that is no function pointer (no such Zig)"
  | some tn =>
    if p.converts tn then
      some "an indirect call of a function type to which an extern call converts a pointer: its arguments are converted (`Func.abiCalls`, not staged)"
    else if f.openFnTys.contains tn then
      some "an indirect call of an open interface: another function than the program's is the environment's (EXT-05, not staged)"
    else match p.fnTable tn with
      | none => some "an indirect call in a program without the blocks of its globals (constants on a cycle; `withGlobals`, not staged)"
      | some table =>
        if table.all fun (_, name) => name.all fun n => (p.lookup n).isSome then none
        else some "an indirect call that can reach a function outside the program (a registry model, stage 6)"

/-! ## The lookup as the generated chain, and its answers -/

/-- The chain of comparisons that the generated call is (`FCtx.lowerCall`): the first row at the block of
`q`, and illegal behaviour for a cut function and for no row. -/
def fnChain : List (Nat × Option String) → Zig.Ptr → Zig.Result String
  | [], _ => throw .illegal
  | (b, name) :: rows, q =>
    if q == ⟨some b, 0⟩ then (match name with | some n => pure n | none => throw .illegal) else fnChain rows q

/-- The rows of a call in `f` through a pointer of the AIR type `ty`, if no function outside the program is
behind one. -/
def Program.fnRowsAt (p : Program) (f : Func) (ty : TyId) : Option (List (Nat × Option String)) :=
  (fnPtrTyName? f.types ty).bind fun tn => if f.openFnTys.contains tn then none else p.fnTable tn

theorem fnChain_eq (rows : List (Nat × Option String)) (q : Zig.Ptr) :
    fnChain rows q = match (if q.off == 0 then q.block else none).bind (List.lookup · rows) with
      | some (some name) => pure name
      | _ => throw .illegal := by
  obtain ⟨b, off⟩ := q
  induction rows with
  | nil => cases b <;> by_cases h : off = 0 <;> simp [fnChain, h]
  | cons r rows ih =>
    obtain ⟨b', name⟩ := r
    simp only [fnChain, ih]
    by_cases ho : off = 0
    · subst ho
      cases b with
      | none => simp
      | some b =>
        by_cases hb : b = b'
        · subst hb; cases name <;> simp
        · have : (b == b') = false := by simpa using hb
          simp [List.lookup_cons, hb, this]
    · simp [ho]

/-- A call through a pointer whose type has the rows `rows` is their chain. -/
theorem Program.fnAt_rows {p : Program} {f : Func} {ty : TyId} {rows : List (Nat × Option String)}
    (h : p.fnRowsAt f ty = some rows) (q : Zig.Ptr) : p.fnAt f (some ty) q = fnChain rows q := by
  unfold Program.fnRowsAt at h
  cases hn : fnPtrTyName? f.types ty with
  | none => simp [hn] at h
  | some tn =>
    simp only [hn, Option.bind_some] at h
    cases ho : f.openFnTys.contains tn with
    | true => simp only [ho, ite_true] at h; cases h
    | false =>
      simp only [ho, Bool.false_eq_true, ite_false] at h
      simp only [fnChain_eq, Program.fnAt, hn, h, Option.bind_some, Option.map_some, ho, Bool.false_eq_true, ite_false]
      cases (if q.off == 0 then q.block else none).bind (List.lookup · rows) with
      | none => rfl
      | some name => cases name <;> rfl

/-- The functions that a call through a pointer in `f` can run: those of every function type that `f` has
a pointer to. -/
def Program.fnTargets (p : Program) (f : Func) : List String :=
  ((List.range f.types.size).flatMap fun t =>
    (((fnPtrTyName? f.types t).bind p.fnTable).getD []).filterMap (·.2)).eraseDups

/-- `fnTargets` holds every answer of the lookup. -/
theorem Program.fnAt_mem {p : Program} {f : Func} {ty : Option TyId} {q : Zig.Ptr} {n : String}
    (h : (p.fnAt f ty q).run = some (.ok n)) : n ∈ p.fnTargets f := by
  unfold Program.fnAt at h
  split at h
  · cases h
  rename_i tn table ht
  obtain ⟨t, rfl⟩ : ∃ t, ty = some t := by cases ty with
    | none => cases ht
    | some t => exact ⟨t, rfl⟩
  simp only [Option.bind_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at ht
  obtain ⟨tn, hn, table, hrows, rfl, rfl⟩ := ht
  split at h
  · rename_i name hl
    cases h
    obtain ⟨b, _, hb⟩ := Option.bind_eq_some_iff.1 hl
    have hmem : (b, some n) ∈ table := by
      obtain ⟨l₁, l₂, h, _⟩ := List.lookup_eq_some_iff.1 hb
      exact h ▸ List.mem_append_right _ (List.mem_cons_self ..)
    have hlt : t < f.types.size := by
      by_cases hs : t < f.types.size
      · exact hs
      · have : f.types[t]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hs)
        simp [fnPtrTyName?, this] at hn
    refine List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨t, List.mem_range.2 hlt, ?_⟩)
    simp only [hn, Option.bind_some, hrows, Option.getD_some]
    exact List.mem_filterMap.2 ⟨_, hmem, rfl⟩
  · cases h
  · split at h <;> cases h

/-- The lookup reads the functions' globals, types, conversions and names only. -/
theorem Program.fnTable_map (p q : Program) (g : Func → Func) (hq : q.funcs = p.funcs.map g)
    (hname : ∀ f, (g f).name = f.name) (hglobals : ∀ f, (g f).globals = f.globals)
    (htypes : ∀ f, (g f).types = f.types) (habi : ∀ f, (g f).abiCalls = f.abiCalls)
    (hio : ∀ f, (g f).ioModel = f.ioModel) : q.fnTable = p.fnTable := by
  have hl (name : String) : (q.lookup name).isNone = (p.lookup name).isNone := by
    simp only [Program.lookup, hq, Array.find?_map, Function.comp_def, hname, Option.isNone_map]
  have hr (f : Func) : q.fnRow? (g f) = p.fnRow? f := by
    funext x; simp only [Program.fnRow?, htypes, hio, hl]
  have hrows : q.fnRows = p.fnRows := by
    simp only [Program.fnRows, hq, Array.toList_map, List.flatMap_map, hglobals, hr]
  have hconv (tn : String) : q.converts tn = p.converts tn := by
    simp only [Program.converts, hq, Array.toList_map, List.any_map, Function.comp_def, habi]
  funext tn
  simp only [Program.fnTable, hrows, hconv]

end Air2Lean
