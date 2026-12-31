import Air2Lean.PolicyNames
import Air2Lean.Sem
import Air2Lean.SemTargets

/-!
# Certificates of calls through a function pointer

The generated call compares the pointer with the address of each function of its type, in the order of the
program's table, and ends in `throw .illegal`, or for an open type in the call of the environment's function
(`FCtx.lowerCall`). `Sem.callPtr` asks the program which
function the address is (`Program.fnAt`). The two meet in one generic theorem, `Program.fnAt_rows`: the
lookup is the chain of the table's rows. A certificate states its instance once per function and type of a
callee (`indirectFacts`); each arm is then a direct call, which the
call oracle of the certificate answers as every other call. The table of a type is a fact about the whole program:
the certificate evaluates it once per type (`tableFacts`), and a function only reads its own types.

The table of `Program.fnTargets` bounds what a call through a pointer can reach, so the certified functions
are closed under those calls too (`Sem.callsIn`).
-/

namespace Air2Lean

/-! ### The alignment of a pointer to a function

`ptrAlign?` tells a pointer to a function by the name of its type (`isFnTy`), a test on a string that `simp` does not
evaluate. A certificate gives the function pointers of a type table as numbers, which the kernel checks once. -/

/-- `a` for a type in `ts`. -/
def alignIn (a : Option Nat) : List TyId → TyId → Option Nat
  | [], _ => none
  | x :: ts, t => if t = x then a else alignIn a ts t

/-- `ptrAlign?` where `ts` are the pointers to functions. -/
def ptrAlignIn (layouts : Array Layout) (arch : String) (ts : List TyId) (t : TyId) : Option Nat :=
  match (layouts[t]?).bind (·.ptrAlign) with
  | some a => some a
  | none => alignIn (fnAlign? arch) ts t

/-- `ts` are the pointers to functions of `types`. -/
def fnPtrsAre (types : Array Ty) (ts : List TyId) : Bool :=
  ts.all (· < types.size) && (List.range types.size).all fun t => (fnPtrTyName? types t).isSome == ts.contains t

theorem alignIn_eq (a : Option Nat) (ts : List TyId) (t : TyId) :
    alignIn a ts t = if ts.contains t then a else none := by
  induction ts with
  | nil => rfl
  | cons x ts ih =>
    unfold alignIn
    by_cases h : t = x
    · subst h; simp
    · simp [h, ih]

theorem ptrAlign?_table {types : Array Ty} {layouts : Array Layout} {arch : String} {ts : List TyId}
    (h : fnPtrsAre types ts = true) (t : TyId) :
    ptrAlign? types layouts arch t = ptrAlignIn layouts arch ts t := by
  have ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp h
  have same : (fnPtrTyName? types t).isSome = ts.contains t := by
    by_cases lt : t < types.size
    · exact eq_of_beq (List.all_eq_true.mp ht t (List.mem_range.mpr lt))
    · have none' : types[t]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt lt)
      have out : ts.contains t = false := by
        cases hc : ts.contains t with
        | false => rfl
        | true => exact absurd (of_decide_eq_true (List.all_eq_true.mp hs t (List.contains_iff_mem.mp hc))) lt
      rw [out]; simp [fnPtrTyName?, none']
  unfold ptrAlign? ptrAlignIn
  cases (layouts[t]?).bind (·.ptrAlign) with
  | some a => rfl
  | none => simp only [alignIn_eq, same]

/-- What a call through a pointer to the type `tn` can run: nothing if `tn` is no function type. `opens`: the program's
open types (`Func.openFnTys`). -/
def reachOf (p : Program) (opens : Array String) (tn : String) : List String :=
  if isFnTy (.other tn) then
    ((p.fnTable tn).getD []).filterMap (·.2) ++ if opens.contains tn then [tn] else []
  else []

theorem reachOf_fn {p : Program} {opens : Array String} {tn : String} {table : Option (List (Nat × Option String))}
    (hf : Eval.startsWith (Eval.bytes "fn (") (Eval.bytes tn) = true) (ht : p.fnTable tn = table) {b : Bool}
    (ho : opens.any (Eval.sameText tn ·) = b) :
    reachOf p opens tn = (table.getD []).filterMap (·.2) ++ if b then [tn] else [] := by
  have hc : opens.contains tn = b := by
    rw [← ho, ← Array.any_beq]
    congr 1; funext y; exact Eval.text_eq ..
  rw [reachOf, isFnTy, Eval.startsWith_eq, ite_eq_left hf, ht, hc]

theorem reachOf_other {p : Program} {opens : Array String} {tn : String}
    (hf : Eval.startsWith (Eval.bytes "fn (") (Eval.bytes tn) = false) : reachOf p opens tn = [] := by
  rw [reachOf, isFnTy, Eval.startsWith_eq, hf]; rfl

/-- Types with what they reach. -/
abbrev Reaches (p : Program) (opens : Array String) :=
  { rows : List (String × List String) // ∀ x ∈ rows, reachOf p opens x.1 = x.2 }

def Reaches.nil {p : Program} {opens : Array String} : Reaches p opens := ⟨[], nofun⟩

/-- `rows` after one more type. -/
def Reaches.cons {p : Program} {opens : Array String} {tn : String} {names : List String} (h : reachOf p opens tn = names)
    (rows : Reaches p opens) : Reaches p opens :=
  ⟨(tn, names) :: rows.1, fun
    | _, .head _ => h
    | x, .tail _ hx => rows.2 x hx⟩

/-- The names of the types behind the pointers of a type table that are written as `other`, the function types among
them. -/
def pointeeNames (types : Array Ty) : List String :=
  (List.range types.size).filterMap fun (t : Nat) => match types[t]? with
    | some (.ptr _ _ c) => match types[c]? with
      | some (.other tn) => some tn
      | _ => none
    | _ => none

/-- `Program.fnTargets` from the types' own facts. The kernel compares the names of `hn` as literals: it needs about
100 KB for each character of a literal that it reads as bytes, and a type table has the 20,000 characters of
`std.Io.VTable`. -/
theorem Program.fnTargets_of {p : Program} {opens : Array String} (rows : Reaches p opens) {f : Func} {names : List String}
    (ho : f.openFnTys = opens) (hn : pointeeNames f.types = rows.1.map (·.1))
    (h : (rows.1.flatMap (·.2)).eraseDups = names) : p.fnTargets f = names := by
  have flat : ∀ types : List TyId, (types.flatMap fun t => match fnPtrTyName? f.types t with
        | some tn => ((p.fnTable tn).getD []).filterMap (·.2) ++ if f.openFnTys.contains tn then [tn] else []
        | none => []) =
      (types.filterMap fun (t : Nat) => match f.types[t]? with
        | some (.ptr _ _ c) => match f.types[c]? with
          | some (.other tn) => some tn
          | _ => none
        | _ => none).flatMap (reachOf p opens) := by
    intro types
    induction types with
    | nil => rfl
    | cons t types ih =>
      rw [List.flatMap_cons, ih, List.filterMap_cons]
      unfold fnPtrTyName?
      generalize f.types[t]? = t
      rcases t with _ | t
      · rfl
      cases t with
      | ptr _ _ c =>
        dsimp only [Option.bind_eq_bind, Option.bind_some]
        generalize f.types[c]? = t
        rcases t with _ | t
        · rfl
        cases t with
        | other tn =>
          rw [List.flatMap_cons, reachOf, ← ho]
          by_cases hf : isFnTy (.other tn) <;> simp [hf]
        | _ => rfl
      | _ => rfl
  have rowsOf : ∀ l : List (String × List String), (∀ x ∈ l, reachOf p opens x.1 = x.2) →
      (l.map (·.1)).flatMap (reachOf p opens) = l.flatMap (·.2) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, hl x (.head _), ih fun y hy => hl y (.tail _ hy)]
  rw [← h, ← rowsOf rows.1 rows.2, ← hn]
  exact congrArg List.eraseDups (flat _)

/-- The rows of a call through a pointer of the type `tn`. -/
theorem Program.fnRowsAt_of {p : Program} {f : Func} {ty : TyId} {tn : String} {rows : List (Nat × Option String)}
    {last : Option String} (hn : fnPtrTyName? f.types ty = some tn) (ht : p.fnTable tn = some rows)
    (hl : p.fnLast? f tn = some last) : p.fnRowsAt f ty = some (rows, last) := by
  simp only [Program.fnRowsAt, hn, ht, hl, Option.bind_some]; rfl

theorem Program.fnLast_open {p : Program} {f : Func} {tn : String} (h : f.openFnTys.contains tn = true)
    (ho : p.isOpen tn = true) : p.fnLast? f tn = some (some tn) := by
  rw [Program.fnLast?, ite_eq_left h, ite_eq_left ho]

theorem Program.fnLast_closed {p : Program} {f : Func} {tn : String} (h : f.openFnTys.contains tn = false) :
    p.fnLast? f tn = some none := by
  rw [Program.fnLast?, ite_eq_right (Bool.eq_false_iff.mp h)]

end Air2Lean

namespace Air2Lean.Certificate

/-- The types of the pointers that `f` calls, each once, with the first call's instruction. -/
def indirectTys (f : Func) : List (InstId × TyId) :=
  (f.allInsts.toList.filterMap fun i => match i.op with
    | .call (.func ..) _ => none
    | .call (.inst k) _ => (f.allInsts.find? (·.id == k)).map fun j => (i.id, j.ty)
    | .call v _ => v.constTy?.map (i.id, ·)
    | _ => none).foldl (init := []) fun acc p => if acc.any (·.2 == p.2) then acc else acc ++ [p]

/-- Does `f` call through a function pointer? -/
def callsIndirect (f : Func) : Bool := f.allInsts.any fun i => match i.op with
  | .call (.func ..) _ => false
  | .call .. => true
  | _ => false

/-- The functions that the calls through a pointer in `f` can run (`Sem.callsIn`). -/
def indirectTargets (program : Program) (f : Func) : Array String :=
  if callsIndirect f then (program.fnTargets f).toArray else #[]

/-- Which parameters of `f` and is its result carried as bytes (`Sem.carriedTy?`)? -/
def carriedSig (f : Func) : Array Bool := (f.params.push f.ret).map fun t => (Sem.carriedTy? f t).isSome

/-- Why a call through a pointer in `f` has no certificate rule: it has no meaning (`Program.fnTypeReason`), or it
reaches functions of which only some take or return bytes, where the generated call converts per function. The
environment's functions of an open type take and return values. -/
def indirectReason (program : Program) (f : Func) : Except String Unit :=
  (indirectTys f).forM fun (id, t) => do
    if let some why := program.fnTypeReason f t then throw s!"inst {id}: {why}"
    let (rows, last) := (program.fnRowsAt f t).getD ([], none)
    let sigs := (rows.filterMap (·.2)).filterMap fun n => (program.funcs.find? (·.name == n)).map carriedSig
    if sigs.any (· != sigs.headD #[]) || (last.isSome && sigs.any (·.contains true)) then
      throw s!"inst {id}: a call through a pointer of functions of which only some carry a value as bytes"

/-- The names of `pointeeNames` in the functions of `funcs` that call through a pointer, each once. -/
private def pointerTys (funcs : Array Func) : List String :=
  ((funcs.filter callsIndirect).toList.flatMap fun f => pointeeNames f.types).eraseDups

private def printRows (rows : List (Nat × Option String)) : String :=
  let row (r : Nat × Option String) := s!"({r.1}, {match r.2 with | some n => s!"some {n.quote}" | none => "none"})"
  s!"[{", ".intercalate (rows.map row)}]"

/-- What the calls through a pointer in `funcs` read of the whole program: the table of each function type, that the
environment has functions of it, and what a call through a pointer of each type can run. A theorem for each: the memory
that the kernel needs for the characters of a name ends with it. -/
def tableFacts (program : Program) (funcs : Array Func) : Array String := Id.run do
  let tys := pointerTys funcs
  if tys.isEmpty then return #[]
  let opens := ((program.funcs[0]?).map (·.openFnTys)).getD #[]
  let mut out := #["/-- The open types of the program. -/",
    s!"def fnOpens : Array String := #[{", ".intercalate (opens.toList.map String.quote)}]"]
  for (tn, k) in tys.zipIdx do
    let proof ← if isFnTy (.other tn) then do
        out := out.push s!"theorem fnTable_{k} : program.fnTable {tn.quote} = {match program.fnTable tn with
          | some rows => s!"some {printRows rows}" | none => "none"} := by decide +kernel"
        if program.isOpen tn then out := out.push s!"theorem fnOpen_{k} : program.isOpen {tn.quote} = true := by decide +kernel"
        pure s!"reachOf_fn (by decide +kernel) fnTable_{k} (b := {opens.contains tn}) (by decide +kernel)"
      else pure "reachOf_other (by decide +kernel)"
    out := out.push s!"theorem fnReach_{k} : _root_.Air2Lean.reachOf program fnOpens {tn.quote} = [{", ".intercalate
      ((reachOf program opens tn).map String.quote)}] :=\n  _root_.Air2Lean.{proof}"
  return out.push ""

/-- Per type of a called pointer, the lookup as the chain that the generated code is; and the functions that
the calls can run, by the facts of `tableFacts program funcs`. `air`: the AIR of `f` in the certificate. -/
def indirectFacts (program : Program) (funcs : Array Func) (f : Func) (air : String) : Array String := Id.run do
  unless callsIndirect f do return #[]
  let mut out := #[]
  let mut names := []
  let tys := pointerTys funcs
  for (_, t) in indirectTys f do
    let some (rows, last) := program.fnRowsAt f t | continue
    let some k := (fnPtrTyName? f.types t).bind fun tn => tys.findIdx? (· == tn) | continue
    let arms := rows.map fun (b, name) =>
      s!"if q == (⟨some {b}, 0⟩ : Zig.Ptr) then {match name with | some n => s!"pure (_root_.Air2Lean.Callee.fn {n.quote})" | none => "throw .illegal"} else "
    names := names ++ [s!"{air}_fn{t}"]
    out := out ++ #[s!"/-- The function behind a pointer of the type {t} of `{f.name}`. -/",
      s!"theorem {air}_fn{t} (q : Zig.Ptr) : program.fnAt {air} (some {t}) q =",
      s!"    ({String.join arms}{match last with
        | some tn => s!"pure (_root_.Air2Lean.Callee.env {tn.quote})" | none => "throw .illegal"}) :=",
      s!"  _root_.Air2Lean.Program.fnAt_rows (rows := {printRows rows}) (last := {match last with
        | some tn => s!"some {tn.quote}" | none => "none"})",
      s!"    (_root_.Air2Lean.Program.fnRowsAt_of (by decide +kernel) fnTable_{k} {if last.isSome
        then s!"(_root_.Air2Lean.Program.fnLast_open (by decide +kernel) fnOpen_{k})"
        else "(_root_.Air2Lean.Program.fnLast_closed (by decide +kernel))"}) q"]
  let targets := (program.fnTargets f).map String.quote
  let rows := (pointeeNames f.types).foldr (fun tn rest => s!"(.cons fnReach_{(tys.findIdx? (· == tn)).getD 0} {rest})") ".nil"
  -- `↓`: before `simp` opens the function (`Certificate.localFacts`).
  return out ++ #[s!"set_option maxRecDepth 100000 in\ntheorem {air}_targets : program.fnTargets {air} = [{", ".intercalate targets}] :=",
    s!"  _root_.Air2Lean.Program.fnTargets_of (opens := fnOpens) {rows} rfl rfl (by decide +kernel)",
    s!"attribute [local air_sem ↓] {air}_targets", s!"attribute [local air_sem] {" ".intercalate names}", ""]

/-- Does a cast in `f` make or take a pointer to a function without `align`? -/
def castsFnPtr (f : Func) : Bool :=
  let insts := f.allInsts.toList
  let tyOf (r : InstId) : Option TyId := (insts.find? (·.id == r)).map (·.ty)
  let bare (t : TyId) : Bool := (fnPtrTyName? f.types t).isSome && (Sem.ptrAlignOf f t).isNone
  insts.any fun i => match i.op with
    | .bitcast _ a => bare i.ty || (Sem.valTy tyOf a).any bare
    | _ => false

/-- The alignments that the pointer types of `f` assert (`ptrAlign?_table`), if a cast in it reads one of a
function. `air`: the AIR of `f` in the certificate. -/
def fnAlignFacts (f : Func) (air : String) : Array String :=
  if !castsFnPtr f then #[] else
    let ts := (List.range f.types.size).filter fun t => (fnPtrTyName? f.types t).isSome
    #[s!"theorem {air}_ptrAlign (t : Nat) : ptrAlign? {air}.types {air}.layouts {air}.dialect.arch t =",
      s!"    ptrAlignIn {air}.layouts {air}.dialect.arch {ts} t := ptrAlign?_table (by decide +kernel) t",
      -- `↓`: before `simp` opens the function (`Certificate.localFacts`).
      s!"attribute [local air_sem ↓] {air}_ptrAlign", ""]

end Air2Lean.Certificate

/-! The step of a call through a pointer and of a cast to one, for the certificates' simp set. -/
attribute [air_sem] Air2Lean.Sem.callPtr Air2Lean.Sem.Value.asPtr Air2Lean.ptrAlignIn Air2Lean.alignIn
