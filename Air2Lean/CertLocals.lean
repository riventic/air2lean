import Air2Lean.Air.Effects
import Air2Lean.Sem

/-!
# Which register locals a certificate has a rule for

A register local is a cell of the interpreter's frame, which its `alloc` clears, and a field of the generated
state, which keeps its last value. Before its `alloc` runs nobody reads the cell, so a certificate starts from the
default of the field (`Renumber.execFunc_selectors`). In between, from the `alloc` until all of the local is set,
the local is *open*: the cell has no value, or one with undefined parts, and the field has another one.

`LocalFlow.walk` follows the open locals through a body, nested bodies included. The one invariant, for a local at any
place: nothing reads an open local, and none is open where a loop is entered, repeated or left, since the lemmas of
a loop relate every cell to its field there. Two branches that join leave open what one of them does.
-/

namespace Air2Lean.Certificate

/-- The operands of an instruction (not its nested bodies or debug information): the classifier's
value and place operands (`Op.effects`), which covers every constructor. -/
def opVals (op : Op) : List Val := (op.effects.values ++ op.effects.places).toList

def instIdsOf (vs : List Val) : List InstId := vs.filterMap fun | .inst k => some k | _ => none

/-- Is every part of a local of the type `t` set, once the parts `set` are? The part `path` is, of the
type `t`. The fuel bounds the nesting of the fields. -/
def allSet (f : Func) (set : List (List Nat)) : Nat → List Nat → TyId → Bool
  | 0, _, _ => false
  | n + 1, path, t => set.contains path || match Sem.cellFields? f t with
    | some cs => cs.size > 0 && (cs.mapIdx fun k c => allSet f set n (path ++ [k]) c).all id
    | none => false

/-- The open register locals, each with the parts that are set. -/
abbrev OpenLocals := List (InstId × List (List Nat))

/-- Open after either of two branches: a part is set if both set it. -/
def OpenLocals.join (xs ys : OpenLocals) : OpenLocals :=
  xs.map (fun (a, set) => (a, match ys.lookup a with | some set' => set.filter set'.contains | none => set)) ++
    ys.filter fun (a, _) => (xs.lookup a).isNone

/-- `join` with the end of a body that no run reaches (`none`). -/
def joinEnds : Option OpenLocals → Option OpenLocals → Option OpenLocals
  | none, y => y
  | x, none => x
  | some x, some y => some (x.join y)

/-- The register locals of `f` as the walk needs them. -/
structure LocalFlow where
  f : Func
  /-- Each register local with the type of its content. -/
  regs : Std.HashMap InstId TyId
  /-- Each pointer to a register local or to a part of one, with the local and the part. -/
  parts : Std.HashMap InstId (InstId × List Nat)

/-- Where the walk is: the blocks inside the innermost loop, if there is one. -/
structure LocalScope where
  inLoop : Bool := false
  blocks : List InstId := []

namespace LocalFlow

/-- No local is open. -/
def closed (o : OpenLocals) (why : String) : Except String Unit :=
  match o with
  | [] => pure ()
  | (a, _) :: _ => throw s!"inst {a}: a register local {why}"

def early {α : Type} (a : InstId) : Except String α := throw s!"inst {a}: a register local read before it is set"

/-- None of the operands `vs` is an address in an open local. -/
def reads (c : LocalFlow) (o : OpenLocals) (vs : List Val) : Except String Unit :=
  (instIdsOf vs).forM fun b => match c.parts[b]? with
    | some (a, _) => if (o.lookup a).isSome then early a else pure ()
    | none => pure ()

/-- `o` after a write to the part `path` of the local `a`. -/
def write (c : LocalFlow) (o : OpenLocals) (a : InstId) (path : List Nat) : OpenLocals :=
  match o.lookup a, c.regs[a]? with
  | some set, some t =>
    let set := path :: set
    let rest := o.filter (·.1 != a)
    if allSet c.f set (c.f.types.size + 1) [] t then rest else (a, set) :: rest
  | _, _ => o

/-- `o` after the instruction `i` stored `undefined` to the part `path` of the local `a`. The field of a local that is
set keeps its value; and a part of a set part would leave the rest set, which the list of parts does not say. -/
def clear (o : OpenLocals) (i a : InstId) (path : List Nat) : Except String OpenLocals :=
  match o.lookup a with
  | none => throw s!"inst {i}: `undefined` stored to a register local that is set"
  | some set =>
    if set.any fun s => s != path && s.isPrefixOf path then early a
    else pure <| o.map fun (b, set) => (b, if b == a then set.filter (!path.isPrefixOf ·) else set)

/-- The part of a register local that the operand is the address of. -/
def part? (c : LocalFlow) : Val → Option (InstId × List Nat)
  | .inst b => c.parts[b]?
  | _ => none

/-- The open locals at the end of a body that starts with `o`, `none` if no run reaches it. The state: what is open at
the `br`s to each enclosing block. -/
partial def walk (c : LocalFlow) (s : LocalScope) : List Inst → OpenLocals →
    StateT (Std.HashMap InstId OpenLocals) (Except String) (Option OpenLocals)
  | [], o => pure (some o)
  | i :: rest, o => do
    let left := "without a value where a loop is left or repeated"
    let loopBody (bodies : List (Array Inst)) := do
      closed o "set after a loop"
      for b in bodies do discard <| walk c { inLoop := true } b.toList o
      pure none
    -- An address in a local is made without a read of it.
    if c.parts.contains i.id && !(i.op matches .alloc) then walk c s rest o else
    match i.op with
    | .alloc => walk c s rest (if c.regs.contains i.id then (i.id, []) :: o.filter (·.1 != i.id) else o)
    | .line _ | .dbg .. | .fieldPtr .. => walk c s rest o
    | .store p v =>
      reads c o [v]
      match part? c p with
      | some (a, path) => do
        let o ← if v matches .undef _ then liftM (clear o i.id a path) else pure (write c o a path)
        walk c s rest o
      | none => walk c s rest o
    | .asm _ _ _ outs ins =>
      reads c o (ins.toList.filterMap (·.ref))
      -- An output that the block reads first is a use.
      reads c o (outs.toList.filterMap fun out => if out.isReadWrite then out.ref else none)
      walk c s rest <| outs.foldl (init := o) fun o out => match out.ref.bind (part? c) with
        | some (a, path) => write c o a path
        | none => o
    | .block b => do
      let last ← walk c { s with blocks := i.id :: s.blocks } b.toList o
      let exits := (← get)[i.id]?
      modify (·.erase i.id)
      match joinEnds last exits with
      | some o => walk c s rest o
      | none => pure none
    | .loop b => loopBody [b]
    | .loopSwitchBr v cs e => do reads c o [v]; loopBody (e :: cs.toList.map (·.body))
    | .br t v => do
      reads c o [v]
      if s.inLoop && !s.blocks.contains t then closed o left
      modify fun exits => exits.insert t (match exits[t]? with | some o' => o.join o' | none => o)
      pure none
    | .«repeat» _ => do closed o left; pure none
    | .switchDispatch _ v => do reads c o [v]; closed o left; pure none
    | .ret v | .retLoad v => do
      reads c o [v]
      if s.inLoop then closed o left
      pure none
    | .unreach | .trap => pure none
    | .condBr v t e => do
      reads c o [v]
      discard <| walk c s t.toList o
      discard <| walk c s e.toList o
      pure none
    | .switchBr _ cs e => do
      reads c o (opVals i.op)
      for b in e :: cs.toList.map (·.body) do discard <| walk c s b.toList o
      pure none
    | .«try» v b | .tryPtr v b => do
      reads c o [v]
      discard <| walk c s b.toList o
      walk c s rest o
    | op => do
      reads c o (opVals op)
      walk c s rest o

end LocalFlow

/-- Why a register local of `f` is outside the certificate fragment: something reads it while it is open, or it is open
at a loop. `regs`: the register locals with the types of their contents. `insts`: the instructions of the body, each
pointer after its base. -/
def openReason (f : Func) (regs : List (InstId × TyId)) (insts : Array Inst) : Except String Unit := do
  let parts := insts.foldl (init := Std.HashMap.ofList (regs.map fun (a, _) => (a, (a, ([] : List Nat)))))
    fun parts i => match i.op with
      | .fieldPtr (.inst b) idx => match parts[b]? with
        | some (a, path) => parts.insert i.id (a, path ++ [idx])
        | none => parts
      -- A cast to a const pointer, and the pointer to the length of a slice (`Sem.readStep`).
      | .bitcast _ (.inst b) => (parts[b]?).elim parts (parts.insert i.id)
      | .sliceFieldPtr _ (.inst b) => match parts[b]? with
        | some (a, path) => parts.insert i.id (a, path ++ [1])
        | none => parts
      | _ => parts
  discard <| (LocalFlow.walk { f, regs := .ofList regs, parts } {} f.body.toList []).run {}

end Air2Lean.Certificate
