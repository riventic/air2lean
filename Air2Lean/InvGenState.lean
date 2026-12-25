import Air2Lean.InvGen

/-!
# `air2lean-invgen`: generated allocator state invariants (P09)

An allocator's invariant is no loop invariant: it is the state its entries share, the layer 3 of
`docs/invariant-synthesis.md` (ledger invariants composed from the library's families). An
allocator state of a module is a struct `S` that a function `f(self: *S) Allocator` (std's
`allocator`) makes an `Allocator` of. Its header (`headerOf`: the compiler's offsets and types)
picks the family:

* **Bump region** (`ZigLean/Sep/Inv/Bump.lean`): the header is one unsigned word, the index, and
  one slice, the region. `S.hdr ctx N i` is the struct's memory when the word holds `i` and the
  slice is the region `N`, and `S.inv ctx N γ e` the library's `bumpInv` over it at epoch `e` of
  the ledger `γ`.

* **Nodes of a child** (`ZigLean/Sep/Inv/NodeBump.lean`): the header is a child `Allocator` value and
  two list heads (`?*Node`), the used nodes' and the free ones'. `Node` is a struct of the module whose
  last word is its only link, behind two words, the node's size and the index of the bytes handed out.
  `Node.layout` is the node's `NodeLayout`, `S.mem CI ctx u f` the struct's memory when the list heads
  are `u` and `f`, and `S.inv CI ctx γ e` the library's `nodeInv` over them at epoch `e` of the
  ledger `γ`, for every child `CI`.

* **A wrapper of one child** (`ZigLean/Sep/Inv/Tally.lean`): the header is one child `Allocator` value and
  words. `S.mem CI ctx w… u` is the struct's memory when its count word holds `u` and every other word its
  parameter `w<offset>`, `S.inv CI ctx w… γ` the library's `tallyInv` over it (the bytes that are out, within
  the limit word or, without one, what the count holds) and `S.invAt … P` the same at a count that `P` says
  (`tallyInvAt`). A wrapper that only forwards has no count: `S.inv CI ctx w…` is the child's invariant that
  also holds the struct (`Zig.FAllocInv.holding`, `ZigLean/Sep/Iface/AllocHolding.lean`). Which word is the
  count and which the limit are candidates (`wrapperOf`).

* **A slot pool** (`ZigLean/Sep/Inv/SlotPool.lean`): the header is one slice, one word and one optional pointer to
  an item of the slice, whose first word is its only link. `S.mem ctx N m c hd` is the struct's memory over the
  `m` slots of the region `N` when `c` slots were cut and the free list starts at `hd`, `S.invAt ctx N m P` the
  library's `slotInvAt` over it in the states that `P` says, and `S.inv ctx N m` the same in any state
  (`slotInv`). The item gives the slot's size and the slice its alignment; whether the word counts the slots that
  were cut or those that were not is a candidate (`poolOf`).

The choice is a candidate like any other. For a bump region `fsym` walks the entries of std's `Allocator.VTable`
(`S.alloc`, `S.resize`, `S.remap`, `S.free`) against `FAllocSpec`'s statements, `f` against the
creation post and `S.reset`, if the module has it, against the ledger's next epoch. For nodes of a child
it walks `f` and `S.free`: `alloc` and `reset` call the child, whose contract the module's proofs
instantiate, and `resize` reads the same state as `free`. For a wrapper it walks the functions of the vtable
that `f` stores, whatever their names, over every child that meets `CAllocSpec`; for a slot pool the same functions,
which have no child, from every exact state. A state whose walks leave
anything gets no invariant, and the record says why. Nothing here is trusted: the
module's proofs walk the same entries with the generated definitions.
-/

open Lean Meta

namespace Air2Lean.InvGen

/-- Whether `ty` is a translated `mem.Allocator` (a context `ptr` and a `vtable`). -/
def isAllocator (env : Environment) (ty : Expr) : Bool :=
  ty.constName?.any (spelledFields env · #["ptr", "vtable"])

/-- The definition of the function `S.e` of the source for the struct `S` of the header `h`, without the
namespace; `none`: the module does not translate it. -/
def Pointees.entry? (p : Pointees) (h : Header) (e : String) : Option String :=
  (p.functions.find? (·.source == s!"{h.source}.{e}")).map (·.definition)

/-- The functions of `module` that make an allocator of a struct state: `f (p : Ptr)` whose
parameter points to a struct (`pointees`) and whose result is a translated `mem.Allocator` (a
structure of a context `ptr` and a `vtable`). -/
def creatorsOf (module ns : Name) (pointees : Pointees) : MetaM (Array Name) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? module | throwError "module {module} is not imported"
  let own := env.header.moduleData[idx.toNat]!.constNames
  let mut out := #[]
  for fn in pointees.functions do
    let f := ns ++ fn.definition.toName
    unless own.contains f && fn.pointees.any (·.param == 0) do continue
    let some c := env.find? f | continue
    let isCreator ← forallTelescope c.type fun xs ty => do
      unless xs.size == 1 && ty.isAppOfArity `Zig.MemM 1 do return false
      return isAllocator env ty.appArg!.getAppFn
    if isCreator then out := out.push f
  return out.qsort (·.toString < ·.toString)

/-- The bump family's definitions for the state `S` with the header `h`. -/
def bumpText (ns S : Name) (h : Header) : MetaM String := do
  let mut word : Option (Nat × Nat) := none
  let mut cells := #[]
  let mut slices : Nat := 0
  for (off, f, ty) in h.fields do
    let p := if off == 0 then "ctx" else s!"(ctx.add {off})"
    let al := Nat.gcd h.align off
    if ty.isConstOf `Zig.Slice then
      slices := slices + 1
      cells := cells.push s!"up (pts {p} {al} (⟨N.ptr, BitVec.ofNat 64 N.cap⟩ : Zig.Slice))"
    else if let some w := bitVecWidth? ty then
      if word.isSome then throwError "the state has two words: which one is the index is not decided"
      word := some (off, w)
      cells := cells.push s!"up (pts {p} {al} i)"
    else throwError "the field `{f}` is neither a word nor a slice: outside the bump family"
  let some (_, w) := word | throwError "the state has no index word: outside the bump family"
  unless slices == 1 do throwError "the state has {slices} slices, not one: outside the bump family"
  let n := relName ns S
  return s!"/-- The memory of the `{n}` at `ctx` when its index word holds `i` and its slice is the region `N`. -/\n\
    def {n}.hdr (ctx : Zig.Ptr) (N : Zig.BumpBuf) (i : BitVec {w}) : FAssn :=\n  \
    alignedAt ctx {h.align} ⋆ {" ⋆ ".intercalate cells.toList}\n\n\
    /-- The invariant of the `{n}` at `ctx`, a bump allocator over the region `N` (`Zig.bumpInv`), at epoch `e` of the ledger `γ`. -/\n\
    abbrev {n}.inv (ctx : Zig.Ptr) (N : Zig.BumpBuf) (γ e : Nat) : Zig.FAllocInv :=\n  \
    bumpInv ({n}.hdr ctx N) (bumpFits {w} N) N γ e\n"

/-- The walks that decide the candidate `text` for the state `S` with the creator `f`: the entries
against `FAllocSpec`'s statements, the creation and, if the module has it, `reset`. -/
def bumpChecks (ns f : Name) (pointees : Pointees) (h : Header) : MetaM (Array (String × String)) := do
  let n := relName ns h.struct
  let entry (e : String) : MetaM String := do
    let some g := pointees.entry? h e | throwError "the module does not translate the entry `{h.source}.{e}`"
    return g
  let I := s!"({n}.inv ctx N γ e)"
  let vars := "(ctx : Zig.Ptr) (N : Zig.BumpBuf) (γ e : Nat)"
  let slice := "(s : Zig.Slice) (k : Nat)"
  let bytes := "(φ : Zig.Frac) (bs : Array Zig.Byte)"
  let al := "⟨BitVec.ofNat 6 k⟩"
  let mut out := #[
    ("alloc", s!"{vars} (len : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Zig.Frac) (_ : 0 < len.toNat) (_ : k < 64)\n    \
      (_ : {I}.fits len.toNat k) :\n    \
      Zig.FTotalTriple ({I}.own ⋆ {I}.fee φ) ({← entry "alloc"} ctx len {al} ra) ({I}.allocPost len.toNat k φ)"),
    ("resize", s!"{vars} {slice} (n ra : BitVec 64) (A S : Nat) (K : Zig.BlockKind) (q q' φ : Zig.Frac)\n    \
      (tl : Array Zig.Byte) (_ : k < 64) (_ : 0 < n.toNat) (_ : {I}.fits n.toNat k) (_ : 0 < s.len.toNat)\n    \
      (_ : q'.val ≤ q.val) :\n    \
      Zig.FTotalTriple ({I}.own ⋆ ({I}.held s.ptr s.len.toNat k A S K q q' φ ⋆\n      \
        {I}.relBytes s.ptr A S K n.toNat s.len.toNat tl)) ({← entry "resize"} ctx s {al} n ra)\n      \
      ({I}.rresizePost s.ptr k s.len.toNat n.toNat A S K q q' φ tl)"),
    ("remap", s!"{vars} {slice} (n ra : BitVec 64) {bytes} (_ : k < 64) (_ : 0 < n.toNat)\n    \
      (_ : {I}.fits n.toNat k) (_ : s.len.toNat = bs.size) (_ : 0 < bs.size) :\n    \
      Zig.FTotalTriple ({I}.own ⋆ {I}.granted s.ptr k φ bs) ({← entry "remap"} ctx s {al} n ra)\n      \
      ({I}.remapPost s.ptr k φ bs n.toNat)"),
    ("free", s!"{vars} {slice} (ra : BitVec 64) {bytes} (_ : k < 64) (_ : s.len.toNat = bs.size)\n    \
      (_ : 0 < bs.size) :\n    \
      Zig.FTotalTriple ({I}.own ⋆ {I}.granted s.ptr k φ bs) ({← entry "free"} ctx s {al} ra)\n      \
      (fun _ => ({I}.own ⋆ {I}.fee φ) ⋆ {I}.freed s.ptr)"),
    ("creation", s!"(ctx : Zig.Ptr) (N : Zig.BumpBuf) :\n    \
      Zig.FTotalTriple (bumpInit ({n}.hdr ctx N 0) N) ({relName ns f} ctx)\n      \
      (fun _ => FAssn.ex fun γ => FAssn.ex fun e => {I}.creationPost)")]
  if let some reset := pointees.entry? h "reset" then
    out := out.push ("reset", s!"{vars} :\n    \
      Zig.FTotalTriple ({I}.own ⋆ epTok γ e Zig.Frac.one) ({reset} ctx)\n      \
      (fun _ => ({n}.inv ctx N γ (e + 1)).own ⋆ epTok γ (e + 1) Zig.Frac.one)")
  return out

/-- The stored fields of a struct of the module: its size, its alignment and each field's offset and type,
read off its registered `Enc.record` instance; `none` for a type stored as one value. -/
def recordOf (ty : Expr) : MetaM (Option (Nat × Nat × Array (Nat × Expr))) := do
  let .const n _ := ty | return none
  unless isStructure (← getEnv) n do return none
  let some inst ← (try some <$> synthInstance (mkApp (mkConst `Zig.Enc) ty) catch _ => pure none) | return none
  let e := ((← unfoldDefinition? inst).getD inst).consumeMData
  unless e.isAppOfArity `Zig.Enc.record 7 do return none
  let some size := natLit? (e.getArg! 2) | return none
  let some align := natLit? (e.getArg! 3) | return none
  let mut fields := #[]
  let mut ps := e.getArg! 6
  while ps.isAppOfArity `Zig.Enc.Parts.cons 5 do
    let some off := natLit? (ps.getArg! 2) | return none
    fields := fields.push (off, ps.getArg! 0)
    ps := ps.getArg! 4
  unless ps.isAppOfArity `Zig.Enc.Parts.last 3 do return none
  let some off := natLit? (ps.getArg! 1) | return none
  return some (size, align, fields.push (off, ps.getArg! 0))

/-- The words of a value of type `ty` at offset `base`, structs opened (`recordOf`) but for an
`Allocator`. -/
partial def leavesOf (base : Nat) (ty : Expr) : MetaM (Array (Nat × Expr)) := do
  if isAllocator (← getEnv) ty then return #[(base, ty)]
  match ← recordOf ty with
  | none => return #[(base, ty)]
  | some (_, _, fields) => fields.foldlM (init := #[]) fun out (off, t) => return out ++ (← leavesOf (base + off) t)

/-- `?*T`. -/
def isLink (ty : Expr) : Bool := ty.isAppOfArity `Option 1 && ty.appArg!.isConstOf `Zig.Ptr

/-- The unit of a size word of type `ty`: `1` for a plain 64-bit word; for a packed one the value of
the lowest bit of its widest field (the flags below it are clear). `none`: not a 64-bit word. -/
def sizeUnit? (ty : Expr) : MetaM (Option Nat) := do
  if bitVecWidth? ty == some 64 then return some 1
  let some n := ty.constName? | return none
  let env ← getEnv
  unless isStructure env n do return none
  let mut (off, best, width) := (0, 0, 0)
  for f in getStructureFields env n do
    let t ← withLocalDeclD `h ty fun h => do inferType (← mkProjection h f)
    let some w := (if t.isConstOf ``Bool then some 1 else bitVecWidth? t) | return none
    if w > width then (best, width) := (off, w)
    off := off + w
  return if off == 64 then some (2 ^ best) else none

/-- The node family's candidate definitions for the state `S` with the header `h`: one per struct of the
module that has a node's shape, per reading of its two words and of the two list heads. -/
def nodeTexts (module ns S : Name) (h : Header) : MetaM (Array String) := do
  let env ← getEnv
  let mut leaves := #[]
  for (off, _, ty) in h.fields do leaves := leaves ++ (← leavesOf off ty)
  let children := leaves.filter fun (_, ty) => isAllocator env ty
  let links := leaves.filter fun (_, ty) => isLink ty
  let (#[(c, _)], #[(l₀, _), (l₁, _)]) := (children, links)
    | throwError "the state has {children.size} child allocators and {links.size} list heads, not one and two: \
        outside the node family"
  unless leaves.size == 3 do throwError "the state has other words than the child and the list heads: \
    outside the node family"
  let some idx := env.getModuleIdx? module | throwError "module {module} is not imported"
  let at' (p : String) (off : Nat) := if off == 0 then p else s!"({p}.add {off})"
  let n := relName ns S
  let mut out := #[]
  for T in env.header.moduleData[idx.toNat]!.constNames do
    unless S.isPrefixOf T || T.toString.startsWith (unsuffixed S.toString ++ "_") do continue
    let some (size, align, _) ← recordOf (.const T []) | continue
    let ws ← leavesOf 0 (.const T [])
    -- two words, then the link
    let #[(o₀, t₀), (o₁, t₁), (o₂, t₂)] := ws.qsort (·.1 < ·.1) | continue
    unless isLink t₂ && o₀ == 0 && o₁ == 8 && o₂ == 16 && size == 24 && align.isPowerOfTwo do continue
    for (sizeTy, ixTy, sizeOff, ixOff) in [(t₀, t₁, o₀, o₁), (t₁, t₀, o₁, o₀)] do
      unless bitVecWidth? ixTy == some 64 do continue
      let some unit ← sizeUnit? sizeTy | continue
      let word (off : Nat) := s!"wpts {at' "N" off} {if off == sizeOff then "(BitVec.ofNat 64 sz)" else "i"}"
      for (u, f) in [(l₀, l₁), (l₁, l₀)] do
        out := out.push s!"/-- The `{relName ns T}` of the `{n}`: its size at {sizeOff}, its index at {ixOff}, lock-free words, and its link. -/\n\
          abbrev {relName ns T}.layout : Zig.NodeLayout where\n  \
          hdr := {size}\n  link := {o₂}\n  lg := {Nat.log2 align}\n  unit := {unit}\n  \
          words N sz i := {word o₀} ⋆ {word o₁}\n\n\
          instance : {relName ns T}.layout.Lawful := ⟨rfl, by decide, rfl, ownsList_words2⟩\n\n\
          /-- The memory of the `{n}` at `ctx` over the child `CI` when its used nodes start at `u` and its free nodes at `f`. -/\n\
          def {n}.mem (CI : Zig.ChildAlloc) (ctx : Zig.Ptr) (u f : Option Zig.Ptr) : FAssn :=\n  \
          (FAssn.ex fun A : Nat => FAssn.ex fun S : Nat => FAssn.ex fun K : Zig.BlockKind => \
          up (regionIn {at' "ctx" c} A S K {Nat.gcd h.align c} CI.bytes)) ⋆\n    \
          (aptsE {at' "ctx" u} u ⋆ aptsE {at' "ctx" f} f)\n\n\
          /-- The invariant of the `{n}` at `ctx`, an allocator over the nodes of the child `CI` (`Zig.nodeInv`), at epoch `e` of the ledger `γ`. -/\n\
          abbrev {n}.inv (CI : Zig.ChildAlloc) (ctx : Zig.Ptr) (γ e : Nat) : Zig.FAllocInv :=\n  \
          nodeInv {relName ns T}.layout CI ({n}.mem CI ctx) γ e\n"
  if out.isEmpty then throwError "no struct of the module has a node's shape: outside the node family"
  return out

/-- The walks that decide a candidate of `nodeTexts`: the creation by `f` and `free`. -/
def nodeChecks (ns f : Name) (pointees : Pointees) (h : Header) : MetaM (Array (String × String)) := do
  let n := relName ns h.struct
  let some free := pointees.entry? h "free" | throwError "the module does not translate the entry `{h.source}.free`"
  let I := s!"({n}.inv CI ctx γ e)"
  return #[
    ("creation", s!"(CI : Zig.ChildAlloc) (ctx : Zig.Ptr) :\n    \
      Zig.FTotalTriple ({n}.mem CI ctx none none ⋆ (CI.cown ⋆ Zig.vtR CI.vtp CI.fns.toList)) ({relName ns f} ctx)\n      \
      (fun _ => FAssn.ex fun γ => FAssn.ex fun e => {I}.creationPost)"),
    ("free", s!"(CI : Zig.ChildAlloc) (ctx : Zig.Ptr) (γ e : Nat) (s : Zig.Slice) (k : Nat) (ra : BitVec 64)\n    \
      (φ : Zig.Frac) (bs : Array Zig.Byte) (_ : s.len.toNat = bs.size) (_ : 0 < bs.size) :\n    \
      Zig.CTriple (Tgt := Tgt) ({I}.own ⋆ {I}.granted s.ptr k φ bs) ({free} ctx s ⟨BitVec.ofNat 6 k⟩ ra)\n      \
      (fun _ => {I}.own ⋆ {I}.fee φ)")]

/-- Whether `proof` (`fsym`) closes the walk `what`, the statement `stmt` over the definitions `text`, with its
own heartbeat budget; throws if it does not. -/
def closesWalk (ns S : Name) (heartbeats : Nat) (text what stmt : String) (proof : String := "fsym") :
    MetaM Unit := do
  let check := s!"namespace {ns}\n{opens}\nset_option linter.unusedVariables false\n\n{text}\n\
    set_option maxHeartbeats {heartbeats} in\ntheorem {relName ns S}.check {stmt} := by\n  {proof}\nend {ns}\n"
  let opts := ({} : Options).setBool `Elab.async false
  let (_, msgs) ← Lean.Elab.process check (← getEnv) opts (some "<air2lean-invgen check>")
  if let some m := msgs.toList.find? (·.severity == .error) then
    throwError "the walk of `{what}` does not close: {← m.data.toString}"

/-- Whether `fsym` closes the walks `checks` over the definitions `text`; throws the first that it does not. -/
def closes (ns S : Name) (heartbeats : Nat) (text : String) (checks : Array (String × String)) :
    MetaM Unit := do
  for (what, stmt) in checks do closesWalk ns S heartbeats text what stmt

/-! ## Wrappers of one child -/

/-- An arm of a generated call through a function pointer (`Zig.callIndirect`): the block of the function that
the pointer is compared with, the function, and the lift of its call (`Zig.callC`, …). -/
structure CallArm where
  block : Nat
  fn : Name
  lift : Name

/-- A generated call through a function pointer: its arms, and the environment's call of an open interface. -/
structure Indirect where
  arms : Array CallArm
  env? : Option Name

/-- The block of a pointer literal `⟨some b, 0⟩`: a global or a function. -/
def globalPtr? (e : Expr) : Option Nat := do
  let e := e.consumeMData
  guard (e.isAppOfArity `Zig.Ptr.mk 2 && natLit? (e.getArg! 1) == some 0)
  let b := (e.getArg! 0).consumeMData
  guard (b.isAppOfArity ``Option.some 2)
  natLit? (b.getArg! 1)

/-- The call through a function pointer that `e` is (`if f == ⟨some b, 0⟩ then … else …`), if it is one. -/
partial def indirect? (ns : Name) (e : Expr) (arms : Array CallArm := #[]) : Option Indirect := do
  let e := e.consumeMData
  if e.isAppOfArity ``ite 5 then
    let c := e.getArg! 1
    guard (c.isAppOfArity ``Eq 3 && (c.getArg! 1).isAppOfArity ``BEq.beq 4)
    let block ← globalPtr? ((c.getArg! 1).getArg! 3)
    let call := (e.getArg! 3).consumeMData
    guard call.isApp
    let fn ← call.appArg!.consumeMData.getAppFn.constName?
    indirect? ns (e.getArg! 4) (arms.push { block, fn, lift := ← call.getAppFn.constName? })
  else
    guard !arms.isEmpty
    return { arms, env? := (e.find? fun
      | .const n _ => (ns ++ `Ext).isPrefixOf n && n != ns ++ `Ext
      | _ => false).bind (·.constName?) }

/-- The names of the four entries of `std.mem.Allocator.VTable`, in field order. -/
def slots : Array Name := #[`alloc, `resize, `remap, `free]

/-- The functions of the vtable that the creator `f` stores: the vtable is the one constant global that `f` names
and that holds four function pointers (`globals0`). -/
def vtableOf (ns f : Name) : MetaM (Array Nat) := do
  let env ← getEnv
  let some code ← codeOf? f | throwError "`{relName ns f}` has no code"
  let named ← IO.mkRef (#[] : Array Nat)
  code.forEachWhere (·.isAppOfArity `Zig.Ptr.mk 2) fun e => do
    if let some b := globalPtr? e then named.modify (·.push b)
  let mut globals := ((env.find? (ns ++ `globals0)).bind (·.value?)).getD (mkConst ``List.nil)
  let mut out := #[]
  let mut block := 0
  while globals.isAppOfArity ``List.cons 3 do
    let item := (globals.getArg! 1).consumeMData
    if (← named.get).contains block && item.isAppOfArity ``Prod.mk 4 then
      let bytes := (item.getArg! 2).consumeMData
      if bytes.isAppOfArity `Zig.Enc.encode 3 then
        let v := (bytes.getArg! 2).consumeMData
        if let some T := (bytes.getArg! 0).constName? then
          if spelledFields env T (slots.map (·.toString)) && v.isAppOfArity (T ++ `mk) 4 then
            if let some fns := v.getAppArgs.mapM globalPtr? then out := out.push fns
    globals := globals.getArg! 2
    block := block + 1
  let #[fns] := out | throwError "`{relName ns f}` stores {out.size} constant vtables, not one: \
    its entries are not known"
  return fns

/-- The entries of the vtable that the creator `f` stores (`slots`): each one's block, and the widest of the
module's calls through its function type (`none`: the module has no such call, so nothing names the entry's
function). -/
def entryCalls (module ns f : Name) : MetaM (Array (Nat × Option Indirect)) := do
  let fns ← vtableOf ns f
  let calls ← IO.mkRef (#[] : Array Indirect)
  for (_, code) in ← codesOf module do
    code.forEachWhere (·.isAppOfArity ``ite 5) fun e => do
      if let some c := indirect? ns e then calls.modify (·.push c)
  fns.mapM fun b =>
    return (b, (← calls.get).foldl (init := (none : Option Indirect)) fun best c =>
      if c.arms.any (·.block == b) && best.all (·.arms.size < c.arms.size) then some c else best)

/-- An entry of a vtable: its call at the arguments `args`, and the function to unfold. -/
def CallArm.call (ns : Name) (a : CallArm) (args : String) : MetaM String := do
  let app := s!"{relName ns a.fn} {args}"
  match a.lift with
  | `Zig.callC => return app
  | `Zig.callMC => return s!"Zig.ConcM.liftMem ({app})"
  | `Zig.callRC => return s!"Zig.ConcM.liftMem (StateT.lift ({app}))"
  | `Zig.callSharedC => return s!"Zig.ConcM.shared ({app})"
  | l => throwError "a call through the vtable runs `{relName ns a.fn}` by `{l}`, not as a concurrent function: \
      the walks need the allocator interface open (`--model-registry`)"

/-- The words of a wrapper besides its child, by offset. -/
structure Word where
  off : Nat
  ty : Expr
  /-- The field of the struct that holds it, for messages. -/
  field : Name

/-- How the words of a wrapper are read: the count and the limit, or no count (it only forwards). -/
structure Roles where
  count? : Option Word
  limit? : Option Word

/-- Whether the struct with the header `h` has exactly one child `Allocator` and no list head: the wrapper
family's candidates (`nodeTexts` has the others). -/
def isWrapper (h : Header) : MetaM Bool := do
  let env ← getEnv
  let leaves ← h.fields.foldlM (init := #[]) fun out (off, _, ty) => return out ++ (← leavesOf off ty)
  return (leaves.filter fun (_, ty) => isAllocator env ty).size == 1 && !leaves.any fun (_, ty) => isLink ty

/-- **The wrapper family** for the state `S` with the header `h` and the creator `f`: its definitions and the
library module that states them. The reading of the words (`Roles`) is decided by the walks of the entries, in
this order: `free` decides the count (each 64-bit word, or none), whatever the limit is; `alloc` the limit (each
other word, or none: what the count holds); `resize`, `remap` and `f` confirm both. An entry whose function type
no call of the module uses is not walked: nothing names its function. -/
def wrapperOf (module ns S f : Name) (h : Header) : MetaM (String × Name) := do
  let env ← getEnv
  let n := relName ns S
  -- the child and the other words
  let mut child := (0, "")
  let mut words : Array Word := #[]
  for (off, field, ty) in h.fields do
    for (o, t) in ← leavesOf off ty do
      if isAllocator env t then child := (o, relName ns t.constName!) else words := words.push { off := o, ty := t, field }
  words := words.qsort (·.off < ·.off)
  -- the entries, and the calls through their function types
  let (fns, slotCalls) := (← entryCalls module ns f).unzip
  -- (`alloc` tells every reading from the others; without its walk a counter would pass as a forwarder)
  if slotCalls[0]!.isNone then
    throwError "the module calls no `alloc` through its function type: no walk decides the words"
  -- the module's allocators, for the child's contract
  let ext := if env.contains (ns ++ `Ext) then "[Ext] " else ""
  let tuple (slot : Name) := match slot with
    | `alloc | `free => "a.1 a.2.1 ⟨BitVec.ofNat 6 a.2.2.1⟩ a.2.2.2"
    | _ => "a.1 a.2.1 ⟨BitVec.ofNat 6 a.2.2.1⟩ a.2.2.2.1 a.2.2.2.2"
  let mut tables := #[]
  let mut envs := #[]
  for (slot, c?) in slots.zip slotCalls do
    let arms ← (c?.map (·.arms)).getD #[] |>.mapM fun a =>
      return s!"(⟨some {a.block}, 0⟩, fun a => {← a.call ns (tuple slot)})"
    tables := tables.push s!"{slot} := [{", ".intercalate arms.toList}]"
    envs := envs.push <| match c?.bind (·.env?) with
      | some e => s!"{slot} := fun f a => {relName ns e} f {tuple slot}"
      | none => s!"{slot} := Zig.EnvFn.closed"
  let prelude := s!"def {n}.tables {ext}: Zig.AllocTables Tgt where\n  {"\n  ".intercalate tables.toList}\n  \
    env := \{ {", ".intercalate envs.toList} }\n"
  -- the definitions of a reading
  let at' (off : Nat) := if off == 0 then "ctx" else s!"(ctx.add {off})"
  let others (r : Roles) := words.filter fun w => r.count?.all (·.off != w.off)
  -- (the limit first, then the others by offset)
  let params (r : Roles) := (r.limit?.toArray ++ (others r).filter fun w => r.limit?.all (·.off != w.off))
  let binders (r : Roles) : MetaM String :=
    return String.join (← (params r).mapM fun w => return s!"(w{w.off} : {← ppExpr w.ty}) ").toList
  let args (r : Roles) := String.join ((params r).toList.map fun w => s!" w{w.off}")
  let limit (r : Roles) := (r.limit?.map fun w => s!"w{w.off}.toNat").getD "(2 ^ 64 - 1)"
  let describe (w : Word) := s!"`{w.field}` at {w.off}"
  let text (r : Roles) : MetaM String := do
    let mut cells := #[]
    let mut leaves := #[(child.1, s!"(⟨CI.cctx, CI.vtp⟩ : {child.2})")]
    for w in words do
      leaves := leaves.push (w.off, if r.count?.any (·.off == w.off) then "u" else s!"w{w.off}")
    for (off, v) in leaves.qsort (·.1 < ·.1) do
      cells := cells.push s!"up (pts {at' off} {Nat.gcd h.align off} {v})"
    let ws ← binders r
    let pinned := if (params r).isEmpty then "" else
      s!" No entry changes {", ".intercalate ((params r).map fun w => s!"`w{w.off}` ({describe w})").toList}."
    let mem (u doc : String) := s!"/-- The memory of the `{n}` at `ctx` over the child `CI`{doc}.{pinned} -/\n\
      def {n}.mem (CI : Zig.ChildAlloc) (ctx : Zig.Ptr) {ws}{u}: FAssn :=\n  \
      alignedAt ctx {h.align} ⋆ ({" ⋆ ".intercalate cells.toList})\n\n"
    match r.count? with
    | none => return mem "" "" ++
        s!"/-- The invariant of the `{n}` at `ctx`, which passes every request on to the child `CI`: the child's, and \
        the struct's memory (`Zig.FAllocInv.holding`). -/\n\
        abbrev {n}.inv (CI : Zig.ChildAlloc) (ctx : Zig.Ptr) {ws}: Zig.FAllocInv :=\n  \
        CI.toFAllocInv.holding ({n}.mem CI ctx{args r} ⋆ vtR CI.vtp CI.fns.toList)\n"
    | some w =>
      let within := (r.limit?.map fun l => s!"within `w{l.off}`").getD "without a limit but the word's"
      return mem "(u : BitVec 64) " s!" when its count ({describe w}) holds `u`" ++
        s!"/-- The invariant of the `{n}` at `ctx`, which counts the bytes of the child `CI` that are out, {within}, \
        at a count that `P` says; `γ` names the count (`Zig.tallyInvAt`). -/\n\
        abbrev {n}.invAt (CI : Zig.ChildAlloc) (ctx : Zig.Ptr) {ws}(γ : Nat) (P : Nat → Prop) : Zig.FAllocInv :=\n  \
        tallyInvAt ({n}.mem CI ctx{args r}) {limit r} CI γ P\n\n\
        /-- The invariant of the `{n}`: any count (`Zig.tallyInv`). -/\n\
        abbrev {n}.inv (CI : Zig.ChildAlloc) (ctx : Zig.Ptr) {ws}(γ : Nat) : Zig.FAllocInv :=\n  \
        tallyInv ({n}.mem CI ctx{args r}) {limit r} CI γ\n"
  -- the walk of an entry of a reading, from every count `c`; a wrapper that only forwards has the child's
  -- contract next to its own resources (`Zig.CAllocSpec.holding_of`)
  let walk (r : Roles) (what : Name) : MetaM Unit := do
    let ws ← binders r
    let count := r.count?.isSome
    let I (P : String) := if count then s!"({n}.invAt CI ctx{args r} γ fun u => {P})" else "CI.toFAllocInv"
    let held := if count then "plain" else s!"(({n}.mem CI ctx{args r} ⋆ Zig.vtR CI.vtp CI.fns.toList) ⋆ plain)"
    let c := I "u = c"
    let vars := s!"{ext}(CI : Zig.ChildAlloc) (h : Zig.CAllocSpec (Zig.CVTable.dispatch {n}.tables CI.fns) CI.cctx \
      CI.toFAllocInv)\n    (ctx : Zig.Ptr) {ws}(γ c : Nat) "
    -- the child's contract at a request, whose `fits` a counting wrapper has for a size within its limit
    let rule (size : String) (e : String → String) := if count then
        s!"fun (h0 : {size}.toNat ≤ {limit r}) => Zig.CAllocSpec.{e "(hfit h0)"}"
      else s!"Zig.CAllocSpec.{e "hfit"}"
    let al := "⟨BitVec.ofNat 6 k⟩"
    let grant := "(φ : Zig.Frac) (bs : Array Zig.Byte)"
    let granted := s!"({c}.own ⋆ {c}.granted s.ptr k φ bs) ⋆ {held}"
    if what == `creation then
      let m := s!"{n}.mem CI ctx{args r}{if count then " 0" else ""}"
      return ← closesWalk ns S 1000000 (← text r) "creation"
        s!"(CI : Zig.ChildAlloc) (ctx : Zig.Ptr) {ws}:\n    \
          Zig.FTTotalTriple ({m}) ({relName ns f} ctx) (fun a => ⟪a.1 = ctx⟫ ⋆ {m})"
    let some i := slots.idxOf? what | throwError "no entry {what}"
    let some call := slotCalls[i]! | return
    let some arm := call.arms.find? (·.block == fns[i]!) | return
    let (stmt, args, post, rules) := match what with
      | `alloc => (s!"(len : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Zig.Frac) (hl : 0 < len.toNat) (hk : k < 64)\n    \
            (hfit : {c}.fits len.toNat k) :\n    Zig.CTriple (Tgt := Tgt) (({c}.own ⋆ {c}.fee φ) ⋆ {held})",
          s!"ctx len {al} ra",
          s!"(fun r => match r with\n      | none => {c}.allocPost len.toNat k φ none ⋆ {held}\n      \
            | some p => {I "u = c + len.toNat"}.allocPost len.toNat k φ (some p) ⋆ {held})",
          rule "len" (s!"alloc h len k ra φ hl hk {·}"))
      | `resize => (s!"(s : Zig.Slice) (k : Nat) (n ra : BitVec 64) (A S : Nat) (K : Zig.BlockKind) (q q' φ : Zig.Frac)\n    \
            (tl : Array Zig.Byte) (hk : k < 64) (hn : 0 < n.toNat) (hfit : {c}.fits n.toNat k) (hpos : 0 < s.len.toNat)\n    \
            (hq : q'.val ≤ q.val) (hqq : n.toNat < s.len.toNat → q' = q) :\n    \
            Zig.CTriple (Tgt := Tgt) (({c}.own ⋆ ({c}.held s.ptr s.len.toNat k A S K q q' φ ⋆\n      \
            {c}.relBytes s.ptr A S K n.toNat s.len.toNat tl)) ⋆ {held})",
          s!"ctx s {al} n ra",
          s!"(fun r => {I "u = if r then c - s.len.toNat + n.toNat else c"}.rresizePost s.ptr k s.len.toNat n.toNat\n      \
            A S K q q' φ tl r ⋆ {held})",
          rule "n" (s!"resize h s k n ra A S K q q' φ tl hk hn {·} hpos hq hqq"))
      | `remap => (s!"(s : Zig.Slice) (k : Nat) (n ra : BitVec 64) {grant} (hk : k < 64) (hn : 0 < n.toNat)\n    \
            (hfit : {c}.fits n.toNat k) (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) :\n    Zig.CTriple (Tgt := Tgt) ({granted})",
          s!"ctx s {al} n ra",
          s!"(fun r => match r with\n      | none => {c}.remapPost s.ptr k φ bs n.toNat none ⋆ {held}\n      \
            | some p => {I "u = c - bs.size + n.toNat"}.remapPost s.ptr k φ bs n.toNat (some p) ⋆ {held})",
          rule "n" (s!"remap h s k n ra φ bs hk hn {·} hlen hpos"))
      | _ => (s!"(s : Zig.Slice) (k : Nat) (ra : BitVec 64) {grant} (hk : k < 64) (hlen : s.len.toNat = bs.size)\n    \
            (hpos : 0 < bs.size) :\n    Zig.CTriple (Tgt := Tgt) ({granted})",
          s!"ctx s {al} ra",
          s!"(fun _ => (({I "u + bs.size = c"}.own ⋆ {c}.fee φ) ⋆ {c}.freed s.ptr) ⋆ {held})",
          "Zig.CAllocSpec.free h")
    closesWalk ns S 1000000 (prelude ++ "\n" ++ (← text r)) what.toString
      s!"{vars}{stmt}\n      ({← arm.call ns args})\n      {post}" s!"rw [{relName ns arm.fn}.eq_def]\n  fsym [{rules}]"
  -- the readings
  let mut why := #[]
  -- (the message's first line: an open goal, a limit, or a definition that does not elaborate)
  let failure? (r : Roles) (whats : Array Name) : MetaM (Option String) := do
    for what in whats do
      try withCurrHeartbeats (walk r what)
      catch ex => return some ((← ex.toMessageData.toString).takeWhile (· != '\n')).toString
    return none
  let word64 := words.filter fun w => bitVecWidth? w.ty == some 64
  for count? in #[none] ++ word64.map some do
    let as := (count?.map fun w => s!"count {describe w}").getD "no count"
    if let some failure ← failure? { count?, limit? := none } #[`free] then
      why := why.push s!"{as}: {failure}"
      continue
    let limits := if count?.isNone then #[none] else
      (words.filter fun w => count?.all (·.off != w.off) && (bitVecWidth? w.ty).isSome).map some ++ #[none]
    for limit? in limits do
      let r := { count?, limit? : Roles }
      match ← failure? r #[`alloc, `resize, `remap, `creation] with
      | none => return (← text r, if count?.isSome then `ZigLean.Sep.Inv.Tally else `ZigLean.Sep.Iface.AllocHolding)
      | some failure =>
        let lim := (limit?.map fun w => s!", limit {describe w}").getD (if count?.isSome then ", no limit" else "")
        why := why.push s!"{as}{lim}: {failure}"
  throwError "the state is no counting wrapper of its child and none that only forwards; by reading of the words, \
    the first walk that fails: {"; ".intercalate why.toList}"

/-! ## Slot pools -/

/-- Whether `ty` is a slice of any pointer width. -/
def isSlice (ty : Expr) : Bool := ty.isConstOf `Zig.Slice || ty.isConstOf `Zig.Slice32 || ty.isAppOf `Zig.SliceOf

/-- Whether the struct with the header `h` has a slice and an optional pointer and no child `Allocator`: the slot
pool family's candidates. -/
def isPool (h : Header) : MetaM Bool := do
  let env ← getEnv
  let leaves ← h.fields.foldlM (init := #[]) fun out (off, _, ty) => return out ++ (← leavesOf off ty)
  return leaves.any (isSlice ·.2) && leaves.any (isLink ·.2) && !leaves.any (isAllocator env ·.2)

/-- **The slot pool family** for the state `S` with the header `h` and the creator `f`: its definitions. The shape
is the compiler's: one slice, one 64-bit word and one optional pointer, to an item of the slice whose link is its
first word. The item gives the size of a slot, and the slice the alignment that every slot has. What the word
counts is a candidate, decided by the walks of the entries that a call of the module names and of `f`. -/
def poolOf (module ns S f : Name) (h : Header) : MetaM String := do
  let n := relName ns S
  -- the three fields, by offset
  let field (what : String) (p : Expr → Bool) : MetaM (Nat × Name) := do
    match h.fields.filter (p ·.2.2) with
    | #[(off, field, _)] => return (off, field)
    | fs => throwError "the state has {fs.size} fields that are {what}, not one: outside the slot pool family"
  let (slice, sliceField) ← field "a slice" isSlice
  unless h.fields.any (·.2.2.isConstOf `Zig.Slice) do throwError "the target's pointers are not 64 bits wide: the \
    allocator contract (`FAllocSpec`) has 64-bit lengths, so the slot pool family has no walk for them"
  let (word, wordField) ← field "a 64-bit word" (bitVecWidth? · == some 64)
  let (link, linkField) ← field "an optional pointer" isLink
  unless h.fields.size == 3 do throwError "the state has other fields than a slice, a 64-bit word and an optional \
    pointer: outside the slot pool family"
  -- the slots
  let item (off : Nat) (field : Name) : MetaM Item := do
    let some (_, i) := h.items.find? (·.1 == off) | throwError "the item type of `{field}` is not known"
    return i
  let slot ← item slice sliceField
  let node ← item link linkField
  unless slot.slice && !node.slice && slot.id == node.id do throwError "`{linkField}` points to `{node.name}`, not to \
    an item of `{sliceField}` (`{slot.name}`): outside the slot pool family"
  unless slot.links == #[0] do throwError "the item `{slot.name}` has its links to the next item at {slot.links}, not \
    one at 0: outside the slot pool family"
  -- (a slot starts a multiple of the size behind the slice's start)
  let align := Nat.gcd slot.ptrAlign slot.size
  -- the entries
  let entries ← entryCalls module ns f
  let arm? (slot : Name) : Option CallArm := do
    let (b, c?) ← entries[← slots.idxOf? slot]?
    (← c?).arms.find? (·.block == b)
  for e in [`alloc, `free] do
    if (arm? e).isNone then throwError "the module calls no `{e}` through its function type: no walk decides the word"
  let at' (off : Nat) := if off == 0 then "ctx" else s!"(ctx.add {off})"
  -- the definitions of a reading of the word `w`: what it counts, and its relation to the slots `c` that were cut
  let text (counts rel : String) : String :=
    let cells := #[(slice, "(⟨N.ptr, m⟩ : Zig.Slice)"), (word, "w"), (link, "hd")].qsort (·.1 < ·.1) |>.map fun (off, v) =>
      s!"up (pts {at' off} {Nat.gcd h.align off} {v})"
    s!"/-- The memory of the `{n}` at `ctx` over the `m` slots (`{slot.name}`) of the region `N`, when `c` slots were cut \
      and the free list starts at `hd`: `{wordField}` at {word} counts {counts}. -/\n\
      def {n}.mem (ctx : Zig.Ptr) (N : Zig.BumpBuf) (m : BitVec 64) (c : Nat) (hd : Option Zig.Ptr) : FAssn :=\n  \
      FAssn.ex fun w : BitVec 64 => ⟪{rel} ∧ N.cap = {slot.size} * m.toNat⟫ ⋆\n    \
      (alignedAt ctx {h.align} ⋆ ({" ⋆ ".intercalate cells.toList}))\n\n\
      /-- The invariant of the `{n}` at `ctx`, which cuts the region `N` into slots of {slot.size} bytes at the alignment \
      {align}, in the states that `P` says: the slots that were cut and the free ones (`Zig.slotInvAt`). -/\n\
      abbrev {n}.invAt (ctx : Zig.Ptr) (N : Zig.BumpBuf) (m : BitVec 64) (P : Nat → List Zig.Ptr → Prop) : Zig.FAllocInv :=\n  \
      slotInvAt ({n}.mem ctx N m) N {slot.size} {Nat.log2 align} P\n\n\
      /-- The invariant of the `{n}`: any state (`Zig.slotInv`). -/\n\
      abbrev {n}.inv (ctx : Zig.Ptr) (N : Zig.BumpBuf) (m : BitVec 64) : Zig.FAllocInv :=\n  \
      slotInv ({n}.mem ctx N m) N {slot.size} {Nat.log2 align}\n"
  let ext := if (← getEnv).contains (ns ++ `Ext) then "[Ext] " else ""
  let I := s!"({n}.inv ctx N m)"
  let own := s!"({n}.invAt ctx N m fun d gs => d = c ∧ gs = fs).own"
  let vars := s!"{ext}(ctx : Zig.Ptr) (N : Zig.BumpBuf) (m : BitVec 64) (c : Nat) (fs : List Zig.Ptr)"
  let slice := "(s : Zig.Slice) (k : Nat)"
  let bytes := "(φ : Zig.Frac) (bs : Array Zig.Byte)"
  let al := "⟨BitVec.ofNat 6 k⟩"
  -- (the length that stays, grows or shrinks: the contract's posts split on it)
  let lengths (old : String) := s!"rcases Nat.lt_trichotomy n.toNat {old} with h | h | h <;> fsym"
  -- the walk of an entry from every state: its statement, its arguments, its post and the proof
  let walks : Array (Name × String × String × String × String) := #[
    (`alloc, s!"(len : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Zig.Frac) (_ : 0 < len.toNat) (_ : k < 64) :\n    \
        Zig.CTriple (Tgt := Tgt) ({own} ⋆ {I}.fee φ)", s!"ctx len {al} ra", s!"({I}.allocPost len.toNat k φ)",
      "cases fs <;> fsym"),
    (`free, s!"{slice} (ra : BitVec 64) {bytes} (_ : k < 64) (_ : s.len.toNat = bs.size) (_ : 0 < bs.size) :\n    \
        Zig.CTriple (Tgt := Tgt) ({own} ⋆ {I}.granted s.ptr k φ bs)", s!"ctx s {al} ra",
      s!"(fun _ => ({I}.own ⋆ {I}.fee φ) ⋆ {I}.freed s.ptr)",
      "exact Zig.CTriple.eupd (Zig.EUpd.frameL Zig.slotInvAt.granted_back) (by fsym)"),
    (`resize, s!"{slice} (n ra : BitVec 64) (A S : Nat) (K : Zig.BlockKind) (q q' φ : Zig.Frac)\n    \
        (tl : Array Zig.Byte) (_ : k < 64) (_ : 0 < n.toNat) (_ : 0 < s.len.toNat) (_ : q'.val ≤ q.val) :\n    \
        Zig.CTriple (Tgt := Tgt) ({own} ⋆ ({I}.held s.ptr s.len.toNat k A S K q q' φ ⋆\n      \
        {I}.relBytes s.ptr A S K n.toNat s.len.toNat tl))", s!"ctx s {al} n ra",
      s!"({I}.rresizePost s.ptr k s.len.toNat n.toNat A S K q q' φ tl)", lengths "s.len.toNat"),
    (`remap, s!"{slice} (n ra : BitVec 64) {bytes} (_ : k < 64) (_ : 0 < n.toNat) (_ : s.len.toNat = bs.size)\n    \
        (_ : 0 < bs.size) :\n    Zig.CTriple (Tgt := Tgt) ({own} ⋆ {I}.granted s.ptr k φ bs)", s!"ctx s {al} n ra",
      s!"({I}.remapPost s.ptr k φ bs n.toNat)", lengths "bs.size")]
  let walkAll (text : String) : MetaM Unit := do
    for (e, stmt, args, post, proof) in walks do
      let some arm := arm? e | continue
      closesWalk ns S 1600000 text e.toString s!"{vars} {stmt}\n      ({← arm.call ns args})\n      {post}" proof
    let fresh := s!"({n}.mem ctx N m 0 none)"
    closesWalk ns S 1000000 text "creation" s!"(ctx : Zig.Ptr) (N : Zig.BumpBuf) (m : BitVec 64) :\n    \
      Zig.FTTotalTriple {fresh} ({relName ns f} ctx) (fun a => ⟪a.1 = ctx⟫ ⋆ {fresh})"
  let mut why := #[]
  for (counts, rel) in [("the slots that were cut", "w.toNat = c"), ("the slots that were not cut", "w.toNat + c = m.toNat")] do
    let text := text counts rel
    try
      withCurrHeartbeats (walkAll text)
      return text
    catch ex => why := why.push s!"{counts}: {((← ex.toMessageData.toString).takeWhile (· != '\n')).toString}"
  throwError "the state is no slot pool; by what `{wordField}` counts, the first walk that fails: \
    {"; ".intercalate why.toList}"

/-- The allocator states of `module` (`creatorsOf`), each with its family's definitions if `fsym`
closes every walk of `bumpChecks`, `nodeChecks`, `wrapperOf` or `poolOf` over them, else the reason. A struct has one invariant, its first
creator's: another creator's allocator has other entries (std's `threadSafeAllocator`), which these
walks do not see. Each walk has its own heartbeat budget. -/
def statesOf (module ns : Name) (pointees : Pointees) : MetaM (Array StateOut) := do
  let mut out : Array StateOut := #[]
  for f in ← creatorsOf module ns pointees do
    let h ← try
        let some h ← headerOf ns module pointees f 0 | throwError "`{relName ns f}` takes no header struct"
        pure h
      catch ex =>
        out := out.push { struct := f, creator := f, result := .error (← ex.toMessageData.toString) }
        continue
    if let some other := out.find? fun s => s.struct == h.struct && s.result.isOk then
      let why := s!"its invariant is that of `{relName ns other.creator}`, whose entries differ"
      out := out.push { struct := h.struct, creator := f, result := .error why }
      continue
    let result ← withCurrHeartbeats <| tryCatchRuntimeEx
      (do
        let env ← getEnv
        if ← isWrapper h then
          let (text, lib) ← wrapperOf module ns h.struct f h
          return Except.ok ("wrapper", text, lib)
        if ← isPool h then
          return Except.ok ("slots", ← poolOf module ns h.struct f h, `ZigLean.Sep.Inv.SlotPool)
        if h.fields.any fun (_, _, ty) => isAllocator env ty then
          let checks ← nodeChecks ns f pointees h
          let mut why : Option Exception := none
          for text in ← nodeTexts module ns h.struct h do
            try
              closes ns h.struct 1000000 text checks
              return Except.ok ("nodes", text, `ZigLean.Sep.Inv.NodeBump)
            catch ex => why := why.or (some ex)
          throw (why.getD (.error .missing m!"no candidate"))
        let text ← bumpText ns h.struct h
        closes ns h.struct 200000 text (← bumpChecks ns f pointees h)
        return Except.ok ("bump", text, `ZigLean.Sep.Inv.Bump))
      fun ex => return .error (← ex.toMessageData.toString)
    out := out.push { struct := h.struct, creator := f, result }
  return out

end Air2Lean.InvGen
