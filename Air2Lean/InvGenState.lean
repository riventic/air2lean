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

The choice is a candidate like any other. For a bump region `fsym` walks the entries of std's `Allocator.VTable`
(`S.alloc`, `S.resize`, `S.remap`, `S.free`) against `FAllocSpec`'s statements, `f` against the
creation post and `S.reset`, if the module has it, against the ledger's next epoch. For nodes of a child
it walks `f` and `S.free`: `alloc` and `reset` call the child, whose contract the module's proofs
instantiate, and `resize` reads the same state as `free`. A state whose walks leave anything gets no
invariant, and the record says why. Nothing here is trusted: the
module's proofs walk the same entries with the generated definitions.
-/

open Lean Meta

namespace Air2Lean.InvGen

/-- The functions of `module` that make an allocator of a struct state: `f (p : Ptr)` whose
parameter points to a struct (`pointees`) and whose result is a translated `mem.Allocator` (a
structure of a context `ptr` and a `vtable`). -/
def creatorsOf (module ns : Name) (pointees : Pointees) : MetaM (Array Name) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? module | throwError "module {module} is not imported"
  let own := env.header.moduleData[idx.toNat]!.constNames
  let mut out := #[]
  for (d, ps) in pointees do
    let f := ns ++ d.toName
    unless own.contains f && ps.any (·.1 == 0) do continue
    let some c := env.find? f | continue
    let isCreator ← forallTelescope c.type fun xs ty => do
      unless xs.size == 1 && ty.isAppOfArity `Zig.MemM 1 do return false
      let .const A _ := ty.appArg!.getAppFn | return false
      return isStructure env A && getStructureFields env A == #[`ptr, `vtable]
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
def bumpChecks (ns S f : Name) : MetaM (Array (String × String)) := do
  let env ← getEnv
  let n := relName ns S
  let entry (e : String) : MetaM String := do
    let g := Name.mkStr S.getPrefix (S.getString! ++ "_" ++ e)
    unless env.contains g do throwError "the module does not translate the entry `{relName ns g}`"
    return relName ns g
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
  let reset := Name.mkStr S.getPrefix (S.getString! ++ "_reset")
  if env.contains reset then
    out := out.push ("reset", s!"{vars} :\n    \
      Zig.FTotalTriple ({I}.own ⋆ epTok γ e Zig.Frac.one) ({relName ns reset} ctx)\n      \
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

/-- Whether `ty` is a translated `mem.Allocator` (a context `ptr` and a `vtable`). -/
def isAllocator (env : Environment) (ty : Expr) : Bool :=
  match ty.constName? with
  | some A => isStructure env A && getStructureFields env A == #[`ptr, `vtable]
  | none => false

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
    unless S.isPrefixOf T || T.toString.startsWith (S.toString ++ "_") do continue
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
def nodeChecks (ns S f : Name) : MetaM (Array (String × String)) := do
  let n := relName ns S
  let free := Name.mkStr S.getPrefix (S.getString! ++ "_free")
  unless (← getEnv).contains free do throwError "the module does not translate the entry `{relName ns free}`"
  let I := s!"({n}.inv CI ctx γ e)"
  return #[
    ("creation", s!"(CI : Zig.ChildAlloc) (ctx : Zig.Ptr) :\n    \
      Zig.FTotalTriple ({n}.mem CI ctx none none ⋆ (CI.cown ⋆ Zig.vtR CI.vtp CI.fns.toList)) ({relName ns f} ctx)\n      \
      (fun _ => FAssn.ex fun γ => FAssn.ex fun e => {I}.creationPost)"),
    ("free", s!"(CI : Zig.ChildAlloc) (ctx : Zig.Ptr) (γ e : Nat) (s : Zig.Slice) (k : Nat) (ra : BitVec 64)\n    \
      (φ : Zig.Frac) (bs : Array Zig.Byte) (_ : s.len.toNat = bs.size) (_ : 0 < bs.size) :\n    \
      Zig.CTriple (Tgt := Tgt) ({I}.own ⋆ {I}.granted s.ptr k φ bs) ({relName ns free} ctx s ⟨BitVec.ofNat 6 k⟩ ra)\n      \
      (fun _ => {I}.own ⋆ {I}.fee φ)")]

/-- Whether `fsym` closes the walks `checks` over the definitions `text` (each with its own heartbeat
budget); throws the first that it does not. -/
def closes (ns S : Name) (heartbeats : Nat) (text : String) (checks : Array (String × String)) :
    MetaM Unit := do
  for (what, stmt) in checks do
    let check := s!"namespace {ns}\n{opens}\nset_option linter.unusedVariables false\n\n{text}\n\
      set_option maxHeartbeats {heartbeats} in\ntheorem {relName ns S}.check {stmt} := by\n  fsym\nend {ns}\n"
    let opts := ({} : Options).setBool `Elab.async false
    let (_, msgs) ← Lean.Elab.process check (← getEnv) opts (some "<air2lean-invgen check>")
    if let some m := msgs.toList.find? (·.severity == .error) then
      throwError "the walk of `{what}` does not close: {← m.data.toString}"

/-- The allocator states of `module` (`creatorsOf`), each with its family's definitions if `fsym`
closes every walk of `bumpChecks` or `nodeChecks` over them, else the reason. A struct has one invariant, its first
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
        if h.fields.any fun (_, _, ty) => isAllocator env ty then
          let checks ← nodeChecks ns h.struct f
          let mut why : Option Exception := none
          for text in ← nodeTexts module ns h.struct h do
            try
              closes ns h.struct 1000000 text checks
              return Except.ok ("nodes", text, `ZigLean.Sep.Inv.NodeBump)
            catch ex => why := why.or (some ex)
          throw (why.getD (.error .missing m!"no candidate"))
        let text ← bumpText ns h.struct h
        closes ns h.struct 200000 text (← bumpChecks ns h.struct f)
        return Except.ok ("bump", text, `ZigLean.Sep.Inv.Bump))
      fun ex => return .error (← ex.toMessageData.toString)
    out := out.push { struct := h.struct, creator := f, result }
  return out

end Air2Lean.InvGen
