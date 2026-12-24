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

The choice is a candidate like any other: `fsym` walks the entries of std's `Allocator.VTable`
(`S.alloc`, `S.resize`, `S.remap`, `S.free`) against `FAllocSpec`'s statements, `f` against the
creation post and `S.reset`, if the module has it, against the ledger's next epoch. A state whose
walks leave anything gets no invariant, and the record says why. Nothing here is trusted: the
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

/-- The allocator states of `module` (`creatorsOf`), each with its family's definitions if `fsym`
closes every walk of `bumpChecks` over them, else the reason. A struct has one invariant, its first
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
        let text ← bumpText ns h.struct h
        for (what, stmt) in ← bumpChecks ns h.struct f do
          let check := s!"namespace {ns}\n{opens}\nset_option linter.unusedVariables false\n\n{text}\n\
            theorem {relName ns h.struct}.check {stmt} := by\n  fsym\nend {ns}\n"
          let opts := ({} : Options).setBool `Elab.async false
          let (_, msgs) ← Lean.Elab.process check (← getEnv) opts (some "<air2lean-invgen check>")
          if let some m := msgs.toList.find? (·.severity == .error) then
            throwError "the walk of `{what}` does not close: {← m.data.toString}"
        return Except.ok ("bump", text, `ZigLean.Sep.Inv.Bump))
      fun ex => return .error (← ex.toMessageData.toString)
    out := out.push { struct := h.struct, creator := f, result }
  return out

end Air2Lean.InvGen
