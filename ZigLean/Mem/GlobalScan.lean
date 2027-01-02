import ZigLean.Mem.Enc

namespace Zig.Mem

/-- Kernel evaluation of global memory can reuse the top of the preceding prefix.
The placement oracle and the out-of-room fallback are unchanged. -/
def scanGlobal (s : Mem × Nat) (g : Array Byte × Nat × BlockKind) : Mem × Nat :=
  let (m, top) := s
  let (bytes, align, kind) := g
  let next := (m.placed? bytes.size align).getD (alignUp top align)
  let addr := match m.sharedPlace? bytes align kind with
    | some A => A
    | none => if decide (next + bytes.size ≤ m.place.addrLimit) then next
              else m.firstFit bytes.size align
  ({ m with blocks := m.blocks.push { bytes, align, kind, live := true, addr } },
   Nat.max top (addr + bytes.size + 1))

private theorem scanGlobal_eq (m : Mem) (hs : m.stacks = #[]) (bs : Array Byte)
    (a : Nat) (k : BlockKind) :
    scanGlobal (m, m.top) (bs, a, k) = (m.addGlobal bs a k, (m.addGlobal bs a k).top) := by
  have hn : (m.placed? bs.size a).getD (alignUp m.top a) = m.newAddr bs.size a := by
    unfold newAddr
    cases m.placed? bs.size a <;> rfl
  simp only [scanGlobal, hn, addGlobal, globalPlace, roomFor]
  simp only [top, hs, Array.foldl_push, Array.foldl_empty]
  rfl

private theorem scanGlobals_eq (gs : List (Array Byte × Nat × BlockKind))
    (m : Mem) (hs : m.stacks = #[]) :
    gs.foldl (fun m (bs, a, k) => m.addGlobal bs a k) m =
      (gs.foldl scanGlobal (m, m.top)).1 := by
  induction gs generalizing m with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨bs, a, k⟩ := g
    simp only [List.foldl_cons, scanGlobal_eq m hs]
    exact ih _ hs

/-- Evaluate any placement of any global list in one scan, with the original memory model. -/
theorem ofGlobals_scan (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    Mem.ofGlobals σ gs = (gs.foldl scanGlobal ({ place := σ }, 4096)).1 :=
  scanGlobals_eq gs { place := σ } rfl

/-- `n` bytes, each one computed when it is read. -/
def lazyBytes (n : Nat) (bs : Array Byte) : Array Byte :=
  ((List.range n).map fun i => bs.getD i .undef).toArray

theorem lazyBytes_eq {n : Nat} {bs : Array Byte} (h : bs.size = n) : lazyBytes n bs = bs := by
  subst h
  apply Array.ext <;> simp +contextual [lazyBytes]

/-- **The start memory with the globals' sizes `ns`.** Its placement, and that of every later block, needs
the sizes alone, so the kernel computes the bytes of the globals that a run reads and of no other
(`Zig.size_splice` and the rules next to it give the sizes). -/
theorem ofGlobals_lazy (σ : Placement) {gs : List (Array Byte × Nat × BlockKind)} {ns : List Nat}
    (h : gs.map (·.1.size) = ns) : Mem.ofGlobals σ gs =
      ((gs.zipWith (fun g n => (lazyBytes n g.1, g.2)) ns).foldl scanGlobal ({ place := σ }, 4096)).1 := by
  have hz : gs.zipWith (fun g n => (lazyBytes n g.1, g.2)) ns = gs := by
    subst h
    induction gs with
    | nil => rfl
    | cons g gs ih => rw [List.map_cons, List.zipWith_cons_cons, ih, lazyBytes_eq rfl]
  rw [hz, ofGlobals_scan]

end Zig.Mem

/-! ## A struct's bytes

`Enc.fields` splices each field into the bytes of the ones before it, so the kernel walks a struct of `n`
fields `n` times and keeps every step. std's `Io.VTable`, a constant of each program over `Io.Threaded`, has
106 fields. -/

namespace Zig.Enc

/-- The bytes from `pos` on of a struct of `size` bytes whose other fields are `parts`, in the order of
their offsets. `none`: a field that starts before `pos` or ends behind the struct. -/
def scanParts (size : Nat) : Nat → List (Nat × Array Byte) → Option (List Byte)
  | pos, [] => some (List.replicate (size - pos) Byte.undef)
  | pos, (o, bs) :: parts =>
    if pos ≤ o ∧ o + bs.size ≤ size then
      (scanParts size (o + bs.size) parts).map fun rest =>
        List.replicate (o - pos) Byte.undef ++ (bs.toList ++ rest)
    else none

private theorem foldl_scanParts {size : Nat} : ∀ {parts : List (Nat × Array Byte)} {pre rest : List Byte},
    pre.length ≤ size → scanParts size pre.length parts = some rest →
    parts.foldl (fun acc (o, bs) => writeBytes acc o bs)
      (pre ++ List.replicate (size - pre.length) Byte.undef).toArray = (pre ++ rest).toArray
  | [], pre, rest, _, h => by simp only [scanParts, Option.some.injEq] at h; rw [← h]; rfl
  | (o, bs) :: parts, pre, rest, _, h => by
    simp only [scanParts] at h
    split at h
    next hc =>
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      have hl : (pre ++ (List.replicate (o - pre.length) Byte.undef ++ bs.toList)).length = o + bs.size := by
        simp only [List.length_append, List.length_replicate, Array.length_toList]; omega
      have := foldl_scanParts (size := size) (rest := tail)
        (pre := pre ++ (List.replicate (o - pre.length) Byte.undef ++ bs.toList))
        (by omega) (by rw [hl]; exact ht)
      rw [hl] at this
      rw [← List.append_assoc (List.replicate _ _), ← List.append_assoc pre, ← this, List.foldl_cons]
      congr 1
      apply Array.ext'
      have ho : pre.length ≤ o := hc.1
      have hs : o + bs.toList.length ≤ size := by simpa using hc.2
      simp only [writeBytes_eq, Array.toList_append, Array.toList_extract, List.extract_eq_take_drop,
        List.length_append, List.length_replicate, ← Array.length_toList]
      simp only [List.drop_zero, Nat.sub_zero, List.take_append, List.drop_append, List.take_replicate,
        List.drop_replicate, List.take_of_length_le ho, List.append_assoc]
      rw [List.drop_eq_nil_of_le (as := pre) (i := o + bs.toList.length) (by omega),
        show Min.min (o - pre.length) (size - pre.length - (0 - pre.length)) = o - pre.length by omega]
      simp only [List.take_nil, List.nil_append, List.length_nil]
      congr 5
      omega
    next => cases h

/-- The bytes of `Enc.fields`, in one scan when the fields are in the order of their offsets. -/
def scanFields (size : Nat) (parts : List (Nat × Array Byte)) : Array Byte :=
  match scanParts size 0 parts with
  | some bs => bs.toArray
  | none => fields size parts

/-- The kernel evaluates a struct's bytes in one scan, by the unchanged definition of its encoding. -/
theorem fields_scan (size : Nat) (parts : List (Nat × Array Byte)) :
    fields size parts = scanFields size parts := by
  unfold scanFields
  split
  next bs h =>
    have := foldl_scanParts (pre := []) (Nat.zero_le size) h
    simpa [fields] using this
  next => rfl

end Zig.Enc
