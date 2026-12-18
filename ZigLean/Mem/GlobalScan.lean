import ZigLean.Mem.Basic

namespace Zig.Mem

/-- Kernel evaluation of global memory can reuse the top of the preceding prefix.
The placement oracle and the out-of-room fallback are unchanged. -/
def scanGlobal (s : Mem × Nat) (g : Array Byte × Nat × BlockKind) : Mem × Nat :=
  let (m, top) := s
  let (bytes, align, kind) := g
  let next := (m.placed? bytes.size align).getD (alignUp top align)
  let addr := if decide (next + bytes.size ≤ m.place.addrLimit) then next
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

end Zig.Mem
