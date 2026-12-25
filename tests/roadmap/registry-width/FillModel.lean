import ZigLean.External.Width
import ZigLean.Sep.Mem.Ops
import tests.roadmap.models.Fill

/-!
# Registry models at every pointer width

The two bindings of `registry_width.zig`, each a family over `Zig.PtrWidth` (a registry row with
`"pointer_width": "target"`, docs/external-models.md §Pointer width): `fill_bytes`, an extern
function of a pointer and a length whose result is a length, and `filler.fill`, which takes a slice.
The same declarations serve the wasm32 and the x86_64 translation; their evidence is proved once, for
both widths.
-/
namespace FillModel
open Zig Zig.External

/-- The `n` bytes at `p` hold `v` in `m`. -/
def Filled (m : Mem) (p : Ptr) (n : Nat) (v : BitVec 8) : Prop :=
  ∀ i < n, ∃ b blk, p.block = some b ∧ m.blocks[b]? = some blk ∧
    blk.bytes[p.off.toNat + i]? = some (Byte.int v)

/-- What a fill of `n` bytes at `p` leaves unchanged: every other block. -/
def Kept (p : Ptr) (before after : Mem) : Prop :=
  ∀ b, some b ≠ p.block → after.blocks[b]? = before.blocks[b]?

/-! ## One run of `@memset` with bytes -/

/-- A fill at any count width fails with `.illegal`, or fills its bytes, changes no other block and
records only writes of its own. -/
theorem memset_cases {k : Nat} (p : Ptr) (n : BitVec k) (v : BitVec 8) (m : Mem) :
    memsetOf 1 p n (some v) m = some (.error .illegal) ∨
    ∃ after, memsetOf 1 p n (some v) m = some (.ok ((), after)) ∧ Filled after p n.toNat v ∧
      Kept p m after ∧ ∃ delta : Array FootprintEntry, after.footprint = m.footprint ++ delta ∧
        ∀ e ∈ delta.toList, some e.block = p.block ∧ e.kind = .write := by
  by_cases h0 : n.toNat = 0
  · exact .inr ⟨m, by simp [memsetOf, h0]; rfl, fun i hi => absurd hi (by omega), fun _ _ => rfl,
      #[], by simp, by simp⟩
  have hsize : Enc.size (BitVec 8) = 1 := rfl
  have hbytes : (Array.replicate n.toNat (Enc.encode v)).flatten =
      Array.replicate n.toNat (Byte.int v) := by
    rw [Enc.encode_byte, Array.flatten_replicate_singleton]
  -- The first range check is the one of the store.
  have hrun : memsetOf 1 p n (some v) m = match m.access p n.toNat 1 with
      | some (.ok _) => (storeBytes p 1 (Array.replicate n.toNat (Byte.int v))).run m
      | some (.error e) => some (.error e)
      | none => none := by
    simp only [memsetOf, hsize, Nat.mul_one, h0, Nat.succ_ne_zero, or_self, if_false, hbytes]
    rw [memM_bind_apply]
    change (match (match m.access p n.toNat 1 with
      | some (.ok x) => some (.ok (x, m))
      | some (.error e) => some (.error e)
      | none => none : Option (Except Error _)) with
      | some (.ok (_, m1)) => storeBytes p 1 (Array.replicate n.toNat (Byte.int v)) m1
      | some (.error e) => some (.error e)
      | none => none) = _
    rcases (m.access p n.toNat 1 : Option (Except Error _)) with _ | _ | _ <;> rfl
  rcases access_cases m p n.toNat 1 with h | ⟨b, blk, o, h⟩
  · exact .inl (by rw [hrun, h]; rfl)
  rw [hrun, h]
  have hn : (Array.replicate n.toNat (Byte.int v)).size = n.toNat := Array.size_replicate
  rcases FillExample.storeBytes_cases p 1 (Array.replicate n.toNat (Byte.int v)) m with
    he | ⟨b', blk', o', hacc, hs⟩
  · exact .inl he
  refine .inr ⟨_, hs, ?_, ?_, #[_], rfl, fun e he => ?_⟩
  all_goals obtain ⟨hb, hblk, -, hpos, hle, -, ho⟩ := access_eq hacc
  · intro i hi
    have hlt : b' < m.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
    refine ⟨b', { blk' with bytes := writeBytes blk'.bytes o' _ }, hb, ?_, ?_⟩
    · simp only [Mem.write, Mem.recordAt, Array.set!_eq_setIfInBounds]
      exact Array.getElem?_setIfInBounds_self_of_lt hlt
    · dsimp only
      subst ho
      rw [writeBytes_getElem? _ _ _ (by omega)]
      simp [hi]
  · intro c hne
    have : b' ≠ c := fun e => hne (e ▸ hb.symm)
    simp only [Mem.write, Mem.recordAt, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds_ne this]
  · simp only [List.mem_singleton] at he
    subst he
    exact ⟨hb.symm, rfl⟩

/-! ## `fill_bytes(ptr: [*]u8, len: usize, byte: u8) usize` -/

abbrev FillArgs (w : PtrWidth) := Ptr × BitVec w.bits × BitVec 8

def fillBytes (w : PtrWidth) (a : FillArgs w) : MemM (BitVec w.bits) := do
  memsetOf 1 a.1 a.2.1 (some a.2.2)
  pure a.2.1

def fillBytesContract (w : PtrWidth) : Contract (FillArgs w) (BitVec w.bits) where
  pre := fun _ _ => True
  post := fun a _ r after => r = a.2.1 ∧ Filled after a.1 a.2.1.toNat a.2.2
  frame := fun a before after => Kept a.1 before after
  access := fun a _ e => some e.block = a.1.block ∧ e.kind = .write
  failure := fun _ _ e => e = .illegal
  divergence := fun _ _ => False

/-- The registry's footprint `{"reads": [], "writes": [0]}`. -/
def fillBytesFootprint (w : PtrWidth) : Footprint (FillArgs w) where
  reads := fun _ => []
  writes := fun a => [Region.block a.1]

/-- Registry `proof` of `extern:fill_bytes`, at every width. -/
theorem fillBytesEvidence (w : PtrWidth) :
    (fillBytesContract w).Holds .total [.illegal] .tracked (fillBytes w) ∧
      (fillBytesContract w).Respects (fillBytesFootprint w) := by
  refine ⟨fun ⟨p, n, v⟩ m _ => ?_, fun a _ e he => .inl (by simp [fillBytesFootprint, Region.block, he.1]),
    fun a m m' _ hk b hb => hk b fun h => hb (by simp [fillBytesFootprint, Region.block, h])⟩
  dsimp only [fillBytes]
  rw [memM_bind_apply]
  rcases memset_cases p n v m with h | ⟨after, h, hf, hk, hd⟩
  · rw [h]; exact ⟨by simp, rfl⟩
  · rw [h]; exact ⟨⟨rfl, hf⟩, hk, hd, fun h => nomatch h⟩

/-! ## `filler.fill(buf: []u8, byte: u8) void` -/

abbrev SliceArgs (w : PtrWidth) := SliceAt w × BitVec 8

def fillSlice (w : PtrWidth) (a : SliceArgs w) : MemM Unit :=
  memsetOf 1 a.1.ptr a.1.len (some a.2)

def fillSliceContract (w : PtrWidth) : Contract (SliceArgs w) Unit where
  pre := fun _ _ => True
  post := fun a _ _ after => Filled after a.1.ptr a.1.len.toNat a.2
  frame := fun a before after => Kept a.1.ptr before after
  access := fun a _ e => some e.block = a.1.ptr.block ∧ e.kind = .write
  failure := fun _ _ e => e = .illegal
  divergence := fun _ _ => False

/-- The registry's footprint `{"reads": [], "writes": [0]}`. -/
def fillSliceFootprint (w : PtrWidth) : Footprint (SliceArgs w) where
  reads := fun _ => []
  writes := fun a => [Region.block a.1]

/-- Registry `proof` of `filler.fill`, at every width. -/
theorem fillSliceEvidence (w : PtrWidth) :
    (fillSliceContract w).Holds .total [.illegal] .tracked (fillSlice w) ∧
      (fillSliceContract w).Respects (fillSliceFootprint w) := by
  refine ⟨fun ⟨s, v⟩ m _ => ?_, fun a _ e he => .inl (by simp [fillSliceFootprint, Region.block, he.1]),
    fun a m m' _ hk b hb => hk b fun h => hb (by simp [fillSliceFootprint, Region.block, h])⟩
  dsimp only [fillSlice]
  rcases memset_cases s.ptr s.len v m with h | ⟨after, h, hf, hk, hd⟩
  · rw [h]; exact ⟨by simp, rfl⟩
  · rw [h]; exact ⟨hf, hk, hd, fun h => nomatch h⟩

end FillModel
