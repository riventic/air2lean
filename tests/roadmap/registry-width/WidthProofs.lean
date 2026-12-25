import RegistryWidth.Gen
import ZigLean.Sep.Fsym.AutoAll

/-!
# Clients of registry models, at the pointer width of the translation

One text for every translation of `registry_width.zig` (check.sh: wasm32 and x86_64-linux, Zig
0.14.1 to 0.17.1): a `usize` is `BitVec 32` in one and `BitVec 64` in the other, and no statement
names the width. The rules of the two models are stated for every `Zig.PtrWidth`.
-/
namespace RegistryWidth.Proofs
open Zig Zig.FAssn Zig.External

variable {p : Ptr} {A S : Nat} {K : BlockKind} {a : Nat} {bs : Array Byte}

/-- `fill_bytes` writes the `n` bytes that it is given and returns `n`. -/
@[fsym] theorem fillBytes_region {w : PtrWidth} {n : BitVec w.bits} {v : BitVec 8}
    (hn : n.toNat = bs.size) :
    FTotalTriple (up (regionIn p A S K a bs)) (FillModel.fillBytes w (p, n, v))
      (fun r => ⟪r = n⟫ ⋆ up (regionIn p A S K a (memsetBytes n.toNat (some v)))) := by
  unfold FillModel.fillBytes
  fsym

/-- `filler.fill` writes the bytes of the slice. -/
theorem fillSlice_region {w : PtrWidth} {s : SliceAt w} {v : BitVec 8}
    (hn : s.len.toNat = bs.size) :
    FTotalTriple (up (regionIn s.ptr A S K a bs)) (FillModel.fillSlice w (s, v))
      (fun _ => up (regionIn s.ptr A S K a (memsetBytes s.len.toNat (some v)))) := by
  unfold FillModel.fillSlice
  fsym

/-- `fillSlice_region` at the slice type of a 32-bit target. -/
@[fsym] theorem fillSlice_w32 {s : Slice32} {v : BitVec 8} (hn : s.len.toNat = bs.size) :
    FTotalTriple (up (regionIn s.ptr A S K a bs)) (FillModel.fillSlice .w32 (s, v))
      (fun _ => up (regionIn s.ptr A S K a (memsetBytes s.len.toNat (some v)))) :=
  fillSlice_region (w := .w32) hn

/-- `fillSlice_region` at the slice type of a 64-bit target. -/
@[fsym] theorem fillSlice_w64 {s : Slice} {v : BitVec 8} (hn : s.len.toNat = bs.size) :
    FTotalTriple (up (regionIn s.ptr A S K a bs)) (FillModel.fillSlice .w64 (s, v))
      (fun _ => up (regionIn s.ptr A S K a (memsetBytes s.len.toNat (some v)))) :=
  fillSlice_region (w := .w64) hn

/-- `clearTail` keeps the first `keep` bytes, clears the others and returns how many it cleared. -/
theorem clearTail_spec (buf : Ptr) (len keep : BitVec _) (hlen : len.toNat = bs.size) :
    FTotalTriple (up (regionIn buf A S K 1 bs)) (clearTail buf len keep)
      (fun r => ⟪r.toNat = len.toNat - keep.toNat⟫ ⋆
        up (regionIn buf A S K 1 (bs.extract 0 keep.toNat ++
          memsetBytes (len.toNat - keep.toNat) (some 0#8)))) := by
  -- Where nothing is left to clear, the bytes are the old ones.
  have none_left (h : len.toNat ≤ keep.toNat) : bs = bs.extract 0 keep.toNat ++
      memsetBytes (len.toNat - keep.toNat) (some 0#8) := by
    rw [Array.extract_eq_self_of_le (hlen ▸ h), Nat.sub_eq_zero_of_le h, memsetBytes_byte,
      Array.replicate_zero, Array.append_empty]
  fsym

/-- `clearAll` clears the whole buffer. -/
theorem clearAll_spec (buf : Ptr) (len : BitVec _) (hlen : len.toNat = bs.size) :
    FTotalTriple (up (regionIn buf A S K 1 bs)) (clearAll buf len)
      (fun _ => up (regionIn buf A S K 1 (memsetBytes len.toNat (some 0#8)))) := by
  fsym

end RegistryWidth.Proofs
