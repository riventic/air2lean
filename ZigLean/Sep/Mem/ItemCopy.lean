import ZigLean.Mem.RawValue
import ZigLean.ReprCast
import ZigLean.Sep.Alloc.TryRegion
import ZigLean.Sep.Mem.Items

/-!
# Items of a copied array (`docs/proof-automation.md`)

Zig 0.14.1 and 0.15.2 lower `a[i]` of a local array to a `load` of the whole array and an item of the
loaded value. While some items are still undefined, the translation carries that value as its bytes
(`Zig.loadCopy`, `Air2Lean/UndefFlow.lean`) and decodes the item where it is read (`Bytes.item`).

`ItemsKept T n bs cs` is what the copy `cs` of the array bytes `bs` keeps: each of its `n` items that holds a value
in `bs` holds that value in `cs`. The copy of a region gives it (`regionLoadCopy`), and an item read of
the copy is then the item of the region (`copiedItem`, `copiedItemFirst`), as a load of the item in
place (`regionLoadItemOf`, `regionLoadFirst`).
-/

namespace Zig

open FAssn

/-- Bytes that hold no value of `T` are undefined ones: `Enc.decode` never fails with `.illegal`. -/
class DecodesOrUndef (T : Type) [Enc T] : Prop where
  decode : ∀ bs, (∃ v : T, Enc.decode bs = pure v) ∨ (Enc.decode bs : Result T) = throw .unspecified

instance (n : Nat) : DecodesOrUndef (BitVec n) where
  decode bs := by
    show (∃ v, intOfBytes n bs false = pure v) ∨ intOfBytes n bs false = throw .unspecified
    unfold intOfBytes
    rw [← Array.foldr_toList]
    generalize (bs.extract 0 ((n + 7) / 8)).zipIdx.toList = l
    induction l with
    | nil => exact .inl ⟨_, rfl⟩
    | cons x xs ih =>
      obtain ⟨b, i⟩ := x
      simp only [List.foldr_cons]
      rcases ih with ⟨v, h⟩ | h
      · rw [h, pure_bind]
        split
        · exact .inl ⟨_, rfl⟩
        · exact .inr rfl
      · rw [h]; exact .inr rfl

/-- Each of the first `n` items of `bs` that holds a value holds it in `cs`. A structure: `fsym` keeps the fact
folded. -/
structure ItemsKept (T : Type) [Enc T] (n : Nat) (bs cs : Array Byte) : Prop where
  item : ∀ i, i < n → ∀ v : T, Enc.decode (itemBytes T bs i) = pure v → Enc.decode (itemBytes T cs i) = pure v

section Copy

variable {T : Type} [Enc T] [LawfulEnc T] [DecodesOrUndef T]

/-- The copy of one item: its size, and its value if it holds one. -/
theorem copyLeaf_run (blocks : Array Block) (bs : Array Byte) :
    ∃ cs, Bytes.Copy.leaf T blocks bs = pure cs ∧ cs.size = Enc.size T ∧
      ∀ v : T, Enc.decode bs = pure v → Enc.decode cs = pure v := by
  have value (v : T) (h : (decodeLoad blocks bs : Result T) = pure v) :
      Bytes.Copy.leaf T blocks bs = pure (Enc.encode v) := by
    unfold Bytes.Copy.leaf; rw [h]; rfl
  have undef (h : (decodeLoad blocks bs : Result T) = throw .unspecified) :
      Bytes.Copy.leaf T blocks bs = pure (Array.replicate (Enc.size T) .undef) := by
    unfold Bytes.Copy.leaf; rw [h]; rfl
  rcases DecodesOrUndef.decode (T := T) bs with ⟨v, h⟩ | h
  · refine ⟨_, value v (decodeLoad_of_decode h), LawfulEnc.size_encode v, fun u hu => ?_⟩
    rw [h] at hu; cases hu; exact LawfulEnc.decode_encode v
  · have none (v : T) (hv : (Enc.decode bs : Result T) = pure v) : False := by rw [h] at hv; cases hv
    have retry : (decodeLoad blocks bs : Result T) =
        if bs.any Byte.isPtrFrag then Enc.decode (exposeBytes blocks bs) else throw .unspecified := by
      unfold decodeLoad; rw [h]
      show ExceptT.mk (if bs.any Byte.isPtrFrag then (Enc.decode (exposeBytes blocks bs) : Result T).run
        else some (.error .unspecified)) = _
      split <;> rfl
    have : (∃ v : T, decodeLoad blocks bs = pure v) ∨ (decodeLoad blocks bs : Result T) = throw .unspecified := by
      rw [retry]; split
      · exact DecodesOrUndef.decode _
      · exact .inr rfl
    rcases this with ⟨v, hv⟩ | hv
    · exact ⟨_, value v hv, LawfulEnc.size_encode v, fun u hu => (none u hu).elim⟩
    · exact ⟨_, undef hv, by simp, fun u hu => (none u hu).elim⟩

/-- The copy of `n` items keeps those that hold a value. -/
theorem copyItems_run (n : Nat) (blocks : Array Block) (bs : Array Byte) :
    ∃ cs, Bytes.Copy.items n (Enc.size T) (Bytes.Copy.leaf T) blocks bs = pure cs ∧ ItemsKept T n bs cs := by
  let g (i : Nat) := (copyLeaf_run (T := T) blocks (bs.extract (i * Enc.size T) (i * Enc.size T + Enc.size T))).choose
  have hg (i : Nat) := (copyLeaf_run (T := T) blocks
    (bs.extract (i * Enc.size T) (i * Enc.size T + Enc.size T))).choose_spec
  refine ⟨((Array.range n).map g).flatten, ?_, ⟨fun i hi v hv => ?_⟩⟩
  · unfold Bytes.Copy.items
    rw [show (fun i => Bytes.Copy.leaf T blocks (bs.extract (i * Enc.size T) (i * Enc.size T + Enc.size T))) =
      fun i => pure (g i) from funext fun i => (hg i).1]
    simp
  · have c := flatten_chunk (s := Enc.size T) ((Array.range n).map g) i
      (by intro a ha; obtain ⟨j, -, rfl⟩ := Array.mem_map.mp ha; exact (hg j).2.1) (by simpa using hi)
    rw [Nat.succ_mul] at c
    rw [itemBytes, Nat.mul_comm, c]
    simp only [Array.getElem_map, Array.getElem_range]
    exact (hg i).2.2 v (by rwa [itemBytes, Nat.mul_comm] at hv)

end Copy

namespace FTotalTriple

variable {T : Type} [Enc T]

/-- **The copy of an array of which some items may be undefined**, from the start of the region that holds it. -/
@[fsym] theorem regionLoadCopy [LawfulEnc T] [DecodesOrUndef T] {n sz sT al a A S : Nat} {K : BlockKind} {p : Ptr}
    {bs : Array Byte} (hpos : 0 < Enc.size T) (hn : 0 < n) (hsT : sT = Enc.size T) (hsz : sz = n * Enc.size T)
    (hfit : sz ≤ bs.size) (hal : al ∣ a) :
    FTotalTriple (up (regionIn p A S K a bs))
      (Zig.loadCopy (Vector T n) sz al p (Bytes.Copy.items n sT (Bytes.Copy.leaf T)))
      (fun cs => ⟪ItemsKept T n bs cs⟫ ⋆ up (regionIn p A S K a bs)) := by
  subst hsT
  have h0 : 0 < sz := hsz ▸ Nat.mul_pos hn hpos
  have hr := (ReadAt.regionIn (p := p) (A := A) (S := S) (K := K) (a := a) (bs := bs) (by omega)).shift (o := 0)
    (n := sz) hal (Nat.dvd_zero _) (by omega)
  simp only [Int.natCast_zero, Ptr.add_zero, Nat.zero_add] at hr
  unfold Zig.loadCopy
  refine (loadBytes_of hr h0 (by simp; omega)).bind fun x => FTotalTriple.lift fun hx => ?_
  subst hx
  refine FTotalTriple.of_run fun m r rF hh hp hs => ?_
  obtain ⟨cs, hc, hk⟩ := copyItems_run (T := T) n m.blocks (bs.extract 0 sz)
  refine ⟨cs, m, r, ?_, hh, sep_lift.mpr ⟨⟨fun i hi v hv => hk.item i hi v ?_⟩, hp⟩, hs⟩
  · show (liftM (Bytes.Copy.items n (Enc.size T) (Bytes.Copy.leaf T) m.blocks (bs.extract 0 sz)) : MemM _).run m = _
    rw [hc]; rfl
  · have hm : Enc.size T * i + Enc.size T ≤ sz := by
      rw [hsz, ← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hi
    rwa [itemBytes, Array.extract_extract, Nat.zero_add, Nat.zero_add, Nat.min_eq_left hm]

/-- **The bytes of an item** of an array carried as bytes. The index is a `usize` of any width. -/
@[fsym] theorem bytesItem {α : Type} {P : FAssn} {n sT w : Nat} {i : BitVec w} {bs : Bytes α}
    (hi : i.toNat < n) (hsT : sT = Enc.size T) :
    FTotalTriple P (StateT.lift (Bytes.item T bs n sT i) : MemM (Bytes T))
      (fun r => ⟪r = itemBytes T bs i.toNat⟫ ⋆ P) := by
  subst hsT
  unfold Bytes.item
  rw [ite_eq_left hi, Bytes.part, Nat.mul_comm]
  exact FTotalTriple.pure_read rfl

/-- **An item of a copied array** that holds a value in the bytes it was copied from (`ItemsKept`). -/
@[fsym] theorem copiedItem [Inhabited T] {P : FAssn} {n i : Nat} {bs cs : Array Byte}
    (hk : ItemsKept T n bs cs) (hit : HasItem T bs i) (hi : i < n) :
    FTotalTriple P (StateT.lift (Bytes.get T (α := T) (itemBytes T cs i) 0) : MemM T)
      (fun r => ⟪r = itemAt T bs i ∧ HasItem T bs i⟫ ⋆ P) := by
  have e : Bytes.get T (α := T) (itemBytes T cs i) 0 = pure (itemAt T bs i) := by
    rw [Bytes.get, itemBytes, Array.extract_extract, Nat.add_zero, Nat.zero_add, Nat.min_self]
    exact hk.item i hi _ hit.decode
  rw [e]
  exact (FTotalTriple.pure_read rfl).post fun _ _ h => have h := sep_lift.mp h; sep_lift.mpr ⟨⟨h.1, hit⟩, h.2⟩

/-- `copiedItem` of a region filled in order (`FirstItems`): the item by its index. -/
@[fsym] theorem copiedItemFirst {P : FAssn} {f : Nat → T} {n k i : Nat} {bs cs : Array Byte}
    (hk : ItemsKept T n bs cs) (h : FirstItems f bs k) (hik : i < k) (hi : i < n) :
    FTotalTriple P (StateT.lift (Bytes.get T (α := T) (itemBytes T cs i) 0) : MemM T)
      (fun r => ⟪r = f i⟫ ⋆ P) := by
  have : Inhabited T := ⟨f 0⟩
  exact (copiedItem hk (h.hasItem hik) hi).post fun _ _ hr =>
    have hr := sep_lift.mp hr; sep_lift.mpr ⟨hr.1.1.trans (h.itemAt_eq hik), hr.2⟩

end FTotalTriple

end Zig
