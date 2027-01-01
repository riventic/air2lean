import ZigLean.Sep.Mem.ItemCopy
import Air2Lean.SemCarried
import Air2Lean.SemConc

/-!
# Loads that nothing reads, in certificates

The generated code of a load that nothing reads checks the access and decodes no value (`Zig.loadDiscardBytes`).
`Sem.carryProgram` gives such a load the type of plain bytes, an array of `u8`, so the interpreter copies the bytes
and drops the copy. The copy of a `u8` never fails: an undefined byte stays undefined (`Zig.DecodesOrUndef`). So the
two do the same, for every size and both byte orders (`copyAt_discard`, `liftMem_copyAt_discard`). Where a proof has
opened the step before the copy is dropped, the two rests are compared for every copy (`discard_congr`).
-/

namespace Air2Lean.Sem

open Zig

variable {Tgt α β : Type}

/-- The copy gives bytes from every memory. -/
class CopyGives (c : Bytes.Copy) : Prop where
  gives : ∀ blocks bs, ∃ cs, c blocks bs = pure cs

/-- A copy as one value, of a type whose decode fails on undefined bytes only. -/
instance CopyGives.leaf [Enc α] [DecodesOrUndef α] : CopyGives (Bytes.Copy.leaf α) := by
  refine ⟨fun blocks bs => ?_⟩
  have h : (∃ v : α, decodeLoad blocks bs = pure v) ∨ (decodeLoad blocks bs : Result α) = throw .unspecified := by
    rcases DecodesOrUndef.decode (T := α) bs with ⟨v, h⟩ | h
    · exact .inl ⟨v, by unfold decodeLoad; rw [h]; rfl⟩
    · have retry : (decodeLoad blocks bs : Result α) =
          if bs.any Byte.isPtrFrag then Enc.decode (exposeBytes blocks bs) else throw .unspecified := by
        unfold decodeLoad; rw [h]
        show ExceptT.mk (if bs.any Byte.isPtrFrag then (Enc.decode (exposeBytes blocks bs) : Result α).run
          else some (.error .unspecified)) = _
        split <;> rfl
      rw [retry]
      split
      · exact DecodesOrUndef.decode _
      · exact .inr rfl
  unfold Bytes.Copy.leaf
  rcases h with ⟨v, h⟩ | h <;> rw [h] <;> exact ⟨_, rfl⟩

instance CopyGives.items {c : Bytes.Copy} [h : CopyGives c] (n size : Nat) : CopyGives (Bytes.Copy.items n size c) := by
  refine ⟨fun blocks bs =>
    ⟨((Array.range n).map fun i => (h.gives blocks (bs.extract (i * size) (i * size + size))).choose).flatten, ?_⟩⟩
  unfold Bytes.Copy.items
  rw [show (fun i => c blocks (bs.extract (i * size) (i * size + size))) =
    fun i => pure (h.gives blocks (bs.extract (i * size) (i * size + size))).choose from
      funext fun i => (h.gives _ _).choose_spec]
  simp

/-- A big-endian integer decodes, or it has an undefined byte. -/
instance decodesOrUndef_big (n : Nat) : @DecodesOrUndef (BitVec n) Zig.BigEndian.encBitVec :=
  @DecodesOrUndef.mk _ Zig.BigEndian.encBitVec fun bs =>
    DecodesOrUndef.decode (T := BitVec n) (bs.extract 0 ((n + 7) / 8)).reverse

variable {c : Bytes.Copy} [h : CopyGives c]

/-- The rests of a run after a load that nothing reads, equal for every copy of its bytes. -/
theorem discard_congr {size al : Nat} {p : Zig.Ptr} {m : Mem} {f : Array Byte × Mem → Result β} {g : Unit × Mem → Result β}
    (hk : ∀ cs m', f (cs, m') = g ((), m')) :
    (copyAt size al p c).run m >>= f = (Zig.loadDiscardBytes size al p).run m >>= g := by
  rw [Zig.loadDiscardBytes_eq]
  simp only [copyAt, Zig.loadCopy, StateT.run_bind, bind_assoc]
  refine bind_congr fun r => ?_
  obtain ⟨cs, hc⟩ := h.gives r.2.blocks r.1
  simp only [StateT.run_get, pure_bind, hc]
  exact hk cs r.2

/-- `discard_congr` where the load is the last step. -/
theorem discard_congr_map {size al : Nat} {p : Zig.Ptr} {m : Mem} {f : Array Byte × Mem → β} {g : Unit × Mem → β}
    (hk : ∀ cs m', f (cs, m') = g ((), m')) :
    f <$> (copyAt size al p c).run m = g <$> (Zig.loadDiscardBytes size al p).run m := by
  rw [map_eq_pure_bind, map_eq_pure_bind]
  exact discard_congr fun cs m' => congrArg pure (hk cs m')

/-- A load whose copy is dropped checks the access and no more. -/
@[air_sem] theorem copyAt_discard (size al : Nat) (p : Zig.Ptr) (k : MemM β) :
    (copyAt size al p c >>= fun _ => k) = Zig.loadDiscardBytes size al p >>= fun _ => k := by
  apply StateT.ext; intro m
  rw [StateT.run_bind, StateT.run_bind]
  exact discard_congr fun _ _ => rfl

/-- `copyAt_discard` in a concurrent function. -/
@[air_sem] theorem liftMem_copyAt_discard (size al : Nat) (p : Zig.Ptr) (k : ConcM Tgt β) :
    (ConcM.liftMem (copyAt size al p c) >>= fun _ => k) = ConcM.liftMem (Zig.loadDiscardBytes size al p) >>= fun _ => k := by
  have h := congrArg (ConcM.liftMem (Tgt := Tgt)) (copyAt_discard (c := c) size al p (pure ()))
  rw [bind_pure_unit, Zig.Auto.liftMem_bind] at h
  rw [← h, bind_assoc]
  refine bind_congr fun _ => ?_
  rw [Zig.CNorm.liftMem_pure, pure_bind]

/-- `discard_congr` in a concurrent function. -/
theorem discard_congrC {size al : Nat} {p : Zig.Ptr} {f : Array Byte → ConcM Tgt β} {g : Unit → ConcM Tgt β}
    (hk : ∀ cs, f cs = g ()) :
    ConcM.liftMem (copyAt size al p c) >>= f = ConcM.liftMem (Zig.loadDiscardBytes size al p) >>= g := by
  rw [show f = fun _ => g () from funext hk]
  exact liftMem_copyAt_discard size al p (g ())

end Air2Lean.Sem
