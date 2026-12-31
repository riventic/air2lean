import ZigLean.Sep.Mem.ItemCopy
import Air2Lean.SemCarried
import Air2Lean.SemConc

/-!
# Loads that nothing reads, in certificates

The generated code of a load that nothing reads checks the access and decodes no value (`Zig.loadDiscardBytes`).
`Sem.carryProgram` gives such a load the type of plain bytes, an array of `u8`, so the interpreter copies the bytes
and drops the copy. The copy of a `u8` never fails: an undefined byte stays undefined (`Zig.DecodesOrUndef`). So the
two do the same, for every size and both byte orders (`copyAt_discard`, `liftMem_copyAt_discard`).
-/

namespace Air2Lean.Sem

open Zig

variable {Tgt α β : Type}

/-- The copy gives bytes from every memory. -/
def CopyGives (c : Bytes.Copy) : Prop := ∀ blocks bs, ∃ cs, c blocks bs = pure cs

/-- A copy as one value, of a type whose decode fails on undefined bytes only. -/
theorem CopyGives.leaf [Enc α] [DecodesOrUndef α] : CopyGives (Bytes.Copy.leaf α) := by
  intro blocks bs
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

theorem CopyGives.items {c : Bytes.Copy} (h : CopyGives c) (n size : Nat) : CopyGives (Bytes.Copy.items n size c) := by
  intro blocks bs
  refine ⟨((Array.range n).map fun i => (h blocks (bs.extract (i * size) (i * size + size))).choose).flatten, ?_⟩
  unfold Bytes.Copy.items
  rw [show (fun i => c blocks (bs.extract (i * size) (i * size + size))) =
    fun i => pure (h blocks (bs.extract (i * size) (i * size + size))).choose from funext fun i => (h _ _).choose_spec]
  simp

/-- A load whose copy is dropped checks the access and no more. -/
theorem CopyGives.discard {c : Bytes.Copy} (h : CopyGives c) (size al : Nat) (p : Zig.Ptr) (k : MemM β) :
    (copyAt size al p c >>= fun _ => k) = Zig.loadDiscardBytes size al p >>= fun _ => k := by
  rw [Zig.loadDiscardBytes_eq]
  simp only [copyAt, Zig.loadCopy, bind_assoc, pure_bind]
  refine bind_congr fun bs => ?_
  apply StateT.ext; intro m
  obtain ⟨cs, hc⟩ := h m.blocks bs
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hc]
  rfl

/-- `CopyGives.discard` in a concurrent function. -/
theorem CopyGives.discardC {c : Bytes.Copy} (h : CopyGives c) (size al : Nat) (p : Zig.Ptr) (k : ConcM Tgt β) :
    (ConcM.liftMem (copyAt size al p c) >>= fun _ => k) = ConcM.liftMem (Zig.loadDiscardBytes size al p) >>= fun _ => k := by
  have h := congrArg (ConcM.liftMem (Tgt := Tgt)) (h.discard size al p (pure ()))
  rw [bind_pure_unit, Zig.Auto.liftMem_bind] at h
  rw [← h, bind_assoc]
  refine bind_congr fun _ => ?_
  rw [Zig.CNorm.liftMem_pure, pure_bind]

/-! ## Plain bytes

The dictionary of `u8` is the registered instance of the profile's byte order. -/

/-- A big-endian integer decodes, or it has an undefined byte. -/
theorem decodesOrUndef_big (n : Nat) : @DecodesOrUndef (BitVec n) Zig.BigEndian.encBitVec :=
  @DecodesOrUndef.mk _ Zig.BigEndian.encBitVec fun bs =>
    DecodesOrUndef.decode (T := BitVec n) (bs.extract 0 ((n + 7) / 8)).reverse

theorem copyGives_bytes (n : Nat) : CopyGives (Bytes.Copy.items n 1 (Bytes.Copy.leaf (BitVec 8))) :=
  CopyGives.leaf.items n 1

theorem copyGives_bytesBig (n : Nat) :
    CopyGives (Bytes.Copy.items n 1 (@Bytes.Copy.leaf (BitVec 8) Zig.BigEndian.encBitVec)) :=
  (@CopyGives.leaf _ Zig.BigEndian.encBitVec (decodesOrUndef_big 8)).items n 1

theorem copyAt_discard (n size al : Nat) (p : Zig.Ptr) (k : MemM β) :
    (copyAt size al p (Bytes.Copy.items n 1 (Bytes.Copy.leaf (BitVec 8))) >>= fun _ => k) =
      Zig.loadDiscardBytes size al p >>= fun _ => k := (copyGives_bytes n).discard size al p k

theorem copyAt_discardBig (n size al : Nat) (p : Zig.Ptr) (k : MemM β) :
    (copyAt size al p (Bytes.Copy.items n 1 (@Bytes.Copy.leaf (BitVec 8) Zig.BigEndian.encBitVec)) >>= fun _ => k) =
      Zig.loadDiscardBytes size al p >>= fun _ => k := (copyGives_bytesBig n).discard size al p k

theorem liftMem_copyAt_discard (n size al : Nat) (p : Zig.Ptr) (k : ConcM Tgt β) :
    (ConcM.liftMem (copyAt size al p (Bytes.Copy.items n 1 (Bytes.Copy.leaf (BitVec 8)))) >>= fun _ => k) =
      ConcM.liftMem (Zig.loadDiscardBytes size al p) >>= fun _ => k := (copyGives_bytes n).discardC size al p k

theorem liftMem_copyAt_discardBig (n size al : Nat) (p : Zig.Ptr) (k : ConcM Tgt β) :
    (ConcM.liftMem (copyAt size al p (Bytes.Copy.items n 1 (@Bytes.Copy.leaf (BitVec 8) Zig.BigEndian.encBitVec))) >>=
      fun _ => k) = ConcM.liftMem (Zig.loadDiscardBytes size al p) >>= fun _ => k :=
  (copyGives_bytesBig n).discardC size al p k

attribute [air_sem] copyAt_discard copyAt_discardBig liftMem_copyAt_discard liftMem_copyAt_discardBig

end Air2Lean.Sem
