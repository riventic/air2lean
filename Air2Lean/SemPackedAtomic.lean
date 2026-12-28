import Air2Lean.SemConc
import Air2Lean.SemStruct

/-!
# Atomic ops on the bits of a value, in certificates

An atomic op on an enum (or another value that is stored as bits) goes through the type's `Zig.Packed` dictionary:
the interpreter through its own over `Value`s (`PackedDict`), the generated code through the registered instance.
`PackedVia` says that the two give the same bits and read the same value; every op then is the generated one mapped
through the encoding. One rule per op, for every type, both byte orders and every order of the op.
-/

namespace Air2Lean.Sem

open Zig (ConcM MemM Result)

namespace Cert

variable {Tgt σ : Type}

/-- The dictionary `d` over `Value`s and the generated one of the Lean type `E` agree on the encoding `enc`. -/
structure PackedVia {E : Type} (d : PackedDict) (i : Zig.Packed E d.bits) (enc : E → Value) : Prop where
  ok : ∀ a, d.ok (enc a) = true
  toBits : ∀ a, d.inst.toBits (enc a) = i.toBits a
  /-- The determined bits: what a store through a pointer to bits writes (`Air2Lean/CertPlace.lean`). -/
  mask : ∀ a, d.inst.mask (enc a) = i.mask a
  ofBits : ∀ b, @Zig.Packed.ofBits? Value d.bits d.inst b = enc <$> @Zig.Packed.ofBits? E d.bits i b

theorem lift_map {α β : Type} (g : α → β) (x : Result α) :
    (StateT.lift (g <$> x) : MemM β) = g <$> StateT.lift x := by
  funext m
  show (g <$> x >>= fun a => pure (a, m)) = (fun p => (g p.1, p.2)) <$> (x >>= fun a => pure (a, m))
  rw [bind_map_left, map_bind]
  simp

section
variable {E : Type} {d : PackedDict} [i : Zig.Packed E d.bits] {enc : E → Value} (h : PackedVia d i enc)
  (o : Zig.ByteOrder) (r s l : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) (x y : E)
include h

private theorem callMC_via (m : MemM (BitVec d.bits)) :
    (Zig.callMC (m >>= fun b => StateT.lift (@Zig.Packed.ofBits? Value d.bits d.inst b)) : Zig.CM Tgt σ Value) =
      enc <$> Zig.callMC (m >>= fun b => StateT.lift (@Zig.Packed.ofBits? E d.bits i b)) := by
  rw [map_callMC, map_bind]
  exact congrArg _ (bind_congr fun b => by rw [h.ofBits, lift_map])

private theorem callRC_via (m : Zig.CM Tgt σ (BitVec d.bits)) :
    (m >>= fun b => Zig.callRC (@Zig.Packed.ofBits? Value d.bits d.inst b)) =
      enc <$> (m >>= fun b => Zig.callRC (@Zig.Packed.ofBits? E d.bits i b)) := by
  rw [map_bind]
  exact bind_congr fun b => by rw [h.ofBits, map_callRC]

theorem atomicLoadBits_via : (atomicLoadBits o (some r) a p d : Zig.CM Tgt Frame Value) =
    enc <$> (match o with
      | .little => Zig.atomicLoadAsC E r a p
      | .big => Zig.atomicLoadAsCOf .big E r a p) := by
  cases o
  · exact (bind_congr fun _ => callMC_via h _).trans (map_bind ..).symm
  · exact callRC_via h _

theorem atomicLoadBits_via_unordered : (atomicLoadBits o none a p d : Zig.CM Tgt Frame Value) =
    enc <$> (match o with
      | .little => Zig.atomicLoadUnorderedAsC E a p
      | .big => Zig.atomicLoadUnorderedAsCOf .big E a p) := by
  cases o
  · exact (bind_congr fun _ => callMC_via h _).trans (map_bind ..).symm
  · exact callRC_via h _

theorem atomicStoreBits_via : (atomicStoreBits o (some r) a p d (enc x) : Zig.CM Tgt Frame Unit) = match o with
    | .little => Zig.atomicStoreAsC r a p x
    | .big => Zig.atomicStoreAsCOf .big r a p x := by
  cases o <;> simp only [atomicStoreBits]
  · unfold Zig.atomicStoreAsC Zig.atomicStoreAs; rw [h.toBits]
  · unfold Zig.atomicStoreAsCOf; rw [h.toBits]

theorem atomicStoreBits_via_unordered : (atomicStoreBits o none a p d (enc x) : Zig.CM Tgt Frame Unit) =
    match o with
      | .little => Zig.atomicStoreUnorderedAsC a p x
      | .big => Zig.atomicStoreUnorderedAsCOf .big a p x := by
  cases o <;> simp only [atomicStoreBits]
  · unfold Zig.atomicStoreUnorderedAsC Zig.atomicStoreUnorderedAsAt; rw [h.toBits]
  · unfold Zig.atomicStoreUnorderedAsCOf; rw [h.toBits]

theorem atomicRmwBits_via (op : RmwOp) : (atomicRmwBits o op r a p d (enc x) : Zig.CM Tgt Frame Value) =
    enc <$> (match o with
      | .little => Zig.atomicRmwAsC (rmwOf op) r a p x
      | .big => Zig.atomicRmwAsCOf .big (rmwOf op) r a p x) := by
  cases o <;> simp only [atomicRmwBits]
  · unfold Zig.atomicRmwAsC Zig.atomicRmwAs
    rw [h.toBits]
    exact (bind_congr fun _ => callMC_via h _).trans (map_bind ..).symm
  · unfold Zig.atomicRmwAsCOf
    rw [h.toBits]
    exact callRC_via h _

theorem cmpxchgBits_via (weak : Bool) :
    (cmpxchgBits o weak s l a p d (enc x) (enc y) : Zig.CM Tgt Frame Value) =
      Value.ofOpt enc <$> (match o, weak with
        | .little, true => Zig.cmpxchgWeakAsC s l a p x y
        | .little, false => Zig.cmpxchgAsC s l a p x y
        | .big, true => Zig.cmpxchgWeakAsCOf .big s l a p x y
        | .big, false => Zig.cmpxchgAsCOf .big s l a p x y) := by
  have hm : ∀ b, (Value.ofOpt id <$> (some <$> StateT.lift (@Zig.Packed.ofBits? Value d.bits d.inst b)) : MemM Value) =
      Value.ofOpt enc <$> (some <$> StateT.lift (@Zig.Packed.ofBits? E d.bits i b)) := fun b => by
    rw [h.ofBits, lift_map, Functor.map_map, Functor.map_map, Functor.map_map]; rfl
  have hc : ∀ b, (Value.ofOpt id <$> (some <$> Zig.callRC (@Zig.Packed.ofBits? Value d.bits d.inst b)) :
      Zig.CM Tgt Frame Value) = Value.ofOpt enc <$> (some <$> Zig.callRC (@Zig.Packed.ofBits? E d.bits i b)) := fun b => by
    rw [h.ofBits, ← map_callRC, Functor.map_map, Functor.map_map, Functor.map_map]; rfl
  cases o <;> cases weak <;> simp only [cmpxchgBits]
  · unfold Zig.cmpxchgAsC Zig.cmpxchgAs
    rw [map_bind, map_bind, h.toBits, h.toBits]
    exact bind_congr fun _ => callMC_map_congr _ fun b => by cases b with | none => rfl | some b => exact hm b
  · unfold Zig.cmpxchgWeakAsC Zig.cmpxchgWeakAs
    rw [map_bind, map_bind, h.toBits, h.toBits]
    exact bind_congr fun _ => callMC_map_congr _ fun b => by cases b with | none => rfl | some b => exact hm b
  · unfold Zig.cmpxchgAsCOf
    rw [map_bind, map_bind, h.toBits, h.toBits]
    exact bind_congr fun b => by cases b with | none => rfl | some b => exact hc b
  · unfold Zig.cmpxchgWeakAsCOf
    rw [map_bind, map_bind, h.toBits, h.toBits]
    exact bind_congr fun b => by cases b with | none => rfl | some b => exact hc b

/-- The rules at any value `w` that encodes one (`Encodes`), as `Stored.storeEnc` is. -/
theorem packed_ok {dec : Value → E} {w : Value} (hw : Encodes enc dec w) : d.ok w = true := by
  have := h.ok (dec w); rwa [show enc (dec w) = w from hw] at this

theorem atomicStoreBits_at {dec : Value → E} {w : Value} (hw : Encodes enc dec w) :
    (atomicStoreBits o (some r) a p d w : Zig.CM Tgt Frame Unit) = match o with
      | .little => Zig.atomicStoreAsC r a p (dec w)
      | .big => Zig.atomicStoreAsCOf .big r a p (dec w) := by
  have := atomicStoreBits_via (Tgt := Tgt) h o r a p (dec w); rwa [show enc (dec w) = w from hw] at this

theorem atomicStoreBits_at_unordered {dec : Value → E} {w : Value} (hw : Encodes enc dec w) :
    (atomicStoreBits o none a p d w : Zig.CM Tgt Frame Unit) = match o with
      | .little => Zig.atomicStoreUnorderedAsC a p (dec w)
      | .big => Zig.atomicStoreUnorderedAsCOf .big a p (dec w) := by
  have := atomicStoreBits_via_unordered (Tgt := Tgt) h o a p (dec w); rwa [show enc (dec w) = w from hw] at this

theorem atomicRmwBits_at (op : RmwOp) {dec : Value → E} {w : Value} (hw : Encodes enc dec w) :
    (atomicRmwBits o op r a p d w : Zig.CM Tgt Frame Value) = enc <$> (match o with
      | .little => Zig.atomicRmwAsC (rmwOf op) r a p (dec w)
      | .big => Zig.atomicRmwAsCOf .big (rmwOf op) r a p (dec w)) := by
  have := atomicRmwBits_via (Tgt := Tgt) h o r a p (dec w) op; rwa [show enc (dec w) = w from hw] at this

theorem cmpxchgBits_at (weak : Bool) {dec : Value → E} {w v : Value} (hw : Encodes enc dec w)
    (hv : Encodes enc dec v) :
    (cmpxchgBits o weak s l a p d w v : Zig.CM Tgt Frame Value) = Value.ofOpt enc <$> (match o, weak with
        | .little, true => Zig.cmpxchgWeakAsC s l a p (dec w) (dec v)
        | .little, false => Zig.cmpxchgAsC s l a p (dec w) (dec v)
        | .big, true => Zig.cmpxchgWeakAsCOf .big s l a p (dec w) (dec v)
        | .big, false => Zig.cmpxchgAsCOf .big s l a p (dec w) (dec v)) := by
  have := cmpxchgBits_via (Tgt := Tgt) h o s l a p (dec w) (dec v) weak
  rwa [show enc (dec w) = w from hw, show enc (dec v) = v from hv] at this

end

/-- An enum: its tag's bits. The hypotheses are those of `Typed.enum` and `Stored.enum` about the generated type. -/
theorem PackedVia.enum {E : Type} {name : String} {tag : TyId} {fields : Array (String × Int)} {s : Bool} {w : Nat}
    {i : Zig.Packed E w} {bits : E → BitVec w} {dec : BitVec w → E} {ofInt : Int → Option E} {dflt : E}
    (hto : ∀ a, i.toBits a = bits a) (hm : ∀ a, i.mask a = BitVec.allOnes w)
    (hof : ∀ b, i.ofBits b = (ofInt (Zig.val s b)).getD dflt) (hvalid : ∀ b, i.valid b = (ofInt (Zig.val s b)).isSome)
    (hok : ∀ a, valOk (.enum name tag true fields) (.int s w (bits a)) = true)
    (hnamed : ∀ b, (Value.int s w b).named fields = (ofInt (Zig.val s b)).isSome)
    (hd : ∀ b, dec b = (ofInt (Zig.val s b)).getD dflt)
    (inv : ∀ v, (valOk (.int s w) v && valOk (.enum name tag true fields) v) = true →
      v = .int s w (bits (dec (v.toBV w)))) :
    PackedVia (enumPacked s w true fields) i (fun a => Value.int s w (bits a)) where
  ok a := by
    have h := hok a
    simp only [valOk, Bool.not_true, Bool.false_or] at h
    simp only [enumPacked, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, h]
  toBits a := by
    show (if h : w = w then (bits a).cast h else 0) = i.toBits a
    rw [hto, dite_eq_left rfl]; rfl
  mask a := (hm a).symm
  ofBits := by
    show ∀ b : BitVec w, (if (!true || (Value.int s w b).named fields) = true then pure (Value.int s w b) else throw .illegal :
        Zig.Result Value) =
      (fun a => Value.int s w (bits a)) <$> (if i.valid b = true then pure (i.ofBits b) else throw .illegal : Zig.Result E)
    intro b
    have hi := inv (.int s w b)
    simp only [hnamed, hd, Value.toBV, dite_true, valOk, BitVec.cast_eq] at hi
    rw [hvalid, hnamed, hof]
    cases ho : ofInt (Zig.val s b) with
    | none => rfl
    | some a =>
      have hb : b = bits a := by simpa [ho] using hi
      simp [← hb]

theorem asOptPtr_ofOpt (x : Option Zig.Ptr) : (Value.ofOpt Value.ptr x).asOptPtr = pure x := by cases x <;> rfl

attribute [air_sem] asOptPtr_ofOpt

end Cert

end Air2Lean.Sem
