import Air2Lean.SemPackedAtomic

/-!
# Accesses through a pointer whose type names bits, in certificates

A bit-pointer and a pointer to a comptime-known lane of a vector name a *place* (`Sem.place?`): bits of a host
integer, or a cell at an offset (`Air2Lean/SemPlace.lean`). The interpreter reads and writes the bits through its
dictionary over `Value`s, the generated code through the registered instance of the Lean type. `PackedVia` relates
the two; a load and a store are then the generated ones, mapped through the encoding: one rule for the load and one
for the store, for every type, bit offset, host, byte order and kind of place (`BitRule`).

The rules of `PackedVia` itself are one per kind of type.
-/

namespace Air2Lean.Sem

open Zig (MemM Result Packed)

namespace Cert

/-! ## The dictionaries of the scalar types -/

theorem PackedVia.int (s : Bool) (w : Nat) :
    PackedVia (intPacked s w) (inferInstance : Packed (BitVec w) w) (Value.int s w) where
  ok _ := by simp [intPacked]
  toBits _ := dite_eq_left rfl
  mask _ := rfl
  ofBits _ := rfl

theorem PackedVia.bool : PackedVia boolPacked (inferInstance : Packed Bool 1) Value.bool where
  ok _ := rfl
  toBits _ := rfl
  mask _ := rfl
  ofBits _ := rfl

/-- A float: its bits, none of a NaN's determined on either side. -/
theorem PackedVia.float (fmt : Zig.FloatFmt) :
    PackedVia (floatPacked fmt) (inferInstance : Packed (Zig.Float fmt) fmt.width) (Value.float fmt) where
  ok _ := by simp [floatPacked]
  toBits _ := dite_eq_left rfl
  mask _ := dite_eq_left rfl
  ofBits _ := rfl

/-- An open enum: its tag's bits, each of them a value. -/
theorem PackedVia.openEnum {E : Type} {fields : Array (String × Int)} {s : Bool} {w : Nat} {i : Packed E w}
    {bits : E → BitVec w} (hto : ∀ a, i.toBits a = bits a) (hm : ∀ a, i.mask a = BitVec.allOnes w)
    (hof : ∀ b, bits (i.ofBits b) = b) (hv : ∀ b, i.valid b = true) :
    PackedVia (enumPacked s w false fields) i (fun a => Value.int s w (bits a)) where
  ok _ := by simp [enumPacked]
  toBits a := (dite_eq_left rfl).trans (hto a).symm
  mask a := (hm a).symm
  ofBits := by
    show ∀ b : BitVec w, (pure (Value.int s w b) : Result Value) =
      (fun a => Value.int s w (bits a)) <$> (if i.valid b = true then pure (i.ofBits b) else throw .illegal : Result E)
    intro b
    rw [hv, ite_eq_left rfl, map_pure, hof]

/-! ## A load and a store of bits -/

section
variable {E : Type} {d : PackedDict} [i : Packed E d.bits] {enc : E → Value} (h : PackedVia d i enc)
include h

/-- The bits that a store writes: none of a value with an undetermined bit. -/
theorem defBits?_via (a : E) : @Packed.defBits? Value d.bits d.inst (enc a) = Packed.defBits? a := by
  simp only [Packed.defBits?, h.toBits, h.mask]

theorem readPart_via (get : Array Zig.Byte → Option (BitVec d.bits)) (size align : Nat) (p : Zig.Ptr) :
    @readPart Value d.bits d.inst get size align p = enc <$> readPart E get size align p := by
  unfold readPart
  rw [map_bind]
  refine bind_congr fun bs => ?_
  cases get bs with
  | none => rfl
  | some b => exact (congrArg _ (h.ofBits b)).trans (lift_map enc _)

theorem _root_.Air2Lean.Sem.BitRule.load_via (r : BitRule) (o : Zig.ByteOrder) (host align off : Nat) (p : Zig.Ptr) :
    @BitRule.load r o Value d.bits d.inst host align off p = enc <$> r.load o E host align off p := by
  cases r with
  | field => exact readPart_via h (fun bs => Zig.readBits (o.arrange bs) off d.bits) _ _ _
  | padded size => exact readPart_via h (fun bs => Zig.readHostExt o host bs off d.bits) _ _ _
  | lane =>
    simp only [BitRule.load, Zig.loadLaneOf, map_bind]
    refine bind_congr fun bs => ?_
    split
    · exact (congrArg _ (h.ofBits _)).trans (lift_map enc _)
    · rfl

/-- A NaN's bits stay undefined through every kind of place (`Zig.writeLane`): `mask` is that of the value. -/
theorem _root_.Air2Lean.Sem.BitRule.store_via (r : BitRule) (o : Zig.ByteOrder) (host align off : Nat) (p : Zig.Ptr)
    (a : E) : @BitRule.store r o Value d.bits d.inst host align off p (enc a) = r.store o host align off p a := by
  cases r <;> simp only [BitRule.store, Zig.storeBitsOf, Zig.storeBitsExt, Zig.storeLaneOf, Zig.writeLane,
    defBits?_via h]

end

/-! The operation that a rule selects, by name: `rfl` between the two at a concrete type opens them down to the
bits. -/

section
variable {E : Type} {n : Nat} [Packed E n] (o : Zig.ByteOrder) (host align off : Nat) (p : Zig.Ptr) (a : E)

theorem loadBits_field : BitRule.field.load o E host align off p = Zig.loadBitsOf o E host align off p := rfl
theorem loadBits_padded (size : Nat) :
    (BitRule.padded size).load o E host align off p = Zig.loadBitsExt o host E size align off p := rfl
theorem loadBits_lane : BitRule.lane.load o E host align off p = Zig.loadLaneOf o E host align off p := rfl
theorem storeBits_field : BitRule.field.store o host align off p a = Zig.storeBitsOf o host align off p a := rfl
theorem storeBits_padded (size : Nat) :
    (BitRule.padded size).store o host align off p a = Zig.storeBitsExt o host size align off p a := rfl
theorem storeBits_lane : BitRule.lane.store o host align off p a = Zig.storeLaneOf o host align off p a := rfl

end

section
variable {E : Type} {d : PackedDict} [i : Packed E d.bits] {enc : E → Value} (h : PackedVia d i enc)
include h

/-- A load through a pointer to bits is the generated operation `g`. -/
theorem loadPlace_via {f : Func} {r : BitRule} {host align off : Nat} {g : Zig.Ptr → MemM E}
    (hg : ∀ q, r.load (byteOrder f) E host align off q = g q) (q : Zig.Ptr) :
    loadPlace f (.bits r host off d) align q = enc <$> g q := by
  rw [← hg]; exact r.load_via h ..

end

/-! ## A store of an operand

An operand is evaluated first; its value then goes into the place (`putPlace`). -/

/-- The store of the value `x` to the place `pl`. -/
def putPlace (f : Func) (pl : Place) (align : Nat) (q : Zig.Ptr) (x : Value) : MemM Unit :=
  match pl with
  | .bits r host off d =>
    if d.ok x then @BitRule.store r (byteOrder f) Value d.bits d.inst host align off q x else StateT.lift stuck
  | .cell .. => StateT.lift stuck

theorem storePlace_put (f : Func) (env : Env) {pl : Place} {r : BitRule} {host off : Nat} {d : PackedDict}
    (hp : pl = .bits r host off d) (align : Nat) (q : Zig.Ptr) {v : Val} (hv : v.isUndef = false)
    {exact : Bool} : storePlace f env pl align q v exact = (do putPlace f pl align q (← StateT.lift (operand f env v))) := by
  subst hp
  cases v <;> first | rfl | cases hv

/-- A store through a pointer to bits is the generated operation `g`. -/
theorem putPlace_via {E : Type} {d : PackedDict} [i : Packed E d.bits] {enc : E → Value} {dec : Value → E}
    (h : PackedVia d i enc) {f : Func} {r : BitRule} {host align off : Nat} {g : Zig.Ptr → E → MemM Unit}
    (hg : ∀ q a, r.store (byteOrder f) host align off q a = g q a) (q : Zig.Ptr) {x : Value}
    (hx : Encodes enc dec x) : putPlace f (.bits r host off d) align q x = g q (dec x) := by
  rw [← hg]
  exact (ite_eq_left (packed_ok h hx)).trans
    ((congrArg _ (show x = enc (dec x) from Eq.symm hx)).trans (r.store_via h ..))

attribute [air_sem] lanePtrAt laneIdx

end Cert

end Air2Lean.Sem
