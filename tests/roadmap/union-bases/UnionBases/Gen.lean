-- air2lean-profile: {"admission":"unqualified-build-mode","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_x86_64","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace UnionBases

inductive WideTag where
  | none
  | half
  | cells
  deriving Repr, Inhabited, DecidableEq

def WideTag.toBits : WideTag → BitVec 32
  | .none => (0 : BitVec 32)
  | .half => (1 : BitVec 32)
  | .cells => (2 : BitVec 32)

def WideTag.tags : Zig.TagTree WideTag :=
  (.node (.node .nil 0 .none .nil) 1 .half (.node .nil 2 .cells .nil))

def WideTag.ofInt? (v : Int) : Option WideTag := Zig.TagTree.find? WideTag.tags v

def WideTag.isNamed (_ : WideTag) : Bool := true

instance : Zig.Packed WideTag 32 where
  toBits := WideTag.toBits
  ofBits b := (WideTag.ofInt? (Zig.val false b)).getD default
  valid b := (WideTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc WideTag where
  size := 4
  align := 4
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    match WideTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive Wide where
  | none
  | half (v : BitVec 16)
  | cells (v : Vector (BitVec 16) 3)
  | undef_half (v : BitVec 16) (written : List String)
  | undef_cells (v : Vector (BitVec 16) 3) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def Wide.tag : Wide → WideTag
  | .none => .none
  | .half _ => .half
  | .undef_half _ _ => .half
  | .cells _ => .cells
  | .undef_cells _ _ => .cells

def Wide.get_none : Wide → Zig.Result (Unit)
  | .none => pure ()
  | _ => throw .illegal

def Wide.modify_none (_g : Unit → Unit) : Wide → Wide
  | .none => .none
  | _ => .none

def Wide.setTag_none : Wide → Wide
  | .none => .none
  | _ => .none

def Wide.get_half : Wide → Zig.Result (BitVec 16)
  | .half v => pure v
  | .undef_half _ _ => throw .unspecified
  | _ => throw .illegal

def Wide.modify_half (g : BitVec 16 → BitVec 16) : Wide → Wide
  | .half v => .half (g v)
  | .undef_half v w => .undef_half (g v) w
  | _ => .undef_half (g default) []

def Wide.setTag_half : Wide → Wide
  | .half v => .half v
  | .undef_half v w => .undef_half v w
  | _ => .undef_half default []

def Wide.set_half (v : BitVec 16) (_ : Wide) : Wide := .half v

def Wide.get_cells : Wide → Zig.Result (Vector (BitVec 16) 3)
  | .cells v => pure v
  | .undef_cells _ _ => throw .unspecified
  | _ => throw .illegal

def Wide.modify_cells (g : Vector (BitVec 16) 3 → Vector (BitVec 16) 3) : Wide → Wide
  | .cells v => .cells (g v)
  | .undef_cells v w => .undef_cells (g v) w
  | _ => .undef_cells (g default) []

def Wide.setTag_cells : Wide → Wide
  | .cells v => .cells v
  | .undef_cells v w => .undef_cells v w
  | _ => .undef_cells default []

def Wide.set_cells (v : Vector (BitVec 16) 3) (_ : Wide) : Wide := .cells v

/-- The arms of `Wide`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def Wide.encArms (d₀ : Zig.Enc (BitVec 16)) (d₁ : Zig.Enc (Vector (BitVec 16) 3)) : Zig.Enc.Arms Wide WideTag where
  parts v := match v with
    | .none => []
    | .half x₀ => [(4, d₀.encode x₀)]
    | .cells x₀ => [(4, d₁.encode x₀)]
    | .undef_half _ _ => []
    | .undef_cells _ _ => []
  decode t bs := match t with
    | .none => pure .none
    | .half => do pure (.half (← @Zig.Enc.decodeAt _ d₀ bs 4))
    | .cells => do pure (.cells (← @Zig.Enc.decodeAt _ d₁ bs 4))

instance : Zig.Enc Wide :=
  Zig.Enc.tagged 12 4 0 (inferInstance : Zig.Enc WideTag) Wide.tag (Wide.encArms (inferInstance : Zig.Enc (BitVec 16)) (inferInstance : Zig.Enc (Vector (BitVec 16) 3)))

structure Pair where
  lo : BitVec 16
  hi : BitVec 16
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Pair :=
  Zig.Enc.record 4 2 (fun (v : Pair) => (v.lo, v.hi)) (fun t => ({ lo := t.1, hi := t.2 } : Pair)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.Parts.last 2 (inferInstance : Zig.Enc (BitVec 16))))

inductive OuterTag where
  | inner
  | none
  deriving Repr, Inhabited, DecidableEq

def OuterTag.toBits : OuterTag → BitVec 64
  | .inner => (0 : BitVec 64)
  | .none => (1 : BitVec 64)

def OuterTag.tags : Zig.TagTree OuterTag :=
  (.node (.node .nil 0 .inner .nil) 1 .none .nil)

def OuterTag.ofInt? (v : Int) : Option OuterTag := Zig.TagTree.find? OuterTag.tags v

def OuterTag.isNamed (_ : OuterTag) : Bool := true

instance : Zig.Packed OuterTag 64 where
  toBits := OuterTag.toBits
  ofBits b := (OuterTag.ofInt? (Zig.val false b)).getD default
  valid b := (OuterTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc OuterTag where
  size := 8
  align := 8
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 64 ← Zig.Enc.decode bs
    match OuterTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive BareTag where
  | byte
  | pair
  deriving Repr, Inhabited, DecidableEq

def BareTag.toBits : BareTag → BitVec 1
  | .byte => (0 : BitVec 1)
  | .pair => (1 : BitVec 1)

def BareTag.tags : Zig.TagTree BareTag :=
  (.node (.node .nil 0 .byte .nil) 1 .pair .nil)

def BareTag.ofInt? (v : Int) : Option BareTag := Zig.TagTree.find? BareTag.tags v

def BareTag.isNamed (_ : BareTag) : Bool := true

instance : Zig.Packed BareTag 1 where
  toBits := BareTag.toBits
  ofBits b := (BareTag.ofInt? (Zig.val false b)).getD default
  valid b := (BareTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc BareTag where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 1).encode v.toBits
  decode bs := do
    let b : BitVec 1 ← (Zig.intEncExt .little false 1).decode bs
    match BareTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive Bare where
  | byte (v : BitVec 8)
  | pair (v : Vector (BitVec 8) 2)
  | undef_byte (v : BitVec 8) (written : List String)
  | undef_pair (v : Vector (BitVec 8) 2) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def Bare.tag : Bare → BareTag
  | .byte _ => .byte
  | .undef_byte _ _ => .byte
  | .pair _ => .pair
  | .undef_pair _ _ => .pair

def Bare.get_byte : Bare → Zig.Result (BitVec 8)
  | .byte v => pure v
  | .undef_byte _ _ => throw .unspecified
  | _ => throw .illegal

def Bare.modify_byte (g : BitVec 8 → BitVec 8) : Bare → Bare
  | .byte v => .byte (g v)
  | .undef_byte v w => .undef_byte (g v) w
  | _ => .undef_byte (g default) []

def Bare.setTag_byte : Bare → Bare
  | .byte v => .byte v
  | .undef_byte v w => .undef_byte v w
  | _ => .undef_byte default []

def Bare.set_byte (v : BitVec 8) (_ : Bare) : Bare := .byte v

def Bare.get_pair : Bare → Zig.Result (Vector (BitVec 8) 2)
  | .pair v => pure v
  | .undef_pair _ _ => throw .unspecified
  | _ => throw .illegal

def Bare.modify_pair (g : Vector (BitVec 8) 2 → Vector (BitVec 8) 2) : Bare → Bare
  | .pair v => .pair (g v)
  | .undef_pair v w => .undef_pair (g v) w
  | _ => .undef_pair (g default) []

def Bare.setTag_pair : Bare → Bare
  | .pair v => .pair v
  | .undef_pair v w => .undef_pair v w
  | _ => .undef_pair default []

def Bare.set_pair (v : Vector (BitVec 8) 2) (_ : Bare) : Bare := .pair v

/-- The arms of `Bare`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def Bare.encArms (d₀ : Zig.Enc (BitVec 8)) (d₁ : Zig.Enc (Vector (BitVec 8) 2)) : Zig.Enc.Arms Bare BareTag where
  parts v := match v with
    | .byte x₀ => [(1, d₀.encode x₀)]
    | .pair x₀ => [(1, d₁.encode x₀)]
    | .undef_byte _ _ => []
    | .undef_pair _ _ => []
  decode t bs := match t with
    | .byte => do pure (.byte (← @Zig.Enc.decodeAt _ d₀ bs 1))
    | .pair => do pure (.pair (← @Zig.Enc.decodeAt _ d₁ bs 1))

instance : Zig.Enc Bare :=
  Zig.Enc.tagged 3 1 0 (inferInstance : Zig.Enc BareTag) Bare.tag (Bare.encArms (inferInstance : Zig.Enc (BitVec 8)) (inferInstance : Zig.Enc (Vector (BitVec 8) 2)))

structure Inner where
  a : BitVec 8
  bare : Bare
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Inner :=
  Zig.Enc.record 4 1 (fun (v : Inner) => (v.a, v.bare)) (fun t => ({ a := t.1, bare := t.2 } : Inner)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.last 1 (inferInstance : Zig.Enc (Bare))))

inductive Outer where
  | inner (v : Inner)
  | none
  | undef_inner (v : Inner) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def Outer.tag : Outer → OuterTag
  | .inner _ => .inner
  | .undef_inner _ _ => .inner
  | .none => .none

def Outer.get_inner : Outer → Zig.Result (Inner)
  | .inner v => pure v
  | .undef_inner _ _ => throw .unspecified
  | _ => throw .illegal

def Outer.modify_inner (g : Inner → Inner) : Outer → Outer
  | .inner v => .inner (g v)
  | .undef_inner v w => .undef_inner (g v) w
  | _ => .undef_inner (g default) []

def Outer.setTag_inner : Outer → Outer
  | .inner v => .inner v
  | .undef_inner v w => .undef_inner v w
  | _ => .undef_inner default []

def Outer.set_inner (v : Inner) (_ : Outer) : Outer := .inner v

def Outer.setField_inner (k : String) (g : Inner → Inner) : Outer → Outer
  | .inner v => .inner (g v)
  | .undef_inner v w => if ["a", "bare"].all (k :: w).contains then .inner (g v) else .undef_inner (g v) (k :: w)
  | _ => if ["a", "bare"].all ([k]).contains then .inner (g default) else .undef_inner (g default) ([k])

def Outer.get_none : Outer → Zig.Result (Unit)
  | .none => pure ()
  | _ => throw .illegal

def Outer.modify_none (_g : Unit → Unit) : Outer → Outer
  | .none => .none
  | _ => .none

def Outer.setTag_none : Outer → Outer
  | .none => .none
  | _ => .none

/-- The arms of `Outer`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def Outer.encArms (d₀ : Zig.Enc (Inner)) : Zig.Enc.Arms Outer OuterTag where
  parts v := match v with
    | .inner x₀ => [(8, d₀.encode x₀)]
    | .none => []
    | .undef_inner _ _ => []
  decode t bs := match t with
    | .inner => do pure (.inner (← @Zig.Enc.decodeAt _ d₀ bs 8))
    | .none => pure .none

instance : Zig.Enc Outer :=
  Zig.Enc.tagged 16 8 0 (inferInstance : Zig.Enc OuterTag) Outer.tag (Outer.encArms (inferInstance : Zig.Enc (Inner)))

inductive MixedTag where
  | res
  | raw
  deriving Repr, Inhabited, DecidableEq

def MixedTag.toBits : MixedTag → BitVec 32
  | .res => (0 : BitVec 32)
  | .raw => (1 : BitVec 32)

def MixedTag.tags : Zig.TagTree MixedTag :=
  (.node (.node .nil 0 .res .nil) 1 .raw .nil)

def MixedTag.ofInt? (v : Int) : Option MixedTag := Zig.TagTree.find? MixedTag.tags v

def MixedTag.isNamed (_ : MixedTag) : Bool := true

instance : Zig.Packed MixedTag 32 where
  toBits := MixedTag.toBits
  ofBits b := (MixedTag.ofInt? (Zig.val false b)).getD default
  valid b := (MixedTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc MixedTag where
  size := 4
  align := 4
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    match MixedTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive Mixed where
  | res (v : Except Zig.ErrName (Vector (BitVec 8) 2))
  | raw (v : Vector (BitVec 8) 4)
  | undef_res (v : Except Zig.ErrName (Vector (BitVec 8) 2)) (written : List String)
  | undef_raw (v : Vector (BitVec 8) 4) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def Mixed.tag : Mixed → MixedTag
  | .res _ => .res
  | .undef_res _ _ => .res
  | .raw _ => .raw
  | .undef_raw _ _ => .raw

def Mixed.get_res : Mixed → Zig.Result (Except Zig.ErrName (Vector (BitVec 8) 2))
  | .res v => pure v
  | .undef_res _ _ => throw .unspecified
  | _ => throw .illegal

def Mixed.modify_res (g : Except Zig.ErrName (Vector (BitVec 8) 2) → Except Zig.ErrName (Vector (BitVec 8) 2)) : Mixed → Mixed
  | .res v => .res (g v)
  | .undef_res v w => .undef_res (g v) w
  | _ => .undef_res (g default) []

def Mixed.setTag_res : Mixed → Mixed
  | .res v => .res v
  | .undef_res v w => .undef_res v w
  | _ => .undef_res default []

def Mixed.set_res (v : Except Zig.ErrName (Vector (BitVec 8) 2)) (_ : Mixed) : Mixed := .res v

def Mixed.get_raw : Mixed → Zig.Result (Vector (BitVec 8) 4)
  | .raw v => pure v
  | .undef_raw _ _ => throw .unspecified
  | _ => throw .illegal

def Mixed.modify_raw (g : Vector (BitVec 8) 4 → Vector (BitVec 8) 4) : Mixed → Mixed
  | .raw v => .raw (g v)
  | .undef_raw v w => .undef_raw (g v) w
  | _ => .undef_raw (g default) []

def Mixed.setTag_raw : Mixed → Mixed
  | .raw v => .raw v
  | .undef_raw v w => .undef_raw v w
  | _ => .undef_raw default []

def Mixed.set_raw (v : Vector (BitVec 8) 4) (_ : Mixed) : Mixed := .raw v

/-- The arms of `Mixed`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def Mixed.encArms (d₀ : Zig.Enc (Except Zig.ErrName (Vector (BitVec 8) 2))) (d₁ : Zig.Enc (Vector (BitVec 8) 4)) : Zig.Enc.Arms Mixed MixedTag where
  parts v := match v with
    | .res x₀ => [(4, d₀.encode x₀)]
    | .raw x₀ => [(4, d₁.encode x₀)]
    | .undef_res _ _ => []
    | .undef_raw _ _ => []
  decode t bs := match t with
    | .res => do pure (.res (← @Zig.Enc.decodeAt _ d₀ bs 4))
    | .raw => do pure (.raw (← @Zig.Enc.decodeAt _ d₁ bs 4))

instance : Zig.Enc Mixed :=
  Zig.Enc.tagged 8 4 0 (inferInstance : Zig.Enc MixedTag) Mixed.tag (Mixed.encArms (Zig.errorUnionEnc (⟨#["Bad"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Vector (BitVec 8) 2)))) (inferInstance : Zig.Enc (Vector (BitVec 8) 4)))

inductive LowTag where
  | wide
  | pair
  deriving Repr, Inhabited, DecidableEq

def LowTag.toBits : LowTag → BitVec 1
  | .wide => (0 : BitVec 1)
  | .pair => (1 : BitVec 1)

def LowTag.tags : Zig.TagTree LowTag :=
  (.node (.node .nil 0 .wide .nil) 1 .pair .nil)

def LowTag.ofInt? (v : Int) : Option LowTag := Zig.TagTree.find? LowTag.tags v

def LowTag.isNamed (_ : LowTag) : Bool := true

instance : Zig.Packed LowTag 1 where
  toBits := LowTag.toBits
  ofBits b := (LowTag.ofInt? (Zig.val false b)).getD default
  valid b := (LowTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc LowTag where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 1).encode v.toBits
  decode bs := do
    let b : BitVec 1 ← (Zig.intEncExt .little false 1).decode bs
    match LowTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive Low where
  | wide (v : BitVec 64)
  | pair (v : Vector (BitVec 8) 2)
  | undef_wide (v : BitVec 64) (written : List String)
  | undef_pair (v : Vector (BitVec 8) 2) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def Low.tag : Low → LowTag
  | .wide _ => .wide
  | .undef_wide _ _ => .wide
  | .pair _ => .pair
  | .undef_pair _ _ => .pair

def Low.get_wide : Low → Zig.Result (BitVec 64)
  | .wide v => pure v
  | .undef_wide _ _ => throw .unspecified
  | _ => throw .illegal

def Low.modify_wide (g : BitVec 64 → BitVec 64) : Low → Low
  | .wide v => .wide (g v)
  | .undef_wide v w => .undef_wide (g v) w
  | _ => .undef_wide (g default) []

def Low.setTag_wide : Low → Low
  | .wide v => .wide v
  | .undef_wide v w => .undef_wide v w
  | _ => .undef_wide default []

def Low.set_wide (v : BitVec 64) (_ : Low) : Low := .wide v

def Low.get_pair : Low → Zig.Result (Vector (BitVec 8) 2)
  | .pair v => pure v
  | .undef_pair _ _ => throw .unspecified
  | _ => throw .illegal

def Low.modify_pair (g : Vector (BitVec 8) 2 → Vector (BitVec 8) 2) : Low → Low
  | .pair v => .pair (g v)
  | .undef_pair v w => .undef_pair (g v) w
  | _ => .undef_pair (g default) []

def Low.setTag_pair : Low → Low
  | .pair v => .pair v
  | .undef_pair v w => .undef_pair v w
  | _ => .undef_pair default []

def Low.set_pair (v : Vector (BitVec 8) 2) (_ : Low) : Low := .pair v

/-- The arms of `Low`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def Low.encArms (d₀ : Zig.Enc (BitVec 64)) (d₁ : Zig.Enc (Vector (BitVec 8) 2)) : Zig.Enc.Arms Low LowTag where
  parts v := match v with
    | .wide x₀ => [(0, d₀.encode x₀)]
    | .pair x₀ => [(0, d₁.encode x₀)]
    | .undef_wide _ _ => []
    | .undef_pair _ _ => []
  decode t bs := match t with
    | .wide => do pure (.wide (← @Zig.Enc.decodeAt _ d₀ bs 0))
    | .pair => do pure (.pair (← @Zig.Enc.decodeAt _ d₁ bs 0))

instance : Zig.Enc Low :=
  Zig.Enc.tagged 16 8 8 (inferInstance : Zig.Enc LowTag) Low.tag (Low.encArms (inferInstance : Zig.Enc (BitVec 64)) (inferInstance : Zig.Enc (Vector (BitVec 8) 2)))

structure Ext where
  bytes : Vector Zig.Byte 4
  deriving Repr, Inhabited, DecidableEq

def Ext.get_word (u : Ext) : Zig.Result (BitVec 32) := Zig.Raw.get (BitVec 32) u.bytes

def Ext.set_word (v : BitVec 32) (u : Ext) : Ext :=
  ⟨Zig.Raw.set u.bytes v⟩

def Ext.get_pair (u : Ext) : Zig.Result (Pair) := Zig.Raw.get (Pair) u.bytes

def Ext.set_pair (v : Pair) (u : Ext) : Ext :=
  ⟨Zig.Raw.set u.bytes v⟩

def Ext.get_bytes (u : Ext) : Zig.Result (Vector (BitVec 8) 4) := Zig.Raw.get (Vector (BitVec 8) 4) u.bytes

def Ext.set_bytes (v : Vector (BitVec 8) 4) (u : Ext) : Ext :=
  ⟨Zig.Raw.set u.bytes v⟩

instance : Zig.Enc Ext where
  size := 4
  align := 4
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 4 bs⟩

structure Holder where
  head : BitVec 32
  ext : Ext
  wide : Wide
  low : Low
  bare : Bare
  outer : Outer
  maybe : Option (Wide)
  res : Except Zig.ErrName (Ext)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Holder :=
  Zig.Enc.record 80 8 (fun (v : Holder) => (v.head, v.ext, v.wide, v.low, v.bare, v.outer, v.maybe, v.res)) (fun t => ({ head := t.1, ext := t.2.1, wide := t.2.2.1, low := t.2.2.2.1, bare := t.2.2.2.2.1, outer := t.2.2.2.2.2.1, maybe := t.2.2.2.2.2.2.1, res := t.2.2.2.2.2.2.2 } : Holder)) (Zig.Enc.Parts.cons 32 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.cons 36 (inferInstance : Zig.Enc (Ext)) (Zig.Enc.Parts.cons 40 (inferInstance : Zig.Enc (Wide)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Low)) (Zig.Enc.Parts.cons 76 (inferInstance : Zig.Enc (Bare)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Outer)) (Zig.Enc.Parts.cons 52 (inferInstance : Zig.Enc (Option (Wide))) (Zig.Enc.Parts.last 68 (Zig.errorUnionEnc (⟨#["Bad"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Ext))))))))))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: union_bases.table
  (Zig.Enc.encode (({ head := (1 : BitVec 32), ext := (⟨Zig.Raw.init 4 ((#v[(17 : BitVec 8), (34 : BitVec 8), (51 : BitVec 8), (68 : BitVec 8)] : Vector (BitVec 8) 4) : Vector (BitVec 8) 4)⟩ : Ext), wide := (Wide.cells (#v[(100 : BitVec 16), (101 : BitVec 16), (102 : BitVec 16)] : Vector (BitVec 16) 3)), low := (Low.pair (#v[(30 : BitVec 8), (31 : BitVec 8)] : Vector (BitVec 8) 2)), bare := (Bare.pair (#v[(40 : BitVec 8), (41 : BitVec 8)] : Vector (BitVec 8) 2)), outer := (Outer.inner ({ a := (50 : BitVec 8), bare := (Bare.pair (#v[(51 : BitVec 8), (52 : BitVec 8)] : Vector (BitVec 8) 2)) } : Inner)), maybe := (some (Wide.cells (#v[(200 : BitVec 16), (201 : BitVec 16), (202 : BitVec 16)] : Vector (BitVec 16) 3))), res := (.ok (⟨Zig.Raw.init 4 ((16909060 : BitVec 32) : BitVec 32)⟩ : Ext) : Except Zig.ErrName (Ext)) } : Holder) : Holder), 4, .constGlobal),
  -- 1: union_bases.mixed
  (Zig.Enc.encode ((Mixed.raw (#v[(60 : BitVec 8), (61 : BitVec 8), (62 : BitVec 8), (63 : BitVec 8)] : Vector (BitVec 8) 4)) : Mixed), 1, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure barePairPtrLocals where
  deriving Inhabited

inductive barePairPtrExit where
  | ret (v : Zig.Ptr)

def barePairPtr  : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    pure (.ret (⟨some 0, 78⟩ : Zig.Ptr))) : Zig.MM barePairPtrLocals barePairPtrExit).run' (default : barePairPtrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] barePairPtr

structure extBytePtrLocals where
  deriving Inhabited

inductive extBytePtrExit where
  | ret (v : Zig.Ptr)

def extBytePtr  : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    pure (.ret (⟨some 0, 38⟩ : Zig.Ptr))) : Zig.MM extBytePtrLocals extBytePtrExit).run' (default : extBytePtrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] extBytePtr

structure extHiPtrLocals where
  deriving Inhabited

inductive extHiPtrExit where
  | ret (v : Zig.Ptr)

def extHiPtr  : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    pure (.ret (⟨some 0, 38⟩ : Zig.Ptr))) : Zig.MM extHiPtrLocals extHiPtrExit).run' (default : extHiPtrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] extHiPtr

structure extWordPtrLocals where
  deriving Inhabited

inductive extWordPtrExit where
  | ret (v : Zig.Ptr)

def extWordPtr  : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    pure (.ret (⟨some 0, 36⟩ : Zig.Ptr))) : Zig.MM extWordPtrLocals extWordPtrExit).run' (default : extWordPtrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] extWordPtr

structure lowPairPtrLocals where
  deriving Inhabited

inductive lowPairPtrExit where
  | ret (v : Zig.Ptr)

def lowPairPtr  : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    pure (.ret (⟨some 0, 1⟩ : Zig.Ptr))) : Zig.MM lowPairPtrLocals lowPairPtrExit).run' (default : lowPairPtrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] lowPairPtr

structure maybeCellPtrLocals where
  deriving Inhabited

inductive maybeCellPtrExit where
  | ret (v : Zig.Ptr)

def maybeCellPtr  : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    pure (.ret (⟨some 0, 58⟩ : Zig.Ptr))) : Zig.MM maybeCellPtrLocals maybeCellPtrExit).run' (default : maybeCellPtrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] maybeCellPtr

structure mixedHighPtrLocals where
  deriving Inhabited

inductive mixedHighPtrExit where
  | ret (v : Zig.Ptr)

def mixedHighPtr  : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    pure (.ret (⟨some 1, 7⟩ : Zig.Ptr))) : Zig.MM mixedHighPtrLocals mixedHighPtrExit).run' (default : mixedHighPtrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mixedHighPtr

structure mixedLowPtrLocals where
  deriving Inhabited

inductive mixedLowPtrExit where
  | ret (v : Zig.Ptr)

def mixedLowPtr  : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    pure (.ret (⟨some 1, 5⟩ : Zig.Ptr))) : Zig.MM mixedLowPtrLocals mixedLowPtrExit).run' (default : mixedLowPtrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mixedLowPtr

structure outerPairPtrLocals where
  deriving Inhabited

inductive outerPairPtrExit where
  | ret (v : Zig.Ptr)

def outerPairPtr  : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    pure (.ret (⟨some 0, 27⟩ : Zig.Ptr))) : Zig.MM outerPairPtrLocals outerPairPtrExit).run' (default : outerPairPtrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] outerPairPtr

structure projectBareLocals where
  deriving Inhabited

inductive projectBareExit where
  | ret (v : Zig.Ptr)
  | br5

def projectBare (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrProject p0 (·.add 76))
    let i2 ← Zig.load (Bare) 1 i1
    let i3 ← pure (Bare.tag i2)
    let i4 ← pure (i3 == BareTag.pair)
    match ← ((do
      if i4 then (do
        pure .br5)
      else (do
        throw (.site projectBareLocals 8 .panic))) : Zig.MM projectBareLocals projectBareExit) with
    | .br5 => (do
      let i10 ← Zig.callM (Zig.ptrProject i1 (·.add 1))
      let i11 ← Zig.callM (Zig.ptrProject i10 (·.elem 1 (1 : BitVec 64)))
      pure (.ret i11))
    | e => pure e) : Zig.MM projectBareLocals projectBareExit).run' (default : projectBareLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] projectBare

structure projectWideLocals where
  deriving Inhabited

inductive projectWideExit where
  | ret (v : Zig.Ptr)
  | br5

def projectWide (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrProject p0 (·.add 40))
    let i2 ← Zig.load (Wide) 4 i1
    let i3 ← pure (Wide.tag i2)
    let i4 ← pure (i3 == WideTag.cells)
    match ← ((do
      if i4 then (do
        pure .br5)
      else (do
        throw (.site projectWideLocals 8 .panic))) : Zig.MM projectWideLocals projectWideExit) with
    | .br5 => (do
      let i10 ← Zig.callM (Zig.ptrProject i1 (·.add 4))
      let i11 ← Zig.callM (Zig.ptrProject i10 (·.elem 2 (2 : BitVec 64)))
      pure (.ret i11))
    | e => pure e) : Zig.MM projectWideLocals projectWideExit).run' (default : projectWideLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] projectWide

structure readExtByteLocals where
  deriving Inhabited

inductive readExtByteExit where
  | ret (v : BitVec 8)
  | br2

def readExtByte (p0 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let i1 ← pure (Zig.lt false p0 (4 : BitVec 64))
    match ← ((do
      if i1 then (do
        pure .br2)
      else (do
        throw (.site readExtByteLocals 5 .outOfBounds))) : Zig.MM readExtByteLocals readExtByteExit) with
    | .br2 => (do
      let i7 ← Zig.callM (Zig.checkIndex (4 : BitVec 64) p0 >>= fun _ => Zig.load (BitVec 8) 1 ((⟨some 0, 36⟩ : Zig.Ptr).elem 1 p0))
      pure (.ret i7))
    | e => pure e) : Zig.MM readExtByteLocals readExtByteExit).run' (default : readExtByteLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] readExtByte

structure readWideCellLocals where
  deriving Inhabited

inductive readWideCellExit where
  | ret (v : BitVec 16)
  | br2

def readWideCell (p0 : BitVec 64) : Zig.MemM (BitVec 16) := do
  let e ← ((do
    let i1 ← pure (Zig.lt false p0 (3 : BitVec 64))
    match ← ((do
      if i1 then (do
        pure .br2)
      else (do
        throw (.site readWideCellLocals 5 .outOfBounds))) : Zig.MM readWideCellLocals readWideCellExit) with
    | .br2 => (do
      let i7 ← Zig.callM (Zig.checkIndex (3 : BitVec 64) p0 >>= fun _ => Zig.load (BitVec 16) 2 ((⟨some 0, 44⟩ : Zig.Ptr).elem 2 p0))
      pure (.ret i7))
    | e => pure e) : Zig.MM readWideCellLocals readWideCellExit).run' (default : readWideCellLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] readWideCell

structure resBytePtrLocals where
  deriving Inhabited

inductive resBytePtrExit where
  | ret (v : Zig.Ptr)

def resBytePtr  : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    pure (.ret (⟨some 0, 71⟩ : Zig.Ptr))) : Zig.MM resBytePtrLocals resBytePtrExit).run' (default : resBytePtrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] resBytePtr

structure wideCellPtrLocals where
  deriving Inhabited

inductive wideCellPtrExit where
  | ret (v : Zig.Ptr)

def wideCellPtr  : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    pure (.ret (⟨some 0, 48⟩ : Zig.Ptr))) : Zig.MM wideCellPtrLocals wideCellPtrExit).run' (default : wideCellPtrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] wideCellPtr

structure wideSliceLocals where
  deriving Inhabited

inductive wideSliceExit where
  | ret (v : Zig.Slice)

def wideSlice  : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret (⟨(⟨some 0, 46⟩ : Zig.Ptr), (2 : BitVec 64)⟩ : Zig.Slice))) : Zig.MM wideSliceLocals wideSliceExit).run' (default : wideSliceLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] wideSlice

end UnionBases