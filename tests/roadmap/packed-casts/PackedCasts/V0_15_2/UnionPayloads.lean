-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.16-musl","zig_version":"0.15.2"}}
import ZigLean


namespace PackedCasts.V0_15_2.UnionPayloads

inductive TS where
  | s
  | z
  deriving Repr, Inhabited, DecidableEq

def TS.toBits : TS → BitVec 16
  | .s => (0 : BitVec 16)
  | .z => (1 : BitVec 16)

def TS.tags : Zig.TagTree TS :=
  (.node (.node .nil 0 .s .nil) 1 .z .nil)

def TS.ofInt? (v : Int) : Option TS := Zig.TagTree.find? TS.tags v

def TS.isNamed (_ : TS) : Bool := true

instance : Zig.Packed TS 16 where
  toBits := TS.toBits
  ofBits b := (TS.ofInt? (Zig.val false b)).getD default
  valid b := (TS.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc TS where
  size := 2
  align := 2
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 16 ← Zig.Enc.decode bs
    match TS.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure Inner where
  e : Zig.ErrName
  y : BitVec 16
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Inner where
  size := 4
  align := 2
  encode v := Zig.Enc.fields 4 [(0, (letI : Zig.Enc (Zig.ErrName) := Zig.errorEnc (⟨#["C", "D"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.Enc.encode v.e)), (2, Zig.Enc.encode v.y)]
  decode bs := do pure { e := ← (letI : Zig.Enc (Zig.ErrName) := Zig.errorEnc (⟨#["C", "D"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.Enc.decodeAt bs 0), y := ← Zig.Enc.decodeAt bs 2 }

inductive US where
  | s (v : Inner)
  | z (v : BitVec 16)
  | undef_s (v : Inner) (written : List String)
  | undef_z (v : BitVec 16) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def US.tag : US → TS
  | .s _ => .s
  | .undef_s _ _ => .s
  | .z _ => .z
  | .undef_z _ _ => .z

def US.get_s : US → Zig.Result (Inner)
  | .s v => pure v
  | .undef_s _ _ => throw .unspecified
  | _ => throw .illegal

def US.modify_s (g : Inner → Inner) : US → US
  | .s v => .s (g v)
  | .undef_s v w => .undef_s (g v) w
  | _ => .undef_s (g default) []

def US.setTag_s : US → US
  | .s v => .s v
  | .undef_s v w => .undef_s v w
  | _ => .undef_s default []

def US.set_s (v : Inner) (_ : US) : US := .s v

def US.setField_s (k : String) (g : Inner → Inner) : US → US
  | .s v => .s (g v)
  | .undef_s v w => if ["e", "y"].all (k :: w).contains then .s (g v) else .undef_s (g v) (k :: w)
  | _ => if ["e", "y"].all ([k]).contains then .s (g default) else .undef_s (g default) ([k])

def US.get_z : US → Zig.Result (BitVec 16)
  | .z v => pure v
  | .undef_z _ _ => throw .unspecified
  | _ => throw .illegal

def US.modify_z (g : BitVec 16 → BitVec 16) : US → US
  | .z v => .z (g v)
  | .undef_z v w => .undef_z (g v) w
  | _ => .undef_z (g default) []

def US.setTag_z : US → US
  | .z v => .z v
  | .undef_z v w => .undef_z v w
  | _ => .undef_z default []

def US.set_z (v : BitVec 16) (_ : US) : US := .z v

/-- The arms of `US`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def US.encArms (d₀ : Zig.Enc (Inner)) (d₁ : Zig.Enc (BitVec 16)) : Zig.Enc.Arms US TS where
  parts v := match v with
    | .s x₀ => [(2, d₀.encode x₀)]
    | .z x₀ => [(2, d₁.encode x₀)]
    | .undef_s _ _ => []
    | .undef_z _ _ => []
  decode t bs := match t with
    | .s => do pure (.s (← @Zig.Enc.decodeAt _ d₀ bs 2))
    | .z => do pure (.z (← @Zig.Enc.decodeAt _ d₁ bs 2))

instance : Zig.Enc US :=
  Zig.Enc.tagged 6 2 0 (inferInstance : Zig.Enc TS) US.tag (US.encArms (inferInstance : Zig.Enc (Inner)) (inferInstance : Zig.Enc (BitVec 16)))

inductive UOptErrTag where
  | o
  | x
  deriving Repr, Inhabited, DecidableEq

def UOptErrTag.toBits : UOptErrTag → BitVec 1
  | .o => (0 : BitVec 1)
  | .x => (1 : BitVec 1)

def UOptErrTag.tags : Zig.TagTree UOptErrTag :=
  (.node (.node .nil 0 .o .nil) 1 .x .nil)

def UOptErrTag.ofInt? (v : Int) : Option UOptErrTag := Zig.TagTree.find? UOptErrTag.tags v

def UOptErrTag.isNamed (_ : UOptErrTag) : Bool := true

instance : Zig.Packed UOptErrTag 1 where
  toBits := UOptErrTag.toBits
  ofBits b := (UOptErrTag.ofInt? (Zig.val false b)).getD default
  valid b := (UOptErrTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc UOptErrTag where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 1 ← Zig.Enc.decode bs
    match UOptErrTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive UOptErr where
  | o (v : Option (Except Zig.ErrName (BitVec 8)))
  | x (v : BitVec 8)
  | undef_o (v : Option (Except Zig.ErrName (BitVec 8))) (written : List String)
  | undef_x (v : BitVec 8) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def UOptErr.tag : UOptErr → UOptErrTag
  | .o _ => .o
  | .undef_o _ _ => .o
  | .x _ => .x
  | .undef_x _ _ => .x

def UOptErr.get_o : UOptErr → Zig.Result (Option (Except Zig.ErrName (BitVec 8)))
  | .o v => pure v
  | .undef_o _ _ => throw .unspecified
  | _ => throw .illegal

def UOptErr.modify_o (g : Option (Except Zig.ErrName (BitVec 8)) → Option (Except Zig.ErrName (BitVec 8))) : UOptErr → UOptErr
  | .o v => .o (g v)
  | .undef_o v w => .undef_o (g v) w
  | _ => .undef_o (g default) []

def UOptErr.setTag_o : UOptErr → UOptErr
  | .o v => .o v
  | .undef_o v w => .undef_o v w
  | _ => .undef_o default []

def UOptErr.set_o (v : Option (Except Zig.ErrName (BitVec 8))) (_ : UOptErr) : UOptErr := .o v

def UOptErr.get_x : UOptErr → Zig.Result (BitVec 8)
  | .x v => pure v
  | .undef_x _ _ => throw .unspecified
  | _ => throw .illegal

def UOptErr.modify_x (g : BitVec 8 → BitVec 8) : UOptErr → UOptErr
  | .x v => .x (g v)
  | .undef_x v w => .undef_x (g v) w
  | _ => .undef_x (g default) []

def UOptErr.setTag_x : UOptErr → UOptErr
  | .x v => .x v
  | .undef_x v w => .undef_x v w
  | _ => .undef_x default []

def UOptErr.set_x (v : BitVec 8) (_ : UOptErr) : UOptErr := .x v

/-- The arms of `UOptErr`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def UOptErr.encArms (d₀ : Zig.Enc (Option (Except Zig.ErrName (BitVec 8)))) (d₁ : Zig.Enc (BitVec 8)) : Zig.Enc.Arms UOptErr UOptErrTag where
  parts v := match v with
    | .o x₀ => [(0, d₀.encode x₀)]
    | .x x₀ => [(0, d₁.encode x₀)]
    | .undef_o _ _ => []
    | .undef_x _ _ => []
  decode t bs := match t with
    | .o => do pure (.o (← @Zig.Enc.decodeAt _ d₀ bs 0))
    | .x => do pure (.x (← @Zig.Enc.decodeAt _ d₁ bs 0))

instance : Zig.Enc UOptErr :=
  Zig.Enc.tagged 8 2 6 (inferInstance : Zig.Enc UOptErrTag) UOptErr.tag (UOptErr.encArms (Zig.Enc.optionWith (Zig.errorUnionEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 8))))) (inferInstance : Zig.Enc (BitVec 8)))

inductive UOptETag where
  | o
  | x
  deriving Repr, Inhabited, DecidableEq

def UOptETag.toBits : UOptETag → BitVec 1
  | .o => (0 : BitVec 1)
  | .x => (1 : BitVec 1)

def UOptETag.tags : Zig.TagTree UOptETag :=
  (.node (.node .nil 0 .o .nil) 1 .x .nil)

def UOptETag.ofInt? (v : Int) : Option UOptETag := Zig.TagTree.find? UOptETag.tags v

def UOptETag.isNamed (_ : UOptETag) : Bool := true

instance : Zig.Packed UOptETag 1 where
  toBits := UOptETag.toBits
  ofBits b := (UOptETag.ofInt? (Zig.val false b)).getD default
  valid b := (UOptETag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc UOptETag where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 1 ← Zig.Enc.decode bs
    match UOptETag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive UOptE where
  | o (v : Option (Zig.ErrName))
  | x (v : BitVec 16)
  | undef_o (v : Option (Zig.ErrName)) (written : List String)
  | undef_x (v : BitVec 16) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def UOptE.tag : UOptE → UOptETag
  | .o _ => .o
  | .undef_o _ _ => .o
  | .x _ => .x
  | .undef_x _ _ => .x

def UOptE.get_o : UOptE → Zig.Result (Option (Zig.ErrName))
  | .o v => pure v
  | .undef_o _ _ => throw .unspecified
  | _ => throw .illegal

def UOptE.modify_o (g : Option (Zig.ErrName) → Option (Zig.ErrName)) : UOptE → UOptE
  | .o v => .o (g v)
  | .undef_o v w => .undef_o (g v) w
  | _ => .undef_o (g default) []

def UOptE.setTag_o : UOptE → UOptE
  | .o v => .o v
  | .undef_o v w => .undef_o v w
  | _ => .undef_o default []

def UOptE.set_o (v : Option (Zig.ErrName)) (_ : UOptE) : UOptE := .o v

def UOptE.get_x : UOptE → Zig.Result (BitVec 16)
  | .x v => pure v
  | .undef_x _ _ => throw .unspecified
  | _ => throw .illegal

def UOptE.modify_x (g : BitVec 16 → BitVec 16) : UOptE → UOptE
  | .x v => .x (g v)
  | .undef_x v w => .undef_x (g v) w
  | _ => .undef_x (g default) []

def UOptE.setTag_x : UOptE → UOptE
  | .x v => .x v
  | .undef_x v w => .undef_x v w
  | _ => .undef_x default []

def UOptE.set_x (v : BitVec 16) (_ : UOptE) : UOptE := .x v

/-- The arms of `UOptE`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def UOptE.encArms (d₀ : Zig.Enc (Option (Zig.ErrName))) (d₁ : Zig.Enc (BitVec 16)) : Zig.Enc.Arms UOptE UOptETag where
  parts v := match v with
    | .o x₀ => [(0, d₀.encode x₀)]
    | .x x₀ => [(0, d₁.encode x₀)]
    | .undef_o _ _ => []
    | .undef_x _ _ => []
  decode t bs := match t with
    | .o => do pure (.o (← @Zig.Enc.decodeAt _ d₀ bs 0))
    | .x => do pure (.x (← @Zig.Enc.decodeAt _ d₁ bs 0))

instance : Zig.Enc UOptE :=
  Zig.Enc.tagged 4 2 2 (inferInstance : Zig.Enc UOptETag) UOptE.tag (UOptE.encArms (Zig.optionalErrorEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) (inferInstance : Zig.Enc (BitVec 16)))

inductive TO where
  | o
  | x
  | n
  deriving Repr, Inhabited, DecidableEq

def TO.toBits : TO → BitVec 16
  | .o => (0 : BitVec 16)
  | .x => (1 : BitVec 16)
  | .n => (2 : BitVec 16)

def TO.tags : Zig.TagTree TO :=
  (.node (.node .nil 0 .o .nil) 1 .x (.node .nil 2 .n .nil))

def TO.ofInt? (v : Int) : Option TO := Zig.TagTree.find? TO.tags v

def TO.isNamed (_ : TO) : Bool := true

instance : Zig.Packed TO 16 where
  toBits := TO.toBits
  ofBits b := (TO.ofInt? (Zig.val false b)).getD default
  valid b := (TO.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc TO where
  size := 2
  align := 2
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 16 ← Zig.Enc.decode bs
    match TO.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive UO where
  | o (v : Option (BitVec 8))
  | x (v : BitVec 16)
  | n
  | undef_o (v : Option (BitVec 8)) (written : List String)
  | undef_x (v : BitVec 16) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def UO.tag : UO → TO
  | .o _ => .o
  | .undef_o _ _ => .o
  | .x _ => .x
  | .undef_x _ _ => .x
  | .n => .n

def UO.get_o : UO → Zig.Result (Option (BitVec 8))
  | .o v => pure v
  | .undef_o _ _ => throw .unspecified
  | _ => throw .illegal

def UO.modify_o (g : Option (BitVec 8) → Option (BitVec 8)) : UO → UO
  | .o v => .o (g v)
  | .undef_o v w => .undef_o (g v) w
  | _ => .undef_o (g default) []

def UO.setTag_o : UO → UO
  | .o v => .o v
  | .undef_o v w => .undef_o v w
  | _ => .undef_o default []

def UO.set_o (v : Option (BitVec 8)) (_ : UO) : UO := .o v

def UO.get_x : UO → Zig.Result (BitVec 16)
  | .x v => pure v
  | .undef_x _ _ => throw .unspecified
  | _ => throw .illegal

def UO.modify_x (g : BitVec 16 → BitVec 16) : UO → UO
  | .x v => .x (g v)
  | .undef_x v w => .undef_x (g v) w
  | _ => .undef_x (g default) []

def UO.setTag_x : UO → UO
  | .x v => .x v
  | .undef_x v w => .undef_x v w
  | _ => .undef_x default []

def UO.set_x (v : BitVec 16) (_ : UO) : UO := .x v

def UO.get_n : UO → Zig.Result (Unit)
  | .n => pure ()
  | _ => throw .illegal

def UO.modify_n (_g : Unit → Unit) : UO → UO
  | .n => .n
  | _ => .n

def UO.setTag_n : UO → UO
  | .n => .n
  | _ => .n

/-- The arms of `UO`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def UO.encArms (d₀ : Zig.Enc (Option (BitVec 8))) (d₁ : Zig.Enc (BitVec 16)) : Zig.Enc.Arms UO TO where
  parts v := match v with
    | .o x₀ => [(2, d₀.encode x₀)]
    | .x x₀ => [(2, d₁.encode x₀)]
    | .n => []
    | .undef_o _ _ => []
    | .undef_x _ _ => []
  decode t bs := match t with
    | .o => do pure (.o (← @Zig.Enc.decodeAt _ d₀ bs 2))
    | .x => do pure (.x (← @Zig.Enc.decodeAt _ d₁ bs 2))
    | .n => pure .n

instance : Zig.Enc UO :=
  Zig.Enc.tagged 4 2 0 (inferInstance : Zig.Enc TO) UO.tag (UO.encArms (inferInstance : Zig.Enc (Option (BitVec 8))) (inferInstance : Zig.Enc (BitVec 16)))

inductive UErrTag where
  | u
  | x
  deriving Repr, Inhabited, DecidableEq

def UErrTag.toBits : UErrTag → BitVec 1
  | .u => (0 : BitVec 1)
  | .x => (1 : BitVec 1)

def UErrTag.tags : Zig.TagTree UErrTag :=
  (.node (.node .nil 0 .u .nil) 1 .x .nil)

def UErrTag.ofInt? (v : Int) : Option UErrTag := Zig.TagTree.find? UErrTag.tags v

def UErrTag.isNamed (_ : UErrTag) : Bool := true

instance : Zig.Packed UErrTag 1 where
  toBits := UErrTag.toBits
  ofBits b := (UErrTag.ofInt? (Zig.val false b)).getD default
  valid b := (UErrTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc UErrTag where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 1 ← Zig.Enc.decode bs
    match UErrTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive UErr where
  | u (v : Except Zig.ErrName (BitVec 8))
  | x (v : BitVec 8)
  | undef_u (v : Except Zig.ErrName (BitVec 8)) (written : List String)
  | undef_x (v : BitVec 8) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def UErr.tag : UErr → UErrTag
  | .u _ => .u
  | .undef_u _ _ => .u
  | .x _ => .x
  | .undef_x _ _ => .x

def UErr.get_u : UErr → Zig.Result (Except Zig.ErrName (BitVec 8))
  | .u v => pure v
  | .undef_u _ _ => throw .unspecified
  | _ => throw .illegal

def UErr.modify_u (g : Except Zig.ErrName (BitVec 8) → Except Zig.ErrName (BitVec 8)) : UErr → UErr
  | .u v => .u (g v)
  | .undef_u v w => .undef_u (g v) w
  | _ => .undef_u (g default) []

def UErr.setTag_u : UErr → UErr
  | .u v => .u v
  | .undef_u v w => .undef_u v w
  | _ => .undef_u default []

def UErr.set_u (v : Except Zig.ErrName (BitVec 8)) (_ : UErr) : UErr := .u v

def UErr.get_x : UErr → Zig.Result (BitVec 8)
  | .x v => pure v
  | .undef_x _ _ => throw .unspecified
  | _ => throw .illegal

def UErr.modify_x (g : BitVec 8 → BitVec 8) : UErr → UErr
  | .x v => .x (g v)
  | .undef_x v w => .undef_x (g v) w
  | _ => .undef_x (g default) []

def UErr.setTag_x : UErr → UErr
  | .x v => .x v
  | .undef_x v w => .undef_x v w
  | _ => .undef_x default []

def UErr.set_x (v : BitVec 8) (_ : UErr) : UErr := .x v

/-- The arms of `UErr`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def UErr.encArms (d₀ : Zig.Enc (Except Zig.ErrName (BitVec 8))) (d₁ : Zig.Enc (BitVec 8)) : Zig.Enc.Arms UErr UErrTag where
  parts v := match v with
    | .u x₀ => [(0, d₀.encode x₀)]
    | .x x₀ => [(0, d₁.encode x₀)]
    | .undef_u _ _ => []
    | .undef_x _ _ => []
  decode t bs := match t with
    | .u => do pure (.u (← @Zig.Enc.decodeAt _ d₀ bs 0))
    | .x => do pure (.x (← @Zig.Enc.decodeAt _ d₁ bs 0))

instance : Zig.Enc UErr :=
  Zig.Enc.tagged 6 2 4 (inferInstance : Zig.Enc UErrTag) UErr.tag (UErr.encArms (Zig.errorUnionEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 8)))) (inferInstance : Zig.Enc (BitVec 8)))

inductive TE where
  | e
  | x
  deriving Repr, Inhabited, DecidableEq

def TE.toBits : TE → BitVec 16
  | .e => (0 : BitVec 16)
  | .x => (1 : BitVec 16)

def TE.tags : Zig.TagTree TE :=
  (.node (.node .nil 0 .e .nil) 1 .x .nil)

def TE.ofInt? (v : Int) : Option TE := Zig.TagTree.find? TE.tags v

def TE.isNamed (_ : TE) : Bool := true

instance : Zig.Packed TE 16 where
  toBits := TE.toBits
  ofBits b := (TE.ofInt? (Zig.val false b)).getD default
  valid b := (TE.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc TE where
  size := 2
  align := 2
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 16 ← Zig.Enc.decode bs
    match TE.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive UE where
  | e (v : Zig.ErrName)
  | x (v : BitVec 16)
  | undef_e (v : Zig.ErrName) (written : List String)
  | undef_x (v : BitVec 16) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def UE.tag : UE → TE
  | .e _ => .e
  | .undef_e _ _ => .e
  | .x _ => .x
  | .undef_x _ _ => .x

def UE.get_e : UE → Zig.Result (Zig.ErrName)
  | .e v => pure v
  | .undef_e _ _ => throw .unspecified
  | _ => throw .illegal

def UE.modify_e (g : Zig.ErrName → Zig.ErrName) : UE → UE
  | .e v => .e (g v)
  | .undef_e v w => .undef_e (g v) w
  | _ => .undef_e (g default) []

def UE.setTag_e : UE → UE
  | .e v => .e v
  | .undef_e v w => .undef_e v w
  | _ => .undef_e default []

def UE.set_e (v : Zig.ErrName) (_ : UE) : UE := .e v

def UE.get_x : UE → Zig.Result (BitVec 16)
  | .x v => pure v
  | .undef_x _ _ => throw .unspecified
  | _ => throw .illegal

def UE.modify_x (g : BitVec 16 → BitVec 16) : UE → UE
  | .x v => .x (g v)
  | .undef_x v w => .undef_x (g v) w
  | _ => .undef_x (g default) []

def UE.setTag_x : UE → UE
  | .x v => .x v
  | .undef_x v w => .undef_x v w
  | _ => .undef_x default []

def UE.set_x (v : BitVec 16) (_ : UE) : UE := .x v

/-- The arms of `UE`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def UE.encArms (d₀ : Zig.Enc (Zig.ErrName)) (d₁ : Zig.Enc (BitVec 16)) : Zig.Enc.Arms UE TE where
  parts v := match v with
    | .e x₀ => [(2, d₀.encode x₀)]
    | .x x₀ => [(2, d₁.encode x₀)]
    | .undef_e _ _ => []
    | .undef_x _ _ => []
  decode t bs := match t with
    | .e => do pure (.e (← @Zig.Enc.decodeAt _ d₀ bs 2))
    | .x => do pure (.x (← @Zig.Enc.decodeAt _ d₁ bs 2))

instance : Zig.Enc UE :=
  Zig.Enc.tagged 4 2 0 (inferInstance : Zig.Enc TE) UE.tag (UE.encArms (Zig.errorEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) (inferInstance : Zig.Enc (BitVec 16)))

inductive UAnyTag where
  | e
  | x
  deriving Repr, Inhabited, DecidableEq

def UAnyTag.toBits : UAnyTag → BitVec 1
  | .e => (0 : BitVec 1)
  | .x => (1 : BitVec 1)

def UAnyTag.tags : Zig.TagTree UAnyTag :=
  (.node (.node .nil 0 .e .nil) 1 .x .nil)

def UAnyTag.ofInt? (v : Int) : Option UAnyTag := Zig.TagTree.find? UAnyTag.tags v

def UAnyTag.isNamed (_ : UAnyTag) : Bool := true

instance : Zig.Packed UAnyTag 1 where
  toBits := UAnyTag.toBits
  ofBits b := (UAnyTag.ofInt? (Zig.val false b)).getD default
  valid b := (UAnyTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc UAnyTag where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 1 ← Zig.Enc.decode bs
    match UAnyTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive UAny where
  | e (v : Zig.ErrName)
  | x (v : BitVec 16)
  | undef_e (v : Zig.ErrName) (written : List String)
  | undef_x (v : BitVec 16) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def UAny.tag : UAny → UAnyTag
  | .e _ => .e
  | .undef_e _ _ => .e
  | .x _ => .x
  | .undef_x _ _ => .x

def UAny.get_e : UAny → Zig.Result (Zig.ErrName)
  | .e v => pure v
  | .undef_e _ _ => throw .unspecified
  | _ => throw .illegal

def UAny.modify_e (g : Zig.ErrName → Zig.ErrName) : UAny → UAny
  | .e v => .e (g v)
  | .undef_e v w => .undef_e (g v) w
  | _ => .undef_e (g default) []

def UAny.setTag_e : UAny → UAny
  | .e v => .e v
  | .undef_e v w => .undef_e v w
  | _ => .undef_e default []

def UAny.set_e (v : Zig.ErrName) (_ : UAny) : UAny := .e v

def UAny.get_x : UAny → Zig.Result (BitVec 16)
  | .x v => pure v
  | .undef_x _ _ => throw .unspecified
  | _ => throw .illegal

def UAny.modify_x (g : BitVec 16 → BitVec 16) : UAny → UAny
  | .x v => .x (g v)
  | .undef_x v w => .undef_x (g v) w
  | _ => .undef_x (g default) []

def UAny.setTag_x : UAny → UAny
  | .x v => .x v
  | .undef_x v w => .undef_x v w
  | _ => .undef_x default []

def UAny.set_x (v : BitVec 16) (_ : UAny) : UAny := .x v

/-- The arms of `UAny`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def UAny.encArms (d₀ : Zig.Enc (Zig.ErrName)) (d₁ : Zig.Enc (BitVec 16)) : Zig.Enc.Arms UAny UAnyTag where
  parts v := match v with
    | .e x₀ => [(0, d₀.encode x₀)]
    | .x x₀ => [(0, d₁.encode x₀)]
    | .undef_e _ _ => []
    | .undef_x _ _ => []
  decode t bs := match t with
    | .e => do pure (.e (← @Zig.Enc.decodeAt _ d₀ bs 0))
    | .x => do pure (.x (← @Zig.Enc.decodeAt _ d₁ bs 0))

structure SU where
  v : UE
  x : BitVec 16
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc SU where
  size := 6
  align := 2
  encode v := Zig.Enc.fields 6 [(0, Zig.Enc.encode v.v), (4, Zig.Enc.encode v.x)]
  decode bs := do pure { v := ← Zig.Enc.decodeAt bs 0, x := ← Zig.Enc.decodeAt bs 4 }

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["C", "D", "A", "B", "WriteFailed", "ReadFailed", "EndOfStream", "Unimplemented", "InputOutput", "SystemResources", "IsDir", "OperationAborted", "BrokenPipe", "ConnectionResetByPeer", "ConnectionTimedOut", "NotOpenForReading", "SocketNotConnected", "WouldBlock", "Canceled", "AccessDenied", "ProcessNotFound", "LockViolation", "Unexpected", "PermissionDenied", "Streaming", "Unseekable", "MissingDebugInfo", "UnsupportedOperatingSystem", "InvalidRegister", "UnimplementedArch", "UnimplementedOs", "RegisterContextRequired", "ThreadContextNotSupported", "IncompatibleRegisterSize", "OutOfMemory", "InvalidDebugInfo", "Found", "SharingViolation", "PathAlreadyExists", "FileNotFound", "PipeBusy", "NoDevice", "NameTooLong", "InvalidUtf8", "InvalidWtf8", "BadPathName", "NetworkNotFound", "AntivirusInterference", "SymLinkLoop", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "FileTooBig", "NoSpaceLeft", "NotDir", "DeviceBusy", "FileLocksNotSupported", "FileBusy", "NotSupported", "FileSystem", "NotLink", "UnrecognizedVolume", "UnknownName", "MemoryMappingNotSupported", "LockedMemoryLimitExceeded", "MappingAlreadyExists", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfEndian", "UnimplementedDwarfForeignEndian", "Overflow", "EndOfBuffer", "InvalidBuffer", "InvalidAddrSize", "PointerBaseNotSpecified", "NonNativeIndirection", "PointerOverflow", "UnsupportedAddrSize", "UnsupportedDwarfVersion", "UnsupportedDwarfSection", "EndOfFile", "DiskQuota", "InvalidArgument", "NotOpenForWriting", "MessageTooBig", "InvalidExe", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "UnsupportedOperation", "BadFileFlags", "Interrupted", "InvalidArguments", "CorruptedData", "OperationNotSupported", "SwapFile", "NotSameFileSystem", "MissingFDE", "MissingCIE", "AddressOutOfRange", "InvalidOperand", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidCFARule", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "InvalidExpressionValue", "NoExpressionValue", "InvalidCFA", "RegisterSizeMismatch", "InvalidAddress", "InvalidExpressionAddress", "UnimplementedRegisterRule", "PkgConfigCrashed", "PkgConfigFailed", "PkgConfigNotInstalled", "PkgConfigInvalidOutput", "CurrentWorkingDirectoryUnlinked", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "ProcessAlreadyExec", "InvalidProcessGroupId", "InvalidName", "InvalidHandle", "WaitAbandoned", "WaitTimeOut", "Timeout", "UnsupportedReparsePointType", "UnmappedMemory", "InvalidSyscallParameters", "StreamTooLong"]

structure ixLocals where
  deriving Inhabited

inductive ixExit where
  | ret (v : BitVec 8)
  | br1 (v : BitVec 8)
  | br5 (v : BitVec 8)
  | br9 (v : BitVec 8)
  | br13 (v : BitVec 8)

def ix (p0 : Zig.ErrName) : Zig.Result (BitVec 8) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (p0 == "A")
      if i2 then (do
        pure (.br1 (1 : BitVec 8)))
      else (do
        match ← ((do
          let i6 ← pure (p0 == "B")
          if i6 then (do
            pure (.br5 (2 : BitVec 8)))
          else (do
            match ← ((do
              let i10 ← pure (p0 == "C")
              if i10 then (do
                pure (.br9 (3 : BitVec 8)))
              else (do
                match ← ((do
                  let i14 ← pure (p0 == "D")
                  if i14 then (do
                    pure (.br13 (4 : BitVec 8)))
                  else (do
                    pure (.br13 (0 : BitVec 8)))) : Zig.M ixLocals ixExit) with
                | .br13 v13 => (do
                  pure (.br9 v13))
                | e => pure e)) : Zig.M ixLocals ixExit) with
            | .br9 v9 => (do
              pure (.br5 v9))
            | e => pure e)) : Zig.M ixLocals ixExit) with
        | .br5 v5 => (do
          pure (.br1 v5))
        | e => pure e)) : Zig.M ixLocals ixExit) with
    | .br1 v1 => (do
      pure (.ret v1))
    | e => pure e) : Zig.M ixLocals ixExit).run' (default : ixLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] ix

structure intToAnyUnionsLocals where
  deriving Inhabited

inductive intToAnyUnionsExit where
  | ret (v : BitVec 32)
  | br4 (v : BitVec 32)
  | br17 (v : BitVec 32)

def intToAnyUnions (p0 : BitVec 64) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (UAny) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tagged 4 2 2 (inferInstance : Zig.Enc UAnyTag) UAny.tag (UAny.encArms (Zig.errorCodeEnc 16 errorTable none) (inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (Vector (UAny) 2) (p0 : BitVec 64))
    let i2 ← Zig.call (Zig.vindex i1 (0 : BitVec 64))
    let i3 ← pure (UAny.tag i2)
    match ← ((do
      match i3 with
      | .e => (do
        let i8 ← Zig.call (UAny.get_e i2)
        let i9 ← Zig.call (ix i8)
        let i10 ← Zig.intCast false false 32 i9 (safe := false)
        pure (.br4 i10))
      | .x => (do
        let i12 ← Zig.call (UAny.get_x i2)
        let i13 ← Zig.intCast false false 32 i12 (safe := false)
        pure (.br4 i13))) : Zig.M intToAnyUnionsLocals intToAnyUnionsExit) with
    | .br4 v4 => (do
      let i15 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i16 ← pure (UAny.tag i15)
      match ← ((do
        match i16 with
        | .e => (do
          let i21 ← Zig.call (UAny.get_e i15)
          let i22 ← Zig.call (ix i21)
          let i23 ← Zig.intCast false false 32 i22 (safe := false)
          pure (.br17 i23))
        | .x => (do
          let i25 ← Zig.call (UAny.get_x i15)
          let i26 ← Zig.intCast false false 32 i25 (safe := false)
          pure (.br17 i26))) : Zig.M intToAnyUnionsLocals intToAnyUnionsExit) with
      | .br17 v17 => (do
        let i28 ← pure (Zig.shl v17 (16 : BitVec 5))
        let i29 ← pure (v4 ||| i28)
        pure (.ret i29))
      | e => pure e)
    | e => pure e) : Zig.M intToAnyUnionsLocals intToAnyUnionsExit).run' (default : intToAnyUnionsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToAnyUnions

structure intToErrPayloadUnionsLocals where
  deriving Inhabited

inductive intToErrPayloadUnionsExit where
  | ret (v : BitVec 32)
  | br9 (v : BitVec 32)
  | br4 (v : BitVec 32)

def intToErrPayloadUnions (p0 : BitVec 96) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (UErr) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tagged 6 2 4 (inferInstance : Zig.Enc UErrTag) UErr.tag (UErr.encArms (Zig.errorUnionCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) ((inferInstance : Zig.Enc (BitVec 8)))) (inferInstance : Zig.Enc (BitVec 8)))); Zig.reprCast (Vector (UErr) 2) (p0 : BitVec 96))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure (UErr.tag i2)
    match ← ((do
      match i3 with
      | .u => (do
        let i8 ← Zig.call (UErr.get_u i2)
        match ← ((do
          let i10 ← pure (Zig.isNonErr i8)
          if i10 then (do
            let i12 ← Zig.call (Zig.unwrapPayload i8)
            let i13 ← Zig.intCast false false 32 i12 (safe := false)
            pure (.br9 i13))
          else (do
            let _i15 ← Zig.call (Zig.unwrapErr i8)
            let i16 ← Zig.call (Zig.unwrapErr i8)
            let i17 ← pure (i16)
            let i18 ← Zig.call (ix i17)
            let i19 ← Zig.intCast false false 32 i18 (safe := false)
            let i20 ← Zig.add false (256 : BitVec 32) i19
            pure (.br9 i20))) : Zig.M intToErrPayloadUnionsLocals intToErrPayloadUnionsExit) with
        | .br9 v9 => (do
          pure (.br4 v9))
        | e => pure e)
      | .x => (do
        let i23 ← Zig.call (UErr.get_x i2)
        let i24 ← Zig.intCast false false 32 i23 (safe := false)
        let i25 ← Zig.add false (512 : BitVec 32) i24
        pure (.br4 i25))) : Zig.M intToErrPayloadUnionsLocals intToErrPayloadUnionsExit) with
    | .br4 v4 => (do
      pure (.ret v4))
    | e => pure e) : Zig.M intToErrPayloadUnionsLocals intToErrPayloadUnionsExit).run' (default : intToErrPayloadUnionsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToErrPayloadUnions

structure intToErrUnionsLocals where
  deriving Inhabited

inductive intToErrUnionsExit where
  | ret (v : BitVec 32)
  | br4 (v : BitVec 32)
  | br19 (v : BitVec 32)

def intToErrUnions (p0 : BitVec 64) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (UE) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tagged 4 2 0 (inferInstance : Zig.Enc TE) UE.tag (UE.encArms (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))) (inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (Vector (UE) 2) (p0 : BitVec 64))
    let i2 ← Zig.call (Zig.vindex i1 (0 : BitVec 64))
    let i3 ← pure (UE.tag i2)
    match ← ((do
      match i3 with
      | .e => (do
        let i8 ← Zig.call (UE.get_e i2)
        let i9 ← pure (i8)
        let i10 ← Zig.call (ix i9)
        let i11 ← Zig.intCast false false 32 i10 (safe := false)
        let i12 ← pure ((256 : BitVec 32) ||| i11)
        pure (.br4 i12))
      | .x => (do
        let i14 ← Zig.call (UE.get_x i2)
        let i15 ← Zig.intCast false false 32 i14 (safe := false)
        pure (.br4 i15))) : Zig.M intToErrUnionsLocals intToErrUnionsExit) with
    | .br4 v4 => (do
      let i17 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i18 ← pure (UE.tag i17)
      match ← ((do
        match i18 with
        | .e => (do
          let i23 ← Zig.call (UE.get_e i17)
          let i24 ← pure (i23)
          let i25 ← Zig.call (ix i24)
          let i26 ← Zig.intCast false false 32 i25 (safe := false)
          let i27 ← pure ((256 : BitVec 32) ||| i26)
          pure (.br19 i27))
        | .x => (do
          let i29 ← Zig.call (UE.get_x i17)
          let i30 ← Zig.intCast false false 32 i29 (safe := false)
          pure (.br19 i30))) : Zig.M intToErrUnionsLocals intToErrUnionsExit) with
      | .br19 v19 => (do
        let i32 ← pure (Zig.shl v19 (16 : BitVec 5))
        let i33 ← pure (v4 ||| i32)
        pure (.ret i33))
      | e => pure e)
    | e => pure e) : Zig.M intToErrUnionsLocals intToErrUnionsExit).run' (default : intToErrUnionsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToErrUnions

structure intToOptErrPayloadUnionsLocals where
  deriving Inhabited

inductive intToOptErrPayloadUnionsExit where
  | ret (v : BitVec 16)
  | br13 (v : BitVec 16)
  | br9 (v : BitVec 16)
  | br4 (v : BitVec 16)

def intToOptErrPayloadUnions (p0 : BitVec 128) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (UOptErr) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tagged 8 2 6 (inferInstance : Zig.Enc UOptErrTag) UOptErr.tag (UOptErr.encArms (Zig.Enc.optionRepr (Zig.errorUnionCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) ((inferInstance : Zig.Enc (BitVec 8))))) (inferInstance : Zig.Enc (BitVec 8)))); Zig.reprCast (Vector (UOptErr) 2) (p0 : BitVec 128))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure (UOptErr.tag i2)
    match ← ((do
      match i3 with
      | .o => (do
        let i8 ← Zig.call (UOptErr.get_o i2)
        match ← ((do
          let i10 ← pure ((i8).isSome)
          if i10 then (do
            let i12 ← Zig.optPayload i8
            match ← ((do
              let i14 ← pure (Zig.isNonErr i12)
              if i14 then (do
                let i16 ← Zig.call (Zig.unwrapPayload i12)
                let i17 ← Zig.intCast false false 16 i16 (safe := false)
                pure (.br13 i17))
              else (do
                let _i19 ← Zig.call (Zig.unwrapErr i12)
                let i20 ← Zig.call (Zig.unwrapErr i12)
                let i21 ← pure (i20)
                let i22 ← Zig.call (ix i21)
                let i23 ← Zig.intCast false false 16 i22 (safe := false)
                let i24 ← Zig.add false (256 : BitVec 16) i23
                pure (.br13 i24))) : Zig.M intToOptErrPayloadUnionsLocals intToOptErrPayloadUnionsExit) with
            | .br13 v13 => (do
              pure (.br9 v13))
            | e => pure e)
          else (do
            pure (.br9 (768 : BitVec 16)))) : Zig.M intToOptErrPayloadUnionsLocals intToOptErrPayloadUnionsExit) with
        | .br9 v9 => (do
          pure (.br4 v9))
        | e => pure e)
      | .x => (do
        let i29 ← Zig.call (UOptErr.get_x i2)
        let i30 ← Zig.intCast false false 16 i29 (safe := false)
        let i31 ← Zig.add false (1024 : BitVec 16) i30
        pure (.br4 i31))) : Zig.M intToOptErrPayloadUnionsLocals intToOptErrPayloadUnionsExit) with
    | .br4 v4 => (do
      pure (.ret v4))
    | e => pure e) : Zig.M intToOptErrPayloadUnionsLocals intToOptErrPayloadUnionsExit).run' (default : intToOptErrPayloadUnionsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToOptErrPayloadUnions

structure intToOptErrUnionsLocals where
  deriving Inhabited

inductive intToOptErrUnionsExit where
  | ret (v : BitVec 8)
  | br9 (v : BitVec 8)
  | br4 (v : BitVec 8)

def intToOptErrUnions (p0 : BitVec 64) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (UOptE) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tagged 4 2 2 (inferInstance : Zig.Enc UOptETag) UOptE.tag (UOptE.encArms (Zig.optionalErrorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))) (inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (Vector (UOptE) 2) (p0 : BitVec 64))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure (UOptE.tag i2)
    match ← ((do
      match i3 with
      | .o => (do
        let i8 ← Zig.call (UOptE.get_o i2)
        match ← ((do
          let i10 ← pure ((i8).isSome)
          if i10 then (do
            let i12 ← Zig.optPayload i8
            let i13 ← pure (i12)
            let i14 ← Zig.call (ix i13)
            pure (.br9 i14))
          else (do
            pure (.br9 (15 : BitVec 8)))) : Zig.M intToOptErrUnionsLocals intToOptErrUnionsExit) with
        | .br9 v9 => (do
          pure (.br4 v9))
        | e => pure e)
      | .x => (do
        pure (.br4 (238 : BitVec 8)))) : Zig.M intToOptErrUnionsLocals intToOptErrUnionsExit) with
    | .br4 v4 => (do
      pure (.ret v4))
    | e => pure e) : Zig.M intToOptErrUnionsLocals intToOptErrUnionsExit).run' (default : intToOptErrUnionsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToOptErrUnions

structure intToOptUnionsLocals where
  deriving Inhabited

inductive intToOptUnionsExit where
  | ret (v : BitVec 32)
  | br9 (v : BitVec 32)
  | br4 (v : BitVec 32)

def intToOptUnions (p0 : BitVec 64) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (UO) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tagged 4 2 0 (inferInstance : Zig.Enc TO) UO.tag (UO.encArms (Zig.Enc.optionRepr ((inferInstance : Zig.Enc (BitVec 8)))) (inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (Vector (UO) 2) (p0 : BitVec 64))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure (UO.tag i2)
    match ← ((do
      match i3 with
      | .o => (do
        let i8 ← Zig.call (UO.get_o i2)
        match ← ((do
          let i10 ← pure ((i8).isSome)
          if i10 then (do
            let i12 ← Zig.optPayload i8
            let i13 ← Zig.intCast false false 32 i12 (safe := false)
            pure (.br9 i13))
          else (do
            pure (.br9 (255 : BitVec 32)))) : Zig.M intToOptUnionsLocals intToOptUnionsExit) with
        | .br9 v9 => (do
          pure (.br4 v9))
        | e => pure e)
      | .x => (do
        let i17 ← Zig.call (UO.get_x i2)
        let i18 ← Zig.intCast false false 32 i17 (safe := false)
        let i19 ← Zig.add false (65536 : BitVec 32) i18
        pure (.br4 i19))
      | .n => (do
        pure (.br4 (131072 : BitVec 32)))) : Zig.M intToOptUnionsLocals intToOptUnionsExit) with
    | .br4 v4 => (do
      pure (.ret v4))
    | e => pure e) : Zig.M intToOptUnionsLocals intToOptUnionsExit).run' (default : intToOptUnionsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToOptUnions

structure intToStructErrUnionsLocals where
  deriving Inhabited

inductive intToStructErrUnionsExit where
  | ret (v : BitVec 32)
  | br4 (v : BitVec 32)

def intToStructErrUnions (p0 : BitVec 96) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (US) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tagged 6 2 0 (inferInstance : Zig.Enc TS) US.tag (US.encArms (Zig.Enc.record 4 2 (fun (v : Inner) => (v.e, v.y)) (fun t => ({ e := t.1, y := t.2 } : Inner)) (Zig.Enc.Parts.cons 0 (Zig.errorCodeEnc 16 errorTable (some (⟨#["C", "D"], by decide, by decide⟩ : Zig.ErrorDomain))) (Zig.Enc.Parts.last 2 (inferInstance : Zig.Enc (BitVec 16))))) (inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (Vector (US) 2) (p0 : BitVec 96))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure (US.tag i2)
    match ← ((do
      match i3 with
      | .s => (do
        let i8 ← Zig.call (US.get_s i2)
        let i9 ← pure ((i8).e)
        let i10 ← pure (i9)
        let i11 ← Zig.call (ix i10)
        let i12 ← pure ((i8).y)
        let i13 ← Zig.intCast false false 32 i12 (safe := false)
        let i14 ← pure (Zig.shl i13 (8 : BitVec 5))
        let i15 ← Zig.intCast false false 32 i11 (safe := false)
        let i16 ← pure (i15 ||| i14)
        pure (.br4 i16))
      | .z => (do
        let i18 ← Zig.call (US.get_z i2)
        let i19 ← Zig.intCast false false 32 i18 (safe := false)
        let i20 ← Zig.add false (16777216 : BitVec 32) i19
        pure (.br4 i20))) : Zig.M intToStructErrUnionsLocals intToStructErrUnionsExit) with
    | .br4 v4 => (do
      pure (.ret v4))
    | e => pure e) : Zig.M intToStructErrUnionsLocals intToStructErrUnionsExit).run' (default : intToStructErrUnionsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToStructErrUnions

structure intToStructUnionFieldsLocals where
  deriving Inhabited

inductive intToStructUnionFieldsExit where
  | ret (v : BitVec 32)
  | br5 (v : BitVec 32)

def intToStructUnionFields (p0 : BitVec 96) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (SU) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.record 6 2 (fun (v : SU) => (v.v, v.x)) (fun t => ({ v := t.1, x := t.2 } : SU)) (Zig.Enc.Parts.cons 0 (Zig.Enc.tagged 4 2 0 (inferInstance : Zig.Enc TE) UE.tag (UE.encArms (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))) (inferInstance : Zig.Enc (BitVec 16)))) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (BitVec 16))))); Zig.reprCast (Vector (SU) 2) (p0 : BitVec 96))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure ((i2).v)
    let i4 ← pure (UE.tag i3)
    match ← ((do
      match i4 with
      | .e => (do
        let i9 ← Zig.call (UE.get_e i3)
        let i10 ← pure (i9)
        let i11 ← Zig.call (ix i10)
        let i12 ← Zig.intCast false false 32 i11 (safe := false)
        let i13 ← pure ((256 : BitVec 32) ||| i12)
        pure (.br5 i13))
      | .x => (do
        let i15 ← Zig.call (UE.get_x i3)
        let i16 ← Zig.intCast false false 32 i15 (safe := false)
        pure (.br5 i16))) : Zig.M intToStructUnionFieldsLocals intToStructUnionFieldsExit) with
    | .br5 v5 => (do
      let i18 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i19 ← pure ((i18).x)
      let i20 ← Zig.intCast false false 32 i19 (safe := false)
      let i21 ← pure (Zig.shl i20 (16 : BitVec 5))
      let i22 ← pure (v5 ||| i21)
      pure (.ret i22))
    | e => pure e) : Zig.M intToStructUnionFieldsLocals intToStructUnionFieldsExit).run' (default : intToStructUnionFieldsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToStructUnionFields

structure intToTupleUnionFieldsLocals where
  deriving Inhabited

inductive intToTupleUnionFieldsExit where
  | ret (v : BitVec 32)
  | br5 (v : BitVec 32)

def intToTupleUnionFields (p0 : BitVec 96) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (UE × BitVec 16) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (Zig.Enc.tagged 4 2 0 (inferInstance : Zig.Enc TE) UE.tag (UE.encArms (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))) (inferInstance : Zig.Enc (BitVec 16)))) (Zig.Enc.tupleLast 6 2 4 (inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (Vector (UE × BitVec 16) 2) (p0 : BitVec 96))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure ((i2).1)
    let i4 ← pure (UE.tag i3)
    match ← ((do
      match i4 with
      | .e => (do
        let i9 ← Zig.call (UE.get_e i3)
        let i10 ← pure (i9)
        let i11 ← Zig.call (ix i10)
        let i12 ← Zig.intCast false false 32 i11 (safe := false)
        let i13 ← pure ((256 : BitVec 32) ||| i12)
        pure (.br5 i13))
      | .x => (do
        let i15 ← Zig.call (UE.get_x i3)
        let i16 ← Zig.intCast false false 32 i15 (safe := false)
        pure (.br5 i16))) : Zig.M intToTupleUnionFieldsLocals intToTupleUnionFieldsExit) with
    | .br5 v5 => (do
      let i18 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i19 ← pure ((i18).2)
      let i20 ← Zig.intCast false false 32 i19 (safe := false)
      let i21 ← pure (Zig.shl i20 (16 : BitVec 5))
      let i22 ← pure (v5 ||| i21)
      pure (.ret i22))
    | e => pure e) : Zig.M intToTupleUnionFieldsLocals intToTupleUnionFieldsExit).run' (default : intToTupleUnionFieldsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToTupleUnionFields

structure otherLocals where
  deriving Inhabited

inductive otherExit where
  | ret (v : Except Zig.ErrName (BitVec 8))
  | br1
  | br6

def other (p0 : BitVec 8) : Zig.Result (Except Zig.ErrName (BitVec 8)) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (p0 == (0 : BitVec 8))
      if i2 then (do
        pure (.ret (.error "C" : Except Zig.ErrName (BitVec 8))))
      else (do
        pure .br1)) : Zig.M otherLocals otherExit) with
    | .br1 => (do
      match ← ((do
        let i7 ← pure (p0 == (1 : BitVec 8))
        if i7 then (do
          pure (.ret (.error "D" : Except Zig.ErrName (BitVec 8))))
        else (do
          pure .br6)) : Zig.M otherLocals otherExit) with
      | .br6 => (do
        let i11 ← pure ((.ok p0) : Except Zig.ErrName (BitVec 8))
        pure (.ret i11))
      | e => pure e)
    | e => pure e) : Zig.M otherLocals otherExit).run' (default : otherLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] other

structure structUnionErrToIntLocals where
  deriving Inhabited

inductive structUnionErrToIntExit where
  | ret (v : BitVec 96)

def structUnionErrToInt (p0 : Vector (SU) 2) : Zig.Result (BitVec 96) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (SU) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.record 6 2 (fun (v : SU) => (v.v, v.x)) (fun t => ({ v := t.1, x := t.2 } : SU)) (Zig.Enc.Parts.cons 0 (Zig.Enc.tagged 4 2 0 (inferInstance : Zig.Enc TE) UE.tag (UE.encArms (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))) (inferInstance : Zig.Enc (BitVec 16)))) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (BitVec 16))))); Zig.reprCast (BitVec 96) (p0 : Vector (SU) 2))
    pure (.ret i1)) : Zig.M structUnionErrToIntLocals structUnionErrToIntExit).run' (default : structUnionErrToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] structUnionErrToInt

structure tupleUnionErrToIntLocals where
  deriving Inhabited

inductive tupleUnionErrToIntExit where
  | ret (v : BitVec 96)

def tupleUnionErrToInt (p0 : Vector (UE × BitVec 16) 2) : Zig.Result (BitVec 96) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (UE × BitVec 16) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (Zig.Enc.tagged 4 2 0 (inferInstance : Zig.Enc TE) UE.tag (UE.encArms (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))) (inferInstance : Zig.Enc (BitVec 16)))) (Zig.Enc.tupleLast 6 2 4 (inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (BitVec 96) (p0 : Vector (UE × BitVec 16) 2))
    pure (.ret i1)) : Zig.M tupleUnionErrToIntLocals tupleUnionErrToIntExit).run' (default : tupleUnionErrToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] tupleUnionErrToInt

structure unionErrToIntLocals where
  deriving Inhabited

inductive unionErrToIntExit where
  | ret (v : BitVec 64)

def unionErrToInt (p0 : Vector (UE) 2) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (UE) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tagged 4 2 0 (inferInstance : Zig.Enc TE) UE.tag (UE.encArms (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))) (inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (BitVec 64) (p0 : Vector (UE) 2))
    pure (.ret i1)) : Zig.M unionErrToIntLocals unionErrToIntExit).run' (default : unionErrToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unionErrToInt

structure unionOptToIntLocals where
  deriving Inhabited

inductive unionOptToIntExit where
  | ret (v : BitVec 64)

def unionOptToInt (p0 : Vector (UO) 2) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (UO) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tagged 4 2 0 (inferInstance : Zig.Enc TO) UO.tag (UO.encArms (Zig.Enc.optionRepr ((inferInstance : Zig.Enc (BitVec 8)))) (inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (BitVec 64) (p0 : Vector (UO) 2))
    pure (.ret i1)) : Zig.M unionOptToIntLocals unionOptToIntExit).run' (default : unionOptToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unionOptToInt

structure unionStructErrToIntLocals where
  deriving Inhabited

inductive unionStructErrToIntExit where
  | ret (v : BitVec 96)

def unionStructErrToInt (p0 : Vector (US) 2) : Zig.Result (BitVec 96) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (US) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tagged 6 2 0 (inferInstance : Zig.Enc TS) US.tag (US.encArms (Zig.Enc.record 4 2 (fun (v : Inner) => (v.e, v.y)) (fun t => ({ e := t.1, y := t.2 } : Inner)) (Zig.Enc.Parts.cons 0 (Zig.errorCodeEnc 16 errorTable (some (⟨#["C", "D"], by decide, by decide⟩ : Zig.ErrorDomain))) (Zig.Enc.Parts.last 2 (inferInstance : Zig.Enc (BitVec 16))))) (inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (BitVec 96) (p0 : Vector (US) 2))
    pure (.ret i1)) : Zig.M unionStructErrToIntLocals unionStructErrToIntExit).run' (default : unionStructErrToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unionStructErrToInt

end PackedCasts.V0_15_2.UnionPayloads