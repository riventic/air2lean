-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"gnu","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"znver4","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","adx","aes","allow_light_256_bit","avx","avx2","avx512bf16","avx512bitalg","avx512bw","avx512cd","avx512dq","avx512f","avx512ifma","avx512vbmi","avx512vbmi2","avx512vl","avx512vnni","avx512vpopcntdq","bmi","bmi2","branchfusion","clflushopt","clwb","clzero","cmov","crc32","cx16","cx8","evex512","f16c","fast_15bytenop","fast_bextr","fast_dpwssd","fast_imm16","fast_lzcnt","fast_movbe","fast_scalar_fsqrt","fast_scalar_shift_masks","fast_variable_perlane_shuffle","fast_vector_fsqrt","fma","fsgsbase","fsrm","fxsr","gfni","idivq_to_divl","invpcid","lzcnt","macrofusion","mmx","movbe","mwaitx","nopl","pclmul","pku","popcnt","prfchw","rdpid","rdpru","rdrnd","rdseed","sahf","sbb_dep_breaking","sha","shstk","slow_shld","smap","smep","sse","sse2","sse3","sse4_1","sse4_2","sse4a","ssse3","vaes","vpclmulqdq","vzeroupper","wbnoinvd","x87","xsave","xsavec","xsaveopt","xsaves"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-gnu.2.28","zig_version":"0.14.1"}}
import ZigLean


namespace Layout.Gen.V0_14_1.H_6c696e7578

structure Word where
  bytes : Vector Zig.Byte 4
  deriving Repr, Inhabited, DecidableEq

def Word.get_int (u : Word) : Zig.Result (BitVec 32) := Zig.Raw.get (BitVec 32) u.bytes

def Word.set_int (v : BitVec 32) (u : Word) : Word :=
  ⟨Zig.Raw.set u.bytes v⟩

def Word.get_half (u : Word) : Zig.Result (BitVec 16) := Zig.Raw.get (BitVec 16) u.bytes

def Word.set_half (v : BitVec 16) (u : Word) : Word :=
  ⟨Zig.Raw.set u.bytes v⟩

def Word.get_bytes (u : Word) : Zig.Result (Vector (BitVec 8) 4) := Zig.Raw.get (Vector (BitVec 8) 4) u.bytes

def Word.set_bytes (v : Vector (BitVec 8) 4) (u : Word) : Word :=
  ⟨Zig.Raw.set u.bytes v⟩

instance : Zig.Enc Word where
  size := 4
  align := 4
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 4 bs⟩

structure Waiter where
  next : BitVec 32
  waiter : Option (Empty)
  flag : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Waiter :=
  Zig.Enc.record 8 4 (fun (v : Waiter) => (v.next, v.waiter, v.flag)) (fun t => ({ next := t.1, waiter := t.2.1, flag := t.2.2 } : Waiter)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.cons 4 (inferInstance : Zig.Enc (Option (Empty))) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (BitVec 8)))))

inductive TaggedTag where
  | byte
  | pair
  deriving Repr, Inhabited, DecidableEq

def TaggedTag.toBits : TaggedTag → BitVec 32
  | .byte => (0 : BitVec 32)
  | .pair => (1 : BitVec 32)

def TaggedTag.tags : Zig.TagTree TaggedTag :=
  (.node (.node .nil 0 .byte .nil) 1 .pair .nil)

def TaggedTag.ofInt? (v : Int) : Option TaggedTag := Zig.TagTree.find? TaggedTag.tags v

def TaggedTag.isNamed (_ : TaggedTag) : Bool := true

instance : Zig.Packed TaggedTag 32 where
  toBits := TaggedTag.toBits
  ofBits b := (TaggedTag.ofInt? (Zig.val false b)).getD default
  valid b := (TaggedTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc TaggedTag where
  size := 4
  align := 4
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    match TaggedTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive Tagged where
  | byte (v : BitVec 8)
  | pair (v : Vector (BitVec 8) 2)
  | undef_byte (v : BitVec 8) (written : List String)
  | undef_pair (v : Vector (BitVec 8) 2) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def Tagged.tag : Tagged → TaggedTag
  | .byte _ => .byte
  | .undef_byte _ _ => .byte
  | .pair _ => .pair
  | .undef_pair _ _ => .pair

def Tagged.get_byte : Tagged → Zig.Result (BitVec 8)
  | .byte v => pure v
  | .undef_byte _ _ => throw .unspecified
  | _ => throw .illegal

def Tagged.modify_byte (g : BitVec 8 → BitVec 8) : Tagged → Tagged
  | .byte v => .byte (g v)
  | .undef_byte v w => .undef_byte (g v) w
  | _ => .undef_byte (g default) []

def Tagged.setTag_byte : Tagged → Tagged
  | .byte v => .byte v
  | .undef_byte v w => .undef_byte v w
  | _ => .undef_byte default []

def Tagged.set_byte (v : BitVec 8) (_ : Tagged) : Tagged := .byte v

def Tagged.get_pair : Tagged → Zig.Result (Vector (BitVec 8) 2)
  | .pair v => pure v
  | .undef_pair _ _ => throw .unspecified
  | _ => throw .illegal

def Tagged.modify_pair (g : Vector (BitVec 8) 2 → Vector (BitVec 8) 2) : Tagged → Tagged
  | .pair v => .pair (g v)
  | .undef_pair v w => .undef_pair (g v) w
  | _ => .undef_pair (g default) []

def Tagged.setTag_pair : Tagged → Tagged
  | .pair v => .pair v
  | .undef_pair v w => .undef_pair v w
  | _ => .undef_pair default []

def Tagged.set_pair (v : Vector (BitVec 8) 2) (_ : Tagged) : Tagged := .pair v

/-- The arms of `Tagged`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def Tagged.encArms (d₀ : Zig.Enc (BitVec 8)) (d₁ : Zig.Enc (Vector (BitVec 8) 2)) : Zig.Enc.Arms Tagged TaggedTag where
  parts v := match v with
    | .byte x₀ => [(4, d₀.encode x₀)]
    | .pair x₀ => [(4, d₁.encode x₀)]
    | .undef_byte _ _ => []
    | .undef_pair _ _ => []
  decode t bs := match t with
    | .byte => do pure (.byte (← @Zig.Enc.decodeAt _ d₀ bs 4))
    | .pair => do pure (.pair (← @Zig.Enc.decodeAt _ d₁ bs 4))

instance : Zig.Enc Tagged :=
  Zig.Enc.tagged 8 4 0 (inferInstance : Zig.Enc TaggedTag) Tagged.tag (Tagged.encArms (inferInstance : Zig.Enc (BitVec 8)) (inferInstance : Zig.Enc (Vector (BitVec 8) 2)))

inductive ShapeTag where
  | circle
  | rect
  | none
  deriving Repr, Inhabited, DecidableEq

def ShapeTag.toBits : ShapeTag → BitVec 2
  | .circle => (0 : BitVec 2)
  | .rect => (1 : BitVec 2)
  | .none => (2 : BitVec 2)

def ShapeTag.tags : Zig.TagTree ShapeTag :=
  (.node (.node .nil 0 .circle .nil) 1 .rect (.node .nil 2 .none .nil))

def ShapeTag.ofInt? (v : Int) : Option ShapeTag := Zig.TagTree.find? ShapeTag.tags v

def ShapeTag.isNamed (_ : ShapeTag) : Bool := true

instance : Zig.Packed ShapeTag 2 where
  toBits := ShapeTag.toBits
  ofBits b := (ShapeTag.ofInt? (Zig.val false b)).getD default
  valid b := (ShapeTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc ShapeTag where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 2 ← Zig.Enc.decode bs
    match ShapeTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure Rect where
  w : BitVec 16
  h : BitVec 16
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Rect :=
  Zig.Enc.record 4 2 (fun (v : Rect) => (v.w, v.h)) (fun t => ({ w := t.1, h := t.2 } : Rect)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.Parts.last 2 (inferInstance : Zig.Enc (BitVec 16))))

inductive Shape where
  | circle (v : BitVec 32)
  | rect (v : Rect)
  | none
  | undef_circle (v : BitVec 32) (written : List String)
  | undef_rect (v : Rect) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def Shape.tag : Shape → ShapeTag
  | .circle _ => .circle
  | .undef_circle _ _ => .circle
  | .rect _ => .rect
  | .undef_rect _ _ => .rect
  | .none => .none

def Shape.get_circle : Shape → Zig.Result (BitVec 32)
  | .circle v => pure v
  | .undef_circle _ _ => throw .unspecified
  | _ => throw .illegal

def Shape.modify_circle (g : BitVec 32 → BitVec 32) : Shape → Shape
  | .circle v => .circle (g v)
  | .undef_circle v w => .undef_circle (g v) w
  | _ => .undef_circle (g default) []

def Shape.setTag_circle : Shape → Shape
  | .circle v => .circle v
  | .undef_circle v w => .undef_circle v w
  | _ => .undef_circle default []

def Shape.set_circle (v : BitVec 32) (_ : Shape) : Shape := .circle v

def Shape.get_rect : Shape → Zig.Result (Rect)
  | .rect v => pure v
  | .undef_rect _ _ => throw .unspecified
  | _ => throw .illegal

def Shape.modify_rect (g : Rect → Rect) : Shape → Shape
  | .rect v => .rect (g v)
  | .undef_rect v w => .undef_rect (g v) w
  | _ => .undef_rect (g default) []

def Shape.setTag_rect : Shape → Shape
  | .rect v => .rect v
  | .undef_rect v w => .undef_rect v w
  | _ => .undef_rect default []

def Shape.set_rect (v : Rect) (_ : Shape) : Shape := .rect v

def Shape.setField_rect (k : String) (g : Rect → Rect) : Shape → Shape
  | .rect v => .rect (g v)
  | .undef_rect v w => if ["w", "h"].all (k :: w).contains then .rect (g v) else .undef_rect (g v) (k :: w)
  | _ => if ["w", "h"].all ([k]).contains then .rect (g default) else .undef_rect (g default) ([k])

def Shape.get_none : Shape → Zig.Result (Unit)
  | .none => pure ()
  | _ => throw .illegal

def Shape.modify_none (_g : Unit → Unit) : Shape → Shape
  | .none => .none
  | _ => .none

def Shape.setTag_none : Shape → Shape
  | .none => .none
  | _ => .none

/-- The arms of `Shape`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def Shape.encArms (d₀ : Zig.Enc (BitVec 32)) (d₁ : Zig.Enc (Rect)) : Zig.Enc.Arms Shape ShapeTag where
  parts v := match v with
    | .circle x₀ => [(0, d₀.encode x₀)]
    | .rect x₀ => [(0, d₁.encode x₀)]
    | .none => []
    | .undef_circle _ _ => []
    | .undef_rect _ _ => []
  decode t bs := match t with
    | .circle => do pure (.circle (← @Zig.Enc.decodeAt _ d₀ bs 0))
    | .rect => do pure (.rect (← @Zig.Enc.decodeAt _ d₁ bs 0))
    | .none => pure .none

instance : Zig.Enc Shape :=
  Zig.Enc.tagged 8 4 4 (inferInstance : Zig.Enc ShapeTag) Shape.tag (Shape.encArms (inferInstance : Zig.Enc (BitVec 32)) (inferInstance : Zig.Enc (Rect)))

structure Flags where
  ready : Bool
  err : Bool
  mode : BitVec 2
  count : BitVec 4
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Flags 8 where
  toBits v := ((Zig.Packed.toBits v.ready).setWidth 8 <<< 0) ||| ((Zig.Packed.toBits v.err).setWidth 8 <<< 1) ||| ((Zig.Packed.toBits v.mode).setWidth 8 <<< 2) ||| ((Zig.Packed.toBits v.count).setWidth 8 <<< 4)
  ofBits b := { ready := Zig.Packed.get b 0, err := Zig.Packed.get b 1, mode := Zig.Packed.get b 2, count := Zig.Packed.get b 4 }

instance : Zig.Enc Flags where
  size := 1
  align := 1
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure Reg where
  bytes : Vector Zig.Byte 1
  deriving Repr, Inhabited, DecidableEq

def Reg.get_raw (u : Reg) : Zig.Result (BitVec 8) := Zig.PackedU.get (BitVec 8) u.bytes

def Reg.set_raw (v : BitVec 8) (u : Reg) : Reg :=
  ⟨Zig.PackedU.set u.bytes v⟩

def Reg.get_signed (u : Reg) : Zig.Result (BitVec 8) := Zig.PackedU.get (BitVec 8) u.bytes

def Reg.set_signed (v : BitVec 8) (u : Reg) : Reg :=
  ⟨Zig.PackedU.set u.bytes v⟩

def Reg.get_flags (u : Reg) : Zig.Result (Flags) := Zig.PackedU.get (Flags) u.bytes

def Reg.set_flags (v : Flags) (u : Reg) : Reg :=
  ⟨Zig.PackedU.set u.bytes v⟩

instance : Zig.Packed Reg 8 where
  toBits u := Zig.PackedU.bitsOf 8 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 1 (Zig.intBytes b)⟩
  mask u := Zig.PackedU.maskOf 8 u.bytes.toArray

instance : Zig.Enc Reg where
  size := 1
  align := 1
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 1 bs⟩

structure Rec where
  a : BitVec 32
  b : BitVec 8
  deriving Repr, Inhabited, DecidableEq

structure Point where
  x : BitVec 32
  y : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Point :=
  Zig.Enc.record 8 4 (fun (v : Point) => (v.x, v.y)) (fun t => ({ x := t.1, y := t.2 } : Point)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (BitVec 32))))

structure Pair where
  lo : BitVec 3
  hi : BitVec 3
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Pair 6 where
  toBits v := ((Zig.Packed.toBits v.lo).setWidth 6 <<< 0) ||| ((Zig.Packed.toBits v.hi).setWidth 6 <<< 3)
  ofBits b := { lo := Zig.Packed.get b 0, hi := Zig.Packed.get b 3 }

instance : Zig.Enc Pair where
  size := 1
  align := 1
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 6 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure Inner where
  a : BitVec 4
  b : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Inner 12 where
  toBits v := ((Zig.Packed.toBits v.a).setWidth 12 <<< 0) ||| ((Zig.Packed.toBits v.b).setWidth 12 <<< 4)
  ofBits b := { a := Zig.Packed.get b 0, b := Zig.Packed.get b 4 }

instance : Zig.Enc Inner where
  size := 2
  align := 2
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 12 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure Outer where
  lo : BitVec 4
  mid : Inner
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Outer 16 where
  toBits v := ((Zig.Packed.toBits v.lo).setWidth 16 <<< 0) ||| ((Zig.Packed.toBits v.mid).setWidth 16 <<< 4)
  ofBits b := { lo := Zig.Packed.get b 0, mid := Zig.Packed.get b 4 }

instance : Zig.Enc Outer where
  size := 2
  align := 2
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 16 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

inductive NumTag where
  | int
  | small
  deriving Repr, Inhabited, DecidableEq

def NumTag.toBits : NumTag → BitVec 1
  | .int => (0 : BitVec 1)
  | .small => (1 : BitVec 1)

def NumTag.tags : Zig.TagTree NumTag :=
  (.node (.node .nil 0 .int .nil) 1 .small .nil)

def NumTag.ofInt? (v : Int) : Option NumTag := Zig.TagTree.find? NumTag.tags v

def NumTag.isNamed (_ : NumTag) : Bool := true

instance : Zig.Packed NumTag 1 where
  toBits := NumTag.toBits
  ofBits b := (NumTag.ofInt? (Zig.val false b)).getD default
  valid b := (NumTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc NumTag where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 1 ← Zig.Enc.decode bs
    match NumTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive Num where
  | int (v : BitVec 32)
  | small (v : BitVec 8)
  | undef_int (v : BitVec 32) (written : List String)
  | undef_small (v : BitVec 8) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def Num.tag : Num → NumTag
  | .int _ => .int
  | .undef_int _ _ => .int
  | .small _ => .small
  | .undef_small _ _ => .small

def Num.get_int : Num → Zig.Result (BitVec 32)
  | .int v => pure v
  | .undef_int _ _ => throw .unspecified
  | _ => throw .illegal

def Num.modify_int (g : BitVec 32 → BitVec 32) : Num → Num
  | .int v => .int (g v)
  | .undef_int v w => .undef_int (g v) w
  | _ => .undef_int (g default) []

def Num.setTag_int : Num → Num
  | .int v => .int v
  | .undef_int v w => .undef_int v w
  | _ => .undef_int default []

def Num.set_int (v : BitVec 32) (_ : Num) : Num := .int v

def Num.get_small : Num → Zig.Result (BitVec 8)
  | .small v => pure v
  | .undef_small _ _ => throw .unspecified
  | _ => throw .illegal

def Num.modify_small (g : BitVec 8 → BitVec 8) : Num → Num
  | .small v => .small (g v)
  | .undef_small v w => .undef_small (g v) w
  | _ => .undef_small (g default) []

def Num.setTag_small : Num → Num
  | .small v => .small v
  | .undef_small v w => .undef_small v w
  | _ => .undef_small default []

def Num.set_small (v : BitVec 8) (_ : Num) : Num := .small v

/-- The arms of `Num`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def Num.encArms (d₀ : Zig.Enc (BitVec 32)) (d₁ : Zig.Enc (BitVec 8)) : Zig.Enc.Arms Num NumTag where
  parts v := match v with
    | .int x₀ => [(0, d₀.encode x₀)]
    | .small x₀ => [(0, d₁.encode x₀)]
    | .undef_int _ _ => []
    | .undef_small _ _ => []
  decode t bs := match t with
    | .int => do pure (.int (← @Zig.Enc.decodeAt _ d₀ bs 0))
    | .small => do pure (.small (← @Zig.Enc.decodeAt _ d₁ bs 0))

instance : Zig.Enc Num :=
  Zig.Enc.tagged 8 4 4 (inferInstance : Zig.Enc NumTag) Num.tag (Num.encArms (inferInstance : Zig.Enc (BitVec 32)) (inferInstance : Zig.Enc (BitVec 8)))

structure Nib where
  bytes : Vector Zig.Byte 1
  deriving Repr, Inhabited, DecidableEq

def Nib.get_lo (u : Nib) : Zig.Result (BitVec 4) := Zig.PackedU.get (BitVec 4) u.bytes

def Nib.set_lo (v : BitVec 4) (u : Nib) : Nib :=
  ⟨Zig.PackedU.set u.bytes v⟩

def Nib.get_signed (u : Nib) : Zig.Result (BitVec 4) := Zig.PackedU.get (BitVec 4) u.bytes

def Nib.set_signed (v : BitVec 4) (u : Nib) : Nib :=
  ⟨Zig.PackedU.set u.bytes v⟩

instance : Zig.Packed Nib 4 where
  toBits u := Zig.PackedU.bitsOf 4 u.bytes.toArray
  ofBits b := ⟨Zig.Raw.ofArray 1 (Zig.intBytes b)⟩
  mask u := Zig.PackedU.maskOf 4 u.bytes.toArray

instance : Zig.Enc Nib where
  size := 1
  align := 1
  encode v := Zig.Packed.encodeOf .little v
  decode bs := pure ⟨Zig.Raw.ofArray 1 bs⟩

structure Nest where
  x : Option (Option (Empty))
  w : Vector (Option (Empty)) 3
  y : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Nest :=
  Zig.Enc.record 2 1 (fun (v : Nest) => (v.x, v.w, v.y)) (fun t => ({ x := t.1, w := t.2.1, y := t.2.2 } : Nest)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Option (Empty)))) (Zig.Enc.Parts.cons 1 (inferInstance : Zig.Enc (Vector (Option (Empty)) 3)) (Zig.Enc.Parts.last 1 (inferInstance : Zig.Enc (BitVec 8)))))

inductive Mode where
  | off
  | low
  | high
  deriving Repr, Inhabited, DecidableEq

def Mode.toBits : Mode → BitVec 2
  | .off => (0 : BitVec 2)
  | .low => (1 : BitVec 2)
  | .high => (2 : BitVec 2)

def Mode.tags : Zig.TagTree Mode :=
  (.node (.node .nil 0 .off .nil) 1 .low (.node .nil 2 .high .nil))

def Mode.ofInt? (v : Int) : Option Mode := Zig.TagTree.find? Mode.tags v

def Mode.isNamed (_ : Mode) : Bool := true

instance : Zig.Packed Mode 2 where
  toBits := Mode.toBits
  ofBits b := (Mode.ofInt? (Zig.val false b)).getD default
  valid b := (Mode.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Mode where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 2 ← Zig.Enc.decode bs
    match Mode.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure Header where
  magic : BitVec 32
  len : BitVec 16
  kind : BitVec 8
  flags : Flags
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Header :=
  Zig.Enc.record 8 4 (fun (v : Header) => (v.magic, v.len, v.kind, v.flags)) (fun t => ({ magic := t.1, len := t.2.1, kind := t.2.2.1, flags := t.2.2.2 } : Header)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.cons 4 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.Parts.cons 6 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.last 7 (inferInstance : Zig.Enc (Flags))))))

structure Failed where
  a : BitVec 32
  r : Except Zig.ErrName (Empty)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Failed :=
  Zig.Enc.record 8 4 (fun (v : Failed) => (v.a, v.r)) (fun t => ({ a := t.1, r := t.2 } : Failed)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 4 (Zig.errorUnionEnc (⟨#["Alpha", "Beta"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Empty))))))

structure Ctl where
  on : Bool
  mode : Mode
  level : BitVec 5
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Ctl 8 where
  toBits v := ((Zig.Packed.toBits v.on).setWidth 8 <<< 0) ||| ((Zig.Packed.toBits v.mode).setWidth 8 <<< 1) ||| ((Zig.Packed.toBits v.level).setWidth 8 <<< 3)
  ofBits b := { on := Zig.Packed.get b 0, mode := Zig.Packed.get b 1, level := Zig.Packed.get b 3 }
  valid b := Zig.Packed.validAt (Mode) b 1

instance : Zig.Enc Ctl where
  size := 1
  align := 1
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

inductive WordTag where
  | int
  | half
  | bytes
  deriving Repr, Inhabited, DecidableEq

def WordTag.toBits : WordTag → BitVec 2
  | .int => (0 : BitVec 2)
  | .half => (1 : BitVec 2)
  | .bytes => (2 : BitVec 2)

def WordTag.tags : Zig.TagTree WordTag :=
  (.node (.node .nil 0 .int .nil) 1 .half (.node .nil 2 .bytes .nil))

def WordTag.ofInt? (v : Int) : Option WordTag := Zig.TagTree.find? WordTag.tags v

def WordTag.isNamed (_ : WordTag) : Bool := true

instance : Zig.Packed WordTag 2 where
  toBits := WordTag.toBits
  ofBits b := (WordTag.ofInt? (Zig.val false b)).getD default
  valid b := (WordTag.ofInt? (Zig.val false b)).isSome

inductive RegTag where
  | raw
  | signed
  | flags
  deriving Repr, Inhabited, DecidableEq

def RegTag.toBits : RegTag → BitVec 2
  | .raw => (0 : BitVec 2)
  | .signed => (1 : BitVec 2)
  | .flags => (2 : BitVec 2)

def RegTag.tags : Zig.TagTree RegTag :=
  (.node (.node .nil 0 .raw .nil) 1 .signed (.node .nil 2 .flags .nil))

def RegTag.ofInt? (v : Int) : Option RegTag := Zig.TagTree.find? RegTag.tags v

def RegTag.isNamed (_ : RegTag) : Bool := true

instance : Zig.Packed RegTag 2 where
  toBits := RegTag.toBits
  ofBits b := (RegTag.ofInt? (Zig.val false b)).getD default
  valid b := (RegTag.ofInt? (Zig.val false b)).isSome

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: layout.double
  (#[.undef], 1, .constGlobal),
  -- 1: layout.square
  (#[.undef], 1, .constGlobal),
  -- 2: layout.succ
  (#[.undef], 1, .constGlobal),
  -- 3: layout.table
  (Zig.Enc.encode ((#v[(10 : BitVec 32), (20 : BitVec 32), (30 : BitVec 32)] : Vector (BitVec 32) 3) : Vector (BitVec 32) 3), 4, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure addrEqLocals where
  deriving Inhabited

inductive addrEqExit where
  | ret (v : Bool)

def addrEq (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i2 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i3 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p1)))
    let i4 ← pure (i2)
    let i5 ← pure (i3)
    let i6 ← pure (i4 == i5)
    pure (.ret i6)) : Zig.MM addrEqLocals addrEqExit).run' (default : addrEqLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] addrEq

structure align4Locals where
  deriving Inhabited

inductive align4Exit where
  | ret (v : Zig.Ptr)
  | br4

def align4 (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i2 ← pure (i1 &&& (3 : BitVec 64))
    let i3 ← pure (i2 == (0 : BitVec 64))
    match ← ((do
      if i3 then (do
        pure .br4)
      else (do
        throw (.site align4Locals 7 .panic))) : Zig.MM align4Locals align4Exit) with
    | .br4 => (do
      let i9 ← Zig.callM (Zig.checkAlign 4 p0 >>= fun _ => pure p0)
      pure (.ret i9))
    | e => pure e) : Zig.MM align4Locals align4Exit).run' (default : align4Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] align4

structure doubleLocals where
  deriving Inhabited

inductive doubleExit where
  | ret (v : BitVec 32)

def double (p0 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← pure (Zig.mulWrap p0 (2 : BitVec 32))
    pure (.ret i1)) : Zig.M doubleLocals doubleExit).run' (default : doubleLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] double

structure squareLocals where
  deriving Inhabited

inductive squareExit where
  | ret (v : BitVec 32)

def square (p0 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← pure (Zig.mulWrap p0 p0)
    pure (.ret i1)) : Zig.M squareLocals squareExit).run' (default : squareLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] square

structure succLocals where
  deriving Inhabited

inductive succExit where
  | ret (v : BitVec 32)

def succ (p0 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← pure (Zig.addWrap p0 (1 : BitVec 32))
    pure (.ret i1)) : Zig.M succLocals succExit).run' (default : succLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] succ

structure applyOpLocals where
  deriving Inhabited

inductive applyOpExit where
  | ret (v : BitVec 32)
  | br3

def applyOp (p0 : BitVec 64) (p1 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← pure (Zig.lt false p0 (3 : BitVec 64))
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw (.site applyOpLocals 6 .outOfBounds))) : Zig.MM applyOpLocals applyOpExit) with
    | .br3 => (do
      let i8 ← Zig.callR (Zig.vindex (#v[(⟨some 0, 0⟩ : Zig.Ptr), (⟨some 1, 0⟩ : Zig.Ptr), (⟨some 2, 0⟩ : Zig.Ptr)] : Vector (Zig.Ptr) 3) p0)
      let i9 ← (if i8 == (⟨some 0, 0⟩ : Zig.Ptr) then Zig.callR (double p1) else if i8 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callR (square p1) else if i8 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callR (succ p1) else throw .illegal)
      pure (.ret i9))
    | e => pure e) : Zig.MM applyOpLocals applyOpExit).run' (default : applyOpLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] applyOp

structure applyTwiceLocals where
  deriving Inhabited

inductive applyTwiceExit where
  | ret (v : BitVec 32)

def applyTwice (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← (if p0 == (⟨some 0, 0⟩ : Zig.Ptr) then Zig.callR (double p1) else if p0 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callR (square p1) else if p0 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callR (succ p1) else throw .illegal)
    let i3 ← (if p0 == (⟨some 0, 0⟩ : Zig.Ptr) then Zig.callR (double i2) else if p0 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callR (square i2) else if p0 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callR (succ i2) else throw .illegal)
    pure (.ret i3)) : Zig.MM applyTwiceLocals applyTwiceExit).run' (default : applyTwiceLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] applyTwice

structure asConstLocals where
  deriving Inhabited

inductive asConstExit where
  | ret (v : Zig.Ptr)

def asConst (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← pure (p0)
    pure (.ret i1)) : Zig.MM asConstLocals asConstExit).run' (default : asConstLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] asConst

structure asVolatileLocals where
  deriving Inhabited

inductive asVolatileExit where
  | ret (v : Zig.Ptr)

def asVolatile (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← pure (i1)
    pure (.ret i2)) : Zig.MM asVolatileLocals asVolatileExit).run' (default : asVolatileLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] asVolatile

structure bitsToFloatLocals where
  deriving Inhabited

inductive bitsToFloatExit where
  | ret (v : Zig.F32)

def bitsToFloat (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Zig.F32) := do
  let e ← ((do
    let i2 ← pure (p0)
    let _i3 ← Zig.store (α := BitVec 32) 4 i2 p1
    let i4 ← Zig.load (Zig.F32) 4 p0
    pure (.ret i4)) : Zig.MM bitsToFloatLocals bitsToFloatExit).run' (default : bitsToFloatLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] bitsToFloat

structure bumpLocals where
  deriving Inhabited

inductive bumpExit where
  | ret
  | br1

def bump (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    match ← ((do
      let i2 ← (letI : Zig.Enc (Except Zig.ErrName (BitVec 8)) := Zig.errorUnionEnc (⟨#["Empty", "TooBig"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 8))); Zig.load (Except Zig.ErrName (BitVec 8)) 2 p0)
      let i3 ← pure (Zig.isNonErr i2)
      if i3 then (do
        let i5 ← Zig.callM (Zig.ptrProject p0 (Zig.errPayloadPtr (BitVec 8)))
        let i6 ← Zig.load (BitVec 8) 1 i5
        let i7 ← pure (Zig.addWrap i6 (1 : BitVec 8))
        let _i8 ← Zig.store (α := BitVec 8) 1 i5 i7
        pure .br1)
      else (do
        let _i10 ← Zig.finiteErrCodeAt (⟨#["Empty", "TooBig"], by decide, by decide⟩ : Zig.ErrorDomain) (BitVec 8) 2 p0
        pure .br1)) : Zig.MM bumpLocals bumpExit) with
    | .br1 => (do
      pure .ret)
    | e => pure e) : Zig.MM bumpLocals bumpExit).run' (default : bumpLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] bump

structure bumpB__anon_c1d1379f99abLocals where
  deriving Inhabited

inductive bumpB__anon_c1d1379f99abExit where
  | ret

def bumpB__anon_c1d1379f99ab (p0 : Zig.Ptr) (p1 : BitVec 8) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.ptrProject p0 (·.add 1))
    let i3 ← Zig.load (BitVec 8) 1 i2
    let i4 ← pure (Zig.addWrap i3 p1)
    let _i5 ← Zig.store (α := BitVec 8) 1 i2 i4
    pure .ret) : Zig.MM bumpB__anon_c1d1379f99abLocals bumpB__anon_c1d1379f99abExit).run' (default : bumpB__anon_c1d1379f99abLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] bumpB__anon_c1d1379f99ab

structure digitLocals where
  deriving Inhabited

inductive digitExit where
  | ret (v : Except Zig.ErrName (BitVec 8))
  | br1
  | br6

def digit (p0 : BitVec 8) : Zig.Result (Except Zig.ErrName (BitVec 8)) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (p0 == (0 : BitVec 8))
      if i2 then (do
        pure (.ret (.error "Empty" : Except Zig.ErrName (BitVec 8))))
      else (do
        pure .br1)) : Zig.M digitLocals digitExit) with
    | .br1 => (do
      match ← ((do
        let i7 ← pure (Zig.gt false p0 (9 : BitVec 8))
        if i7 then (do
          pure (.ret (.error "TooBig" : Except Zig.ErrName (BitVec 8))))
        else (do
          pure .br6)) : Zig.M digitLocals digitExit) with
      | .br6 => (do
        let i11 ← pure ((.ok p0) : Except Zig.ErrName (BitVec 8))
        pure (.ret i11))
      | e => pure e)
    | e => pure e) : Zig.M digitLocals digitExit).run' (default : digitLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] digit

structure bumpDigitLocals where
  r : Zig.Ptr
  deriving Inhabited

inductive bumpDigitExit where
  | ret (v : BitVec 8)
  | br7 (v : BitVec 8)

def bumpDigit (p0 : BitVec 8) : Zig.MemM (BitVec 8) := do
  let s1 ← Zig.allocStack 4 2
  let e ← ((do
    let i1 ← pure (← get).r
    let i2 ← Zig.callR (digit p0)
    let _i3 ← (letI : Zig.Enc (Except Zig.ErrName (BitVec 8)) := Zig.errorUnionEnc (⟨#["Empty", "TooBig"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 8))); Zig.store (α := Except Zig.ErrName (BitVec 8)) 2 i1 i2)
    let _i4 ← Zig.callM (bump i1)
    let i5 ← (letI : Zig.Enc (Except Zig.ErrName (BitVec 8)) := Zig.errorUnionEnc (⟨#["Empty", "TooBig"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 8))); Zig.load (Except Zig.ErrName (BitVec 8)) 2 i1)
    let i6 ← pure (Zig.isNonErr i5)
    match ← ((do
      if i6 then (do
        let i9 ← Zig.callR (Zig.unwrapPayload i5)
        pure (.br7 i9))
      else (do
        let i11 ← Zig.callR (Zig.unwrapErr i5)
        if i11 == "Empty" then (do
          pure (.br7 (100 : BitVec 8)))
        else (do
          if i11 == "TooBig" then (do
            pure (.br7 (200 : BitVec 8)))
          else (do
            throw (.site bumpDigitLocals 13 .panic))))) : Zig.MM bumpDigitLocals bumpDigitExit) with
    | .br7 v7 => (do
      pure (.ret v7))
    | e => pure e) : Zig.MM bumpDigitLocals bumpDigitExit).run' { (default : bumpDigitLocals) with r := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] bumpDigit

structure bumpInnerLocals where
  deriving Inhabited

inductive bumpInnerExit where
  | ret (v : BitVec 16)

def bumpInner (p0 : Zig.Ptr) (p1 : BitVec 16) (p2 : BitVec 8) : Zig.MemM (BitVec 16) := do
  let e ← ((do
    let i3 ← Zig.Packed.ofBits? (α := Outer) p1
    let _i4 ← Zig.store (α := Outer) 2 p0 i3
    let i5 ← pure p0
    let _i6 ← Zig.callM (bumpB__anon_c1d1379f99ab i5 p2)
    let i7 ← Zig.load (Outer) 2 p0
    let i8 ← pure (Zig.Packed.toBits i7)
    pure (.ret i8)) : Zig.MM bumpInnerLocals bumpInnerExit).run' (default : bumpInnerLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] bumpInner

structure bumpPairLocals where
  deriving Inhabited

inductive bumpPairExit where
  | ret (v : BitVec 3)

def bumpPair (p0 : Zig.Ptr) (p1 : BitVec 6) : Zig.MemM (BitVec 3) := do
  let e ← ((do
    let i2 ← Zig.Packed.ofBits? (α := Pair) p1
    let _i3 ← Zig.store (α := Pair) 1 p0 i2
    let i4 ← pure p0
    let i5 ← Zig.loadBits (BitVec 3) 1 1 3 i4
    let i6 ← pure (Zig.addWrap i5 (1 : BitVec 3))
    let _i7 ← Zig.storeBits (α := BitVec 3) 1 1 3 i4 i6
    let i8 ← pure p0
    let i9 ← Zig.loadBits (BitVec 3) 1 1 0 i8
    pure (.ret i9)) : Zig.MM bumpPairLocals bumpPairExit).run' (default : bumpPairLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] bumpPair

structure bumpTaggedLocals where
  deriving Inhabited

inductive bumpTaggedExit where
  | ret (v : BitVec 8)

def bumpTagged (p0 : Zig.Ptr) (p1 : BitVec 8) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let i2 ← Zig.load (Tagged) 4 p0
    let i3 ← pure (Tagged.tag i2)
    match i3 with
    | .byte => (do
      let i7 ← Zig.callM (Zig.ptrProject p0 (·.add 4))
      let i8 ← Zig.load (BitVec 8) 1 i7
      let i9 ← pure (Zig.addWrap i8 p1)
      let _i10 ← Zig.store (α := BitVec 8) 1 i7 i9
      let i11 ← Zig.load (BitVec 8) 1 i7
      pure (.ret i11))
    | .pair => (do
      let i13 ← Zig.callM (Zig.ptrProject p0 (·.add 4))
      let i14 ← pure i13
      let i15 ← Zig.load (BitVec 8) 1 i14
      let i16 ← pure (Zig.addWrap i15 p1)
      let _i17 ← Zig.store (α := BitVec 8) 1 i14 i16
      let i18 ← Zig.callM (Zig.load (BitVec 8) 1 (i13.elem 1 (1 : BitVec 64)))
      pure (.ret i18))) : Zig.MM bumpTaggedLocals bumpTaggedExit).run' (default : bumpTaggedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] bumpTagged

structure byteToFlagsLocals where
  deriving Inhabited

inductive byteToFlagsExit where
  | ret (v : Flags)

def byteToFlags (p0 : BitVec 8) : Zig.Result (Flags) := do
  let e ← ((do
    let i1 ← Zig.Packed.ofBits? (α := Flags) p0
    pure (.ret i1)) : Zig.M byteToFlagsLocals byteToFlagsExit).run' (default : byteToFlagsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] byteToFlags

structure shapeAreaLocals where
  deriving Inhabited

inductive shapeAreaExit where
  | ret (v : BitVec 32)
  | br3 (v : BitVec 32)

def shapeArea (p0 : Zig.Ptr) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i1 ← Zig.load (Shape) 4 p0
    let i2 ← pure (Shape.tag i1)
    match ← ((do
      match i2 with
      | .circle => (do
        let i7 ← Zig.callR (Shape.get_circle i1)
        let i8 ← pure (Zig.mulWrap (3 : BitVec 32) i7)
        let i9 ← pure (Zig.mulWrap i8 i7)
        pure (.br3 i9))
      | .rect => (do
        let i11 ← Zig.callR (Shape.get_rect i1)
        let i12 ← pure ((i11).w)
        let i13 ← Zig.intCast false false 32 i12 (safe := false)
        let i14 ← pure ((i11).h)
        let i15 ← Zig.intCast false false 32 i14 (safe := false)
        let i16 ← pure (Zig.mulWrap i13 i15)
        pure (.br3 i16))
      | .none => (do
        pure (.br3 (0 : BitVec 32)))) : Zig.MM shapeAreaLocals shapeAreaExit) with
    | .br3 v3 => (do
      pure (.ret v3))
    | e => pure e) : Zig.MM shapeAreaLocals shapeAreaExit).run' (default : shapeAreaLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] shapeArea

structure copyShapeLocals where
  deriving Inhabited

inductive copyShapeExit where
  | ret (v : BitVec 32)

def copyShape (p0 : Zig.Ptr) (p1 : Shape) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i2 ← Zig.store (α := Shape) 4 p0 p1
    let i3 ← pure (p0)
    let i4 ← Zig.callM (shapeArea i3)
    pure (.ret i4)) : Zig.MM copyShapeLocals copyShapeExit).run' (default : copyShapeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] copyShape

structure ctlModeLocals where
  deriving Inhabited

inductive ctlModeExit where
  | ret (v : BitVec 8)

def ctlMode (p0 : Zig.Ptr) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.loadBits (Mode) 1 1 1 i1
    let i3 ← pure (Mode.toBits i2)
    let i4 ← Zig.intCast false false 8 i3 (safe := false)
    pure (.ret i4)) : Zig.MM ctlModeLocals ctlModeExit).run' (default : ctlModeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] ctlMode

structure ctlSumLocals where
  deriving Inhabited

inductive ctlSumExit where
  | ret (v : BitVec 8)

def ctlSum (p0 : BitVec 8) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← Zig.Packed.ofBits? (α := Ctl) p0
    let i2 ← pure ((i1).mode)
    let i3 ← pure (Mode.toBits i2)
    let i4 ← Zig.intCast false false 8 i3 (safe := false)
    let i5 ← pure ((i1).level)
    let i6 ← Zig.intCast false false 8 i5 (safe := false)
    let i7 ← Zig.add false i4 i6
    pure (.ret i7)) : Zig.M ctlSumLocals ctlSumExit).run' (default : ctlSumLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] ctlSum

structure dropConstLocals where
  deriving Inhabited

inductive dropConstExit where
  | ret (v : Zig.Ptr)

def dropConst (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← pure (p0)
    pure (.ret i1)) : Zig.MM dropConstLocals dropConstExit).run' (default : dropConstLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] dropConst

structure failedSetLocals where
  deriving Inhabited

inductive failedSetExit where
  | ret (v : BitVec 32)
  | br3 (v : Except Zig.ErrName (Empty))
  | br13 (v : BitVec 32)

def failedSet (p0 : Zig.Ptr) (p1 : Bool) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.ptrProject p0 (·.add 4))
    match ← ((do
      if p1 then (do
        pure (.br3 (.error "Alpha" : Except Zig.ErrName (Empty))))
      else (do
        pure (.br3 (.error "Beta" : Except Zig.ErrName (Empty))))) : Zig.MM failedSetLocals failedSetExit) with
    | .br3 v3 => (do
      let _i7 ← (letI : Zig.Enc (Except Zig.ErrName (Empty)) := Zig.errorUnionEnc (⟨#["Alpha", "Beta"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Empty))); Zig.store (α := Except Zig.ErrName (Empty)) 2 i2 v3)
      let i8 ← Zig.callM (Zig.ptrProject p0 (·.add 4))
      let i9 ← (letI : Zig.Enc (Except Zig.ErrName (Empty)) := Zig.errorUnionEnc (⟨#["Alpha", "Beta"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Empty))); Zig.load (Except Zig.ErrName (Empty)) 2 i8)
      let i10 ← Zig.callR (Zig.unwrapErr i9)
      let i11 ← pure p0
      let i12 ← Zig.load (BitVec 32) 4 i11
      match ← ((do
        if i10 == "Alpha" then (do
          pure (.br13 (1 : BitVec 32)))
        else (do
          if i10 == "Beta" then (do
            pure (.br13 (2 : BitVec 32)))
          else (do
            throw (.site failedSetLocals 15 .panic)))) : Zig.MM failedSetLocals failedSetExit) with
      | .br13 v13 => (do
        let i19 ← pure (Zig.addWrap i12 v13)
        pure (.ret i19))
      | e => pure e)
    | e => pure e) : Zig.MM failedSetLocals failedSetExit).run' (default : failedSetLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] failedSet

structure flagsToByteLocals where
  deriving Inhabited

inductive flagsToByteExit where
  | ret (v : BitVec 8)

def flagsToByte (p0 : Flags) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← pure (Zig.Packed.toBits p0)
    pure (.ret i1)) : Zig.M flagsToByteLocals flagsToByteExit).run' (default : flagsToByteLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] flagsToByte

structure floatBitsLocals where
  deriving Inhabited

inductive floatBitsExit where
  | ret (v : BitVec 32)

def floatBits (p0 : Zig.Ptr) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.load (BitVec 32) 4 i1
    pure (.ret i2)) : Zig.MM floatBitsLocals floatBitsExit).run' (default : floatBitsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] floatBits

structure growCircleLocals where
  deriving Inhabited

inductive growCircleExit where
  | ret
  | br3
  | br6

def growCircle (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i1 ← Zig.load (Shape) 4 p0
    let i2 ← pure (Shape.tag i1)
    match ← ((do
      if i2 == ShapeTag.circle then (do
        let i12 ← pure p0
        let i13 ← Zig.load (BitVec 32) 4 i12
        let i14 ← pure (Zig.addWrap i13 (1 : BitVec 32))
        let _i15 ← Zig.store (α := BitVec 32) 4 i12 i14
        pure .br3)
      else (do
        let i5 ← pure (ShapeTag.isNamed i2)
        match ← ((do
          if i5 then (do
            pure .br6)
          else (do
            throw (.site growCircleLocals 9 .panic))) : Zig.MM growCircleLocals growCircleExit) with
        | .br6 => (do
          pure .br3)
        | e => pure e)) : Zig.MM growCircleLocals growCircleExit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.MM growCircleLocals growCircleExit).run' (default : growCircleLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] growCircle

structure headerLenLocals where
  deriving Inhabited

inductive headerLenExit where
  | ret (v : Option (BitVec 16))
  | br1
  | br10

def headerLen (p0 : Zig.Slice) : Zig.MemM (Option (BitVec 16)) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure p0.len
      let i3 ← pure (i2)
      let i4 ← pure (Zig.lt false i3 (8 : BitVec 64))
      if i4 then (do
        pure (.ret none))
      else (do
        pure .br1)) : Zig.MM headerLenLocals headerLenExit) with
    | .br1 => (do
      let i8 ← pure p0.ptr
      let i9 ← pure (i8)
      match ← ((do
        let i11 ← pure i9
        let i12 ← Zig.load (BitVec 32) 1 i11
        let i13 ← pure (i12 != (1280461121 : BitVec 32))
        if i13 then (do
          pure (.ret none))
        else (do
          pure .br10)) : Zig.MM headerLenLocals headerLenExit) with
      | .br10 => (do
        let i17 ← Zig.callM (Zig.ptrProject i9 (·.add 4))
        let i18 ← Zig.load (BitVec 16) 1 i17
        let i19 ← pure (some i18)
        pure (.ret i19))
      | e => pure e)
    | e => pure e) : Zig.MM headerLenLocals headerLenExit).run' (default : headerLenLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] headerLen

structure incCountLocals where
  deriving Inhabited

inductive incCountExit where
  | ret

def incCount (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.loadBits (BitVec 4) 1 1 4 i1
    let i3 ← pure (Zig.addWrap i2 (1 : BitVec 4))
    let _i4 ← Zig.storeBits (α := BitVec 4) 1 1 4 i1 i3
    pure .ret) : Zig.MM incCountLocals incCountExit).run' (default : incCountLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] incCount

structure isOkLocals where
  deriving Inhabited

inductive isOkExit where
  | ret (v : Bool)
  | br3 (v : Bool)

def isOk (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.loadBits (Bool) 1 1 0 i1
    match ← ((do
      if i2 then (do
        let i5 ← pure p0
        let i6 ← Zig.loadBits (Bool) 1 1 1 i5
        let i7 ← pure (!i6)
        pure (.br3 i7))
      else (do
        pure (.br3 false))) : Zig.MM isOkLocals isOkExit) with
    | .br3 v3 => (do
      pure (.ret v3))
    | e => pure e) : Zig.MM isOkLocals isOkExit).run' (default : isOkLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] isOk

structure laneSetLocals where
  deriving Inhabited

inductive laneSetExit where
  | ret (v : BitVec 32)

def laneSet (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.ptrProject p0 (·.elem 4 (2 : BitVec 64)))
    let _i3 ← Zig.store (α := BitVec 32) 4 i2 p1
    let i4 ← Zig.callM (Zig.load (BitVec 32) 4 (p0.elem 4 (1 : BitVec 64)))
    let i5 ← Zig.callM (Zig.load (BitVec 32) 4 (p0.elem 4 (2 : BitVec 64)))
    let i6 ← pure (Zig.addWrap i4 i5)
    pure (.ret i6)) : Zig.MM laneSetLocals laneSetExit).run' (default : laneSetLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] laneSet

structure lowByteLocals where
  deriving Inhabited

inductive lowByteExit where
  | ret (v : BitVec 8)

def lowByte (p0 : Word) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← Zig.call (Word.get_bytes p0)
    let i2 ← Zig.call (Zig.vindex i1 (0 : BitVec 64))
    pure (.ret i2)) : Zig.M lowByteLocals lowByteExit).run' (default : lowByteLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] lowByte

structure maskCountLocals where
  deriving Inhabited

inductive maskCountExit where
  | ret (v : BitVec 32)

def maskCount (p0 : Zig.Ptr) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i1 ← Zig.load (Zig.Vec (Bool) 4) 1 p0
    let i2 ← pure (Zig.Vec.select i1 ((⟨#v[(1 : BitVec 32), (1 : BitVec 32), (1 : BitVec 32), (1 : BitVec 32)]⟩) : Zig.Vec (BitVec 32) 4) ((⟨#v[(0 : BitVec 32), (0 : BitVec 32), (0 : BitVec 32), (0 : BitVec 32)]⟩) : Zig.Vec (BitVec 32) 4))
    let i3 ← pure (Zig.Vec.reduce Zig.addWrap i2)
    pure (.ret i3)) : Zig.MM maskCountLocals maskCountExit).run' (default : maskCountLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] maskCount

structure maskStoreLocals where
  local2 : Zig.Ptr
  deriving Inhabited

inductive maskStoreExit where
  | ret (v : BitVec 32)

def maskStore (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let s2 ← Zig.allocStack 16 16
  let e ← ((do
    let i2 ← pure (← get).local2
    let i3 ← pure i2
    let i4 ← pure (p1 &&& (255 : BitVec 32))
    let _i5 ← Zig.store (α := BitVec 32) 4 i3 i4
    let i6 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (1 : BitVec 64)))
    let i7 ← pure (Zig.shr false p1 (8 : BitVec 5))
    let i8 ← pure (i7 &&& (255 : BitVec 32))
    let _i9 ← Zig.store (α := BitVec 32) 4 i6 i8
    let i10 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (2 : BitVec 64)))
    let i11 ← pure (Zig.shr false p1 (16 : BitVec 5))
    let i12 ← pure (i11 &&& (255 : BitVec 32))
    let _i13 ← Zig.store (α := BitVec 32) 4 i10 i12
    let i14 ← Zig.callM (Zig.ptrProject i2 (·.elem 4 (3 : BitVec 64)))
    let i15 ← pure (Zig.shr false p1 (24 : BitVec 5))
    let _i16 ← Zig.store (α := BitVec 32) 4 i14 i15
    let i17 ← pure (i2)
    let i18 ← Zig.load (Zig.Vec (BitVec 32) 4) 16 i17
    let i19 ← Zig.Vec.map2M (fun x0 x1 => pure (Zig.gt false x0 x1)) i18 ((⟨#v[(127 : BitVec 32), (127 : BitVec 32), (127 : BitVec 32), (127 : BitVec 32)]⟩) : Zig.Vec (BitVec 32) 4)
    let _i20 ← Zig.store (α := Zig.Vec (Bool) 4) 1 p0 i19
    let i21 ← Zig.load (Zig.Vec (Bool) 4) 1 p0
    let i22 ← pure (Zig.Vec.select i21 ((⟨#v[(1 : BitVec 32), (1 : BitVec 32), (1 : BitVec 32), (1 : BitVec 32)]⟩) : Zig.Vec (BitVec 32) 4) ((⟨#v[(0 : BitVec 32), (0 : BitVec 32), (0 : BitVec 32), (0 : BitVec 32)]⟩) : Zig.Vec (BitVec 32) 4))
    let i23 ← pure (Zig.Vec.reduce Zig.addWrap i22)
    pure (.ret i23)) : Zig.MM maskStoreLocals maskStoreExit).run' { (default : maskStoreLocals) with local2 := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] maskStore

structure mkRecLocals where
  local2 : Rec
  deriving Inhabited

inductive mkRecExit where
  | ret (v : Rec)

def mkRec (p0 : BitVec 32) (p1 : BitVec 8) : Zig.Result (Rec) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local2 := { s.local2 with a := p0 } })
    let _i6 ← modify (fun s => { s with local2 := { s.local2 with b := p1 } })
    pure (.ret (← get).local2)) : Zig.M mkRecLocals mkRecExit).run' (default : mkRecLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mkRec

structure nestSetLocals where
  deriving Inhabited

inductive nestSetExit where
  | ret (v : BitVec 8)
  | br3 (v : Option (Option (Empty)))
  | br10 (v : BitVec 8)

def nestSet (p0 : Zig.Ptr) (p1 : Bool) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let i2 ← pure p0
    match ← ((do
      if p1 then (do
        pure (.br3 (some none)))
      else (do
        pure (.br3 none))) : Zig.MM nestSetLocals nestSetExit) with
    | .br3 v3 => (do
      let _i7 ← Zig.store (α := Option (Option (Empty))) 1 i2 v3
      let i8 ← Zig.callM (Zig.ptrProject p0 (·.add 1))
      let _i9 ← pure i8
      match ← ((do
        let i11 ← pure p0
        let i12 ← Zig.load (Option (Option (Empty))) 1 i11
        let i13 ← pure ((i12).isSome)
        if i13 then (do
          pure (.br10 (2 : BitVec 8)))
        else (do
          pure (.br10 (1 : BitVec 8)))) : Zig.MM nestSetLocals nestSetExit) with
      | .br10 v10 => (do
        let i17 ← Zig.callM (Zig.ptrProject p0 (·.add 1))
        let i18 ← Zig.load (BitVec 8) 1 i17
        let i19 ← pure (Zig.addWrap v10 i18)
        pure (.ret i19))
      | e => pure e)
    | e => pure e) : Zig.MM nestSetLocals nestSetExit).run' (default : nestSetLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] nestSet

structure nibSignedLocals where
  deriving Inhabited

inductive nibSignedExit where
  | ret (v : BitVec 4)

def nibSigned (p0 : Nib) : Zig.Result (BitVec 4) := do
  let e ← ((do
    let i1 ← Zig.call (Nib.get_signed p0)
    pure (.ret i1)) : Zig.M nibSignedLocals nibSignedExit).run' (default : nibSignedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] nibSigned

structure nibArgLocals where
  deriving Inhabited

inductive nibArgExit where
  | ret (v : BitVec 4)

def nibArg (p0 : BitVec 4) : Zig.Result (BitVec 4) := do
  let e ← ((do
    let i1 ← pure (⟨Zig.PackedU.init 1 (p0 : BitVec 4)⟩ : Nib)
    let i2 ← Zig.call (nibSigned i1)
    pure (.ret i2)) : Zig.M nibArgLocals nibArgExit).run' (default : nibArgLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] nibArg

structure numIntLocals where
  deriving Inhabited

inductive numIntExit where
  | ret (v : BitVec 32)
  | br4

def numInt (p0 : Zig.Ptr) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i1 ← Zig.load (Num) 4 p0
    let i2 ← pure (Num.tag i1)
    let i3 ← pure (i2 == NumTag.int)
    match ← ((do
      if i3 then (do
        pure .br4)
      else (do
        throw (.site numIntLocals 7 .panic))) : Zig.MM numIntLocals numIntExit) with
    | .br4 => (do
      let i9 ← pure p0
      let i10 ← Zig.load (BitVec 32) 4 i9
      pure (.ret i10))
    | e => pure e) : Zig.MM numIntLocals numIntExit).run' (default : numIntLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] numInt

structure setNumLocals where
  deriving Inhabited

inductive setNumExit where
  | ret
  | br3

def setNum (p0 : Zig.Ptr) (p1 : Bool) (p2 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    match ← ((do
      if p1 then (do
        let i5 ← pure p0
        let _i6 ← Zig.store (α := BitVec 32) 4 i5 p2
        let _i7 ← Zig.store (α := NumTag) 1 (p0.add 4) NumTag.int
        pure .br3)
      else (do
        let i9 ← pure p0
        let i10 ← pure (Zig.trunc 8 p2)
        let _i11 ← Zig.store (α := BitVec 8) 1 i9 i10
        let _i12 ← Zig.store (α := NumTag) 1 (p0.add 4) NumTag.small
        pure .br3)) : Zig.MM setNumLocals setNumExit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.MM setNumLocals setNumExit).run' (default : setNumLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] setNum

structure numRoundTripLocals where
  n : Zig.Ptr
  deriving Inhabited

inductive numRoundTripExit where
  | ret (v : BitVec 32)

def numRoundTrip (p0 : Bool) (p1 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let s2 ← Zig.allocStack 8 4
  let e ← ((do
    let i2 ← pure (← get).n
    let _i3 ← Zig.storeUndef (Num) 4 i2
    let _i4 ← Zig.callM (setNum i2 p0 p1)
    let i5 ← pure (i2)
    let i6 ← Zig.callM (numInt i5)
    pure (.ret i6)) : Zig.MM numRoundTripLocals numRoundTripExit).run' { (default : numRoundTripLocals) with n := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] numRoundTrip

structure parentOfXLocals where
  deriving Inhabited

inductive parentOfXExit where
  | ret (v : Zig.Ptr)

def parentOfX (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← (do let q ← pure p0; Zig.callM (Zig.checkParent 8 4 q >>= fun _ => pure q))
    pure (.ret i1)) : Zig.MM parentOfXLocals parentOfXExit).run' (default : parentOfXLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] parentOfX

structure parentOfYLocals where
  deriving Inhabited

inductive parentOfYExit where
  | ret (v : Zig.Ptr)

def parentOfY (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← (do let q ← Zig.callM (Zig.ptrProject p0 (·.add (-(4 : Int)))); Zig.callM (Zig.checkParent 8 4 q >>= fun _ => pure q))
    pure (.ret i1)) : Zig.MM parentOfYLocals parentOfYExit).run' (default : parentOfYLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] parentOfY

structure ptrFromAddrLocals where
  deriving Inhabited

inductive ptrFromAddrExit where
  | ret (v : Zig.Ptr)
  | br2
  | br9

def ptrFromAddr (p0 : BitVec 64) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← pure (p0 != (0 : BitVec 64))
    match ← ((do
      if i1 then (do
        pure .br2)
      else (do
        throw (.site ptrFromAddrLocals 5 .panic))) : Zig.MM ptrFromAddrLocals ptrFromAddrExit) with
    | .br2 => (do
      let i7 ← pure (p0 &&& (3 : BitVec 64))
      let i8 ← pure (i7 == (0 : BitVec 64))
      match ← ((do
        if i8 then (do
          pure .br9)
        else (do
          throw (.site ptrFromAddrLocals 12 .panic))) : Zig.MM ptrFromAddrLocals ptrFromAddrExit) with
      | .br9 => (do
        let i14 ← Zig.callM (Zig.checkAddr 4 true (p0).toNat >>= fun _ => Zig.ptrFromAddr (p0).toNat)
        pure (.ret i14))
      | e => pure e)
    | e => pure e) : Zig.MM ptrFromAddrLocals ptrFromAddrExit).run' (default : ptrFromAddrLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] ptrFromAddr

structure ptrRoundTripLocals where
  deriving Inhabited

inductive ptrRoundTripExit where
  | ret (v : Zig.Ptr)
  | br3
  | br10

def ptrRoundTrip (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i2 ← pure (i1 != (0 : BitVec 64))
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw (.site ptrRoundTripLocals 6 .panic))) : Zig.MM ptrRoundTripLocals ptrRoundTripExit) with
    | .br3 => (do
      let i8 ← pure (i1 &&& (3 : BitVec 64))
      let i9 ← pure (i8 == (0 : BitVec 64))
      match ← ((do
        if i9 then (do
          pure .br10)
        else (do
          throw (.site ptrRoundTripLocals 13 .panic))) : Zig.MM ptrRoundTripLocals ptrRoundTripExit) with
      | .br10 => (do
        let i15 ← Zig.callM (Zig.checkAddr 4 true (i1).toNat >>= fun _ => Zig.ptrFromAddr (i1).toNat)
        pure (.ret i15))
      | e => pure e)
    | e => pure e) : Zig.MM ptrRoundTripLocals ptrRoundTripExit).run' (default : ptrRoundTripLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] ptrRoundTrip

structure readHeaderLocals where
  deriving Inhabited

inductive readHeaderExit where
  | ret (v : Header)

def readHeader (p0 : Zig.Slice) : Zig.MemM (Header) := do
  let e ← ((do
    let i1 ← pure p0.ptr
    let i2 ← pure (i1)
    let i3 ← Zig.load (Header) 1 i2
    pure (.ret i3)) : Zig.MM readHeaderLocals readHeaderExit).run' (default : readHeaderLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] readHeader

structure regSignedLocals where
  local1 : Reg
  deriving Inhabited

inductive regSignedExit where
  | ret (v : BitVec 8)

def regSigned (p0 : BitVec 8) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local1 := (Reg.set_raw (p0) s.local1) })
    let i6 ← pure ((← get).local1)
    let i7 ← Zig.call (Reg.get_signed i6)
    pure (.ret i7)) : Zig.M regSignedLocals regSignedExit).run' (default : regSignedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] regSigned

structure setCircleLocals where
  deriving Inhabited

inductive setCircleExit where
  | ret

def setCircle (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let _i3 ← Zig.store (α := BitVec 32) 4 i2 p1
    let _i4 ← Zig.store (α := ShapeTag) 1 (p0.add 4) ShapeTag.circle
    pure .ret) : Zig.MM setCircleLocals setCircleExit).run' (default : setCircleLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] setCircle

structure setHalfLocals where
  deriving Inhabited

inductive setHalfExit where
  | ret (v : BitVec 32)

def setHalf (p0 : Zig.Ptr) (p1 : BitVec 16) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← pure p0
    let _i3 ← Zig.store (α := BitVec 16) 2 i2 p1
    let i4 ← pure p0
    let i5 ← Zig.load (BitVec 32) 4 i4
    pure (.ret i5)) : Zig.MM setHalfLocals setHalfExit).run' (default : setHalfLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] setHalf

structure setModeLocals where
  f : Flags
  deriving Inhabited

inductive setModeExit where
  | ret (v : BitVec 8)

def setMode (p0 : BitVec 8) (p1 : BitVec 2) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i3 ← Zig.Packed.ofBits? (α := Flags) p0
    let _i4 ← modify (fun s => { s with f := i3 })
    let _i6 ← modify (fun s => { s with f := { s.f with mode := p1 } })
    let i7 ← pure ((← get).f)
    let i8 ← pure (Zig.Packed.toBits i7)
    pure (.ret i8)) : Zig.M setModeLocals setModeExit).run' (default : setModeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] setMode

structure setNibLocals where
  deriving Inhabited

inductive setNibExit where
  | ret (v : BitVec 4)

def setNib (p0 : Zig.Ptr) (p1 : BitVec 4) : Zig.MemM (BitVec 4) := do
  let e ← ((do
    let i2 ← pure p0
    let _i3 ← Zig.store (α := BitVec 4) 1 i2 p1
    let i4 ← pure p0
    let i5 ← Zig.load (BitVec 4) 1 i4
    pure (.ret i5)) : Zig.MM setNibLocals setNibExit).run' (default : setNibLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] setNib

structure setRegFlagsLocals where
  deriving Inhabited

inductive setRegFlagsExit where
  | ret (v : BitVec 8)

def setRegFlags (p0 : Zig.Ptr) (p1 : Flags) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let i2 ← pure p0
    let _i3 ← Zig.store (α := Flags) 1 i2 p1
    let i4 ← pure p0
    let i5 ← Zig.load (BitVec 8) 1 i4
    pure (.ret i5)) : Zig.MM setRegFlagsLocals setRegFlagsExit).run' (default : setRegFlagsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] setRegFlags

structure twiceLocals where
  deriving Inhabited

inductive twiceExit where
  | ret (v : BitVec 32)
  | br2 (v : Zig.Ptr)

def twice (p0 : Bool) (p1 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    match ← ((do
      if p0 then (do
        pure (.br2 (⟨some 1, 0⟩ : Zig.Ptr)))
      else (do
        pure (.br2 (⟨some 0, 0⟩ : Zig.Ptr)))) : Zig.MM twiceLocals twiceExit) with
    | .br2 v2 => (do
      let i6 ← Zig.callM (applyTwice v2 p1)
      pure (.ret i6))
    | e => pure e) : Zig.MM twiceLocals twiceExit).run' (default : twiceLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] twice

structure useRecLocals where
  deriving Inhabited

inductive useRecExit where
  | ret (v : BitVec 32)

def useRec (p0 : BitVec 32) (p1 : BitVec 8) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i2 ← Zig.call (mkRec p0 p1)
    let i3 ← pure ((i2).a)
    let i4 ← pure ((i2).b)
    let i5 ← Zig.intCast false false 32 i4 (safe := false)
    let i6 ← pure (Zig.addWrap i3 i5)
    pure (.ret i6)) : Zig.M useRecLocals useRecExit).run' (default : useRecLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] useRec

structure waiterCopyLocals where
  deriving Inhabited

inductive waiterCopyExit where
  | ret (v : BitVec 8)

def waiterCopy (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let i2 ← Zig.load (Waiter) 4 p1
    let _i3 ← Zig.store (α := Waiter) 4 p0 i2
    let _i4 ← Zig.callM (Zig.ptrProject p0 (·.add 4))
    let i5 ← Zig.callM (Zig.ptrProject p0 (·.add 4))
    let i6 ← Zig.load (BitVec 8) 1 i5
    pure (.ret i6)) : Zig.MM waiterCopyLocals waiterCopyExit).run' (default : waiterCopyLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] waiterCopy

structure waiterInitLocals where
  deriving Inhabited

inductive waiterInitExit where
  | ret (v : BitVec 32)

def waiterInit (p0 : Zig.Ptr) (p1 : BitVec 32) (p2 : BitVec 8) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i3 ← pure p0
    let _i4 ← Zig.store (α := BitVec 32) 4 i3 p1
    let _i5 ← Zig.callM (Zig.ptrProject p0 (·.add 4))
    let i6 ← Zig.callM (Zig.ptrProject p0 (·.add 4))
    let _i7 ← Zig.store (α := BitVec 8) 1 i6 p2
    let _i8 ← Zig.callM (Zig.ptrProject p0 (·.add 4))
    let _i9 ← Zig.callM (Zig.ptrProject p0 (·.add 4))
    let i10 ← pure p0
    let i11 ← Zig.load (BitVec 32) 4 i10
    let i12 ← Zig.callM (Zig.ptrProject p0 (·.add 4))
    let i13 ← Zig.load (BitVec 8) 1 i12
    let i14 ← Zig.intCast false false 32 i13 (safe := false)
    let i15 ← pure (Zig.addWrap i11 i14)
    pure (.ret i15)) : Zig.MM waiterInitLocals waiterInitExit).run' (default : waiterInitLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] waiterInit

structure wordArgLocals where
  deriving Inhabited

inductive wordArgExit where
  | ret (v : BitVec 8)

def wordArg (p0 : BitVec 32) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← pure (⟨Zig.Raw.init 4 (p0 : BitVec 32)⟩ : Word)
    let i2 ← Zig.call (lowByte i1)
    pure (.ret i2)) : Zig.M wordArgLocals wordArgExit).run' (default : wordArgLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] wordArg

structure wordOfLocals where
  local1 : Word
  deriving Inhabited

inductive wordOfExit where
  | ret (v : Word)

def wordOf (p0 : BitVec 32) : Zig.Result (Word) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local1 := (Word.set_int (p0) s.local1) })
    pure (.ret (← get).local1)) : Zig.M wordOfLocals wordOfExit).run' (default : wordOfLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] wordOf

structure wordByteLocals where
  w : Zig.Ptr
  deriving Inhabited

inductive wordByteExit where
  | ret (v : BitVec 8)
  | br8

def wordByte (p0 : BitVec 32) (p1 : BitVec 2) : Zig.MemM (BitVec 8) := do
  let s2 ← Zig.allocStack 4 4
  let e ← ((do
    let i2 ← pure (← get).w
    let i3 ← Zig.callR (wordOf p0)
    let _i4 ← Zig.store (α := Word) 4 i2 i3
    let i5 ← pure i2
    let i6 ← Zig.intCast false false 64 p1 (safe := false)
    let i7 ← pure (Zig.lt false i6 (4 : BitVec 64))
    match ← ((do
      if i7 then (do
        pure .br8)
      else (do
        throw (.site wordByteLocals 11 .outOfBounds))) : Zig.MM wordByteLocals wordByteExit) with
    | .br8 => (do
      let i13 ← Zig.callM (Zig.checkIndex (4 : BitVec 64) i6 >>= fun _ => Zig.load (BitVec 8) 1 (i5.elem 1 i6))
      pure (.ret i13))
    | e => pure e) : Zig.MM wordByteLocals wordByteExit).run' { (default : wordByteLocals) with w := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] wordByte

structure wordHalfLocals where
  deriving Inhabited

inductive wordHalfExit where
  | ret (v : BitVec 16)

def wordHalf (p0 : BitVec 32) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← Zig.call (wordOf p0)
    let i2 ← Zig.call (Word.get_half i1)
    pure (.ret i2)) : Zig.M wordHalfLocals wordHalfExit).run' (default : wordHalfLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] wordHalf

structure writeTableLocals where
  deriving Inhabited

inductive writeTableExit where
  | ret (v : BitVec 32)
  | br3

def writeTable (p0 : BitVec 64) (p1 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← pure (Zig.lt false p0 (3 : BitVec 64))
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw (.site writeTableLocals 6 .outOfBounds))) : Zig.MM writeTableLocals writeTableExit) with
    | .br3 => (do
      let i8 ← Zig.callM (Zig.checkIndex (3 : BitVec 64) p0) >>= fun _ => Zig.callM (Zig.ptrProject (⟨some 3, 0⟩ : Zig.Ptr) (·.elem 4 p0))
      let i9 ← pure (i8)
      let _i10 ← Zig.store (α := BitVec 32) 4 i9 p1
      let i11 ← Zig.callR (Zig.vindex (#v[(10 : BitVec 32), (20 : BitVec 32), (30 : BitVec 32)] : Vector (BitVec 32) 3) p0)
      pure (.ret i11))
    | e => pure e) : Zig.MM writeTableLocals writeTableExit).run' (default : writeTableLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] writeTable

end Layout.Gen.V0_14_1.H_6c696e7578