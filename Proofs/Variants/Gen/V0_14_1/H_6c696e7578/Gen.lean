-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"gnu","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"znver4","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","adx","aes","allow_light_256_bit","avx","avx2","avx512bf16","avx512bitalg","avx512bw","avx512cd","avx512dq","avx512f","avx512ifma","avx512vbmi","avx512vbmi2","avx512vl","avx512vnni","avx512vpopcntdq","bmi","bmi2","branchfusion","clflushopt","clwb","clzero","cmov","crc32","cx16","cx8","evex512","f16c","fast_15bytenop","fast_bextr","fast_dpwssd","fast_imm16","fast_lzcnt","fast_movbe","fast_scalar_fsqrt","fast_scalar_shift_masks","fast_variable_perlane_shuffle","fast_vector_fsqrt","fma","fsgsbase","fsrm","fxsr","gfni","idivq_to_divl","invpcid","lzcnt","macrofusion","mmx","movbe","nopl","pclmul","pku","popcnt","prfchw","rdpid","rdrnd","rdseed","sahf","sbb_dep_breaking","sha","slow_shld","smap","smep","sse","sse2","sse3","sse4_1","sse4_2","sse4a","ssse3","vaes","vpclmulqdq","vzeroupper","wbnoinvd","x87","xsave","xsavec","xsaveopt","xsaves"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.7.0...7.0-gnu.2.43","zig_version":"0.14.1"}}
import ZigLean


namespace Variants.Gen.V0_14_1.H_6c696e7578

inductive ShapeTag where
  | circle
  | rect
  | square
  | empty
  deriving Repr, Inhabited, DecidableEq

def ShapeTag.toBits : ShapeTag → BitVec 2
  | .circle => (0 : BitVec 2)
  | .rect => (1 : BitVec 2)
  | .square => (2 : BitVec 2)
  | .empty => (3 : BitVec 2)

def ShapeTag.tags : Zig.TagTree ShapeTag :=
  (.node (.node (.node .nil 0 .circle .nil) 1 .rect .nil) 2 .square (.node .nil 3 .empty .nil))

def ShapeTag.ofInt? (v : Int) : Option ShapeTag := Zig.TagTree.find? ShapeTag.tags v

def ShapeTag.isNamed (_ : ShapeTag) : Bool := true

instance : Zig.Packed ShapeTag 2 where
  toBits := ShapeTag.toBits
  ofBits b := (ShapeTag.ofInt? (Zig.val false b)).getD default
  valid b := (ShapeTag.ofInt? (Zig.val false b)).isSome

structure Rect where
  w : BitVec 32
  h : BitVec 32
  deriving Repr, Inhabited, DecidableEq

inductive Shape where
  | circle (v : BitVec 32)
  | rect (v : Rect)
  | square (v : BitVec 32)
  | empty
  | undef_circle (v : BitVec 32) (written : List String)
  | undef_rect (v : Rect) (written : List String)
  | undef_square (v : BitVec 32) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def Shape.tag : Shape → ShapeTag
  | .circle _ => .circle
  | .undef_circle _ _ => .circle
  | .rect _ => .rect
  | .undef_rect _ _ => .rect
  | .square _ => .square
  | .undef_square _ _ => .square
  | .empty => .empty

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

def Shape.get_square : Shape → Zig.Result (BitVec 32)
  | .square v => pure v
  | .undef_square _ _ => throw .unspecified
  | _ => throw .illegal

def Shape.modify_square (g : BitVec 32 → BitVec 32) : Shape → Shape
  | .square v => .square (g v)
  | .undef_square v w => .undef_square (g v) w
  | _ => .undef_square (g default) []

def Shape.setTag_square : Shape → Shape
  | .square v => .square v
  | .undef_square v w => .undef_square v w
  | _ => .undef_square default []

def Shape.set_square (v : BitVec 32) (_ : Shape) : Shape := .square v

def Shape.get_empty : Shape → Zig.Result (Unit)
  | .empty => pure ()
  | _ => throw .illegal

def Shape.modify_empty (_g : Unit → Unit) : Shape → Shape
  | .empty => .empty
  | _ => .empty

def Shape.setTag_empty : Shape → Shape
  | .empty => .empty
  | _ => .empty

inductive Prio where
  | low
  | mid
  | high
  deriving Repr, Inhabited, DecidableEq

def Prio.toBits : Prio → BitVec 8
  | .low => (-(1 : BitVec 8))
  | .mid => (0 : BitVec 8)
  | .high => (5 : BitVec 8)

def Prio.tags : Zig.TagTree Prio :=
  (.node (.node .nil (-1) .low .nil) 0 .mid (.node .nil 5 .high .nil))

def Prio.ofInt? (v : Int) : Option Prio := Zig.TagTree.find? Prio.tags v

def Prio.isNamed (_ : Prio) : Bool := true

instance : Zig.Packed Prio 8 where
  toBits := Prio.toBits
  ofBits b := (Prio.ofInt? (Zig.val true b)).getD default
  valid b := (Prio.ofInt? (Zig.val true b)).isSome

inductive Light where
  | red
  | yellow
  | green
  deriving Repr, Inhabited, DecidableEq

def Light.toBits : Light → BitVec 8
  | .red => (0 : BitVec 8)
  | .yellow => (1 : BitVec 8)
  | .green => (2 : BitVec 8)

def Light.tags : Zig.TagTree Light :=
  (.node (.node .nil 0 .red .nil) 1 .yellow (.node .nil 2 .green .nil))

def Light.ofInt? (v : Int) : Option Light := Zig.TagTree.find? Light.tags v

def Light.isNamed (_ : Light) : Bool := true

instance : Zig.Packed Light 8 where
  toBits := Light.toBits
  ofBits b := (Light.ofInt? (Zig.val false b)).getD default
  valid b := (Light.ofInt? (Zig.val false b)).isSome

structure Code where
  bits : BitVec 8
  deriving Repr, Inhabited, DecidableEq

def Code.ok : Code := ⟨(0 : BitVec 8)⟩
def Code.warn : Code := ⟨(1 : BitVec 8)⟩

def Code.toBits (e : Code) : BitVec 8 := e.bits

def Code.ofInt? (v : Int) : Option Code :=
  if 0 ≤ v ∧ v ≤ 255 then Option.some ⟨BitVec.ofInt 8 v⟩ else Option.none

def Code.tags : Zig.TagTree Code :=
  (.node (.node .nil 0 .ok .nil) 1 .warn .nil)

def Code.isNamed (e : Code) : Bool :=
  (Zig.TagTree.find? Code.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed Code 8 where
  toBits := Code.toBits
  ofBits b := ⟨b⟩

structure nextLocals where
  deriving Inhabited

inductive nextExit where
  | ret (v : Light)
  | br1 (v : Light)

def next (p0 : Light) : Zig.Result (Light) := do
  let e ← ((do
    match ← ((do
      match p0 with
      | .red => (do
        pure (.br1 Light.green))
      | .green => (do
        pure (.br1 Light.yellow))
      | .yellow => (do
        pure (.br1 Light.red))) : Zig.M nextLocals nextExit) with
    | .br1 v1 => (do
      pure (.ret v1))
    | e => pure e) : Zig.M nextLocals nextExit).run' (default : nextLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] next

structure advanceLocals where
  cur : Light
  i : BitVec 32
  deriving Inhabited

inductive advanceExit where
  | ret (v : Light)
  | br8
  | br6
  | rep7

def advance.again7 : advanceExit → Bool
  | .rep7 => true
  | _ => false

def advance.loop7 (p1 : BitVec 32) : Zig.M advanceLocals advanceExit := do
  match ← ((do
    let i9 ← pure ((← get).i)
    let i10 ← pure (Zig.lt false i9 p1)
    if i10 then (do
      let i12 ← pure ((← get).cur)
      let i13 ← Zig.call (next i12)
      let _i14 ← modify (fun s => { s with cur := i13 })
      let i15 ← pure ((← get).i)
      let i16 ← Zig.add false i15 (1 : BitVec 32)
      let _i17 ← modify (fun s => { s with i := i16 })
      pure .br8)
    else (do
      pure .br6)) : Zig.M advanceLocals advanceExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def advance (p0 : Light) (p1 : BitVec 32) : Zig.Result (Light) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with cur := p0 })
    let _i5 ← modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (advance.loop7 p1) advance.again7) : Zig.M advanceLocals advanceExit) with
    | .br6 => (do
      let i21 ← pure ((← get).cur)
      pure (.ret i21))
    | e => pure e) : Zig.M advanceLocals advanceExit).run' (default : advanceLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] advance.loop7 advance

structure areaLocals where
  deriving Inhabited

inductive areaExit where
  | ret (v : BitVec 64)
  | br2 (v : BitVec 64)

def area (p0 : Shape) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (Shape.tag p0)
    match ← ((do
      match i1 with
      | .circle => (do
        let i6 ← Zig.call (Shape.get_circle p0)
        let i7 ← Zig.intCast false false 64 i6 (safe := false)
        let i8 ← Zig.mul false (3 : BitVec 64) i7
        let i9 ← Zig.intCast false false 64 i6 (safe := false)
        let i10 ← Zig.mul false i8 i9
        pure (.br2 i10))
      | .rect => (do
        let i12 ← Zig.call (Shape.get_rect p0)
        let i13 ← pure ((i12).w)
        let i14 ← Zig.intCast false false 64 i13 (safe := false)
        let i15 ← pure ((i12).h)
        let i16 ← Zig.intCast false false 64 i15 (safe := false)
        let i17 ← Zig.mul false i14 i16
        pure (.br2 i17))
      | .square => (do
        let i19 ← Zig.call (Shape.get_square p0)
        let i20 ← Zig.intCast false false 64 i19 (safe := false)
        let i21 ← Zig.intCast false false 64 i19 (safe := false)
        let i22 ← Zig.mul false i20 i21
        pure (.br2 i22))
      | .empty => (do
        pure (.br2 (0 : BitVec 64)))) : Zig.M areaLocals areaExit) with
    | .br2 v2 => (do
      pure (.ret v2))
    | e => pure e) : Zig.M areaLocals areaExit).run' (default : areaLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] area

structure codeOfLocals where
  deriving Inhabited

inductive codeOfExit where
  | ret (v : Code)

def codeOf (p0 : BitVec 8) : Zig.Result (Code) := do
  let e ← ((do
    let i1 ← Zig.enumOf (Code.ofInt? (Zig.val false p0))
    pure (.ret i1)) : Zig.M codeOfLocals codeOfExit).run' (default : codeOfLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] codeOf

structure isRoundLocals where
  deriving Inhabited

inductive isRoundExit where
  | ret (v : Bool)

def isRound (p0 : Shape) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← pure (Shape.tag p0)
    let i2 ← pure (i1 == ShapeTag.circle)
    pure (.ret i2)) : Zig.M isRoundLocals isRoundExit).run' (default : isRoundLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] isRound

structure isUrgentLocals where
  deriving Inhabited

inductive isUrgentExit where
  | ret (v : Bool)

def isUrgent (p0 : Prio) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← pure (p0 == Prio.high)
    pure (.ret i1)) : Zig.M isUrgentLocals isUrgentExit).run' (default : isUrgentLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] isUrgent

structure lightOfLocals where
  deriving Inhabited

inductive lightOfExit where
  | ret (v : Light)

def lightOf (p0 : BitVec 8) : Zig.Result (Light) := do
  let e ← ((do
    let i1 ← Zig.enumOf (Light.ofInt? (Zig.val false p0))
    pure (.ret i1)) : Zig.M lightOfLocals lightOfExit).run' (default : lightOfLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] lightOf

structure prioValueLocals where
  deriving Inhabited

inductive prioValueExit where
  | ret (v : BitVec 8)

def prioValue (p0 : Prio) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← pure (Prio.toBits p0)
    pure (.ret i1)) : Zig.M prioValueLocals prioValueExit).run' (default : prioValueLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] prioValue

structure radiusLocals where
  deriving Inhabited

inductive radiusExit where
  | ret (v : BitVec 32)
  | br3

def radius (p0 : Shape) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← pure (Shape.tag p0)
    let i2 ← pure (i1 == ShapeTag.circle)
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw (.site radiusLocals 6 .panic))) : Zig.M radiusLocals radiusExit) with
    | .br3 => (do
      let i8 ← Zig.call (Shape.get_circle p0)
      pure (.ret i8))
    | e => pure e) : Zig.M radiusLocals radiusExit).run' (default : radiusLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] radius

structure scaleLocals where
  local2 : Shape
  deriving Inhabited

inductive scaleExit where
  | ret (v : Shape)
  | br4

def scale (p0 : Shape) (p1 : BitVec 32) : Zig.Result (Shape) := do
  let e ← ((do
    let i3 ← pure (Shape.tag p0)
    match ← ((do
      match i3 with
      | .circle => (do
        let i8 ← Zig.call (Shape.get_circle p0)
        let i10 ← Zig.mul false i8 p1
        let _i11 ← modify (fun s => { s with local2 := (Shape.set_circle (i10) s.local2) })
        let _i12 ← modify (fun s => { s with local2 := (Shape.setTag_circle s.local2) })
        pure .br4)
      | .rect => (do
        let i14 ← Zig.call (Shape.get_rect p0)
        let i17 ← pure ((i14).w)
        let i18 ← Zig.mul false i17 p1
        let _i19 ← modify (fun s => { s with local2 := (Shape.setField_rect "w" (fun x => { x with w := i18 }) s.local2) })
        let i21 ← pure ((i14).h)
        let i22 ← Zig.mul false i21 p1
        let _i23 ← modify (fun s => { s with local2 := (Shape.setField_rect "h" (fun x => { x with h := i22 }) s.local2) })
        let _i24 ← modify (fun s => { s with local2 := (Shape.setTag_rect s.local2) })
        pure .br4)
      | .square => (do
        let i26 ← Zig.call (Shape.get_square p0)
        let i28 ← Zig.mul false i26 p1
        let _i29 ← modify (fun s => { s with local2 := (Shape.set_square (i28) s.local2) })
        let _i30 ← modify (fun s => { s with local2 := (Shape.setTag_square s.local2) })
        pure .br4)
      | .empty => (do
        let _i32 ← modify (fun s => { s with local2 := Shape.empty })
        pure .br4)) : Zig.M scaleLocals scaleExit) with
    | .br4 => (do
      let _i34 ← pure ((← get).local2)
      pure (.ret (← get).local2))
    | e => pure e) : Zig.M scaleLocals scaleExit).run' (default : scaleLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] scale

structure severityLocals where
  deriving Inhabited

inductive severityExit where
  | ret (v : BitVec 8)
  | br1 (v : BitVec 8)

def severity (p0 : Code) : Zig.Result (BitVec 8) := do
  let e ← ((do
    match ← ((do
      if p0 == Code.ok then (do
        pure (.br1 (0 : BitVec 8)))
      else (do
        if p0 == Code.warn then (do
          pure (.br1 (1 : BitVec 8)))
        else (do
          pure (.br1 (2 : BitVec 8))))) : Zig.M severityLocals severityExit) with
    | .br1 v1 => (do
      pure (.ret v1))
    | e => pure e) : Zig.M severityLocals severityExit).run' (default : severityLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] severity

structure totalAreaLocals where
  total : BitVec 64
  local3 : BitVec 64
  deriving Inhabited

inductive totalAreaExit where
  | ret (v : BitVec 64)
  | br9
  | br6
  | rep7

def totalArea.again7 : totalAreaExit → Bool
  | .rep7 => true
  | _ => false

def totalArea.loop7 (p0 : Array (Shape)) (i5 : BitVec 64) : Zig.M totalAreaLocals totalAreaExit := do
  let i8 ← pure ((← get).local3)
  match ← ((do
    let i10 ← pure (i8)
    let i11 ← pure (i5)
    let i12 ← pure (Zig.lt false i10 i11)
    if i12 then (do
      let i14 ← Zig.call (Zig.index p0 i8)
      let i15 ← pure ((← get).total)
      let i16 ← Zig.call (area i14)
      let i17 ← Zig.add false i15 i16
      let _i18 ← modify (fun s => { s with total := i17 })
      pure .br9)
    else (do
      pure .br6)) : Zig.M totalAreaLocals totalAreaExit) with
  | .br9 => (do
    let i21 ← Zig.add false i8 (1 : BitVec 64) (safe := false)
    let _i22 ← modify (fun s => { s with local3 := i21 })
    pure .rep7)
  | e => pure e

def totalArea (p0 : Array (Shape)) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with total := (0 : BitVec 64) })
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure (Zig.len p0)
    match ← ((do
      Zig.loop (totalArea.loop7 p0 i5) totalArea.again7) : Zig.M totalAreaLocals totalAreaExit) with
    | .br6 => (do
      let i24 ← pure ((← get).total)
      pure (.ret i24))
    | e => pure e) : Zig.M totalAreaLocals totalAreaExit).run' (default : totalAreaLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] totalArea.loop7 totalArea

end Variants.Gen.V0_14_1.H_6c696e7578