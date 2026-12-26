-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace Fold

structure backwardsLocals where
  h : BitVec 32
  i : BitVec 32
  deriving Inhabited

inductive backwardsExit where
  | ret (v : BitVec 32)
  | br7
  | br5
  | rep6

def backwards.again6 : backwardsExit → Bool
  | .rep6 => true
  | _ => false

def backwards.loop6  : Zig.M backwardsLocals backwardsExit := do
  match ← ((do
    let i8 ← pure ((← get).i)
    let i9 ← pure (Zig.gt false i8 (0 : BitVec 32))
    if i9 then (do
      let i11 ← pure ((← get).h)
      let i12 ← pure (Zig.mulWrap i11 (31 : BitVec 32))
      let i13 ← pure ((← get).i)
      let i14 ← pure (Zig.addWrap i12 i13)
      let _i15 ← modify (fun s => { s with h := i14 })
      let i16 ← pure ((← get).i)
      let i17 ← Zig.sub false i16 (1 : BitVec 32)
      let _i18 ← modify (fun s => { s with i := i17 })
      pure .br7)
    else (do
      pure .br5)) : Zig.M backwardsLocals backwardsExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def backwards (p0 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with h := (0 : BitVec 32) })
    let _i4 ← modify (fun s => { s with i := p0 })
    match ← ((do
      Zig.loop (backwards.loop6 ) backwards.again6) : Zig.M backwardsLocals backwardsExit) with
    | .br5 => (do
      let i22 ← pure ((← get).h)
      pure (.ret i22))
    | e => pure e) : Zig.M backwardsLocals backwardsExit).run' (default : backwardsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] backwards.loop6 backwards

structure bothLocals where
  a : BitVec 16
  b : BitVec 16
  local6 : BitVec 64
  deriving Inhabited

inductive bothExit where
  | ret (v : BitVec 16)
  | br11
  | br19
  | br16
  | rep17

def both.again17 : bothExit → Bool
  | .rep17 => true
  | _ => false

def both.loop17 (p0 : Array (BitVec 16)) (p1 : Array (BitVec 16)) (i8 : BitVec 64) : Zig.M bothLocals bothExit := do
  let i18 ← pure ((← get).local6)
  match ← ((do
    let i20 ← pure (i18)
    let i21 ← pure (i8)
    let i22 ← pure (Zig.lt false i20 i21)
    if i22 then (do
      let i24 ← Zig.call (Zig.index p0 i18)
      let i25 ← Zig.call (Zig.index p1 i18)
      let i26 ← pure ((← get).a)
      let i27 ← pure (i24 &&& i25)
      let i28 ← pure (i26 ^^^ i27)
      let _i29 ← modify (fun s => { s with a := i28 })
      let i30 ← pure ((← get).b)
      let i31 ← pure (Zig.mulWrap i30 i24)
      let i32 ← pure (Zig.subWrap i31 i25)
      let _i33 ← modify (fun s => { s with b := i32 })
      pure .br19)
    else (do
      pure .br16)) : Zig.M bothLocals bothExit) with
  | .br19 => (do
    let i36 ← Zig.add false i18 (1 : BitVec 64) (safe := false)
    let _i37 ← modify (fun s => { s with local6 := i36 })
    pure .rep17)
  | e => pure e

def both (p0 : Array (BitVec 16)) (p1 : Array (BitVec 16)) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with a := (0 : BitVec 16) })
    let _i5 ← modify (fun s => { s with b := (1 : BitVec 16) })
    let _i7 ← modify (fun s => { s with local6 := (0 : BitVec 64) })
    let i8 ← pure (Zig.len p0)
    let i9 ← pure (Zig.len p1)
    let i10 ← pure (i8 == i9)
    match ← ((do
      if i10 then (do
        pure .br11)
      else (do
        throw (.site bothLocals 14 .panic))) : Zig.M bothLocals bothExit) with
    | .br11 => (do
      match ← ((do
        Zig.loop (both.loop17 p0 p1 i8) both.again17) : Zig.M bothLocals bothExit) with
      | .br16 => (do
        let i39 ← pure ((← get).a)
        let i40 ← pure ((← get).b)
        let i41 ← pure (i39 ^^^ i40)
        pure (.ret i41))
      | e => pure e)
    | e => pure e) : Zig.M bothLocals bothExit).run' (default : bothLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] both.loop17 both

structure collatzLocals where
  x : BitVec 32
  deriving Inhabited

inductive collatzExit where
  | ret (v : BitVec 32)
  | br5
  | br3
  | rep4

def collatz.again4 : collatzExit → Bool
  | .rep4 => true
  | _ => false

def collatz.loop4  : Zig.M collatzLocals collatzExit := do
  match ← ((do
    let i6 ← pure ((← get).x)
    let i7 ← pure (i6 &&& (1 : BitVec 32))
    let i8 ← pure (i7 == (0 : BitVec 32))
    if i8 then (do
      let i10 ← pure ((← get).x)
      let i11 ← pure (Zig.shr false i10 (1 : BitVec 5))
      let _i12 ← modify (fun s => { s with x := i11 })
      pure .br5)
    else (do
      pure .br3)) : Zig.M collatzLocals collatzExit) with
  | .br5 => (do
    pure .rep4)
  | e => pure e

def collatz (p0 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with x := p0 })
    match ← ((do
      Zig.loop (collatz.loop4 ) collatz.again4) : Zig.M collatzLocals collatzExit) with
    | .br3 => (do
      let i16 ← pure ((← get).x)
      pure (.ret i16))
    | e => pure e) : Zig.M collatzLocals collatzExit).run' (default : collatzLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] collatz.loop4 collatz

structure fibonacciLocals where
  a : BitVec 32
  b : BitVec 32
  i : BitVec 32
  deriving Inhabited

inductive fibonacciExit where
  | ret (v : BitVec 32)
  | br13
  | br9
  | br7
  | rep8

def fibonacci.again8 : fibonacciExit → Bool
  | .rep8 => true
  | _ => false

def fibonacci.loop8 (p0 : BitVec 32) : Zig.M fibonacciLocals fibonacciExit := do
  match ← ((do
    let i10 ← pure ((← get).i)
    let i11 ← pure (Zig.lt false i10 p0)
    if i11 then (do
      match ← ((do
        let i14 ← pure ((← get).a)
        let i15 ← pure ((← get).b)
        let i16 ← pure (Zig.addWrap i14 i15)
        let i17 ← pure ((← get).b)
        let _i18 ← modify (fun s => { s with a := i17 })
        let _i19 ← modify (fun s => { s with b := i16 })
        pure .br13) : Zig.M fibonacciLocals fibonacciExit) with
      | .br13 => (do
        let i21 ← pure ((← get).i)
        let i22 ← Zig.add false i21 (1 : BitVec 32)
        let _i23 ← modify (fun s => { s with i := i22 })
        pure .br9)
      | e => pure e)
    else (do
      pure .br7)) : Zig.M fibonacciLocals fibonacciExit) with
  | .br9 => (do
    pure .rep8)
  | e => pure e

def fibonacci (p0 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with a := (0 : BitVec 32) })
    let _i4 ← modify (fun s => { s with b := (1 : BitVec 32) })
    let _i6 ← modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (fibonacci.loop8 p0) fibonacci.again8) : Zig.M fibonacciLocals fibonacciExit) with
    | .br7 => (do
      let i27 ← pure ((← get).a)
      pure (.ret i27))
    | e => pure e) : Zig.M fibonacciLocals fibonacciExit).run' (default : fibonacciLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] fibonacci.loop8 fibonacci

structure fnvLocals where
  h : BitVec 32
  local3 : BitVec 64
  deriving Inhabited

inductive fnvExit where
  | ret (v : BitVec 32)
  | br9
  | br6
  | rep7

def fnv.again7 : fnvExit → Bool
  | .rep7 => true
  | _ => false

def fnv.loop7 (p0 : Array (BitVec 8)) (i5 : BitVec 64) : Zig.M fnvLocals fnvExit := do
  let i8 ← pure ((← get).local3)
  match ← ((do
    let i10 ← pure (i8)
    let i11 ← pure (i5)
    let i12 ← pure (Zig.lt false i10 i11)
    if i12 then (do
      let i14 ← Zig.call (Zig.index p0 i8)
      let i15 ← pure ((← get).h)
      let i16 ← Zig.intCast false false 32 i14 (safe := false)
      let i17 ← pure (i15 ^^^ i16)
      let i18 ← pure (Zig.mulWrap i17 (16777619 : BitVec 32))
      let _i19 ← modify (fun s => { s with h := i18 })
      pure .br9)
    else (do
      pure .br6)) : Zig.M fnvLocals fnvExit) with
  | .br9 => (do
    let i22 ← Zig.add false i8 (1 : BitVec 64) (safe := false)
    let _i23 ← modify (fun s => { s with local3 := i22 })
    pure .rep7)
  | e => pure e

def fnv (p0 : Array (BitVec 8)) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with h := (2166136261 : BitVec 32) })
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure (Zig.len p0)
    match ← ((do
      Zig.loop (fnv.loop7 p0 i5) fnv.again7) : Zig.M fnvLocals fnvExit) with
    | .br6 => (do
      let i25 ← pure ((← get).h)
      pure (.ret i25))
    | e => pure e) : Zig.M fnvLocals fnvExit).run' (default : fnvLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] fnv.loop7 fnv

structure hornerLocals where
  y : Zig.F32
  local4 : BitVec 64
  deriving Inhabited

inductive hornerExit where
  | ret (v : Zig.F32)
  | br10
  | br7
  | rep8

def horner.again8 : hornerExit → Bool
  | .rep8 => true
  | _ => false

def horner.loop8 (p0 : Array (Zig.F32)) (p1 : Zig.F32) (i6 : BitVec 64) : Zig.M hornerLocals hornerExit := do
  let i9 ← pure ((← get).local4)
  match ← ((do
    let i11 ← pure (i9)
    let i12 ← pure (i6)
    let i13 ← pure (Zig.lt false i11 i12)
    if i13 then (do
      let i15 ← Zig.call (Zig.index p0 i9)
      let i16 ← pure ((← get).y)
      let i17 ← pure (Zig.Float.mul i16 p1)
      let i18 ← pure (Zig.Float.add i17 i15)
      let _i19 ← modify (fun s => { s with y := i18 })
      pure .br10)
    else (do
      pure .br7)) : Zig.M hornerLocals hornerExit) with
  | .br10 => (do
    let i22 ← Zig.add false i9 (1 : BitVec 64) (safe := false)
    let _i23 ← modify (fun s => { s with local4 := i22 })
    pure .rep8)
  | e => pure e

def horner (p0 : Array (Zig.F32)) (p1 : Zig.F32) : Zig.Result (Zig.F32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with y := (Zig.Float.ofBits (0 : BitVec 32) : Zig.F32) })
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure (Zig.len p0)
    match ← ((do
      Zig.loop (horner.loop8 p0 p1 i6) horner.again8) : Zig.M hornerLocals hornerExit) with
    | .br7 => (do
      let i25 ← pure ((← get).y)
      pure (.ret i25))
    | e => pure e) : Zig.M hornerLocals hornerExit).run' (default : hornerLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] horner.loop8 horner

structure leastLocals where
  min : BitVec 32
  local4 : BitVec 64
  deriving Inhabited

inductive leastExit where
  | ret (v : BitVec 32)
  | br10
  | br7
  | rep8

def least.again8 : leastExit → Bool
  | .rep8 => true
  | _ => false

def least.loop8 (p0 : Array (BitVec 8)) (p1 : BitVec 8) (i6 : BitVec 64) : Zig.M leastLocals leastExit := do
  let i9 ← pure ((← get).local4)
  match ← ((do
    let i11 ← pure (i9)
    let i12 ← pure (i6)
    let i13 ← pure (Zig.lt false i11 i12)
    if i13 then (do
      let i15 ← Zig.call (Zig.index p0 i9)
      let i16 ← pure ((← get).min)
      let i17 ← pure (i15 ^^^ p1)
      let i18 ← Zig.intCast false false 32 i17 (safe := false)
      let i19 ← pure (Zig.min false i16 i18)
      let _i20 ← modify (fun s => { s with min := i19 })
      pure .br10)
    else (do
      pure .br7)) : Zig.M leastLocals leastExit) with
  | .br10 => (do
    let i23 ← Zig.add false i9 (1 : BitVec 64) (safe := false)
    let _i24 ← modify (fun s => { s with local4 := i23 })
    pure .rep8)
  | e => pure e

def least (p0 : Array (BitVec 8)) (p1 : BitVec 8) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with min := (4294967295 : BitVec 32) })
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure (Zig.len p0)
    match ← ((do
      Zig.loop (least.loop8 p0 p1 i6) least.again8) : Zig.M leastLocals leastExit) with
    | .br7 => (do
      let i26 ← pure ((← get).min)
      pure (.ret i26))
    | e => pure e) : Zig.M leastLocals leastExit).run' (default : leastLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] least.loop8 least

structure maskedLocals where
  total : BitVec 64
  local4 : BitVec 64
  deriving Inhabited

inductive maskedExit where
  | ret (v : BitVec 64)
  | br10
  | br7
  | rep8

def masked.again8 : maskedExit → Bool
  | .rep8 => true
  | _ => false

def masked.loop8 (p0 : Array (BitVec 32)) (p1 : BitVec 32) (i6 : BitVec 64) : Zig.M maskedLocals maskedExit := do
  let i9 ← pure ((← get).local4)
  match ← ((do
    let i11 ← pure (i9)
    let i12 ← pure (i6)
    let i13 ← pure (Zig.lt false i11 i12)
    if i13 then (do
      let i15 ← Zig.call (Zig.index p0 i9)
      let i16 ← pure ((← get).total)
      let i17 ← pure (i15 &&& p1)
      let i18 ← Zig.intCast false false 64 i17 (safe := false)
      let i19 ← Zig.add false i16 i18
      let _i20 ← modify (fun s => { s with total := i19 })
      pure .br10)
    else (do
      pure .br7)) : Zig.M maskedLocals maskedExit) with
  | .br10 => (do
    let i23 ← Zig.add false i9 (1 : BitVec 64) (safe := false)
    let _i24 ← modify (fun s => { s with local4 := i23 })
    pure .rep8)
  | e => pure e

def masked (p0 : Array (BitVec 32)) (p1 : BitVec 32) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with total := (0 : BitVec 64) })
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure (Zig.len p0)
    match ← ((do
      Zig.loop (masked.loop8 p0 p1 i6) masked.again8) : Zig.M maskedLocals maskedExit) with
    | .br7 => (do
      let i26 ← pure ((← get).total)
      pure (.ret i26))
    | e => pure e) : Zig.M maskedLocals maskedExit).run' (default : maskedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] masked.loop8 masked

structure mixLocals where
  h : BitVec 64
  i : BitVec 64
  deriving Inhabited

inductive mixExit where
  | ret (v : BitVec 64)
  | br8
  | br6
  | rep7

def mix.again7 : mixExit → Bool
  | .rep7 => true
  | _ => false

def mix.loop7 (p0 : BitVec 64) : Zig.M mixLocals mixExit := do
  match ← ((do
    let i9 ← pure ((← get).i)
    let i10 ← pure (Zig.lt false i9 p0)
    if i10 then (do
      let i12 ← pure ((← get).h)
      let i13 ← pure ((← get).i)
      let i14 ← pure (i12 ^^^ i13)
      let i15 ← pure (Zig.mulWrap i14 (11400714819323198485 : BitVec 64))
      let _i16 ← modify (fun s => { s with h := i15 })
      let i17 ← pure ((← get).i)
      let i18 ← Zig.add false i17 (1 : BitVec 64)
      let _i19 ← modify (fun s => { s with i := i18 })
      pure .br8)
    else (do
      pure .br6)) : Zig.M mixLocals mixExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def mix (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with h := p1 })
    let _i5 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (mix.loop7 p0) mix.again7) : Zig.M mixLocals mixExit) with
    | .br6 => (do
      let i23 ← pure ((← get).h)
      pure (.ret i23))
    | e => pure e) : Zig.M mixLocals mixExit).run' (default : mixLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mix.loop7 mix

structure productLocals where
  p : BitVec 32
  local3 : BitVec 64
  deriving Inhabited

inductive productExit where
  | ret (v : BitVec 32)
  | br9
  | br6
  | rep7

def product.again7 : productExit → Bool
  | .rep7 => true
  | _ => false

def product.loop7 (p0 : Array (BitVec 32)) (i5 : BitVec 64) : Zig.M productLocals productExit := do
  let i8 ← pure ((← get).local3)
  match ← ((do
    let i10 ← pure (i8)
    let i11 ← pure (i5)
    let i12 ← pure (Zig.lt false i10 i11)
    if i12 then (do
      let i14 ← Zig.call (Zig.index p0 i8)
      let i15 ← pure ((← get).p)
      let i16 ← Zig.mul false i15 i14
      let _i17 ← modify (fun s => { s with p := i16 })
      pure .br9)
    else (do
      pure .br6)) : Zig.M productLocals productExit) with
  | .br9 => (do
    let i20 ← Zig.add false i8 (1 : BitVec 64) (safe := false)
    let _i21 ← modify (fun s => { s with local3 := i20 })
    pure .rep7)
  | e => pure e

def product (p0 : Array (BitVec 32)) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with p := (1 : BitVec 32) })
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure (Zig.len p0)
    match ← ((do
      Zig.loop (product.loop7 p0 i5) product.again7) : Zig.M productLocals productExit) with
    | .br6 => (do
      let i23 ← pure ((← get).p)
      pure (.ret i23))
    | e => pure e) : Zig.M productLocals productExit).run' (default : productLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] product.loop7 product

end Fold