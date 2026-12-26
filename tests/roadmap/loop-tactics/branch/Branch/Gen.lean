-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace Branch

structure Order where
  count : BitVec 8
  price : BitVec 16
  gift : Bool
  deriving Repr, Inhabited, DecidableEq

structure budgetLocals where
  total : BitVec 32
  local4 : BitVec 64
  deriving Inhabited

inductive budgetExit where
  | ret (v : BitVec 32)
  | br16
  | br10
  | br7
  | rep8

def budget.again8 : budgetExit → Bool
  | .rep8 => true
  | _ => false

def budget.loop8 (p0 : Array (BitVec 16)) (p1 : BitVec 32) (i6 : BitVec 64) : Zig.M budgetLocals budgetExit := do
  let i9 ← pure ((← get).local4)
  match ← ((do
    let i11 ← pure (i9)
    let i12 ← pure (i6)
    let i13 ← pure (Zig.lt false i11 i12)
    if i13 then (do
      let i15 ← Zig.call (Zig.index p0 i9)
      match ← ((do
        let i17 ← pure ((← get).total)
        let i18 ← pure (Zig.gt false i17 p1)
        if i18 then (do
          let i20 ← pure ((← get).total)
          pure (.ret i20))
        else (do
          pure .br16)) : Zig.M budgetLocals budgetExit) with
      | .br16 => (do
        let i23 ← pure ((← get).total)
        let i24 ← Zig.intCast false false 32 i15 (safe := false)
        let i25 ← Zig.add false i23 i24
        let _i26 ← modify (fun s => { s with total := i25 })
        pure .br10)
      | e => pure e)
    else (do
      pure .br7)) : Zig.M budgetLocals budgetExit) with
  | .br10 => (do
    let i29 ← Zig.add false i9 (1 : BitVec 64) (safe := false)
    let _i30 ← modify (fun s => { s with local4 := i29 })
    pure .rep8)
  | e => pure e

def budget (p0 : Array (BitVec 16)) (p1 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with total := (0 : BitVec 32) })
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure (Zig.len p0)
    match ← ((do
      Zig.loop (budget.loop8 p0 p1 i6) budget.again8) : Zig.M budgetLocals budgetExit) with
    | .br7 => (do
      let i32 ← pure ((← get).total)
      pure (.ret i32))
    | e => pure e) : Zig.M budgetLocals budgetExit).run' (default : budgetLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] budget.loop8 budget

structure chargeLocals where
  deriving Inhabited

inductive chargeExit where
  | ret (v : BitVec 32)
  | br2

def charge (p0 : Order) (p1 : BitVec 16) : Zig.Result (BitVec 32) := do
  let e ← ((do
    match ← ((do
      let i3 ← pure ((p0).gift)
      if i3 then (do
        let i5 ← Zig.intCast false false 32 p1 (safe := false)
        pure (.ret i5))
      else (do
        pure .br2)) : Zig.M chargeLocals chargeExit) with
    | .br2 => (do
      let i8 ← pure ((p0).count)
      let i9 ← Zig.intCast false false 32 i8 (safe := false)
      let i10 ← pure ((p0).price)
      let i11 ← Zig.intCast false false 32 i10 (safe := false)
      let i12 ← Zig.mul false i9 i11
      pure (.ret i12))
    | e => pure e) : Zig.M chargeLocals chargeExit).run' (default : chargeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] charge

structure digitLocals where
  deriving Inhabited

inductive digitExit where
  | ret (v : Except Zig.ErrName (BitVec 8))
  | br1
  | br8 (v : Bool)
  | br6

def digit (p0 : BitVec 8) : Zig.Result (Except Zig.ErrName (BitVec 8)) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (p0 == (95 : BitVec 8))
      if i2 then (do
        pure (.ret (.error "Separator" : Except Zig.ErrName (BitVec 8))))
      else (do
        pure .br1)) : Zig.M digitLocals digitExit) with
    | .br1 => (do
      match ← ((do
        let i7 ← pure (Zig.lt false p0 (48 : BitVec 8))
        match ← ((do
          if i7 then (do
            pure (.br8 true))
          else (do
            let i11 ← pure (Zig.gt false p0 (57 : BitVec 8))
            pure (.br8 i11))) : Zig.M digitLocals digitExit) with
        | .br8 v8 => (do
          if v8 then (do
            pure (.ret (.error "NotDigit" : Except Zig.ErrName (BitVec 8))))
          else (do
            pure .br6))
        | e => pure e) : Zig.M digitLocals digitExit) with
      | .br6 => (do
        let i16 ← Zig.sub false p0 (48 : BitVec 8)
        let i17 ← pure ((.ok i16) : Except Zig.ErrName (BitVec 8))
        pure (.ret i17))
      | e => pure e)
    | e => pure e) : Zig.M digitLocals digitExit).run' (default : digitLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] digit

structure digitsLocals where
  total : BitVec 32
  local3 : BitVec 64
  deriving Inhabited

inductive digitsExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br9
  | br6
  | rep7

def digits.again7 : digitsExit → Bool
  | .rep7 => true
  | _ => false

def digits.loop7 (p0 : Array (BitVec 8)) (i5 : BitVec 64) : Zig.M digitsLocals digitsExit := do
  let i8 ← pure ((← get).local3)
  match ← ((do
    let i10 ← pure (i8)
    let i11 ← pure (i5)
    let i12 ← pure (Zig.lt false i10 i11)
    if i12 then (do
      let i14 ← Zig.call (Zig.index p0 i8)
      let i15 ← pure ((← get).total)
      let i16 ← Zig.call (digit i14)
      match i16 with
      | .error _ => (do
        let i18 ← Zig.call (Zig.unwrapErr i16)
        let i19 ← pure ((.error i18) : Except Zig.ErrName (BitVec 32))
        pure (.ret i19))
      | .ok v17 => (do
        let i21 ← Zig.intCast false false 32 v17 (safe := false)
        let i22 ← Zig.add false i15 i21
        let _i23 ← modify (fun s => { s with total := i22 })
        pure .br9))
    else (do
      pure .br6)) : Zig.M digitsLocals digitsExit) with
  | .br9 => (do
    let i26 ← Zig.add false i8 (1 : BitVec 64) (safe := false)
    let _i27 ← modify (fun s => { s with local3 := i26 })
    pure .rep7)
  | e => pure e

def digits (p0 : Array (BitVec 8)) : Zig.Result (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with total := (0 : BitVec 32) })
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure (Zig.len p0)
    match ← ((do
      Zig.loop (digits.loop7 p0 i5) digits.again7) : Zig.M digitsLocals digitsExit) with
    | .br6 => (do
      let i29 ← pure ((← get).total)
      let i30 ← pure ((.ok i29) : Except Zig.ErrName (BitVec 32))
      pure (.ret i30))
    | e => pure e) : Zig.M digitsLocals digitsExit).run' (default : digitsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] digits.loop7 digits

structure doublingLocals where
  total : BitVec 32
  local3 : BitVec 64
  deriving Inhabited

inductive doublingExit where
  | ret (v : BitVec 32)
  | br16 (v : BitVec 8)
  | br15
  | br9
  | br6
  | rep7

def doubling.again7 : doublingExit → Bool
  | .rep7 => true
  | _ => false

def doubling.loop7 (p0 : Array (BitVec 8)) (i5 : BitVec 64) : Zig.M doublingLocals doublingExit := do
  let i8 ← pure ((← get).local3)
  match ← ((do
    let i10 ← pure (i8)
    let i11 ← pure (i5)
    let i12 ← pure (Zig.lt false i10 i11)
    if i12 then (do
      let i14 ← Zig.call (Zig.index p0 i8)
      match ← ((do
        match ← ((do
          let i17 ← Zig.call (digit i14)
          let i18 ← pure (Zig.isNonErr i17)
          if i18 then (do
            let i20 ← Zig.call (Zig.unwrapPayload i17)
            pure (.br16 i20))
          else (do
            let _i22 ← Zig.call (Zig.unwrapErr i17)
            pure (.br16 (0 : BitVec 8)))) : Zig.M doublingLocals doublingExit) with
        | .br16 v16 => (do
          let i24 ← pure (Zig.gt false v16 (4 : BitVec 8))
          if i24 then (do
            let i26 ← pure ((← get).total)
            let i27 ← pure ((← get).total)
            let i28 ← Zig.add false i26 i27
            let _i29 ← modify (fun s => { s with total := i28 })
            pure .br15)
          else (do
            pure .br15))
        | e => pure e) : Zig.M doublingLocals doublingExit) with
      | .br15 => (do
        pure .br9)
      | e => pure e)
    else (do
      pure .br6)) : Zig.M doublingLocals doublingExit) with
  | .br9 => (do
    let i34 ← Zig.add false i8 (1 : BitVec 64) (safe := false)
    let _i35 ← modify (fun s => { s with local3 := i34 })
    pure .rep7)
  | e => pure e

def doubling (p0 : Array (BitVec 8)) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with total := (1 : BitVec 32) })
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure (Zig.len p0)
    match ← ((do
      Zig.loop (doubling.loop7 p0 i5) doubling.again7) : Zig.M doublingLocals doublingExit) with
    | .br6 => (do
      let i37 ← pure ((← get).total)
      pure (.ret i37))
    | e => pure e) : Zig.M doublingLocals doublingExit).run' (default : doublingLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] doubling.loop7 doubling

structure halvesLocals where
  low : BitVec 32
  high : BitVec 32
  local5 : BitVec 64
  deriving Inhabited

inductive halvesExit where
  | ret (v : BitVec 64)
  | br17
  | br11
  | br8
  | rep9

def halves.again9 : halvesExit → Bool
  | .rep9 => true
  | _ => false

def halves.loop9 (p0 : Array (BitVec 16)) (i7 : BitVec 64) : Zig.M halvesLocals halvesExit := do
  let i10 ← pure ((← get).local5)
  match ← ((do
    let i12 ← pure (i10)
    let i13 ← pure (i7)
    let i14 ← pure (Zig.lt false i12 i13)
    if i14 then (do
      let i16 ← Zig.call (Zig.index p0 i10)
      match ← ((do
        let i18 ← pure (Zig.lt false i16 (32768 : BitVec 16))
        if i18 then (do
          let i20 ← pure ((← get).low)
          let i21 ← Zig.intCast false false 32 i16 (safe := false)
          let i22 ← Zig.add false i20 i21
          let _i23 ← modify (fun s => { s with low := i22 })
          pure .br17)
        else (do
          let i25 ← pure ((← get).high)
          let i26 ← Zig.add false i25 (1 : BitVec 32)
          let _i27 ← modify (fun s => { s with high := i26 })
          pure .br17)) : Zig.M halvesLocals halvesExit) with
      | .br17 => (do
        pure .br11)
      | e => pure e)
    else (do
      pure .br8)) : Zig.M halvesLocals halvesExit) with
  | .br11 => (do
    let i31 ← Zig.add false i10 (1 : BitVec 64) (safe := false)
    let _i32 ← modify (fun s => { s with local5 := i31 })
    pure .rep9)
  | e => pure e

def halves (p0 : Array (BitVec 16)) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with low := (0 : BitVec 32) })
    let _i4 ← modify (fun s => { s with high := (0 : BitVec 32) })
    let _i6 ← modify (fun s => { s with local5 := (0 : BitVec 64) })
    let i7 ← pure (Zig.len p0)
    match ← ((do
      Zig.loop (halves.loop9 p0 i7) halves.again9) : Zig.M halvesLocals halvesExit) with
    | .br8 => (do
      let i34 ← pure ((← get).low)
      let i35 ← Zig.intCast false false 64 i34 (safe := false)
      let i36 ← Zig.mul false i35 (4294967296 : BitVec 64)
      let i37 ← pure ((← get).high)
      let i38 ← Zig.intCast false false 64 i37 (safe := false)
      let i39 ← Zig.add false i36 i38
      pure (.ret i39))
    | e => pure e) : Zig.M halvesLocals halvesExit).run' (default : halvesLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] halves.loop9 halves

structure invoiceLocals where
  number : BitVec 32
  total : BitVec 64
  local6 : BitVec 64
  deriving Inhabited

inductive invoiceExit where
  | ret (v : BitVec 64)
  | br12
  | br9
  | rep10

def invoice.again10 : invoiceExit → Bool
  | .rep10 => true
  | _ => false

def invoice.loop10 (p0 : Array (Order)) (p1 : BitVec 16) (i8 : BitVec 64) : Zig.M invoiceLocals invoiceExit := do
  let i11 ← pure ((← get).local6)
  match ← ((do
    let i13 ← pure (i11)
    let i14 ← pure (i8)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      let i17 ← Zig.call (Zig.index p0 i11)
      let i18 ← pure ((← get).total)
      let i19 ← Zig.call (charge i17 p1)
      let i20 ← pure ((← get).number)
      let i21 ← Zig.add false i19 i20
      let i22 ← Zig.intCast false false 64 i21 (safe := false)
      let i23 ← Zig.add false i18 i22
      let _i24 ← modify (fun s => { s with total := i23 })
      let i25 ← pure ((← get).number)
      let i26 ← pure ((i17).count)
      let i27 ← Zig.intCast false false 32 i26 (safe := false)
      let i28 ← Zig.add false i25 i27
      let _i29 ← modify (fun s => { s with number := i28 })
      pure .br12)
    else (do
      pure .br9)) : Zig.M invoiceLocals invoiceExit) with
  | .br12 => (do
    let i32 ← Zig.add false i11 (1 : BitVec 64) (safe := false)
    let _i33 ← modify (fun s => { s with local6 := i32 })
    pure .rep10)
  | e => pure e

def invoice (p0 : Array (Order)) (p1 : BitVec 16) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with number := (0 : BitVec 32) })
    let _i5 ← modify (fun s => { s with total := (0 : BitVec 64) })
    let _i7 ← modify (fun s => { s with local6 := (0 : BitVec 64) })
    let i8 ← pure (Zig.len p0)
    match ← ((do
      Zig.loop (invoice.loop10 p0 p1 i8) invoice.again10) : Zig.M invoiceLocals invoiceExit) with
    | .br9 => (do
      let i35 ← pure ((← get).total)
      pure (.ret i35))
    | e => pure e) : Zig.M invoiceLocals invoiceExit).run' (default : invoiceLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] invoice.loop10 invoice

structure lastLocals where
  d : BitVec 8
  local3 : BitVec 64
  deriving Inhabited

inductive lastExit where
  | ret (v : BitVec 8)
  | br18 (v : BitVec 8)
  | br15
  | br9
  | br6
  | rep7

def last.again7 : lastExit → Bool
  | .rep7 => true
  | _ => false

def last.loop7 (p0 : Array (BitVec 8)) (i5 : BitVec 64) : Zig.M lastLocals lastExit := do
  let i8 ← pure ((← get).local3)
  match ← ((do
    let i10 ← pure (i8)
    let i11 ← pure (i5)
    let i12 ← pure (Zig.lt false i10 i11)
    if i12 then (do
      let i14 ← Zig.call (Zig.index p0 i8)
      match ← ((do
        let i16 ← pure (Zig.ge false i14 (48 : BitVec 8))
        if i16 then (do
          match ← ((do
            let i19 ← Zig.call (digit i14)
            let i20 ← pure (Zig.isNonErr i19)
            if i20 then (do
              let i22 ← Zig.call (Zig.unwrapPayload i19)
              pure (.br18 i22))
            else (do
              let _i24 ← Zig.call (Zig.unwrapErr i19)
              pure (.br18 (0 : BitVec 8)))) : Zig.M lastLocals lastExit) with
          | .br18 v18 => (do
            let _i26 ← modify (fun s => { s with d := v18 })
            pure .br15)
          | e => pure e)
        else (do
          pure .br15)) : Zig.M lastLocals lastExit) with
      | .br15 => (do
        pure .br9)
      | e => pure e)
    else (do
      pure .br6)) : Zig.M lastLocals lastExit) with
  | .br9 => (do
    let i31 ← Zig.add false i8 (1 : BitVec 64) (safe := false)
    let _i32 ← modify (fun s => { s with local3 := i31 })
    pure .rep7)
  | e => pure e

def last (p0 : Array (BitVec 8)) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with d := (0 : BitVec 8) })
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure (Zig.len p0)
    match ← ((do
      Zig.loop (last.loop7 p0 i5) last.again7) : Zig.M lastLocals lastExit) with
    | .br6 => (do
      let i34 ← pure ((← get).d)
      pure (.ret i34))
    | e => pure e) : Zig.M lastLocals lastExit).run' (default : lastLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] last.loop7 last

structure lenientLocals where
  total : BitVec 32
  local3 : BitVec 64
  deriving Inhabited

inductive lenientExit where
  | ret (v : BitVec 32)
  | br16 (v : BitVec 32)
  | br9
  | br6
  | rep7

def lenient.again7 : lenientExit → Bool
  | .rep7 => true
  | _ => false

def lenient.loop7 (p0 : Array (BitVec 8)) (i5 : BitVec 64) : Zig.M lenientLocals lenientExit := do
  let i8 ← pure ((← get).local3)
  match ← ((do
    let i10 ← pure (i8)
    let i11 ← pure (i5)
    let i12 ← pure (Zig.lt false i10 i11)
    if i12 then (do
      let i14 ← Zig.call (Zig.index p0 i8)
      let i15 ← pure ((← get).total)
      match ← ((do
        let i17 ← Zig.call (digit i14)
        let i18 ← pure (Zig.isNonErr i17)
        if i18 then (do
          let i20 ← Zig.call (Zig.unwrapPayload i17)
          let i21 ← Zig.intCast false false 32 i20 (safe := false)
          pure (.br16 i21))
        else (do
          let _i23 ← Zig.call (Zig.unwrapErr i17)
          pure (.br16 (1 : BitVec 32)))) : Zig.M lenientLocals lenientExit) with
      | .br16 v16 => (do
        let i25 ← Zig.add false i15 v16
        let _i26 ← modify (fun s => { s with total := i25 })
        pure .br9)
      | e => pure e)
    else (do
      pure .br6)) : Zig.M lenientLocals lenientExit) with
  | .br9 => (do
    let i29 ← Zig.add false i8 (1 : BitVec 64) (safe := false)
    let _i30 ← modify (fun s => { s with local3 := i29 })
    pure .rep7)
  | e => pure e

def lenient (p0 : Array (BitVec 8)) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with total := (0 : BitVec 32) })
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure (Zig.len p0)
    match ← ((do
      Zig.loop (lenient.loop7 p0 i5) lenient.again7) : Zig.M lenientLocals lenientExit) with
    | .br6 => (do
      let i32 ← pure ((← get).total)
      pure (.ret i32))
    | e => pure e) : Zig.M lenientLocals lenientExit).run' (default : lenientLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] lenient.loop7 lenient

structure onesLocals where
  n : BitVec 32
  i : BitVec 8
  deriving Inhabited

inductive onesExit where
  | ret (v : BitVec 32)
  | br7
  | br5
  | rep6

def ones.again6 : onesExit → Bool
  | .rep6 => true
  | _ => false

def ones.loop6 (p0 : BitVec 8) : Zig.M onesLocals onesExit := do
  match ← ((do
    let i8 ← pure ((← get).i)
    let i9 ← pure (Zig.lt false i8 p0)
    if i9 then (do
      let i11 ← pure ((← get).n)
      let i12 ← Zig.add false i11 (1 : BitVec 32)
      let _i13 ← modify (fun s => { s with n := i12 })
      let i14 ← pure ((← get).i)
      let i15 ← Zig.add false i14 (1 : BitVec 8)
      let _i16 ← modify (fun s => { s with i := i15 })
      pure .br7)
    else (do
      pure .br5)) : Zig.M onesLocals onesExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def ones (p0 : BitVec 8) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with n := (0 : BitVec 32) })
    let _i4 ← modify (fun s => { s with i := (0 : BitVec 8) })
    match ← ((do
      Zig.loop (ones.loop6 p0) ones.again6) : Zig.M onesLocals onesExit) with
    | .br5 => (do
      let i20 ← pure ((← get).n)
      pure (.ret i20))
    | e => pure e) : Zig.M onesLocals onesExit).run' (default : onesLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] ones.loop6 ones

structure overLocals where
  total : BitVec 32
  local4 : BitVec 64
  deriving Inhabited

inductive overExit where
  | ret (v : Option (BitVec 32))
  | br20
  | br10
  | br7
  | rep8

def over.again8 : overExit → Bool
  | .rep8 => true
  | _ => false

def over.loop8 (p0 : Array (BitVec 16)) (p1 : BitVec 32) (i6 : BitVec 64) : Zig.M overLocals overExit := do
  let i9 ← pure ((← get).local4)
  match ← ((do
    let i11 ← pure (i9)
    let i12 ← pure (i6)
    let i13 ← pure (Zig.lt false i11 i12)
    if i13 then (do
      let i15 ← Zig.call (Zig.index p0 i9)
      let i16 ← pure ((← get).total)
      let i17 ← Zig.intCast false false 32 i15 (safe := false)
      let i18 ← Zig.add false i16 i17
      let _i19 ← modify (fun s => { s with total := i18 })
      match ← ((do
        let i21 ← pure ((← get).total)
        let i22 ← pure (Zig.gt false i21 p1)
        if i22 then (do
          let i24 ← pure ((← get).total)
          let i25 ← pure (some i24)
          pure (.ret i25))
        else (do
          pure .br20)) : Zig.M overLocals overExit) with
      | .br20 => (do
        pure .br10)
      | e => pure e)
    else (do
      pure .br7)) : Zig.M overLocals overExit) with
  | .br10 => (do
    let i30 ← Zig.add false i9 (1 : BitVec 64) (safe := false)
    let _i31 ← modify (fun s => { s with local4 := i30 })
    pure .rep8)
  | e => pure e

def over (p0 : Array (BitVec 16)) (p1 : BitVec 32) : Zig.Result (Option (BitVec 32)) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with total := (0 : BitVec 32) })
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure (Zig.len p0)
    match ← ((do
      Zig.loop (over.loop8 p0 p1 i6) over.again8) : Zig.M overLocals overExit) with
    | .br7 => (do
      pure (.ret none))
    | e => pure e) : Zig.M overLocals overExit).run' (default : overLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] over.loop8 over

structure unaryLocals where
  total : BitVec 32
  local3 : BitVec 64
  deriving Inhabited

inductive unaryExit where
  | ret (v : BitVec 32)
  | br9
  | br6
  | rep7

def unary.again7 : unaryExit → Bool
  | .rep7 => true
  | _ => false

def unary.loop7 (p0 : Array (BitVec 8)) (i5 : BitVec 64) : Zig.M unaryLocals unaryExit := do
  let i8 ← pure ((← get).local3)
  match ← ((do
    let i10 ← pure (i8)
    let i11 ← pure (i5)
    let i12 ← pure (Zig.lt false i10 i11)
    if i12 then (do
      let i14 ← Zig.call (Zig.index p0 i8)
      let i15 ← pure ((← get).total)
      let i16 ← Zig.call (ones i14)
      let i17 ← Zig.add false i15 i16
      let _i18 ← modify (fun s => { s with total := i17 })
      pure .br9)
    else (do
      pure .br6)) : Zig.M unaryLocals unaryExit) with
  | .br9 => (do
    let i21 ← Zig.add false i8 (1 : BitVec 64) (safe := false)
    let _i22 ← modify (fun s => { s with local3 := i21 })
    pure .rep7)
  | e => pure e

def unary (p0 : Array (BitVec 8)) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with total := (0 : BitVec 32) })
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure (Zig.len p0)
    match ← ((do
      Zig.loop (unary.loop7 p0 i5) unary.again7) : Zig.M unaryLocals unaryExit) with
    | .br6 => (do
      let i24 ← pure ((← get).total)
      pure (.ret i24))
    | e => pure e) : Zig.M unaryLocals unaryExit).run' (default : unaryLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] unary.loop7 unary

end Branch