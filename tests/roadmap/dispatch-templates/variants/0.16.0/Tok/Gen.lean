-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace Tok

inductive State where
  | start
  | ident
  | number
  | done
  deriving Repr, Inhabited, DecidableEq

def State.toBits : State → BitVec 8
  | .start => (0 : BitVec 8)
  | .ident => (1 : BitVec 8)
  | .number => (2 : BitVec 8)
  | .done => (3 : BitVec 8)

def State.tags : Zig.TagTree State :=
  (.node (.node (.node .nil 0 .start .nil) 1 .ident .nil) 2 .number (.node .nil 3 .done .nil))

def State.ofInt? (v : Int) : Option State := Zig.TagTree.find? State.tags v

def State.isNamed (_ : State) : Bool := true

instance : Zig.Packed State 8 where
  toBits := State.toBits
  ofBits b := (State.ofInt? (Zig.val false b)).getD default
  valid b := (State.ofInt? (Zig.val false b)).isSome

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: a constant
  (Zig.Enc.encode ((#v[(97 : BitVec 8), (98 : BitVec 8), (32 : BitVec 8), (49 : BitVec 8), (50 : BitVec 8), (32 : BitVec 8), (99 : BitVec 8), (0 : BitVec 8)] : Vector (BitVec 8) 8) : Vector (BitVec 8) 8), 1, .constGlobal),
  -- 1: a constant
  (Zig.Enc.encode ((#v[(120 : BitVec 8), (49 : BitVec 8), (43 : BitVec 8), (50 : BitVec 8), (50 : BitVec 8), (121 : BitVec 8), (95 : BitVec 8), (122 : BitVec 8), (59 : BitVec 8), (59 : BitVec 8), (57 : BitVec 8), (0 : BitVec 8)] : Vector (BitVec 8) 12) : Vector (BitVec 8) 12), 1, .constGlobal),
  -- 2: a constant
  (Zig.Enc.encode ((#v[(0 : BitVec 8)] : Vector (BitVec 8) 1) : Vector (BitVec 8) 1), 1, .constGlobal),
  -- 3: a constant
  (Zig.Enc.encode ((#v[(32 : BitVec 8), (32 : BitVec 8), (95 : BitVec 8), (95 : BitVec 8), (105 : BitVec 8), (110 : BitVec 8), (105 : BitVec 8), (116 : BitVec 8), (95 : BitVec 8), (95 : BitVec 8), (32 : BitVec 8), (48 : BitVec 8), (120 : BitVec 8), (49 : BitVec 8), (70 : BitVec 8), (32 : BitVec 8), (48 : BitVec 8), (48 : BitVec 8), (55 : BitVec 8), (32 : BitVec 8), (97 : BitVec 8), (46 : BitVec 8), (98 : BitVec 8), (0 : BitVec 8)] : Vector (BitVec 8) 24) : Vector (BitVec 8) 24), 1, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure isAlphaLocals where
  deriving Inhabited

inductive isAlphaExit where
  | ret (v : Bool)
  | br2 (v : Bool)
  | br7 (v : Bool)
  | br11 (v : Bool)
  | br17 (v : Bool)

def isAlpha (p0 : BitVec 8) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← pure (Zig.ge false p0 (97 : BitVec 8))
    match ← ((do
      if i1 then (do
        let i4 ← pure (Zig.le false p0 (122 : BitVec 8))
        pure (.br2 i4))
      else (do
        pure (.br2 false))) : Zig.M isAlphaLocals isAlphaExit) with
    | .br2 v2 => (do
      match ← ((do
        if v2 then (do
          pure (.br7 true))
        else (do
          let i10 ← pure (Zig.ge false p0 (65 : BitVec 8))
          match ← ((do
            if i10 then (do
              let i13 ← pure (Zig.le false p0 (90 : BitVec 8))
              pure (.br11 i13))
            else (do
              pure (.br11 false))) : Zig.M isAlphaLocals isAlphaExit) with
          | .br11 v11 => (do
            pure (.br7 v11))
          | e => pure e)) : Zig.M isAlphaLocals isAlphaExit) with
      | .br7 v7 => (do
        match ← ((do
          if v7 then (do
            pure (.br17 true))
          else (do
            let i20 ← pure (p0 == (95 : BitVec 8))
            pure (.br17 i20))) : Zig.M isAlphaLocals isAlphaExit) with
        | .br17 v17 => (do
          pure (.ret v17))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.M isAlphaLocals isAlphaExit).run' (default : isAlphaLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] isAlpha

structure isDigitLocals where
  deriving Inhabited

inductive isDigitExit where
  | ret (v : Bool)
  | br2 (v : Bool)

def isDigit (p0 : BitVec 8) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← pure (Zig.ge false p0 (48 : BitVec 8))
    match ← ((do
      if i1 then (do
        let i4 ← pure (Zig.le false p0 (57 : BitVec 8))
        pure (.br2 i4))
      else (do
        pure (.br2 false))) : Zig.M isDigitLocals isDigitExit) with
    | .br2 v2 => (do
      pure (.ret v2))
    | e => pure e) : Zig.M isDigitLocals isDigitExit).run' (default : isDigitLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] isDigit

structure countTokensLocals where
  i : BitVec 64
  count : BitVec 32
  dispatchValue10 : State
  deriving Inhabited

inductive countTokensExit where
  | ret (v : BitVec 32)
  | br13
  | br25
  | br34
  | br42
  | br62
  | br69 (v : Bool)
  | br75
  | br57 (v : Bool)
  | br51
  | br103
  | br98 (v : Bool)
  | br92
  | br9
  | dispatch10 (v : State)

def countTokens.again10 : countTokensExit → Bool
  | .dispatch10 _ => true
  | _ => false

def countTokens.loop10 (i4 : Zig.Slice) : Zig.MM countTokensLocals countTokensExit := do
  Zig.callM Zig.tick
  let dispatchValue := (← get).dispatchValue10
  let dispatchExit ← ((do
    match dispatchValue with
    | .start => (do
      match ← ((do
        let i14 ← pure ((← get).i)
        let i15 ← pure i4.len
        let i16 ← pure (i14)
        let i17 ← pure (i15)
        let i18 ← pure (i16 == i17)
        if i18 then (do
          pure (.dispatch10 State.done))
        else (do
          pure .br13)) : Zig.MM countTokensLocals countTokensExit) with
      | .br13 => (do
        let i22 ← pure ((← get).i)
        let i23 ← pure i4.len
        let i24 ← pure (Zig.lt false i22 i23)
        match ← ((do
          if i24 then (do
            pure .br25)
          else (do
            throw (.site countTokensLocals 28 .outOfBounds))) : Zig.MM countTokensLocals countTokensExit) with
        | .br25 => (do
          let i30 ← Zig.callM (Zig.checkIndex i4.len i22 >>= fun _ => Zig.load (BitVec 8) 1 (i4.ptr.elem 1 i22))
          let i31 ← pure ((← get).i)
          let i32 ← Zig.add false i31 (1 : BitVec 64)
          let _i33 ← modify (fun s => { s with i := i32 })
          match ← ((do
            let i35 ← Zig.callR (isAlpha i30)
            if i35 then (do
              let i37 ← pure ((← get).count)
              let i38 ← pure (Zig.addWrap i37 (1 : BitVec 32))
              let _i39 ← modify (fun s => { s with count := i38 })
              pure (.dispatch10 State.ident))
            else (do
              pure .br34)) : Zig.MM countTokensLocals countTokensExit) with
          | .br34 => (do
            match ← ((do
              let i43 ← Zig.callR (isDigit i30)
              if i43 then (do
                let i45 ← pure ((← get).count)
                let i46 ← pure (Zig.addWrap i45 (1 : BitVec 32))
                let _i47 ← modify (fun s => { s with count := i46 })
                pure (.dispatch10 State.number))
              else (do
                pure .br42)) : Zig.MM countTokensLocals countTokensExit) with
            | .br42 => (do
              pure (.dispatch10 State.start))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | .ident => (do
      match ← ((do
        let i52 ← pure ((← get).i)
        let i53 ← pure i4.len
        let i54 ← pure (i52)
        let i55 ← pure (i53)
        let i56 ← pure (Zig.lt false i54 i55)
        match ← ((do
          if i56 then (do
            let i59 ← pure ((← get).i)
            let i60 ← pure i4.len
            let i61 ← pure (Zig.lt false i59 i60)
            match ← ((do
              if i61 then (do
                pure .br62)
              else (do
                throw (.site countTokensLocals 65 .outOfBounds))) : Zig.MM countTokensLocals countTokensExit) with
            | .br62 => (do
              let i67 ← Zig.callM (Zig.checkIndex i4.len i59 >>= fun _ => Zig.load (BitVec 8) 1 (i4.ptr.elem 1 i59))
              let i68 ← Zig.callR (isAlpha i67)
              match ← ((do
                if i68 then (do
                  pure (.br69 true))
                else (do
                  let i72 ← pure ((← get).i)
                  let i73 ← pure i4.len
                  let i74 ← pure (Zig.lt false i72 i73)
                  match ← ((do
                    if i74 then (do
                      pure .br75)
                    else (do
                      throw (.site countTokensLocals 78 .outOfBounds))) : Zig.MM countTokensLocals countTokensExit) with
                  | .br75 => (do
                    let i80 ← Zig.callM (Zig.checkIndex i4.len i72 >>= fun _ => Zig.load (BitVec 8) 1 (i4.ptr.elem 1 i72))
                    let i81 ← Zig.callR (isDigit i80)
                    pure (.br69 i81))
                  | e => pure e)) : Zig.MM countTokensLocals countTokensExit) with
              | .br69 v69 => (do
                pure (.br57 v69))
              | e => pure e)
            | e => pure e)
          else (do
            pure (.br57 false))) : Zig.MM countTokensLocals countTokensExit) with
        | .br57 v57 => (do
          if v57 then (do
            let i86 ← pure ((← get).i)
            let i87 ← Zig.add false i86 (1 : BitVec 64)
            let _i88 ← modify (fun s => { s with i := i87 })
            pure (.dispatch10 State.ident))
          else (do
            pure .br51))
        | e => pure e) : Zig.MM countTokensLocals countTokensExit) with
      | .br51 => (do
        pure (.dispatch10 State.start))
      | e => pure e)
    | .number => (do
      match ← ((do
        let i93 ← pure ((← get).i)
        let i94 ← pure i4.len
        let i95 ← pure (i93)
        let i96 ← pure (i94)
        let i97 ← pure (Zig.lt false i95 i96)
        match ← ((do
          if i97 then (do
            let i100 ← pure ((← get).i)
            let i101 ← pure i4.len
            let i102 ← pure (Zig.lt false i100 i101)
            match ← ((do
              if i102 then (do
                pure .br103)
              else (do
                throw (.site countTokensLocals 106 .outOfBounds))) : Zig.MM countTokensLocals countTokensExit) with
            | .br103 => (do
              let i108 ← Zig.callM (Zig.checkIndex i4.len i100 >>= fun _ => Zig.load (BitVec 8) 1 (i4.ptr.elem 1 i100))
              let i109 ← Zig.callR (isDigit i108)
              pure (.br98 i109))
            | e => pure e)
          else (do
            pure (.br98 false))) : Zig.MM countTokensLocals countTokensExit) with
        | .br98 v98 => (do
          if v98 then (do
            let i113 ← pure ((← get).i)
            let i114 ← Zig.add false i113 (1 : BitVec 64)
            let _i115 ← modify (fun s => { s with i := i114 })
            pure (.dispatch10 State.number))
          else (do
            pure .br92))
        | e => pure e) : Zig.MM countTokensLocals countTokensExit) with
      | .br92 => (do
        pure (.dispatch10 State.start))
      | e => pure e)
    | .done => (do
      pure .br9)) : Zig.MM countTokensLocals countTokensExit)
  match dispatchExit with
  | .dispatch10 dispatchValue => do
    let _i10 ← modify fun s => { s with dispatchValue10 := dispatchValue }
    pure dispatchExit
  | _ => pure dispatchExit

def countTokens (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i4 ← pure (⟨i2, i3⟩ : Zig.Slice)
    let _i6 ← modify (fun s => { s with i := (0 : BitVec 64) })
    let _i8 ← modify (fun s => { s with count := (0 : BitVec 32) })
    match ← ((do
      let _i10 ← modify fun s => { s with dispatchValue10 := State.start }
      Zig.loop (countTokens.loop10 i4) countTokens.again10) : Zig.MM countTokensLocals countTokensExit) with
    | .br9 => (do
      let i120 ← pure ((← get).count)
      pure (.ret i120))
    | e => pure e) : Zig.MM countTokensLocals countTokensExit).run' (default : countTokensLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] countTokens.loop10 countTokens

structure sampleALocals where
  deriving Inhabited

inductive sampleAExit where
  | ret (v : BitVec 32)

def sampleA  : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i0 ← Zig.callM (countTokens (⟨some 0, 0⟩ : Zig.Ptr) (7 : BitVec 64))
    pure (.ret i0)) : Zig.MM sampleALocals sampleAExit).run' (default : sampleALocals)
  match e with
  | .ret v => pure v

attribute [zig_run] sampleA

structure sampleBLocals where
  deriving Inhabited

inductive sampleBExit where
  | ret (v : BitVec 32)

def sampleB  : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i0 ← Zig.callM (countTokens (⟨some 1, 0⟩ : Zig.Ptr) (11 : BitVec 64))
    pure (.ret i0)) : Zig.MM sampleBLocals sampleBExit).run' (default : sampleBLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] sampleB

structure sampleCLocals where
  deriving Inhabited

inductive sampleCExit where
  | ret (v : BitVec 32)

def sampleC  : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i0 ← Zig.callM (countTokens (⟨some 2, 0⟩ : Zig.Ptr) (0 : BitVec 64))
    pure (.ret i0)) : Zig.MM sampleCLocals sampleCExit).run' (default : sampleCLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] sampleC

structure sampleDLocals where
  deriving Inhabited

inductive sampleDExit where
  | ret (v : BitVec 32)

def sampleD  : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i0 ← Zig.callM (countTokens (⟨some 3, 0⟩ : Zig.Ptr) (23 : BitVec 64))
    pure (.ret i0)) : Zig.MM sampleDLocals sampleDExit).run' (default : sampleDLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] sampleD

end Tok