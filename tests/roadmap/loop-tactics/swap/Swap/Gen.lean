-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace Swap

structure Pair where
  key : BitVec 32
  live : Bool
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Pair :=
  Zig.Enc.record 8 4 (fun (v : Pair) => (v.key, v.live)) (fun t => ({ key := t.1, live := t.2 } : Pair)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (Bool))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure countingLocals where
  n : BitVec 64
  i : BitVec 64
  j : BitVec 64
  deriving Inhabited

inductive countingExit where
  | ret (v : BitVec 64)
  | br1
  | br29
  | br38
  | br47
  | br57
  | br25
  | br18
  | br16
  | rep17

def counting.again17 : countingExit → Bool
  | .rep17 => true
  | _ => false

def counting.loop17 (p0 : Zig.Slice) : Zig.MM countingLocals countingExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i19 ← pure ((← get).i)
    let i20 ← pure ((← get).j)
    let i21 ← pure (i19)
    let i22 ← pure (i20)
    let i23 ← pure (Zig.lt false i21 i22)
    if i23 then (do
      match ← ((do
        let i26 ← pure ((← get).i)
        let i27 ← pure p0.len
        let i28 ← pure (Zig.lt false i26 i27)
        match ← ((do
          if i28 then (do
            pure .br29)
          else (do
            throw (.site countingLocals 32 .outOfBounds))) : Zig.MM countingLocals countingExit) with
        | .br29 => (do
          let i34 ← Zig.callM (Zig.checkIndex p0.len i26 >>= fun _ => Zig.load (BitVec 16) 2 (p0.ptr.elem 2 i26))
          let i35 ← pure ((← get).i)
          let i36 ← pure p0.len
          let i37 ← pure (Zig.lt false i35 i36)
          match ← ((do
            if i37 then (do
              pure .br38)
            else (do
              throw (.site countingLocals 41 .outOfBounds))) : Zig.MM countingLocals countingExit) with
          | .br38 => (do
            let i43 ← Zig.callM (Zig.checkIndex p0.len i35) >>= fun _ => Zig.callM (Zig.ptrProject p0.ptr (·.elem 2 i35))
            let i44 ← pure ((← get).j)
            let i45 ← pure p0.len
            let i46 ← pure (Zig.lt false i44 i45)
            match ← ((do
              if i46 then (do
                pure .br47)
              else (do
                throw (.site countingLocals 50 .outOfBounds))) : Zig.MM countingLocals countingExit) with
            | .br47 => (do
              let i52 ← Zig.callM (Zig.checkIndex p0.len i44 >>= fun _ => Zig.load (BitVec 16) 2 (p0.ptr.elem 2 i44))
              let _i53 ← Zig.store (α := BitVec 16) 2 i43 i52
              let i54 ← pure ((← get).j)
              let i55 ← pure p0.len
              let i56 ← pure (Zig.lt false i54 i55)
              match ← ((do
                if i56 then (do
                  pure .br57)
                else (do
                  throw (.site countingLocals 60 .outOfBounds))) : Zig.MM countingLocals countingExit) with
              | .br57 => (do
                let i62 ← Zig.callM (Zig.checkIndex p0.len i54) >>= fun _ => Zig.callM (Zig.ptrProject p0.ptr (·.elem 2 i54))
                let _i63 ← Zig.store (α := BitVec 16) 2 i62 i34
                let i64 ← pure ((← get).i)
                let i65 ← Zig.add false i64 (1 : BitVec 64)
                let _i66 ← modify (fun s => { s with i := i65 })
                let i67 ← pure ((← get).j)
                let i68 ← Zig.sub false i67 (1 : BitVec 64)
                let _i69 ← modify (fun s => { s with j := i68 })
                let i70 ← pure ((← get).n)
                let i71 ← Zig.add false i70 (1 : BitVec 64)
                let _i72 ← modify (fun s => { s with n := i71 })
                pure .br25)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM countingLocals countingExit) with
      | .br25 => (do
        pure .br18)
      | e => pure e)
    else (do
      pure .br16)) : Zig.MM countingLocals countingExit) with
  | .br18 => (do
    pure .rep17)
  | e => pure e

def counting (p0 : Zig.Slice) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure p0.len
      let i3 ← pure (i2)
      let i4 ← pure (i3 == (0 : BitVec 64))
      if i4 then (do
        pure (.ret (0 : BitVec 64)))
      else (do
        pure .br1)) : Zig.MM countingLocals countingExit) with
    | .br1 => (do
      let _i9 ← modify (fun s => { s with n := (0 : BitVec 64) })
      let _i11 ← modify (fun s => { s with i := (0 : BitVec 64) })
      let i13 ← pure p0.len
      let i14 ← Zig.sub false i13 (1 : BitVec 64)
      let _i15 ← modify (fun s => { s with j := i14 })
      match ← ((do
        Zig.loop (counting.loop17 p0) counting.again17) : Zig.MM countingLocals countingExit) with
      | .br16 => (do
        let i77 ← pure ((← get).n)
        pure (.ret i77))
      | e => pure e)
    | e => pure e) : Zig.MM countingLocals countingExit).run' (default : countingLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] counting.loop17 counting

structure flipLocals where
  a : BitVec 64
  b : BitVec 64
  deriving Inhabited

inductive flipExit where
  | ret (v : BitVec 64)
  | br20
  | br29
  | br38
  | br48
  | br16
  | br9
  | br7
  | rep8

def flip.again8 : flipExit → Bool
  | .rep8 => true
  | _ => false

def flip.loop8 (p0 : Zig.Slice) : Zig.MM flipLocals flipExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i10 ← pure ((← get).b)
    let i11 ← pure ((← get).a)
    let i12 ← pure (i10)
    let i13 ← pure (i11)
    let i14 ← pure (Zig.gt false i12 i13)
    if i14 then (do
      match ← ((do
        let i17 ← pure ((← get).b)
        let i18 ← pure p0.len
        let i19 ← pure (Zig.lt false i17 i18)
        match ← ((do
          if i19 then (do
            pure .br20)
          else (do
            throw (.site flipLocals 23 .outOfBounds))) : Zig.MM flipLocals flipExit) with
        | .br20 => (do
          let i25 ← Zig.callM (Zig.checkIndex p0.len i17 >>= fun _ => Zig.load (Pair) 4 (p0.ptr.elem 8 i17))
          let i26 ← pure ((← get).b)
          let i27 ← pure p0.len
          let i28 ← pure (Zig.lt false i26 i27)
          match ← ((do
            if i28 then (do
              pure .br29)
            else (do
              throw (.site flipLocals 32 .outOfBounds))) : Zig.MM flipLocals flipExit) with
          | .br29 => (do
            let i34 ← Zig.callM (Zig.checkIndex p0.len i26) >>= fun _ => Zig.callM (Zig.ptrProject p0.ptr (·.elem 8 i26))
            let i35 ← pure ((← get).a)
            let i36 ← pure p0.len
            let i37 ← pure (Zig.lt false i35 i36)
            match ← ((do
              if i37 then (do
                pure .br38)
              else (do
                throw (.site flipLocals 41 .outOfBounds))) : Zig.MM flipLocals flipExit) with
            | .br38 => (do
              let i43 ← Zig.callM (Zig.checkIndex p0.len i35 >>= fun _ => Zig.load (Pair) 4 (p0.ptr.elem 8 i35))
              let _i44 ← Zig.store (α := Pair) 4 i34 i43
              let i45 ← pure ((← get).a)
              let i46 ← pure p0.len
              let i47 ← pure (Zig.lt false i45 i46)
              match ← ((do
                if i47 then (do
                  pure .br48)
                else (do
                  throw (.site flipLocals 51 .outOfBounds))) : Zig.MM flipLocals flipExit) with
              | .br48 => (do
                let i53 ← Zig.callM (Zig.checkIndex p0.len i45) >>= fun _ => Zig.callM (Zig.ptrProject p0.ptr (·.elem 8 i45))
                let _i54 ← Zig.store (α := Pair) 4 i53 i25
                let i55 ← pure ((← get).b)
                let i56 ← Zig.sub false i55 (1 : BitVec 64)
                let _i57 ← modify (fun s => { s with b := i56 })
                let i58 ← pure ((← get).a)
                let i59 ← Zig.add false i58 (1 : BitVec 64)
                let _i60 ← modify (fun s => { s with a := i59 })
                pure .br16)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM flipLocals flipExit) with
      | .br16 => (do
        pure .br9)
      | e => pure e)
    else (do
      pure .br7)) : Zig.MM flipLocals flipExit) with
  | .br9 => (do
    pure .rep8)
  | e => pure e

def flip (p0 : Zig.Slice) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with a := p1 })
    let _i6 ← modify (fun s => { s with b := p2 })
    match ← ((do
      Zig.loop (flip.loop8 p0) flip.again8) : Zig.MM flipLocals flipExit) with
    | .br7 => (do
      let i65 ← pure ((← get).a)
      pure (.ret i65))
    | e => pure e) : Zig.MM flipLocals flipExit).run' (default : flipLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] flip.loop8 flip

structure mirrorLocals where
  i : BitVec 64
  deriving Inhabited

inductive mirrorExit where
  | ret
  | br17
  | br26
  | br38
  | br51
  | br13
  | br5
  | br3
  | rep4

def mirror.again4 : mirrorExit → Bool
  | .rep4 => true
  | _ => false

def mirror.loop4 (p0 : Zig.Slice) : Zig.MM mirrorLocals mirrorExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i6 ← pure ((← get).i)
    let i7 ← pure p0.len
    let i8 ← Zig.divTrunc false i7 (2 : BitVec 64)
    let i9 ← pure (i6)
    let i10 ← pure (i8)
    let i11 ← pure (Zig.lt false i9 i10)
    if i11 then (do
      match ← ((do
        let i14 ← pure ((← get).i)
        let i15 ← pure p0.len
        let i16 ← pure (Zig.lt false i14 i15)
        match ← ((do
          if i16 then (do
            pure .br17)
          else (do
            throw (.site mirrorLocals 20 .outOfBounds))) : Zig.MM mirrorLocals mirrorExit) with
        | .br17 => (do
          let i22 ← Zig.callM (Zig.checkIndex p0.len i14 >>= fun _ => Zig.load (BitVec 16) 2 (p0.ptr.elem 2 i14))
          let i23 ← pure ((← get).i)
          let i24 ← pure p0.len
          let i25 ← pure (Zig.lt false i23 i24)
          match ← ((do
            if i25 then (do
              pure .br26)
            else (do
              throw (.site mirrorLocals 29 .outOfBounds))) : Zig.MM mirrorLocals mirrorExit) with
          | .br26 => (do
            let i31 ← Zig.callM (Zig.checkIndex p0.len i23) >>= fun _ => Zig.callM (Zig.ptrProject p0.ptr (·.elem 2 i23))
            let i32 ← pure p0.len
            let i33 ← Zig.sub false i32 (1 : BitVec 64)
            let i34 ← pure ((← get).i)
            let i35 ← Zig.sub false i33 i34
            let i36 ← pure p0.len
            let i37 ← pure (Zig.lt false i35 i36)
            match ← ((do
              if i37 then (do
                pure .br38)
              else (do
                throw (.site mirrorLocals 41 .outOfBounds))) : Zig.MM mirrorLocals mirrorExit) with
            | .br38 => (do
              let i43 ← Zig.callM (Zig.checkIndex p0.len i35 >>= fun _ => Zig.load (BitVec 16) 2 (p0.ptr.elem 2 i35))
              let _i44 ← Zig.store (α := BitVec 16) 2 i31 i43
              let i45 ← pure p0.len
              let i46 ← Zig.sub false i45 (1 : BitVec 64)
              let i47 ← pure ((← get).i)
              let i48 ← Zig.sub false i46 i47
              let i49 ← pure p0.len
              let i50 ← pure (Zig.lt false i48 i49)
              match ← ((do
                if i50 then (do
                  pure .br51)
                else (do
                  throw (.site mirrorLocals 54 .outOfBounds))) : Zig.MM mirrorLocals mirrorExit) with
              | .br51 => (do
                let i56 ← Zig.callM (Zig.checkIndex p0.len i48) >>= fun _ => Zig.callM (Zig.ptrProject p0.ptr (·.elem 2 i48))
                let _i57 ← Zig.store (α := BitVec 16) 2 i56 i22
                pure .br13)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM mirrorLocals mirrorExit) with
      | .br13 => (do
        let i59 ← pure ((← get).i)
        let i60 ← Zig.add false i59 (1 : BitVec 64)
        let _i61 ← modify (fun s => { s with i := i60 })
        pure .br5)
      | e => pure e)
    else (do
      pure .br3)) : Zig.MM mirrorLocals mirrorExit) with
  | .br5 => (do
    pure .rep4)
  | e => pure e

def mirror (p0 : Zig.Slice) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (mirror.loop4 p0) mirror.again4) : Zig.MM mirrorLocals mirrorExit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.MM mirrorLocals mirrorExit).run' (default : mirrorLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mirror.loop4 mirror

structure reverseLocals where
  i : BitVec 64
  j : BitVec 64
  deriving Inhabited

inductive reverseExit where
  | ret
  | br1
  | br27
  | br36
  | br45
  | br55
  | br23
  | br16
  | br14
  | rep15

def reverse.again15 : reverseExit → Bool
  | .rep15 => true
  | _ => false

def reverse.loop15 (p0 : Zig.Slice) : Zig.MM reverseLocals reverseExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i17 ← pure ((← get).i)
    let i18 ← pure ((← get).j)
    let i19 ← pure (i17)
    let i20 ← pure (i18)
    let i21 ← pure (Zig.lt false i19 i20)
    if i21 then (do
      match ← ((do
        let i24 ← pure ((← get).i)
        let i25 ← pure p0.len
        let i26 ← pure (Zig.lt false i24 i25)
        match ← ((do
          if i26 then (do
            pure .br27)
          else (do
            throw (.site reverseLocals 30 .outOfBounds))) : Zig.MM reverseLocals reverseExit) with
        | .br27 => (do
          let i32 ← Zig.callM (Zig.checkIndex p0.len i24 >>= fun _ => Zig.load (BitVec 16) 2 (p0.ptr.elem 2 i24))
          let i33 ← pure ((← get).i)
          let i34 ← pure p0.len
          let i35 ← pure (Zig.lt false i33 i34)
          match ← ((do
            if i35 then (do
              pure .br36)
            else (do
              throw (.site reverseLocals 39 .outOfBounds))) : Zig.MM reverseLocals reverseExit) with
          | .br36 => (do
            let i41 ← Zig.callM (Zig.checkIndex p0.len i33) >>= fun _ => Zig.callM (Zig.ptrProject p0.ptr (·.elem 2 i33))
            let i42 ← pure ((← get).j)
            let i43 ← pure p0.len
            let i44 ← pure (Zig.lt false i42 i43)
            match ← ((do
              if i44 then (do
                pure .br45)
              else (do
                throw (.site reverseLocals 48 .outOfBounds))) : Zig.MM reverseLocals reverseExit) with
            | .br45 => (do
              let i50 ← Zig.callM (Zig.checkIndex p0.len i42 >>= fun _ => Zig.load (BitVec 16) 2 (p0.ptr.elem 2 i42))
              let _i51 ← Zig.store (α := BitVec 16) 2 i41 i50
              let i52 ← pure ((← get).j)
              let i53 ← pure p0.len
              let i54 ← pure (Zig.lt false i52 i53)
              match ← ((do
                if i54 then (do
                  pure .br55)
                else (do
                  throw (.site reverseLocals 58 .outOfBounds))) : Zig.MM reverseLocals reverseExit) with
              | .br55 => (do
                let i60 ← Zig.callM (Zig.checkIndex p0.len i52) >>= fun _ => Zig.callM (Zig.ptrProject p0.ptr (·.elem 2 i52))
                let _i61 ← Zig.store (α := BitVec 16) 2 i60 i32
                let i62 ← pure ((← get).i)
                let i63 ← Zig.add false i62 (1 : BitVec 64)
                let _i64 ← modify (fun s => { s with i := i63 })
                let i65 ← pure ((← get).j)
                let i66 ← Zig.sub false i65 (1 : BitVec 64)
                let _i67 ← modify (fun s => { s with j := i66 })
                pure .br23)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM reverseLocals reverseExit) with
      | .br23 => (do
        pure .br16)
      | e => pure e)
    else (do
      pure .br14)) : Zig.MM reverseLocals reverseExit) with
  | .br16 => (do
    pure .rep15)
  | e => pure e

def reverse (p0 : Zig.Slice) : Zig.MemM (Unit) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure p0.len
      let i3 ← pure (i2)
      let i4 ← pure (i3 == (0 : BitVec 64))
      if i4 then (do
        pure .ret)
      else (do
        pure .br1)) : Zig.MM reverseLocals reverseExit) with
    | .br1 => (do
      let _i9 ← modify (fun s => { s with i := (0 : BitVec 64) })
      let i11 ← pure p0.len
      let i12 ← Zig.sub false i11 (1 : BitVec 64)
      let _i13 ← modify (fun s => { s with j := i12 })
      match ← ((do
        Zig.loop (reverse.loop15 p0) reverse.again15) : Zig.MM reverseLocals reverseExit) with
      | .br14 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM reverseLocals reverseExit).run' (default : reverseLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] reverse.loop15 reverse

structure sparseLocals where
  i : BitVec 64
  j : BitVec 64
  deriving Inhabited

inductive sparseExit where
  | ret
  | br1
  | br27
  | br36
  | br45
  | br55
  | br23
  | br16
  | br14
  | rep15

def sparse.again15 : sparseExit → Bool
  | .rep15 => true
  | _ => false

def sparse.loop15 (p0 : Zig.Slice) : Zig.MM sparseLocals sparseExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i17 ← pure ((← get).i)
    let i18 ← pure ((← get).j)
    let i19 ← pure (i17)
    let i20 ← pure (i18)
    let i21 ← pure (Zig.lt false i19 i20)
    if i21 then (do
      match ← ((do
        let i24 ← pure ((← get).i)
        let i25 ← pure p0.len
        let i26 ← pure (Zig.lt false i24 i25)
        match ← ((do
          if i26 then (do
            pure .br27)
          else (do
            throw (.site sparseLocals 30 .outOfBounds))) : Zig.MM sparseLocals sparseExit) with
        | .br27 => (do
          let i32 ← Zig.callM (Zig.checkIndex p0.len i24 >>= fun _ => Zig.load (BitVec 16) 2 (p0.ptr.elem 2 i24))
          let i33 ← pure ((← get).i)
          let i34 ← pure p0.len
          let i35 ← pure (Zig.lt false i33 i34)
          match ← ((do
            if i35 then (do
              pure .br36)
            else (do
              throw (.site sparseLocals 39 .outOfBounds))) : Zig.MM sparseLocals sparseExit) with
          | .br36 => (do
            let i41 ← Zig.callM (Zig.checkIndex p0.len i33) >>= fun _ => Zig.callM (Zig.ptrProject p0.ptr (·.elem 2 i33))
            let i42 ← pure ((← get).j)
            let i43 ← pure p0.len
            let i44 ← pure (Zig.lt false i42 i43)
            match ← ((do
              if i44 then (do
                pure .br45)
              else (do
                throw (.site sparseLocals 48 .outOfBounds))) : Zig.MM sparseLocals sparseExit) with
            | .br45 => (do
              let i50 ← Zig.callM (Zig.checkIndex p0.len i42 >>= fun _ => Zig.load (BitVec 16) 2 (p0.ptr.elem 2 i42))
              let _i51 ← Zig.store (α := BitVec 16) 2 i41 i50
              let i52 ← pure ((← get).j)
              let i53 ← pure p0.len
              let i54 ← pure (Zig.lt false i52 i53)
              match ← ((do
                if i54 then (do
                  pure .br55)
                else (do
                  throw (.site sparseLocals 58 .outOfBounds))) : Zig.MM sparseLocals sparseExit) with
              | .br55 => (do
                let i60 ← Zig.callM (Zig.checkIndex p0.len i52) >>= fun _ => Zig.callM (Zig.ptrProject p0.ptr (·.elem 2 i52))
                let _i61 ← Zig.store (α := BitVec 16) 2 i60 i32
                let i62 ← pure ((← get).i)
                let i63 ← Zig.add false i62 (2 : BitVec 64)
                let _i64 ← modify (fun s => { s with i := i63 })
                let i65 ← pure ((← get).j)
                let i66 ← Zig.sub false i65 (1 : BitVec 64)
                let _i67 ← modify (fun s => { s with j := i66 })
                pure .br23)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM sparseLocals sparseExit) with
      | .br23 => (do
        pure .br16)
      | e => pure e)
    else (do
      pure .br14)) : Zig.MM sparseLocals sparseExit) with
  | .br16 => (do
    pure .rep15)
  | e => pure e

def sparse (p0 : Zig.Slice) : Zig.MemM (Unit) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure p0.len
      let i3 ← pure (i2)
      let i4 ← pure (i3 == (0 : BitVec 64))
      if i4 then (do
        pure .ret)
      else (do
        pure .br1)) : Zig.MM sparseLocals sparseExit) with
    | .br1 => (do
      let _i9 ← modify (fun s => { s with i := (0 : BitVec 64) })
      let i11 ← pure p0.len
      let i12 ← Zig.sub false i11 (1 : BitVec 64)
      let _i13 ← modify (fun s => { s with j := i12 })
      match ← ((do
        Zig.loop (sparse.loop15 p0) sparse.again15) : Zig.MM sparseLocals sparseExit) with
      | .br14 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM sparseLocals sparseExit).run' (default : sparseLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] sparse.loop15 sparse

structure untilLocals where
  i : BitVec 64
  j : BitVec 64
  deriving Inhabited

inductive untilExit where
  | ret
  | br2
  | br28
  | br34
  | br42
  | br51
  | br61
  | br24
  | br17
  | br15
  | rep16

def «until».again16 : untilExit → Bool
  | .rep16 => true
  | _ => false

def «until».loop16 (p0 : Zig.Slice) (p1 : BitVec 16) : Zig.MM untilLocals untilExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i18 ← pure ((← get).i)
    let i19 ← pure ((← get).j)
    let i20 ← pure (i18)
    let i21 ← pure (i19)
    let i22 ← pure (Zig.lt false i20 i21)
    if i22 then (do
      match ← ((do
        let i25 ← pure ((← get).i)
        let i26 ← pure p0.len
        let i27 ← pure (Zig.lt false i25 i26)
        match ← ((do
          if i27 then (do
            pure .br28)
          else (do
            throw (.site untilLocals 31 .outOfBounds))) : Zig.MM untilLocals untilExit) with
        | .br28 => (do
          let i33 ← Zig.callM (Zig.checkIndex p0.len i25 >>= fun _ => Zig.load (BitVec 16) 2 (p0.ptr.elem 2 i25))
          match ← ((do
            let i35 ← pure (i33 == p1)
            if i35 then (do
              pure .ret)
            else (do
              pure .br34)) : Zig.MM untilLocals untilExit) with
          | .br34 => (do
            let i39 ← pure ((← get).i)
            let i40 ← pure p0.len
            let i41 ← pure (Zig.lt false i39 i40)
            match ← ((do
              if i41 then (do
                pure .br42)
              else (do
                throw (.site untilLocals 45 .outOfBounds))) : Zig.MM untilLocals untilExit) with
            | .br42 => (do
              let i47 ← Zig.callM (Zig.checkIndex p0.len i39) >>= fun _ => Zig.callM (Zig.ptrProject p0.ptr (·.elem 2 i39))
              let i48 ← pure ((← get).j)
              let i49 ← pure p0.len
              let i50 ← pure (Zig.lt false i48 i49)
              match ← ((do
                if i50 then (do
                  pure .br51)
                else (do
                  throw (.site untilLocals 54 .outOfBounds))) : Zig.MM untilLocals untilExit) with
              | .br51 => (do
                let i56 ← Zig.callM (Zig.checkIndex p0.len i48 >>= fun _ => Zig.load (BitVec 16) 2 (p0.ptr.elem 2 i48))
                let _i57 ← Zig.store (α := BitVec 16) 2 i47 i56
                let i58 ← pure ((← get).j)
                let i59 ← pure p0.len
                let i60 ← pure (Zig.lt false i58 i59)
                match ← ((do
                  if i60 then (do
                    pure .br61)
                  else (do
                    throw (.site untilLocals 64 .outOfBounds))) : Zig.MM untilLocals untilExit) with
                | .br61 => (do
                  let i66 ← Zig.callM (Zig.checkIndex p0.len i58) >>= fun _ => Zig.callM (Zig.ptrProject p0.ptr (·.elem 2 i58))
                  let _i67 ← Zig.store (α := BitVec 16) 2 i66 i33
                  let i68 ← pure ((← get).i)
                  let i69 ← Zig.add false i68 (1 : BitVec 64)
                  let _i70 ← modify (fun s => { s with i := i69 })
                  let i71 ← pure ((← get).j)
                  let i72 ← Zig.sub false i71 (1 : BitVec 64)
                  let _i73 ← modify (fun s => { s with j := i72 })
                  pure .br24)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM untilLocals untilExit) with
      | .br24 => (do
        pure .br17)
      | e => pure e)
    else (do
      pure .br15)) : Zig.MM untilLocals untilExit) with
  | .br17 => (do
    pure .rep16)
  | e => pure e

def «until» (p0 : Zig.Slice) (p1 : BitVec 16) : Zig.MemM (Unit) := do
  let e ← ((do
    match ← ((do
      let i3 ← pure p0.len
      let i4 ← pure (i3)
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        pure .ret)
      else (do
        pure .br2)) : Zig.MM untilLocals untilExit) with
    | .br2 => (do
      let _i10 ← modify (fun s => { s with i := (0 : BitVec 64) })
      let i12 ← pure p0.len
      let i13 ← Zig.sub false i12 (1 : BitVec 64)
      let _i14 ← modify (fun s => { s with j := i13 })
      match ← ((do
        Zig.loop («until».loop16 p0 p1) «until».again16) : Zig.MM untilLocals untilExit) with
      | .br15 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM untilLocals untilExit).run' (default : untilLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] «until».loop16 «until»

end Swap