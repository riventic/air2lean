-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"none","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"apple_m1","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["aes","aggressive_fma","alternate_sextload_cvt_f32_pattern","altnzcv","am","arith_bcc_fusion","arith_cbz_fusion","ccdp","ccidx","ccpp","complxnum","contextidr_el2","crc","disable_latency_sched_heuristic","dit","dotprod","el2vmsa","el3","flagm","fp16fml","fp_armv8","fptoint","fullfp16","fuse_address","fuse_aes","fuse_arith_logic","fuse_crypto_eor","fuse_csel","fuse_literals","jsconv","lor","lse","lse2","mpam","neon","nv","pan","pan_rwv","pauth","perfmon","predres","ras","rcpc","rcpc_immo","rdm","sb","sel2","sha2","sha3","specrestrict","ssbs","store_pair_suppress","tlb_rmi","tracev8_4","uaops","v8_1a","v8_2a","v8_3a","v8_4a","v8a","vh","zcm","zcz","zcz_gp"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"aarch64-macos.13.0...15.6-none","zig_version":"0.15.2"}}
import ZigLean


namespace UnfairMutex

structure c_darwin_os_unfair_lock where
  _os_unfair_lock_opaque : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc c_darwin_os_unfair_lock :=
  Zig.Enc.record 4 4 (fun (v : c_darwin_os_unfair_lock) => (v._os_unfair_lock_opaque)) (fun t => ({ _os_unfair_lock_opaque := t } : c_darwin_os_unfair_lock)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 32)))

structure Thread_Mutex_DarwinImpl where
  oul : c_darwin_os_unfair_lock
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Thread_Mutex_DarwinImpl :=
  Zig.Enc.record 4 4 (fun (v : Thread_Mutex_DarwinImpl) => (v.oul)) (fun t => ({ oul := t } : Thread_Mutex_DarwinImpl)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (c_darwin_os_unfair_lock)))

structure Thread_Mutex where
  impl : Thread_Mutex_DarwinImpl
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Thread_Mutex :=
  Zig.Enc.record 4 4 (fun (v : Thread_Mutex) => (v.impl)) (fun t => ({ impl := t } : Thread_Mutex)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Thread_Mutex_DarwinImpl)))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program. -/
inductive Tgt where

structure Thread_Mutex_DarwinImpl_lockLocals where
  deriving Inhabited

inductive Thread_Mutex_DarwinImpl_lockExit where
  | ret

def Thread_Mutex_DarwinImpl_lock (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_lock i1)
    pure .ret) : Zig.CM Tgt Thread_Mutex_DarwinImpl_lockLocals Thread_Mutex_DarwinImpl_lockExit).run' (default : Thread_Mutex_DarwinImpl_lockLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Thread_Mutex_DarwinImpl_lock

structure Thread_Mutex_DarwinImpl_tryLockLocals where
  deriving Inhabited

inductive Thread_Mutex_DarwinImpl_tryLockExit where
  | ret (v : Bool)

def Thread_Mutex_DarwinImpl_tryLock (p0 : Zig.Ptr) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_trylock i1)
    pure (.ret i2)) : Zig.CM Tgt Thread_Mutex_DarwinImpl_tryLockLocals Thread_Mutex_DarwinImpl_tryLockExit).run' (default : Thread_Mutex_DarwinImpl_tryLockLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Thread_Mutex_DarwinImpl_tryLock

structure Thread_Mutex_DarwinImpl_unlockLocals where
  deriving Inhabited

inductive Thread_Mutex_DarwinImpl_unlockExit where
  | ret

def Thread_Mutex_DarwinImpl_unlock (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_unlock i1)
    pure .ret) : Zig.CM Tgt Thread_Mutex_DarwinImpl_unlockLocals Thread_Mutex_DarwinImpl_unlockExit).run' (default : Thread_Mutex_DarwinImpl_unlockLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Thread_Mutex_DarwinImpl_unlock

structure Thread_Mutex_lockLocals where
  deriving Inhabited

inductive Thread_Mutex_lockExit where
  | ret

def Thread_Mutex_lock (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.callC (Thread_Mutex_DarwinImpl_lock i1)
    pure .ret) : Zig.CM Tgt Thread_Mutex_lockLocals Thread_Mutex_lockExit).run' (default : Thread_Mutex_lockLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Thread_Mutex_lock

structure Thread_Mutex_tryLockLocals where
  deriving Inhabited

inductive Thread_Mutex_tryLockExit where
  | ret (v : Bool)

def Thread_Mutex_tryLock (p0 : Zig.Ptr) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.callC (Thread_Mutex_DarwinImpl_tryLock i1)
    pure (.ret i2)) : Zig.CM Tgt Thread_Mutex_tryLockLocals Thread_Mutex_tryLockExit).run' (default : Thread_Mutex_tryLockLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Thread_Mutex_tryLock

structure Thread_Mutex_unlockLocals where
  deriving Inhabited

inductive Thread_Mutex_unlockExit where
  | ret

def Thread_Mutex_unlock (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.callC (Thread_Mutex_DarwinImpl_unlock i1)
    pure .ret) : Zig.CM Tgt Thread_Mutex_unlockLocals Thread_Mutex_unlockExit).run' (default : Thread_Mutex_unlockLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Thread_Mutex_unlock

structure mutexTriesLocals where
  m : Zig.Ptr
  got : BitVec 32
  deriving Inhabited

inductive mutexTriesExit where
  | ret (v : BitVec 32)
  | br4
  | br12
  | br22
  | br31

def mutexTries  : Zig.ConcM Tgt (BitVec 32) := do
  let s0 ← Zig.allocStack 4 4
  let e ← ((do
    let i0 ← pure (← get).m
    let _i1 ← Zig.store (α := Thread_Mutex) 4 i0 ({ impl := ({ oul := ({ _os_unfair_lock_opaque := (0 : BitVec 32) } : c_darwin_os_unfair_lock) } : Thread_Mutex_DarwinImpl) } : Thread_Mutex)
    let _i3 ← modify (fun s => { s with got := (0 : BitVec 32) })
    match ← ((do
      let i5 ← Zig.callC (Thread_Mutex_tryLock i0)
      if i5 then (do
        let i7 ← pure ((← get).got)
        let i8 ← Zig.add false i7 (1 : BitVec 32)
        let _i9 ← modify (fun s => { s with got := i8 })
        pure .br4)
      else (do
        pure .br4)) : Zig.CM Tgt mutexTriesLocals mutexTriesExit) with
    | .br4 => (do
      match ← ((do
        let i13 ← Zig.callC (Thread_Mutex_tryLock i0)
        if i13 then (do
          let i15 ← pure ((← get).got)
          let i16 ← Zig.add false i15 (2 : BitVec 32)
          let _i17 ← modify (fun s => { s with got := i16 })
          pure .br12)
        else (do
          pure .br12)) : Zig.CM Tgt mutexTriesLocals mutexTriesExit) with
      | .br12 => (do
        let _i20 ← Zig.callC (Thread_Mutex_unlock i0)
        let _i21 ← Zig.callC (Thread_Mutex_lock i0)
        match ← ((do
          let i23 ← Zig.callC (Thread_Mutex_tryLock i0)
          if i23 then (do
            let i25 ← pure ((← get).got)
            let i26 ← Zig.add false i25 (2 : BitVec 32)
            let _i27 ← modify (fun s => { s with got := i26 })
            pure .br22)
          else (do
            pure .br22)) : Zig.CM Tgt mutexTriesLocals mutexTriesExit) with
        | .br22 => (do
          let _i30 ← Zig.callC (Thread_Mutex_unlock i0)
          match ← ((do
            let i32 ← Zig.callC (Thread_Mutex_tryLock i0)
            if i32 then (do
              let i34 ← pure ((← get).got)
              let i35 ← Zig.add false i34 (4 : BitVec 32)
              let _i36 ← modify (fun s => { s with got := i35 })
              pure .br31)
            else (do
              pure .br31)) : Zig.CM Tgt mutexTriesLocals mutexTriesExit) with
          | .br31 => (do
            let _i39 ← Zig.callC (Thread_Mutex_unlock i0)
            let i40 ← pure ((← get).got)
            pure (.ret i40))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mutexTriesLocals mutexTriesExit).run' { (default : mutexTriesLocals) with m := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mutexTries

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end UnfairMutex