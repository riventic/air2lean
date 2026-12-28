-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"none","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"apple_m1","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["aes","aggressive_fma","alternate_sextload_cvt_f32_pattern","altnzcv","am","arith_bcc_fusion","arith_cbz_fusion","ccdp","ccidx","ccpp","complxnum","contextidr_el2","crc","disable_latency_sched_heuristic","dit","dotprod","el2vmsa","el3","flagm","fp16fml","fp_armv8","fptoint","fullfp16","fuse_address","fuse_arith_logic","fuse_crypto_eor","fuse_csel","fuse_literals","jsconv","lor","lse","lse2","max_interleave_factor_4","mpam","neon","no_zcz_fpr64","nv","pan","pan_rwv","pauth","perfmon","predres","ras","rcpc","rcpc_immo","rdm","sb","sel2","sha2","sha3","specrestrict","ssbs","store_pair_suppress","tlb_rmi","tracev8_4","uaops","v8_1a","v8_2a","v8_3a","v8_4a","v8a","vh","zcm_fpr128","zcm_gpr64","zcz_fpr128","zcz_gpr32","zcz_gpr64"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"aarch64-macos.15.0...27.0-none","zig_version":"0.17.1"}}
import ZigLean


namespace UnfairLock

structure c_darwin_os_unfair_lock where
  _os_unfair_lock_opaque : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc c_darwin_os_unfair_lock :=
  Zig.Enc.record 4 4 (fun (v : c_darwin_os_unfair_lock) => (v._os_unfair_lock_opaque)) (fun t => ({ _os_unfair_lock_opaque := t } : c_darwin_os_unfair_lock)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 32)))

structure Shared where
  l : c_darwin_os_unfair_lock
  n : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Shared :=
  Zig.Enc.record 8 4 (fun (v : Shared) => (v.l, v.n)) (fun t => ({ l := t.1, n := t.2 } : Shared)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (c_darwin_os_unfair_lock)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (BitVec 32))))

structure mem_Allocator_VTable where
  alloc : Zig.Ptr
  resize : Zig.Ptr
  remap : Zig.Ptr
  free : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc mem_Allocator_VTable :=
  Zig.Enc.record 32 8 (fun (v : mem_Allocator_VTable) => (v.alloc, v.resize, v.remap, v.free)) (fun t => ({ alloc := t.1, resize := t.2.1, remap := t.2.2.1, free := t.2.2.2 } : mem_Allocator_VTable)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (Zig.Ptr))))))

structure mem_Allocator where
  ptr : Zig.Ptr
  vtable : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

structure Thread_SpawnConfig where
  stack_size : BitVec 64
  allocator : Option (mem_Allocator)
  deriving Repr, Inhabited, DecidableEq

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program. -/
inductive Tgt where
  | add (a : Zig.Ptr)
  | release (a : Zig.Ptr)

structure addLocals where
  deriving Inhabited

inductive addExit where
  | ret

def add (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_lock i1)
    let i3 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let i4 ← Zig.load (BitVec 32) 4 i3
    let i5 ← Zig.add false i4 (1 : BitVec 32)
    let _i6 ← Zig.store (α := BitVec 32) 4 i3 i5
    let i7 ← pure p0
    let _i8 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_unlock i7)
    pure .ret) : Zig.CM Tgt addLocals addExit).run' (default : addLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] add

structure counterLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive counterExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def counter  : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s0 ← Zig.allocStack 8 4
  let e ← ((do
    let i0 ← pure (← get).s
    let _i1 ← Zig.store (α := Shared) 4 i0 ({ l := ({ _os_unfair_lock_opaque := (0 : BitVec 32) } : c_darwin_os_unfair_lock), n := (0 : BitVec 32) } : Shared)
    let i2 ← pure (i0)
    let i3 ← Zig.spawnC (Tgt.add i2)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure (i5)
      let i7 ← pure ((.error i6) : Except Zig.ErrName (BitVec 32))
      pure (.ret i7))
    | .ok v4 => (do
      let _i9 ← Zig.callC (add i0)
      let _i10 ← Zig.joinC v4
      let i11 ← Zig.callMC (Zig.ptrProject i0 (·.add 4))
      let i12 ← Zig.load (BitVec 32) 4 i11
      let i13 ← pure ((.ok i12) : Except Zig.ErrName (BitVec 32))
      pure (.ret i13))) : Zig.CM Tgt counterLocals counterExit).run' { (default : counterLocals) with s := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] counter

structure releaseLocals where
  deriving Inhabited

inductive releaseExit where
  | ret

def release (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i1 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_unlock p0)
    pure .ret) : Zig.CM Tgt releaseLocals releaseExit).run' (default : releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] release

structure foreignUnlockLocals where
  l : Zig.Ptr
  deriving Inhabited

inductive foreignUnlockExit where
  | ret (v : Except Zig.ErrName (Unit))

def foreignUnlock  : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let s0 ← Zig.allocStack 4 4
  let e ← ((do
    let i0 ← pure (← get).l
    let _i1 ← Zig.store (α := c_darwin_os_unfair_lock) 4 i0 ({ _os_unfair_lock_opaque := (0 : BitVec 32) } : c_darwin_os_unfair_lock)
    let _i2 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_lock i0)
    let i3 ← pure (i0)
    let i4 ← Zig.spawnC (Tgt.release i3)
    match i4 with
    | .error _ => (do
      let i6 ← Zig.callRC (Zig.unwrapErr i4)
      let i7 ← pure (i6)
      let i8 ← pure ((.error i7) : Except Zig.ErrName (Unit))
      pure (.ret i8))
    | .ok v5 => (do
      let _i10 ← Zig.joinC v5
      pure (.ret (.ok () : Except Zig.ErrName (Unit))))) : Zig.CM Tgt foreignUnlockLocals foreignUnlockExit).run' { (default : foreignUnlockLocals) with l := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] foreignUnlock

structure freeWordLocals where
  l : Zig.Ptr
  deriving Inhabited

inductive freeWordExit where
  | ret (v : BitVec 32)

def freeWord  : Zig.ConcM Tgt (BitVec 32) := do
  let s0 ← Zig.allocStack 4 4
  let e ← ((do
    let i0 ← pure (← get).l
    let _i1 ← Zig.store (α := c_darwin_os_unfair_lock) 4 i0 ({ _os_unfair_lock_opaque := (0 : BitVec 32) } : c_darwin_os_unfair_lock)
    let _i2 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_lock i0)
    let _i3 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_unlock i0)
    let i4 ← pure i0
    let i5 ← Zig.load (BitVec 32) 4 i4
    pure (.ret i5)) : Zig.CM Tgt freeWordLocals freeWordExit).run' { (default : freeWordLocals) with l := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] freeWord

structure heldWordLocals where
  l : Zig.Ptr
  deriving Inhabited

inductive heldWordExit where
  | ret (v : BitVec 32)

def heldWord  : Zig.ConcM Tgt (BitVec 32) := do
  let s0 ← Zig.allocStack 4 4
  let e ← ((do
    let i0 ← pure (← get).l
    let _i1 ← Zig.store (α := c_darwin_os_unfair_lock) 4 i0 ({ _os_unfair_lock_opaque := (0 : BitVec 32) } : c_darwin_os_unfair_lock)
    let _i2 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_lock i0)
    let i3 ← pure i0
    let i4 ← Zig.load (BitVec 32) 4 i3
    let _i5 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_unlock i0)
    pure (.ret i4)) : Zig.CM Tgt heldWordLocals heldWordExit).run' { (default : heldWordLocals) with l := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] heldWord

structure recursiveLocals where
  l : Zig.Ptr
  deriving Inhabited

inductive recursiveExit where
  | ret

def recursive  : Zig.ConcM Tgt (Unit) := do
  let s0 ← Zig.allocStack 4 4
  let e ← ((do
    let i0 ← pure (← get).l
    let _i1 ← Zig.store (α := c_darwin_os_unfair_lock) 4 i0 ({ _os_unfair_lock_opaque := (0 : BitVec 32) } : c_darwin_os_unfair_lock)
    let _i2 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_lock i0)
    let _i3 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_lock i0)
    pure .ret) : Zig.CM Tgt recursiveLocals recursiveExit).run' { (default : recursiveLocals) with l := s0 }
  Zig.free s0
  match e with
  | .ret => pure ()

attribute [zig_run] recursive

structure triesLocals where
  l : Zig.Ptr
  got : BitVec 32
  deriving Inhabited

inductive triesExit where
  | ret (v : BitVec 32)
  | br4
  | br12
  | br21

def tries  : Zig.ConcM Tgt (BitVec 32) := do
  let s0 ← Zig.allocStack 4 4
  let e ← ((do
    let i0 ← pure (← get).l
    let _i1 ← Zig.store (α := c_darwin_os_unfair_lock) 4 i0 ({ _os_unfair_lock_opaque := (0 : BitVec 32) } : c_darwin_os_unfair_lock)
    let _i3 ← modify (fun s => { s with got := (0 : BitVec 32) })
    match ← ((do
      let i5 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_trylock i0)
      if i5 then (do
        let i7 ← pure ((← get).got)
        let i8 ← Zig.add false i7 (1 : BitVec 32)
        let _i9 ← modify (fun s => { s with got := i8 })
        pure .br4)
      else (do
        pure .br4)) : Zig.CM Tgt triesLocals triesExit) with
    | .br4 => (do
      match ← ((do
        let i13 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_trylock i0)
        if i13 then (do
          let i15 ← pure ((← get).got)
          let i16 ← Zig.add false i15 (2 : BitVec 32)
          let _i17 ← modify (fun s => { s with got := i16 })
          pure .br12)
        else (do
          pure .br12)) : Zig.CM Tgt triesLocals triesExit) with
      | .br12 => (do
        let _i20 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_unlock i0)
        match ← ((do
          let i22 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_trylock i0)
          if i22 then (do
            let i24 ← pure ((← get).got)
            let i25 ← Zig.add false i24 (4 : BitVec 32)
            let _i26 ← modify (fun s => { s with got := i25 })
            pure .br21)
          else (do
            pure .br21)) : Zig.CM Tgt triesLocals triesExit) with
        | .br21 => (do
          let _i29 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_unlock i0)
          let i30 ← pure ((← get).got)
          pure (.ret i30))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt triesLocals triesExit).run' { (default : triesLocals) with l := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] tries

structure unlockFreeLocals where
  l : Zig.Ptr
  deriving Inhabited

inductive unlockFreeExit where
  | ret

def unlockFree  : Zig.ConcM Tgt (Unit) := do
  let s0 ← Zig.allocStack 4 4
  let e ← ((do
    let i0 ← pure (← get).l
    let _i1 ← Zig.store (α := c_darwin_os_unfair_lock) 4 i0 ({ _os_unfair_lock_opaque := (0 : BitVec 32) } : c_darwin_os_unfair_lock)
    let _i2 ← Zig.callC (Zig.Os.Darwin.os_unfair_lock_unlock i0)
    pure .ret) : Zig.CM Tgt unlockFreeLocals unlockFreeExit).run' { (default : unlockFreeLocals) with l := s0 }
  Zig.free s0
  match e with
  | .ret => pure ()

attribute [zig_run] unlockFree

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit
  | .add a => discard (add a)
  | .release a => discard (release a)

attribute [zig_run] dispatch

end UnfairLock