-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","io_model":"translated","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (?*anyopaque, Io.Clock) Io.Timestamp"},{"field":"call1","type":"fn (?*anyopaque) bool"}],"interfaces":[{"contract":"Zig.clockOrdPre","interface":"std.Io","premise":"EXT-05","struct":"Io.VTable"},{"contract":"DeadlineBudget.Client.StepSpec","interface":"Solver","premise":"EXT-05","struct":"deadline_budget.Solver"}]}
import ZigLean


namespace DeadlineBudget

inductive Verdict where
  | solved
  | expired
  | capped
  deriving Repr, Inhabited, DecidableEq

def Verdict.toBits : Verdict → BitVec 8
  | .solved => (0 : BitVec 8)
  | .expired => (1 : BitVec 8)
  | .capped => (2 : BitVec 8)

def Verdict.tags : Zig.TagTree Verdict :=
  (.node (.node .nil 0 .solved .nil) 1 .expired (.node .nil 2 .capped .nil))

def Verdict.ofInt? (v : Int) : Option Verdict := Zig.TagTree.find? Verdict.tags v

def Verdict.isNamed (_ : Verdict) : Bool := true

instance : Zig.Packed Verdict 8 where
  toBits := Verdict.toBits
  ofBits b := (Verdict.ofInt? (Zig.val false b)).getD default
  valid b := (Verdict.ofInt? (Zig.val false b)).isSome

structure Solver where
  ctx : Option (Zig.Ptr)
  step : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Solver :=
  Zig.Enc.record 16 8 (fun (v : Solver) => (v.ctx, v.step)) (fun t => ({ ctx := t.1, step := t.2 } : Solver)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Ptr))))

structure Io_net_Stream_ReadResult where
  data_len : BitVec 64
  control_len : BitVec 64
  control_truncated : Bool
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_net_Stream_ReadResult :=
  Zig.Enc.record 24 8 (fun (v : Io_net_Stream_ReadResult) => (v.data_len, v.control_len, v.control_truncated)) (fun t => ({ data_len := t.1, control_len := t.2.1, control_truncated := t.2.2 } : Io_net_Stream_ReadResult)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (Bool)))))

structure Io_net_SendFlags where
  confirm : Bool
  dont_route : Bool
  eor : Bool
  oob : Bool
  fastopen : Bool
  «_» : BitVec 3
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Io_net_SendFlags 8 where
  toBits v := ((Zig.Packed.toBits v.confirm).setWidth 8 <<< 0) ||| ((Zig.Packed.toBits v.dont_route).setWidth 8 <<< 1) ||| ((Zig.Packed.toBits v.eor).setWidth 8 <<< 2) ||| ((Zig.Packed.toBits v.oob).setWidth 8 <<< 3) ||| ((Zig.Packed.toBits v.fastopen).setWidth 8 <<< 4) ||| ((Zig.Packed.toBits v.«_»).setWidth 8 <<< 5)
  ofBits b := { confirm := Zig.Packed.get b 0, dont_route := Zig.Packed.get b 1, eor := Zig.Packed.get b 2, oob := Zig.Packed.get b 3, fastopen := Zig.Packed.get b 4, «_» := Zig.Packed.get b 5 }

structure Io_net_ReceiveFlags where
  oob : Bool
  peek : Bool
  trunc : Bool
  «_» : BitVec 5
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Io_net_ReceiveFlags 8 where
  toBits v := ((Zig.Packed.toBits v.oob).setWidth 8 <<< 0) ||| ((Zig.Packed.toBits v.peek).setWidth 8 <<< 1) ||| ((Zig.Packed.toBits v.trunc).setWidth 8 <<< 2) ||| ((Zig.Packed.toBits v.«_»).setWidth 8 <<< 3)
  ofBits b := { oob := Zig.Packed.get b 0, peek := Zig.Packed.get b 1, trunc := Zig.Packed.get b 2, «_» := Zig.Packed.get b 3 }

structure Io_net_OutgoingMessage where
  address : Zig.Ptr
  data_ptr : Zig.Ptr
  data_len : BitVec 64
  control : Zig.Slice
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_net_OutgoingMessage :=
  Zig.Enc.record 40 8 (fun (v : Io_net_OutgoingMessage) => (v.address, v.data_ptr, v.data_len, v.control)) (fun t => ({ address := t.1, data_ptr := t.2.1, data_len := t.2.2.1, control := t.2.2.2 } : Io_net_OutgoingMessage)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (Zig.Slice))))))

inductive Io_net_IpAddressTag where
  | ip4
  | ip6
  deriving Repr, Inhabited, DecidableEq

def Io_net_IpAddressTag.toBits : Io_net_IpAddressTag → BitVec 1
  | .ip4 => (0 : BitVec 1)
  | .ip6 => (1 : BitVec 1)

def Io_net_IpAddressTag.tags : Zig.TagTree Io_net_IpAddressTag :=
  (.node (.node .nil 0 .ip4 .nil) 1 .ip6 .nil)

def Io_net_IpAddressTag.ofInt? (v : Int) : Option Io_net_IpAddressTag := Zig.TagTree.find? Io_net_IpAddressTag.tags v

def Io_net_IpAddressTag.isNamed (_ : Io_net_IpAddressTag) : Bool := true

instance : Zig.Packed Io_net_IpAddressTag 1 where
  toBits := Io_net_IpAddressTag.toBits
  ofBits b := (Io_net_IpAddressTag.ofInt? (Zig.val false b)).getD default
  valid b := (Io_net_IpAddressTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Io_net_IpAddressTag where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 1).encode v.toBits
  decode bs := do
    let b : BitVec 1 ← (Zig.intEncExt .little false 1).decode bs
    match Io_net_IpAddressTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure Io_net_Ip4Address where
  bytes : Vector (BitVec 8) 4
  port : BitVec 16
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_net_Ip4Address :=
  Zig.Enc.record 6 2 (fun (v : Io_net_Ip4Address) => (v.bytes, v.port)) (fun t => ({ bytes := t.1, port := t.2 } : Io_net_Ip4Address)) (Zig.Enc.Parts.cons 2 (inferInstance : Zig.Enc (Vector (BitVec 8) 4)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 16))))

structure Io_net_Interface where
  index : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_net_Interface :=
  Zig.Enc.record 4 4 (fun (v : Io_net_Interface) => (v.index)) (fun t => ({ index := t } : Io_net_Interface)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 32)))

structure Io_net_Ip6Address where
  port : BitVec 16
  bytes : Vector (BitVec 8) 16
  flow : BitVec 32
  interface : Io_net_Interface
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_net_Ip6Address :=
  Zig.Enc.record 28 4 (fun (v : Io_net_Ip6Address) => (v.port, v.bytes, v.flow, v.interface)) (fun t => ({ port := t.1, bytes := t.2.1, flow := t.2.2.1, interface := t.2.2.2 } : Io_net_Ip6Address)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.Parts.cons 10 (inferInstance : Zig.Enc (Vector (BitVec 8) 16)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (Io_net_Interface))))))

inductive Io_net_IpAddress where
  | ip4 (v : Io_net_Ip4Address)
  | ip6 (v : Io_net_Ip6Address)
  | undef_ip4 (v : Io_net_Ip4Address) (written : List String)
  | undef_ip6 (v : Io_net_Ip6Address) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def Io_net_IpAddress.tag : Io_net_IpAddress → Io_net_IpAddressTag
  | .ip4 _ => .ip4
  | .undef_ip4 _ _ => .ip4
  | .ip6 _ => .ip6
  | .undef_ip6 _ _ => .ip6

def Io_net_IpAddress.get_ip4 : Io_net_IpAddress → Zig.Result (Io_net_Ip4Address)
  | .ip4 v => pure v
  | .undef_ip4 _ _ => throw .unspecified
  | _ => throw .illegal

def Io_net_IpAddress.modify_ip4 (g : Io_net_Ip4Address → Io_net_Ip4Address) : Io_net_IpAddress → Io_net_IpAddress
  | .ip4 v => .ip4 (g v)
  | .undef_ip4 v w => .undef_ip4 (g v) w
  | _ => .undef_ip4 (g default) []

def Io_net_IpAddress.setTag_ip4 : Io_net_IpAddress → Io_net_IpAddress
  | .ip4 v => .ip4 v
  | .undef_ip4 v w => .undef_ip4 v w
  | _ => .undef_ip4 default []

def Io_net_IpAddress.set_ip4 (v : Io_net_Ip4Address) (_ : Io_net_IpAddress) : Io_net_IpAddress := .ip4 v

def Io_net_IpAddress.setField_ip4 (k : String) (g : Io_net_Ip4Address → Io_net_Ip4Address) : Io_net_IpAddress → Io_net_IpAddress
  | .ip4 v => .ip4 (g v)
  | .undef_ip4 v w => if ["bytes", "port"].all (k :: w).contains then .ip4 (g v) else .undef_ip4 (g v) (k :: w)
  | _ => if ["bytes", "port"].all ([k]).contains then .ip4 (g default) else .undef_ip4 (g default) ([k])

def Io_net_IpAddress.get_ip6 : Io_net_IpAddress → Zig.Result (Io_net_Ip6Address)
  | .ip6 v => pure v
  | .undef_ip6 _ _ => throw .unspecified
  | _ => throw .illegal

def Io_net_IpAddress.modify_ip6 (g : Io_net_Ip6Address → Io_net_Ip6Address) : Io_net_IpAddress → Io_net_IpAddress
  | .ip6 v => .ip6 (g v)
  | .undef_ip6 v w => .undef_ip6 (g v) w
  | _ => .undef_ip6 (g default) []

def Io_net_IpAddress.setTag_ip6 : Io_net_IpAddress → Io_net_IpAddress
  | .ip6 v => .ip6 v
  | .undef_ip6 v w => .undef_ip6 v w
  | _ => .undef_ip6 default []

def Io_net_IpAddress.set_ip6 (v : Io_net_Ip6Address) (_ : Io_net_IpAddress) : Io_net_IpAddress := .ip6 v

def Io_net_IpAddress.setField_ip6 (k : String) (g : Io_net_Ip6Address → Io_net_Ip6Address) : Io_net_IpAddress → Io_net_IpAddress
  | .ip6 v => .ip6 (g v)
  | .undef_ip6 v w => if ["port", "bytes", "flow", "interface"].all (k :: w).contains then .ip6 (g v) else .undef_ip6 (g v) (k :: w)
  | _ => if ["port", "bytes", "flow", "interface"].all ([k]).contains then .ip6 (g default) else .undef_ip6 (g default) ([k])

/-- The arms of `Io_net_IpAddress`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def Io_net_IpAddress.encArms (d₀ : Zig.Enc (Io_net_Ip4Address)) (d₁ : Zig.Enc (Io_net_Ip6Address)) : Zig.Enc.Arms Io_net_IpAddress Io_net_IpAddressTag where
  parts v := match v with
    | .ip4 x₀ => [(0, d₀.encode x₀)]
    | .ip6 x₀ => [(0, d₁.encode x₀)]
    | .undef_ip4 _ _ => []
    | .undef_ip6 _ _ => []
  decode t bs := match t with
    | .ip4 => do pure (.ip4 (← @Zig.Enc.decodeAt _ d₀ bs 0))
    | .ip6 => do pure (.ip6 (← @Zig.Enc.decodeAt _ d₁ bs 0))

instance : Zig.Enc Io_net_IpAddress :=
  Zig.Enc.tagged 32 4 28 (inferInstance : Zig.Enc Io_net_IpAddressTag) Io_net_IpAddress.tag (Io_net_IpAddress.encArms (inferInstance : Zig.Enc (Io_net_Ip4Address)) (inferInstance : Zig.Enc (Io_net_Ip6Address)))

structure Io_net_IncomingMessage_Flags where
  eor : Bool
  trunc : Bool
  ctrunc : Bool
  oob : Bool
  errqueue : Bool
  «_» : BitVec 3
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Io_net_IncomingMessage_Flags 8 where
  toBits v := ((Zig.Packed.toBits v.eor).setWidth 8 <<< 0) ||| ((Zig.Packed.toBits v.trunc).setWidth 8 <<< 1) ||| ((Zig.Packed.toBits v.ctrunc).setWidth 8 <<< 2) ||| ((Zig.Packed.toBits v.oob).setWidth 8 <<< 3) ||| ((Zig.Packed.toBits v.errqueue).setWidth 8 <<< 4) ||| ((Zig.Packed.toBits v.«_»).setWidth 8 <<< 5)
  ofBits b := { eor := Zig.Packed.get b 0, trunc := Zig.Packed.get b 1, ctrunc := Zig.Packed.get b 2, oob := Zig.Packed.get b 3, errqueue := Zig.Packed.get b 4, «_» := Zig.Packed.get b 5 }

instance : Zig.Enc Io_net_IncomingMessage_Flags where
  size := 1
  align := 1
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure Io_net_IncomingMessage where
  «from» : Io_net_IpAddress
  data : Zig.Slice
  control : Zig.Slice
  flags : Io_net_IncomingMessage_Flags
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_net_IncomingMessage :=
  Zig.Enc.record 72 8 (fun (v : Io_net_IncomingMessage) => (v.«from», v.data, v.control, v.flags)) (fun t => ({ «from» := t.1, data := t.2.1, control := t.2.2.1, flags := t.2.2.2 } : Io_net_IncomingMessage)) (Zig.Enc.Parts.cons 32 (inferInstance : Zig.Enc (Io_net_IpAddress)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Slice)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Zig.Slice)) (Zig.Enc.Parts.last 64 (inferInstance : Zig.Enc (Io_net_IncomingMessage_Flags))))))

structure Io_VTable where
  crashHandler : Zig.Ptr
  async : Zig.Ptr
  concurrent : Zig.Ptr
  await : Zig.Ptr
  cancel : Zig.Ptr
  groupAsync : Zig.Ptr
  groupConcurrent : Zig.Ptr
  groupAwait : Zig.Ptr
  groupCancel : Zig.Ptr
  recancel : Zig.Ptr
  swapCancelProtection : Zig.Ptr
  checkCancel : Zig.Ptr
  futexWait : Zig.Ptr
  futexWaitUncancelable : Zig.Ptr
  futexWake : Zig.Ptr
  operate : Zig.Ptr
  batchAwaitAsync : Zig.Ptr
  batchAwaitConcurrent : Zig.Ptr
  batchCancel : Zig.Ptr
  dirCreateDir : Zig.Ptr
  dirCreateDirPath : Zig.Ptr
  dirCreateDirPathOpen : Zig.Ptr
  dirOpenDir : Zig.Ptr
  dirStat : Zig.Ptr
  dirStatFile : Zig.Ptr
  dirAccess : Zig.Ptr
  dirCreateFile : Zig.Ptr
  dirCreateFileAtomic : Zig.Ptr
  dirOpenFile : Zig.Ptr
  dirClose : Zig.Ptr
  dirRead : Zig.Ptr
  dirRealPath : Zig.Ptr
  dirRealPathFile : Zig.Ptr
  dirDeleteFile : Zig.Ptr
  dirDeleteDir : Zig.Ptr
  dirRename : Zig.Ptr
  dirRenamePreserve : Zig.Ptr
  dirSymLink : Zig.Ptr
  dirReadLink : Zig.Ptr
  dirSetOwner : Zig.Ptr
  dirSetFileOwner : Zig.Ptr
  dirSetPermissions : Zig.Ptr
  dirSetFilePermissions : Zig.Ptr
  dirSetTimestamps : Zig.Ptr
  dirHardLink : Zig.Ptr
  fileStat : Zig.Ptr
  fileLength : Zig.Ptr
  fileClose : Zig.Ptr
  fileWritePositional : Zig.Ptr
  fileWriteFileStreaming : Zig.Ptr
  fileWriteFilePositional : Zig.Ptr
  fileReadPositional : Zig.Ptr
  fileSeekBy : Zig.Ptr
  fileSeekTo : Zig.Ptr
  fileSync : Zig.Ptr
  fileIsTty : Zig.Ptr
  fileEnableAnsiEscapeCodes : Zig.Ptr
  fileSupportsAnsiEscapeCodes : Zig.Ptr
  fileSetLength : Zig.Ptr
  fileSetOwner : Zig.Ptr
  fileSetPermissions : Zig.Ptr
  fileSetTimestamps : Zig.Ptr
  fileLock : Zig.Ptr
  fileTryLock : Zig.Ptr
  fileUnlock : Zig.Ptr
  fileDowngradeLock : Zig.Ptr
  fileRealPath : Zig.Ptr
  fileHardLink : Zig.Ptr
  fileMemoryMapCreate : Zig.Ptr
  fileMemoryMapDestroy : Zig.Ptr
  fileMemoryMapSetLength : Zig.Ptr
  fileMemoryMapRead : Zig.Ptr
  fileMemoryMapWrite : Zig.Ptr
  processExecutableOpen : Zig.Ptr
  processExecutablePath : Zig.Ptr
  lockStderr : Zig.Ptr
  tryLockStderr : Zig.Ptr
  unlockStderr : Zig.Ptr
  processCurrentPath : Zig.Ptr
  processSetCurrentDir : Zig.Ptr
  processSetCurrentPath : Zig.Ptr
  processReplace : Zig.Ptr
  processSpawn : Zig.Ptr
  childWait : Zig.Ptr
  childKill : Zig.Ptr
  progressParentFile : Zig.Ptr
  inheritParentDir : Zig.Ptr
  inheritParentFile : Zig.Ptr
  now : Zig.Ptr
  clockResolution : Zig.Ptr
  sleep : Zig.Ptr
  random : Zig.Ptr
  randomSecure : Zig.Ptr
  netListenIp : Zig.Ptr
  netAccept : Zig.Ptr
  netBindIp : Zig.Ptr
  netConnectIp : Zig.Ptr
  netListenUnix : Zig.Ptr
  netConnectUnix : Zig.Ptr
  netSocketCreatePair : Zig.Ptr
  netWriteFile : Zig.Ptr
  netClose : Zig.Ptr
  netShutdown : Zig.Ptr
  netInterfaceNameResolve : Zig.Ptr
  netInterfaceName : Zig.Ptr
  netLookup : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_VTable :=
  Zig.Enc.record 848 8 (fun (v : Io_VTable) => (v.crashHandler, v.async, v.concurrent, v.await, v.cancel, v.groupAsync, v.groupConcurrent, v.groupAwait, v.groupCancel, v.recancel, v.swapCancelProtection, v.checkCancel, v.futexWait, v.futexWaitUncancelable, v.futexWake, v.operate, v.batchAwaitAsync, v.batchAwaitConcurrent, v.batchCancel, v.dirCreateDir, v.dirCreateDirPath, v.dirCreateDirPathOpen, v.dirOpenDir, v.dirStat, v.dirStatFile, v.dirAccess, v.dirCreateFile, v.dirCreateFileAtomic, v.dirOpenFile, v.dirClose, v.dirRead, v.dirRealPath, v.dirRealPathFile, v.dirDeleteFile, v.dirDeleteDir, v.dirRename, v.dirRenamePreserve, v.dirSymLink, v.dirReadLink, v.dirSetOwner, v.dirSetFileOwner, v.dirSetPermissions, v.dirSetFilePermissions, v.dirSetTimestamps, v.dirHardLink, v.fileStat, v.fileLength, v.fileClose, v.fileWritePositional, v.fileWriteFileStreaming, v.fileWriteFilePositional, v.fileReadPositional, v.fileSeekBy, v.fileSeekTo, v.fileSync, v.fileIsTty, v.fileEnableAnsiEscapeCodes, v.fileSupportsAnsiEscapeCodes, v.fileSetLength, v.fileSetOwner, v.fileSetPermissions, v.fileSetTimestamps, v.fileLock, v.fileTryLock, v.fileUnlock, v.fileDowngradeLock, v.fileRealPath, v.fileHardLink, v.fileMemoryMapCreate, v.fileMemoryMapDestroy, v.fileMemoryMapSetLength, v.fileMemoryMapRead, v.fileMemoryMapWrite, v.processExecutableOpen, v.processExecutablePath, v.lockStderr, v.tryLockStderr, v.unlockStderr, v.processCurrentPath, v.processSetCurrentDir, v.processSetCurrentPath, v.processReplace, v.processSpawn, v.childWait, v.childKill, v.progressParentFile, v.inheritParentDir, v.inheritParentFile, v.now, v.clockResolution, v.sleep, v.random, v.randomSecure, v.netListenIp, v.netAccept, v.netBindIp, v.netConnectIp, v.netListenUnix, v.netConnectUnix, v.netSocketCreatePair, v.netWriteFile, v.netClose, v.netShutdown, v.netInterfaceNameResolve, v.netInterfaceName, v.netLookup)) (fun t => ({ crashHandler := t.1, async := t.2.1, concurrent := t.2.2.1, await := t.2.2.2.1, cancel := t.2.2.2.2.1, groupAsync := t.2.2.2.2.2.1, groupConcurrent := t.2.2.2.2.2.2.1, groupAwait := t.2.2.2.2.2.2.2.1, groupCancel := t.2.2.2.2.2.2.2.2.1, recancel := t.2.2.2.2.2.2.2.2.2.1, swapCancelProtection := t.2.2.2.2.2.2.2.2.2.2.1, checkCancel := t.2.2.2.2.2.2.2.2.2.2.2.1, futexWait := t.2.2.2.2.2.2.2.2.2.2.2.2.1, futexWaitUncancelable := t.2.2.2.2.2.2.2.2.2.2.2.2.2.1, futexWake := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, operate := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, batchAwaitAsync := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, batchAwaitConcurrent := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, batchCancel := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirCreateDir := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirCreateDirPath := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirCreateDirPathOpen := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirOpenDir := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirStat := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirStatFile := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirAccess := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirCreateFile := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirCreateFileAtomic := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirOpenFile := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirClose := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirRead := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirRealPath := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirRealPathFile := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirDeleteFile := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirDeleteDir := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirRename := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirRenamePreserve := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirSymLink := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirReadLink := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirSetOwner := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirSetFileOwner := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirSetPermissions := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirSetFilePermissions := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirSetTimestamps := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirHardLink := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileStat := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileLength := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileClose := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileWritePositional := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileWriteFileStreaming := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileWriteFilePositional := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileReadPositional := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileSeekBy := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileSeekTo := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileSync := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileIsTty := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileEnableAnsiEscapeCodes := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileSupportsAnsiEscapeCodes := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileSetLength := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileSetOwner := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileSetPermissions := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileSetTimestamps := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileLock := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileTryLock := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileUnlock := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileDowngradeLock := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileRealPath := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileHardLink := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileMemoryMapCreate := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileMemoryMapDestroy := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileMemoryMapSetLength := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileMemoryMapRead := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileMemoryMapWrite := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, processExecutableOpen := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, processExecutablePath := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, lockStderr := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, tryLockStderr := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, unlockStderr := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, processCurrentPath := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, processSetCurrentDir := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, processSetCurrentPath := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, processReplace := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, processSpawn := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, childWait := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, childKill := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, progressParentFile := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, inheritParentDir := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, inheritParentFile := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, now := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, clockResolution := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, sleep := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, random := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, randomSecure := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netListenIp := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netAccept := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netBindIp := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netConnectIp := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netListenUnix := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netConnectUnix := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netSocketCreatePair := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netWriteFile := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netClose := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netShutdown := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netInterfaceNameResolve := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netInterfaceName := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netLookup := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 } : Io_VTable)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 24 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 32 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 40 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 48 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 56 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 64 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 72 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 80 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 88 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 96 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 104 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 112 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 120 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 128 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 136 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 144 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 152 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 160 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 168 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 176 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 184 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 192 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 200 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 208 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 216 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 224 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 232 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 240 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 248 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 256 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 264 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 272 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 280 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 288 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 296 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 304 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 312 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 320 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 328 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 336 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 344 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 352 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 360 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 368 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 376 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 384 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 392 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 400 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 408 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 416 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 424 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 432 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 440 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 448 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 456 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 464 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 472 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 480 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 488 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 496 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 504 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 512 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 520 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 528 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 536 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 544 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 552 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 560 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 568 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 576 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 584 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 592 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 600 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 608 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 616 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 624 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 632 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 640 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 648 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 656 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 664 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 672 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 680 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 688 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 696 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 704 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 712 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 720 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 728 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 736 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 744 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 752 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 760 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 768 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 776 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 784 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 792 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 800 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 808 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 816 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 824 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 832 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 840 (inferInstance : Zig.Enc (Zig.Ptr))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

structure Io_Timestamp where
  nanoseconds : BitVec 96
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Timestamp :=
  Zig.Enc.record 16 16 (fun (v : Io_Timestamp) => (v.nanoseconds)) (fun t => ({ nanoseconds := t } : Io_Timestamp)) (Zig.Enc.Parts.last 0 (Zig.intEncExt .little true 96))

inductive Io_TimeoutTag where
  | none
  | duration
  | deadline
  deriving Repr, Inhabited, DecidableEq

def Io_TimeoutTag.toBits : Io_TimeoutTag → BitVec 2
  | .none => (0 : BitVec 2)
  | .duration => (1 : BitVec 2)
  | .deadline => (2 : BitVec 2)

def Io_TimeoutTag.tags : Zig.TagTree Io_TimeoutTag :=
  (.node (.node .nil 0 .none .nil) 1 .duration (.node .nil 2 .deadline .nil))

def Io_TimeoutTag.ofInt? (v : Int) : Option Io_TimeoutTag := Zig.TagTree.find? Io_TimeoutTag.tags v

def Io_TimeoutTag.isNamed (_ : Io_TimeoutTag) : Bool := true

instance : Zig.Packed Io_TimeoutTag 2 where
  toBits := Io_TimeoutTag.toBits
  ofBits b := (Io_TimeoutTag.ofInt? (Zig.val false b)).getD default
  valid b := (Io_TimeoutTag.ofInt? (Zig.val false b)).isSome

structure Io_Duration where
  nanoseconds : BitVec 96
  deriving Repr, Inhabited, DecidableEq

inductive Io_Clock where
  | real
  | awake
  | boot
  | cpu_process
  | cpu_thread
  deriving Repr, Inhabited, DecidableEq

def Io_Clock.toBits : Io_Clock → BitVec 3
  | .real => (0 : BitVec 3)
  | .awake => (1 : BitVec 3)
  | .boot => (2 : BitVec 3)
  | .cpu_process => (3 : BitVec 3)
  | .cpu_thread => (4 : BitVec 3)

def Io_Clock.tags : Zig.TagTree Io_Clock :=
  (.node (.node (.node .nil 0 .real .nil) 1 .awake .nil) 2 .boot (.node (.node .nil 3 .cpu_process .nil) 4 .cpu_thread .nil))

def Io_Clock.ofInt? (v : Int) : Option Io_Clock := Zig.TagTree.find? Io_Clock.tags v

def Io_Clock.isNamed (_ : Io_Clock) : Bool := true

instance : Zig.Packed Io_Clock 3 where
  toBits := Io_Clock.toBits
  ofBits b := (Io_Clock.ofInt? (Zig.val false b)).getD default
  valid b := (Io_Clock.ofInt? (Zig.val false b)).isSome

structure Io_Clock_Duration where
  raw : Io_Duration
  clock : Io_Clock
  deriving Repr, Inhabited, DecidableEq

structure Io_Clock_Timestamp where
  raw : Io_Timestamp
  clock : Io_Clock
  deriving Repr, Inhabited, DecidableEq

inductive Io_Timeout where
  | none
  | duration (v : Io_Clock_Duration)
  | deadline (v : Io_Clock_Timestamp)
  | undef_duration (v : Io_Clock_Duration) (written : List String)
  | undef_deadline (v : Io_Clock_Timestamp) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def Io_Timeout.tag : Io_Timeout → Io_TimeoutTag
  | .none => .none
  | .duration _ => .duration
  | .undef_duration _ _ => .duration
  | .deadline _ => .deadline
  | .undef_deadline _ _ => .deadline

def Io_Timeout.get_none : Io_Timeout → Zig.Result (Unit)
  | .none => pure ()
  | _ => throw .illegal

def Io_Timeout.modify_none (_g : Unit → Unit) : Io_Timeout → Io_Timeout
  | .none => .none
  | _ => .none

def Io_Timeout.setTag_none : Io_Timeout → Io_Timeout
  | .none => .none
  | _ => .none

def Io_Timeout.get_duration : Io_Timeout → Zig.Result (Io_Clock_Duration)
  | .duration v => pure v
  | .undef_duration _ _ => throw .unspecified
  | _ => throw .illegal

def Io_Timeout.modify_duration (g : Io_Clock_Duration → Io_Clock_Duration) : Io_Timeout → Io_Timeout
  | .duration v => .duration (g v)
  | .undef_duration v w => .undef_duration (g v) w
  | _ => .undef_duration (g default) []

def Io_Timeout.setTag_duration : Io_Timeout → Io_Timeout
  | .duration v => .duration v
  | .undef_duration v w => .undef_duration v w
  | _ => .undef_duration default []

def Io_Timeout.set_duration (v : Io_Clock_Duration) (_ : Io_Timeout) : Io_Timeout := .duration v

def Io_Timeout.setField_duration (k : String) (g : Io_Clock_Duration → Io_Clock_Duration) : Io_Timeout → Io_Timeout
  | .duration v => .duration (g v)
  | .undef_duration v w => if ["raw", "clock"].all (k :: w).contains then .duration (g v) else .undef_duration (g v) (k :: w)
  | _ => if ["raw", "clock"].all ([k]).contains then .duration (g default) else .undef_duration (g default) ([k])

def Io_Timeout.get_deadline : Io_Timeout → Zig.Result (Io_Clock_Timestamp)
  | .deadline v => pure v
  | .undef_deadline _ _ => throw .unspecified
  | _ => throw .illegal

def Io_Timeout.modify_deadline (g : Io_Clock_Timestamp → Io_Clock_Timestamp) : Io_Timeout → Io_Timeout
  | .deadline v => .deadline (g v)
  | .undef_deadline v w => .undef_deadline (g v) w
  | _ => .undef_deadline (g default) []

def Io_Timeout.setTag_deadline : Io_Timeout → Io_Timeout
  | .deadline v => .deadline v
  | .undef_deadline v w => .undef_deadline v w
  | _ => .undef_deadline default []

def Io_Timeout.set_deadline (v : Io_Clock_Timestamp) (_ : Io_Timeout) : Io_Timeout := .deadline v

def Io_Timeout.setField_deadline (k : String) (g : Io_Clock_Timestamp → Io_Clock_Timestamp) : Io_Timeout → Io_Timeout
  | .deadline v => .deadline (g v)
  | .undef_deadline v w => if ["raw", "clock"].all (k :: w).contains then .deadline (g v) else .undef_deadline (g v) (k :: w)
  | _ => if ["raw", "clock"].all ([k]).contains then .deadline (g default) else .undef_deadline (g default) ([k])

inductive Io_OperationTag where
  | file_read_streaming
  | file_write_streaming
  | device_io_control
  | net_receive
  | net_send
  | net_read
  | net_write
  deriving Repr, Inhabited, DecidableEq

def Io_OperationTag.toBits : Io_OperationTag → BitVec 3
  | .file_read_streaming => (0 : BitVec 3)
  | .file_write_streaming => (1 : BitVec 3)
  | .device_io_control => (2 : BitVec 3)
  | .net_receive => (3 : BitVec 3)
  | .net_send => (4 : BitVec 3)
  | .net_read => (5 : BitVec 3)
  | .net_write => (6 : BitVec 3)

def Io_OperationTag.tags : Zig.TagTree Io_OperationTag :=
  (.node (.node (.node .nil 0 .file_read_streaming .nil) 1 .file_write_streaming (.node .nil 2 .device_io_control .nil)) 3 .net_receive (.node (.node .nil 4 .net_send .nil) 5 .net_read (.node .nil 6 .net_write .nil)))

def Io_OperationTag.ofInt? (v : Int) : Option Io_OperationTag := Zig.TagTree.find? Io_OperationTag.tags v

def Io_OperationTag.isNamed (_ : Io_OperationTag) : Bool := true

instance : Zig.Packed Io_OperationTag 3 where
  toBits := Io_OperationTag.toBits
  ofBits b := (Io_OperationTag.ofInt? (Zig.val false b)).getD default
  valid b := (Io_OperationTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Io_OperationTag where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 3).encode v.toBits
  decode bs := do
    let b : BitVec 3 ← (Zig.intEncExt .little false 3).decode bs
    match Io_OperationTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive Io_Operation_Result__union_1 where
  | file_read_streaming (v : Except Zig.ErrName (BitVec 64))
  | file_write_streaming (v : Except Zig.ErrName (BitVec 64))
  | device_io_control (v : BitVec 32)
  | net_receive (v : Option (Zig.ErrName) × BitVec 64)
  | net_send (v : Option (Zig.ErrName) × BitVec 64)
  | net_read (v : Except Zig.ErrName (Io_net_Stream_ReadResult))
  | net_write (v : Except Zig.ErrName (BitVec 64))
  | undef_file_read_streaming (v : Except Zig.ErrName (BitVec 64)) (written : List String)
  | undef_file_write_streaming (v : Except Zig.ErrName (BitVec 64)) (written : List String)
  | undef_device_io_control (v : BitVec 32) (written : List String)
  | undef_net_receive (v : Option (Zig.ErrName) × BitVec 64) (written : List String)
  | undef_net_send (v : Option (Zig.ErrName) × BitVec 64) (written : List String)
  | undef_net_read (v : Except Zig.ErrName (Io_net_Stream_ReadResult)) (written : List String)
  | undef_net_write (v : Except Zig.ErrName (BitVec 64)) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def Io_Operation_Result__union_1.tag : Io_Operation_Result__union_1 → Io_OperationTag
  | .file_read_streaming _ => .file_read_streaming
  | .undef_file_read_streaming _ _ => .file_read_streaming
  | .file_write_streaming _ => .file_write_streaming
  | .undef_file_write_streaming _ _ => .file_write_streaming
  | .device_io_control _ => .device_io_control
  | .undef_device_io_control _ _ => .device_io_control
  | .net_receive _ => .net_receive
  | .undef_net_receive _ _ => .net_receive
  | .net_send _ => .net_send
  | .undef_net_send _ _ => .net_send
  | .net_read _ => .net_read
  | .undef_net_read _ _ => .net_read
  | .net_write _ => .net_write
  | .undef_net_write _ _ => .net_write

def Io_Operation_Result__union_1.get_file_read_streaming : Io_Operation_Result__union_1 → Zig.Result (Except Zig.ErrName (BitVec 64))
  | .file_read_streaming v => pure v
  | .undef_file_read_streaming _ _ => throw .unspecified
  | _ => throw .illegal

def Io_Operation_Result__union_1.modify_file_read_streaming (g : Except Zig.ErrName (BitVec 64) → Except Zig.ErrName (BitVec 64)) : Io_Operation_Result__union_1 → Io_Operation_Result__union_1
  | .file_read_streaming v => .file_read_streaming (g v)
  | .undef_file_read_streaming v w => .undef_file_read_streaming (g v) w
  | _ => .undef_file_read_streaming (g default) []

def Io_Operation_Result__union_1.setTag_file_read_streaming : Io_Operation_Result__union_1 → Io_Operation_Result__union_1
  | .file_read_streaming v => .file_read_streaming v
  | .undef_file_read_streaming v w => .undef_file_read_streaming v w
  | _ => .undef_file_read_streaming default []

def Io_Operation_Result__union_1.set_file_read_streaming (v : Except Zig.ErrName (BitVec 64)) (_ : Io_Operation_Result__union_1) : Io_Operation_Result__union_1 := .file_read_streaming v

def Io_Operation_Result__union_1.get_file_write_streaming : Io_Operation_Result__union_1 → Zig.Result (Except Zig.ErrName (BitVec 64))
  | .file_write_streaming v => pure v
  | .undef_file_write_streaming _ _ => throw .unspecified
  | _ => throw .illegal

def Io_Operation_Result__union_1.modify_file_write_streaming (g : Except Zig.ErrName (BitVec 64) → Except Zig.ErrName (BitVec 64)) : Io_Operation_Result__union_1 → Io_Operation_Result__union_1
  | .file_write_streaming v => .file_write_streaming (g v)
  | .undef_file_write_streaming v w => .undef_file_write_streaming (g v) w
  | _ => .undef_file_write_streaming (g default) []

def Io_Operation_Result__union_1.setTag_file_write_streaming : Io_Operation_Result__union_1 → Io_Operation_Result__union_1
  | .file_write_streaming v => .file_write_streaming v
  | .undef_file_write_streaming v w => .undef_file_write_streaming v w
  | _ => .undef_file_write_streaming default []

def Io_Operation_Result__union_1.set_file_write_streaming (v : Except Zig.ErrName (BitVec 64)) (_ : Io_Operation_Result__union_1) : Io_Operation_Result__union_1 := .file_write_streaming v

def Io_Operation_Result__union_1.get_device_io_control : Io_Operation_Result__union_1 → Zig.Result (BitVec 32)
  | .device_io_control v => pure v
  | .undef_device_io_control _ _ => throw .unspecified
  | _ => throw .illegal

def Io_Operation_Result__union_1.modify_device_io_control (g : BitVec 32 → BitVec 32) : Io_Operation_Result__union_1 → Io_Operation_Result__union_1
  | .device_io_control v => .device_io_control (g v)
  | .undef_device_io_control v w => .undef_device_io_control (g v) w
  | _ => .undef_device_io_control (g default) []

def Io_Operation_Result__union_1.setTag_device_io_control : Io_Operation_Result__union_1 → Io_Operation_Result__union_1
  | .device_io_control v => .device_io_control v
  | .undef_device_io_control v w => .undef_device_io_control v w
  | _ => .undef_device_io_control default []

def Io_Operation_Result__union_1.set_device_io_control (v : BitVec 32) (_ : Io_Operation_Result__union_1) : Io_Operation_Result__union_1 := .device_io_control v

def Io_Operation_Result__union_1.get_net_receive : Io_Operation_Result__union_1 → Zig.Result (Option (Zig.ErrName) × BitVec 64)
  | .net_receive v => pure v
  | .undef_net_receive _ _ => throw .unspecified
  | _ => throw .illegal

def Io_Operation_Result__union_1.modify_net_receive (g : Option (Zig.ErrName) × BitVec 64 → Option (Zig.ErrName) × BitVec 64) : Io_Operation_Result__union_1 → Io_Operation_Result__union_1
  | .net_receive v => .net_receive (g v)
  | .undef_net_receive v w => .undef_net_receive (g v) w
  | _ => .undef_net_receive (g default) []

def Io_Operation_Result__union_1.setTag_net_receive : Io_Operation_Result__union_1 → Io_Operation_Result__union_1
  | .net_receive v => .net_receive v
  | .undef_net_receive v w => .undef_net_receive v w
  | _ => .undef_net_receive default []

def Io_Operation_Result__union_1.set_net_receive (v : Option (Zig.ErrName) × BitVec 64) (_ : Io_Operation_Result__union_1) : Io_Operation_Result__union_1 := .net_receive v

def Io_Operation_Result__union_1.get_net_send : Io_Operation_Result__union_1 → Zig.Result (Option (Zig.ErrName) × BitVec 64)
  | .net_send v => pure v
  | .undef_net_send _ _ => throw .unspecified
  | _ => throw .illegal

def Io_Operation_Result__union_1.modify_net_send (g : Option (Zig.ErrName) × BitVec 64 → Option (Zig.ErrName) × BitVec 64) : Io_Operation_Result__union_1 → Io_Operation_Result__union_1
  | .net_send v => .net_send (g v)
  | .undef_net_send v w => .undef_net_send (g v) w
  | _ => .undef_net_send (g default) []

def Io_Operation_Result__union_1.setTag_net_send : Io_Operation_Result__union_1 → Io_Operation_Result__union_1
  | .net_send v => .net_send v
  | .undef_net_send v w => .undef_net_send v w
  | _ => .undef_net_send default []

def Io_Operation_Result__union_1.set_net_send (v : Option (Zig.ErrName) × BitVec 64) (_ : Io_Operation_Result__union_1) : Io_Operation_Result__union_1 := .net_send v

def Io_Operation_Result__union_1.get_net_read : Io_Operation_Result__union_1 → Zig.Result (Except Zig.ErrName (Io_net_Stream_ReadResult))
  | .net_read v => pure v
  | .undef_net_read _ _ => throw .unspecified
  | _ => throw .illegal

def Io_Operation_Result__union_1.modify_net_read (g : Except Zig.ErrName (Io_net_Stream_ReadResult) → Except Zig.ErrName (Io_net_Stream_ReadResult)) : Io_Operation_Result__union_1 → Io_Operation_Result__union_1
  | .net_read v => .net_read (g v)
  | .undef_net_read v w => .undef_net_read (g v) w
  | _ => .undef_net_read (g default) []

def Io_Operation_Result__union_1.setTag_net_read : Io_Operation_Result__union_1 → Io_Operation_Result__union_1
  | .net_read v => .net_read v
  | .undef_net_read v w => .undef_net_read v w
  | _ => .undef_net_read default []

def Io_Operation_Result__union_1.set_net_read (v : Except Zig.ErrName (Io_net_Stream_ReadResult)) (_ : Io_Operation_Result__union_1) : Io_Operation_Result__union_1 := .net_read v

def Io_Operation_Result__union_1.get_net_write : Io_Operation_Result__union_1 → Zig.Result (Except Zig.ErrName (BitVec 64))
  | .net_write v => pure v
  | .undef_net_write _ _ => throw .unspecified
  | _ => throw .illegal

def Io_Operation_Result__union_1.modify_net_write (g : Except Zig.ErrName (BitVec 64) → Except Zig.ErrName (BitVec 64)) : Io_Operation_Result__union_1 → Io_Operation_Result__union_1
  | .net_write v => .net_write (g v)
  | .undef_net_write v w => .undef_net_write (g v) w
  | _ => .undef_net_write (g default) []

def Io_Operation_Result__union_1.setTag_net_write : Io_Operation_Result__union_1 → Io_Operation_Result__union_1
  | .net_write v => .net_write v
  | .undef_net_write v w => .undef_net_write v w
  | _ => .undef_net_write default []

def Io_Operation_Result__union_1.set_net_write (v : Except Zig.ErrName (BitVec 64)) (_ : Io_Operation_Result__union_1) : Io_Operation_Result__union_1 := .net_write v

/-- The arms of `Io_Operation_Result__union_1`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def Io_Operation_Result__union_1.encArms (d₀ : Zig.Enc (Except Zig.ErrName (BitVec 64))) (d₁ : Zig.Enc (Except Zig.ErrName (BitVec 64))) (d₂ : Zig.Enc (BitVec 32)) (d₃ : Zig.Enc (Option (Zig.ErrName) × BitVec 64)) (d₄ : Zig.Enc (Option (Zig.ErrName) × BitVec 64)) (d₅ : Zig.Enc (Except Zig.ErrName (Io_net_Stream_ReadResult))) (d₆ : Zig.Enc (Except Zig.ErrName (BitVec 64))) : Zig.Enc.Arms Io_Operation_Result__union_1 Io_OperationTag where
  parts v := match v with
    | .file_read_streaming x₀ => [(0, d₀.encode x₀)]
    | .file_write_streaming x₀ => [(0, d₁.encode x₀)]
    | .device_io_control x₀ => [(0, d₂.encode x₀)]
    | .net_receive x₀ => [(0, d₃.encode x₀)]
    | .net_send x₀ => [(0, d₄.encode x₀)]
    | .net_read x₀ => [(0, d₅.encode x₀)]
    | .net_write x₀ => [(0, d₆.encode x₀)]
    | .undef_file_read_streaming _ _ => []
    | .undef_file_write_streaming _ _ => []
    | .undef_device_io_control _ _ => []
    | .undef_net_receive _ _ => []
    | .undef_net_send _ _ => []
    | .undef_net_read _ _ => []
    | .undef_net_write _ _ => []
  decode t bs := match t with
    | .file_read_streaming => do pure (.file_read_streaming (← @Zig.Enc.decodeAt _ d₀ bs 0))
    | .file_write_streaming => do pure (.file_write_streaming (← @Zig.Enc.decodeAt _ d₁ bs 0))
    | .device_io_control => do pure (.device_io_control (← @Zig.Enc.decodeAt _ d₂ bs 0))
    | .net_receive => do pure (.net_receive (← @Zig.Enc.decodeAt _ d₃ bs 0))
    | .net_send => do pure (.net_send (← @Zig.Enc.decodeAt _ d₄ bs 0))
    | .net_read => do pure (.net_read (← @Zig.Enc.decodeAt _ d₅ bs 0))
    | .net_write => do pure (.net_write (← @Zig.Enc.decodeAt _ d₆ bs 0))

instance : Zig.Enc Io_Operation_Result__union_1 :=
  Zig.Enc.tagged 40 8 32 (inferInstance : Zig.Enc Io_OperationTag) Io_Operation_Result__union_1.tag (Io_Operation_Result__union_1.encArms (Zig.errorUnionEnc (⟨#["AccessDenied", "ConnectionResetByPeer", "EndOfStream", "InputOutput", "IsDir", "LockViolation", "NotOpenForReading", "SocketUnconnected", "SystemResources", "Unexpected", "WouldBlock"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 64)))) (Zig.errorUnionEnc (⟨#["AccessDenied", "BrokenPipe", "DeviceBusy", "DiskQuota", "FileBusy", "FileTooBig", "InputOutput", "LockViolation", "NoDevice", "NoSpaceLeft", "NotOpenForWriting", "PermissionDenied", "SystemResources", "Unexpected", "WouldBlock"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 64)))) (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.tupleCons 0 (Zig.optionalErrorEnc (⟨#["Canceled", "ConnectionResetByPeer", "ConnectionTimedOut", "MessageOversize", "NetworkDown", "PortUnreachable", "ProcessFdQuotaExceeded", "SocketUnconnected", "SystemFdQuotaExceeded", "SystemResources", "Unexpected"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.tupleLast 16 8 8 (inferInstance : Zig.Enc (BitVec 64)))) (Zig.Enc.tupleCons 0 (Zig.optionalErrorEnc (⟨#["AccessDenied", "AddressFamilyUnsupported", "Canceled", "ConnectionRefused", "ConnectionResetByPeer", "ConnectionTimedOut", "FastOpenAlreadyInProgress", "HostUnreachable", "MessageOversize", "NetworkDown", "NetworkUnreachable", "SocketUnconnected", "SystemResources", "Unexpected"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.tupleLast 16 8 8 (inferInstance : Zig.Enc (BitVec 64)))) (Zig.errorUnionEnc (⟨#["AccessDenied", "ConnectionResetByPeer", "ConnectionTimedOut", "NetworkDown", "SocketUnconnected", "SystemResources", "Unexpected"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Io_net_Stream_ReadResult)))) (Zig.errorUnionEnc (⟨#["AddressFamilyUnsupported", "ConnectionRefused", "ConnectionResetByPeer", "ConnectionTimedOut", "FastOpenAlreadyInProgress", "HostUnreachable", "NetworkDown", "NetworkUnreachable", "SocketNotBound", "SocketUnconnected", "SystemResources", "Unexpected"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 64)))))

structure Io_Operation_NetWrite where
  socket_handle : BitVec 32
  header : Zig.Slice
  data : Zig.Slice
  splat : BitVec 64
  control : Zig.Slice
  deriving Repr, Inhabited, DecidableEq

structure Io_Operation_NetSend where
  socket_handle : BitVec 32
  messages : Zig.Slice
  flags : Io_net_SendFlags
  deriving Repr, Inhabited, DecidableEq

structure Io_Operation_NetReceive where
  socket_handle : BitVec 32
  message_buffer : Zig.Slice
  data_buffer : Zig.Slice
  flags : Io_net_ReceiveFlags
  deriving Repr, Inhabited, DecidableEq

structure Io_Operation_NetRead where
  socket_handle : BitVec 32
  data : Zig.Slice
  control : Zig.Slice
  deriving Repr, Inhabited, DecidableEq

structure Io_File_Flags where
  nonblocking : Bool
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_File_Flags :=
  Zig.Enc.record 1 1 (fun (v : Io_File_Flags) => (v.nonblocking)) (fun t => ({ nonblocking := t } : Io_File_Flags)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Bool)))

structure Io_File where
  handle : BitVec 32
  flags : Io_File_Flags
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_File :=
  Zig.Enc.record 8 4 (fun (v : Io_File) => (v.handle, v.flags)) (fun t => ({ handle := t.1, flags := t.2 } : Io_File)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (Io_File_Flags))))

structure Io_Operation_FileWriteStreaming where
  file : Io_File
  header : Zig.Slice
  data : Zig.Slice
  splat : BitVec 64
  deriving Repr, Inhabited, DecidableEq

structure Io_Operation_FileReadStreaming where
  file : Io_File
  data : Zig.Slice
  deriving Repr, Inhabited, DecidableEq

structure Io_Operation_DeviceIoControl__struct_1 where
  file : Io_File
  code : BitVec 32
  arg : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

inductive Io_Operation where
  | file_read_streaming (v : Io_Operation_FileReadStreaming)
  | file_write_streaming (v : Io_Operation_FileWriteStreaming)
  | device_io_control (v : Io_Operation_DeviceIoControl__struct_1)
  | net_receive (v : Io_Operation_NetReceive)
  | net_send (v : Io_Operation_NetSend)
  | net_read (v : Io_Operation_NetRead)
  | net_write (v : Io_Operation_NetWrite)
  | undef_file_read_streaming (v : Io_Operation_FileReadStreaming) (written : List String)
  | undef_file_write_streaming (v : Io_Operation_FileWriteStreaming) (written : List String)
  | undef_device_io_control (v : Io_Operation_DeviceIoControl__struct_1) (written : List String)
  | undef_net_receive (v : Io_Operation_NetReceive) (written : List String)
  | undef_net_send (v : Io_Operation_NetSend) (written : List String)
  | undef_net_read (v : Io_Operation_NetRead) (written : List String)
  | undef_net_write (v : Io_Operation_NetWrite) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def Io_Operation.tag : Io_Operation → Io_OperationTag
  | .file_read_streaming _ => .file_read_streaming
  | .undef_file_read_streaming _ _ => .file_read_streaming
  | .file_write_streaming _ => .file_write_streaming
  | .undef_file_write_streaming _ _ => .file_write_streaming
  | .device_io_control _ => .device_io_control
  | .undef_device_io_control _ _ => .device_io_control
  | .net_receive _ => .net_receive
  | .undef_net_receive _ _ => .net_receive
  | .net_send _ => .net_send
  | .undef_net_send _ _ => .net_send
  | .net_read _ => .net_read
  | .undef_net_read _ _ => .net_read
  | .net_write _ => .net_write
  | .undef_net_write _ _ => .net_write

def Io_Operation.get_file_read_streaming : Io_Operation → Zig.Result (Io_Operation_FileReadStreaming)
  | .file_read_streaming v => pure v
  | .undef_file_read_streaming _ _ => throw .unspecified
  | _ => throw .illegal

def Io_Operation.modify_file_read_streaming (g : Io_Operation_FileReadStreaming → Io_Operation_FileReadStreaming) : Io_Operation → Io_Operation
  | .file_read_streaming v => .file_read_streaming (g v)
  | .undef_file_read_streaming v w => .undef_file_read_streaming (g v) w
  | _ => .undef_file_read_streaming (g default) []

def Io_Operation.setTag_file_read_streaming : Io_Operation → Io_Operation
  | .file_read_streaming v => .file_read_streaming v
  | .undef_file_read_streaming v w => .undef_file_read_streaming v w
  | _ => .undef_file_read_streaming default []

def Io_Operation.set_file_read_streaming (v : Io_Operation_FileReadStreaming) (_ : Io_Operation) : Io_Operation := .file_read_streaming v

def Io_Operation.setField_file_read_streaming (k : String) (g : Io_Operation_FileReadStreaming → Io_Operation_FileReadStreaming) : Io_Operation → Io_Operation
  | .file_read_streaming v => .file_read_streaming (g v)
  | .undef_file_read_streaming v w => if ["file", "data"].all (k :: w).contains then .file_read_streaming (g v) else .undef_file_read_streaming (g v) (k :: w)
  | _ => if ["file", "data"].all ([k]).contains then .file_read_streaming (g default) else .undef_file_read_streaming (g default) ([k])

def Io_Operation.get_file_write_streaming : Io_Operation → Zig.Result (Io_Operation_FileWriteStreaming)
  | .file_write_streaming v => pure v
  | .undef_file_write_streaming _ _ => throw .unspecified
  | _ => throw .illegal

def Io_Operation.modify_file_write_streaming (g : Io_Operation_FileWriteStreaming → Io_Operation_FileWriteStreaming) : Io_Operation → Io_Operation
  | .file_write_streaming v => .file_write_streaming (g v)
  | .undef_file_write_streaming v w => .undef_file_write_streaming (g v) w
  | _ => .undef_file_write_streaming (g default) []

def Io_Operation.setTag_file_write_streaming : Io_Operation → Io_Operation
  | .file_write_streaming v => .file_write_streaming v
  | .undef_file_write_streaming v w => .undef_file_write_streaming v w
  | _ => .undef_file_write_streaming default []

def Io_Operation.set_file_write_streaming (v : Io_Operation_FileWriteStreaming) (_ : Io_Operation) : Io_Operation := .file_write_streaming v

def Io_Operation.setField_file_write_streaming (k : String) (g : Io_Operation_FileWriteStreaming → Io_Operation_FileWriteStreaming) : Io_Operation → Io_Operation
  | .file_write_streaming v => .file_write_streaming (g v)
  | .undef_file_write_streaming v w => if ["file", "header", "data", "splat"].all (k :: w).contains then .file_write_streaming (g v) else .undef_file_write_streaming (g v) (k :: w)
  | _ => if ["file", "header", "data", "splat"].all ([k]).contains then .file_write_streaming (g default) else .undef_file_write_streaming (g default) ([k])

def Io_Operation.get_device_io_control : Io_Operation → Zig.Result (Io_Operation_DeviceIoControl__struct_1)
  | .device_io_control v => pure v
  | .undef_device_io_control _ _ => throw .unspecified
  | _ => throw .illegal

def Io_Operation.modify_device_io_control (g : Io_Operation_DeviceIoControl__struct_1 → Io_Operation_DeviceIoControl__struct_1) : Io_Operation → Io_Operation
  | .device_io_control v => .device_io_control (g v)
  | .undef_device_io_control v w => .undef_device_io_control (g v) w
  | _ => .undef_device_io_control (g default) []

def Io_Operation.setTag_device_io_control : Io_Operation → Io_Operation
  | .device_io_control v => .device_io_control v
  | .undef_device_io_control v w => .undef_device_io_control v w
  | _ => .undef_device_io_control default []

def Io_Operation.set_device_io_control (v : Io_Operation_DeviceIoControl__struct_1) (_ : Io_Operation) : Io_Operation := .device_io_control v

def Io_Operation.setField_device_io_control (k : String) (g : Io_Operation_DeviceIoControl__struct_1 → Io_Operation_DeviceIoControl__struct_1) : Io_Operation → Io_Operation
  | .device_io_control v => .device_io_control (g v)
  | .undef_device_io_control v w => if ["file", "code", "arg"].all (k :: w).contains then .device_io_control (g v) else .undef_device_io_control (g v) (k :: w)
  | _ => if ["file", "code", "arg"].all ([k]).contains then .device_io_control (g default) else .undef_device_io_control (g default) ([k])

def Io_Operation.get_net_receive : Io_Operation → Zig.Result (Io_Operation_NetReceive)
  | .net_receive v => pure v
  | .undef_net_receive _ _ => throw .unspecified
  | _ => throw .illegal

def Io_Operation.modify_net_receive (g : Io_Operation_NetReceive → Io_Operation_NetReceive) : Io_Operation → Io_Operation
  | .net_receive v => .net_receive (g v)
  | .undef_net_receive v w => .undef_net_receive (g v) w
  | _ => .undef_net_receive (g default) []

def Io_Operation.setTag_net_receive : Io_Operation → Io_Operation
  | .net_receive v => .net_receive v
  | .undef_net_receive v w => .undef_net_receive v w
  | _ => .undef_net_receive default []

def Io_Operation.set_net_receive (v : Io_Operation_NetReceive) (_ : Io_Operation) : Io_Operation := .net_receive v

def Io_Operation.setField_net_receive (k : String) (g : Io_Operation_NetReceive → Io_Operation_NetReceive) : Io_Operation → Io_Operation
  | .net_receive v => .net_receive (g v)
  | .undef_net_receive v w => if ["socket_handle", "message_buffer", "data_buffer", "flags"].all (k :: w).contains then .net_receive (g v) else .undef_net_receive (g v) (k :: w)
  | _ => if ["socket_handle", "message_buffer", "data_buffer", "flags"].all ([k]).contains then .net_receive (g default) else .undef_net_receive (g default) ([k])

def Io_Operation.get_net_send : Io_Operation → Zig.Result (Io_Operation_NetSend)
  | .net_send v => pure v
  | .undef_net_send _ _ => throw .unspecified
  | _ => throw .illegal

def Io_Operation.modify_net_send (g : Io_Operation_NetSend → Io_Operation_NetSend) : Io_Operation → Io_Operation
  | .net_send v => .net_send (g v)
  | .undef_net_send v w => .undef_net_send (g v) w
  | _ => .undef_net_send (g default) []

def Io_Operation.setTag_net_send : Io_Operation → Io_Operation
  | .net_send v => .net_send v
  | .undef_net_send v w => .undef_net_send v w
  | _ => .undef_net_send default []

def Io_Operation.set_net_send (v : Io_Operation_NetSend) (_ : Io_Operation) : Io_Operation := .net_send v

def Io_Operation.setField_net_send (k : String) (g : Io_Operation_NetSend → Io_Operation_NetSend) : Io_Operation → Io_Operation
  | .net_send v => .net_send (g v)
  | .undef_net_send v w => if ["socket_handle", "messages", "flags"].all (k :: w).contains then .net_send (g v) else .undef_net_send (g v) (k :: w)
  | _ => if ["socket_handle", "messages", "flags"].all ([k]).contains then .net_send (g default) else .undef_net_send (g default) ([k])

def Io_Operation.get_net_read : Io_Operation → Zig.Result (Io_Operation_NetRead)
  | .net_read v => pure v
  | .undef_net_read _ _ => throw .unspecified
  | _ => throw .illegal

def Io_Operation.modify_net_read (g : Io_Operation_NetRead → Io_Operation_NetRead) : Io_Operation → Io_Operation
  | .net_read v => .net_read (g v)
  | .undef_net_read v w => .undef_net_read (g v) w
  | _ => .undef_net_read (g default) []

def Io_Operation.setTag_net_read : Io_Operation → Io_Operation
  | .net_read v => .net_read v
  | .undef_net_read v w => .undef_net_read v w
  | _ => .undef_net_read default []

def Io_Operation.set_net_read (v : Io_Operation_NetRead) (_ : Io_Operation) : Io_Operation := .net_read v

def Io_Operation.setField_net_read (k : String) (g : Io_Operation_NetRead → Io_Operation_NetRead) : Io_Operation → Io_Operation
  | .net_read v => .net_read (g v)
  | .undef_net_read v w => if ["socket_handle", "data", "control"].all (k :: w).contains then .net_read (g v) else .undef_net_read (g v) (k :: w)
  | _ => if ["socket_handle", "data", "control"].all ([k]).contains then .net_read (g default) else .undef_net_read (g default) ([k])

def Io_Operation.get_net_write : Io_Operation → Zig.Result (Io_Operation_NetWrite)
  | .net_write v => pure v
  | .undef_net_write _ _ => throw .unspecified
  | _ => throw .illegal

def Io_Operation.modify_net_write (g : Io_Operation_NetWrite → Io_Operation_NetWrite) : Io_Operation → Io_Operation
  | .net_write v => .net_write (g v)
  | .undef_net_write v w => .undef_net_write (g v) w
  | _ => .undef_net_write (g default) []

def Io_Operation.setTag_net_write : Io_Operation → Io_Operation
  | .net_write v => .net_write v
  | .undef_net_write v w => .undef_net_write v w
  | _ => .undef_net_write default []

def Io_Operation.set_net_write (v : Io_Operation_NetWrite) (_ : Io_Operation) : Io_Operation := .net_write v

def Io_Operation.setField_net_write (k : String) (g : Io_Operation_NetWrite → Io_Operation_NetWrite) : Io_Operation → Io_Operation
  | .net_write v => .net_write (g v)
  | .undef_net_write v w => if ["socket_handle", "header", "data", "splat", "control"].all (k :: w).contains then .net_write (g v) else .undef_net_write (g v) (k :: w)
  | _ => if ["socket_handle", "header", "data", "splat", "control"].all ([k]).contains then .net_write (g default) else .undef_net_write (g default) ([k])

structure Io where
  userdata : Option (Zig.Ptr)
  vtable : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io :=
  Zig.Enc.record 16 8 (fun (v : Io) => (v.userdata, v.vtable)) (fun t => ({ userdata := t.1, vtable := t.2 } : Io)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Ptr))))

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["ConcurrencyUnavailable", "Canceled", "InputOutput", "SystemResources", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "Unexpected", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "OutOfMemory", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "WriteFailed", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "ThreadQuotaExceeded", "SizeTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: deadline_budget.tick_vtable
  (Zig.Enc.encode (({ crashHandler := (⟨some 2, 0⟩ : Zig.Ptr), async := (⟨some 3, 0⟩ : Zig.Ptr), concurrent := (⟨some 4, 0⟩ : Zig.Ptr), await := (⟨some 5, 0⟩ : Zig.Ptr), cancel := (⟨some 6, 0⟩ : Zig.Ptr), groupAsync := (⟨some 7, 0⟩ : Zig.Ptr), groupConcurrent := (⟨some 8, 0⟩ : Zig.Ptr), groupAwait := (⟨some 9, 0⟩ : Zig.Ptr), groupCancel := (⟨some 10, 0⟩ : Zig.Ptr), recancel := (⟨some 11, 0⟩ : Zig.Ptr), swapCancelProtection := (⟨some 12, 0⟩ : Zig.Ptr), checkCancel := (⟨some 13, 0⟩ : Zig.Ptr), futexWait := (⟨some 14, 0⟩ : Zig.Ptr), futexWaitUncancelable := (⟨some 15, 0⟩ : Zig.Ptr), futexWake := (⟨some 16, 0⟩ : Zig.Ptr), operate := (⟨some 17, 0⟩ : Zig.Ptr), batchAwaitAsync := (⟨some 18, 0⟩ : Zig.Ptr), batchAwaitConcurrent := (⟨some 19, 0⟩ : Zig.Ptr), batchCancel := (⟨some 20, 0⟩ : Zig.Ptr), dirCreateDir := (⟨some 21, 0⟩ : Zig.Ptr), dirCreateDirPath := (⟨some 22, 0⟩ : Zig.Ptr), dirCreateDirPathOpen := (⟨some 23, 0⟩ : Zig.Ptr), dirOpenDir := (⟨some 24, 0⟩ : Zig.Ptr), dirStat := (⟨some 25, 0⟩ : Zig.Ptr), dirStatFile := (⟨some 26, 0⟩ : Zig.Ptr), dirAccess := (⟨some 27, 0⟩ : Zig.Ptr), dirCreateFile := (⟨some 28, 0⟩ : Zig.Ptr), dirCreateFileAtomic := (⟨some 29, 0⟩ : Zig.Ptr), dirOpenFile := (⟨some 30, 0⟩ : Zig.Ptr), dirClose := (⟨some 31, 0⟩ : Zig.Ptr), dirRead := (⟨some 32, 0⟩ : Zig.Ptr), dirRealPath := (⟨some 33, 0⟩ : Zig.Ptr), dirRealPathFile := (⟨some 34, 0⟩ : Zig.Ptr), dirDeleteFile := (⟨some 35, 0⟩ : Zig.Ptr), dirDeleteDir := (⟨some 36, 0⟩ : Zig.Ptr), dirRename := (⟨some 37, 0⟩ : Zig.Ptr), dirRenamePreserve := (⟨some 38, 0⟩ : Zig.Ptr), dirSymLink := (⟨some 39, 0⟩ : Zig.Ptr), dirReadLink := (⟨some 40, 0⟩ : Zig.Ptr), dirSetOwner := (⟨some 41, 0⟩ : Zig.Ptr), dirSetFileOwner := (⟨some 42, 0⟩ : Zig.Ptr), dirSetPermissions := (⟨some 43, 0⟩ : Zig.Ptr), dirSetFilePermissions := (⟨some 44, 0⟩ : Zig.Ptr), dirSetTimestamps := (⟨some 45, 0⟩ : Zig.Ptr), dirHardLink := (⟨some 46, 0⟩ : Zig.Ptr), fileStat := (⟨some 47, 0⟩ : Zig.Ptr), fileLength := (⟨some 48, 0⟩ : Zig.Ptr), fileClose := (⟨some 49, 0⟩ : Zig.Ptr), fileWritePositional := (⟨some 50, 0⟩ : Zig.Ptr), fileWriteFileStreaming := (⟨some 51, 0⟩ : Zig.Ptr), fileWriteFilePositional := (⟨some 52, 0⟩ : Zig.Ptr), fileReadPositional := (⟨some 53, 0⟩ : Zig.Ptr), fileSeekBy := (⟨some 54, 0⟩ : Zig.Ptr), fileSeekTo := (⟨some 55, 0⟩ : Zig.Ptr), fileSync := (⟨some 56, 0⟩ : Zig.Ptr), fileIsTty := (⟨some 57, 0⟩ : Zig.Ptr), fileEnableAnsiEscapeCodes := (⟨some 58, 0⟩ : Zig.Ptr), fileSupportsAnsiEscapeCodes := (⟨some 59, 0⟩ : Zig.Ptr), fileSetLength := (⟨some 60, 0⟩ : Zig.Ptr), fileSetOwner := (⟨some 61, 0⟩ : Zig.Ptr), fileSetPermissions := (⟨some 62, 0⟩ : Zig.Ptr), fileSetTimestamps := (⟨some 63, 0⟩ : Zig.Ptr), fileLock := (⟨some 64, 0⟩ : Zig.Ptr), fileTryLock := (⟨some 65, 0⟩ : Zig.Ptr), fileUnlock := (⟨some 66, 0⟩ : Zig.Ptr), fileDowngradeLock := (⟨some 67, 0⟩ : Zig.Ptr), fileRealPath := (⟨some 68, 0⟩ : Zig.Ptr), fileHardLink := (⟨some 69, 0⟩ : Zig.Ptr), fileMemoryMapCreate := (⟨some 70, 0⟩ : Zig.Ptr), fileMemoryMapDestroy := (⟨some 71, 0⟩ : Zig.Ptr), fileMemoryMapSetLength := (⟨some 72, 0⟩ : Zig.Ptr), fileMemoryMapRead := (⟨some 73, 0⟩ : Zig.Ptr), fileMemoryMapWrite := (⟨some 74, 0⟩ : Zig.Ptr), processExecutableOpen := (⟨some 75, 0⟩ : Zig.Ptr), processExecutablePath := (⟨some 76, 0⟩ : Zig.Ptr), lockStderr := (⟨some 77, 0⟩ : Zig.Ptr), tryLockStderr := (⟨some 78, 0⟩ : Zig.Ptr), unlockStderr := (⟨some 79, 0⟩ : Zig.Ptr), processCurrentPath := (⟨some 80, 0⟩ : Zig.Ptr), processSetCurrentDir := (⟨some 81, 0⟩ : Zig.Ptr), processSetCurrentPath := (⟨some 82, 0⟩ : Zig.Ptr), processReplace := (⟨some 83, 0⟩ : Zig.Ptr), processSpawn := (⟨some 84, 0⟩ : Zig.Ptr), childWait := (⟨some 85, 0⟩ : Zig.Ptr), childKill := (⟨some 86, 0⟩ : Zig.Ptr), progressParentFile := (⟨some 87, 0⟩ : Zig.Ptr), inheritParentDir := (⟨some 88, 0⟩ : Zig.Ptr), inheritParentFile := (⟨some 89, 0⟩ : Zig.Ptr), now := (⟨some 90, 0⟩ : Zig.Ptr), clockResolution := (⟨some 91, 0⟩ : Zig.Ptr), sleep := (⟨some 92, 0⟩ : Zig.Ptr), random := (⟨some 93, 0⟩ : Zig.Ptr), randomSecure := (⟨some 94, 0⟩ : Zig.Ptr), netListenIp := (⟨some 95, 0⟩ : Zig.Ptr), netAccept := (⟨some 96, 0⟩ : Zig.Ptr), netBindIp := (⟨some 97, 0⟩ : Zig.Ptr), netConnectIp := (⟨some 98, 0⟩ : Zig.Ptr), netListenUnix := (⟨some 99, 0⟩ : Zig.Ptr), netConnectUnix := (⟨some 100, 0⟩ : Zig.Ptr), netSocketCreatePair := (⟨some 101, 0⟩ : Zig.Ptr), netWriteFile := (⟨some 102, 0⟩ : Zig.Ptr), netClose := (⟨some 103, 0⟩ : Zig.Ptr), netShutdown := (⟨some 104, 0⟩ : Zig.Ptr), netInterfaceNameResolve := (⟨some 105, 0⟩ : Zig.Ptr), netInterfaceName := (⟨some 106, 0⟩ : Zig.Ptr), netLookup := (⟨some 107, 0⟩ : Zig.Ptr) } : Io_VTable) : Io_VTable), 8, .constGlobal),
  -- 1: deadline_budget.countStep
  (#[.undef], 1, .constGlobal),
  -- 2: Io.noCrashHandler
  (#[.undef], 1, .constGlobal),
  -- 3: Io.noAsync
  (#[.undef], 1, .constGlobal),
  -- 4: Io.failingConcurrent
  (#[.undef], 1, .constGlobal),
  -- 5: Io.unreachableAwait
  (#[.undef], 1, .constGlobal),
  -- 6: Io.unreachableCancel
  (#[.undef], 1, .constGlobal),
  -- 7: Io.noGroupAsync
  (#[.undef], 1, .constGlobal),
  -- 8: Io.failingGroupConcurrent
  (#[.undef], 1, .constGlobal),
  -- 9: Io.unreachableGroupAwait
  (#[.undef], 1, .constGlobal),
  -- 10: Io.unreachableGroupCancel
  (#[.undef], 1, .constGlobal),
  -- 11: Io.unreachableRecancel
  (#[.undef], 1, .constGlobal),
  -- 12: Io.unreachableSwapCancelProtection
  (#[.undef], 1, .constGlobal),
  -- 13: Io.unreachableCheckCancel
  (#[.undef], 1, .constGlobal),
  -- 14: Io.noFutexWait
  (#[.undef], 1, .constGlobal),
  -- 15: Io.noFutexWaitUncancelable
  (#[.undef], 1, .constGlobal),
  -- 16: Io.noFutexWake
  (#[.undef], 1, .constGlobal),
  -- 17: Io.failingOperate
  (#[.undef], 1, .constGlobal),
  -- 18: Io.unreachableBatchAwaitAsync
  (#[.undef], 1, .constGlobal),
  -- 19: Io.unreachableBatchAwaitConcurrent
  (#[.undef], 1, .constGlobal),
  -- 20: Io.unreachableBatchCancel
  (#[.undef], 1, .constGlobal),
  -- 21: Io.failingDirCreateDir
  (#[.undef], 1, .constGlobal),
  -- 22: Io.failingDirCreateDirPath
  (#[.undef], 1, .constGlobal),
  -- 23: Io.failingDirCreateDirPathOpen
  (#[.undef], 1, .constGlobal),
  -- 24: Io.failingDirOpenDir
  (#[.undef], 1, .constGlobal),
  -- 25: Io.failingDirStat
  (#[.undef], 1, .constGlobal),
  -- 26: Io.failingDirStatFile
  (#[.undef], 1, .constGlobal),
  -- 27: Io.failingDirAccess
  (#[.undef], 1, .constGlobal),
  -- 28: Io.failingDirCreateFile
  (#[.undef], 1, .constGlobal),
  -- 29: Io.failingDirCreateFileAtomic
  (#[.undef], 1, .constGlobal),
  -- 30: Io.failingDirOpenFile
  (#[.undef], 1, .constGlobal),
  -- 31: Io.unreachableDirClose
  (#[.undef], 1, .constGlobal),
  -- 32: Io.noDirRead
  (#[.undef], 1, .constGlobal),
  -- 33: Io.failingDirRealPath
  (#[.undef], 1, .constGlobal),
  -- 34: Io.failingDirRealPathFile
  (#[.undef], 1, .constGlobal),
  -- 35: Io.failingDirDeleteFile
  (#[.undef], 1, .constGlobal),
  -- 36: Io.failingDirDeleteDir
  (#[.undef], 1, .constGlobal),
  -- 37: Io.failingDirRename
  (#[.undef], 1, .constGlobal),
  -- 38: Io.failingDirRenamePreserve
  (#[.undef], 1, .constGlobal),
  -- 39: Io.failingDirSymLink
  (#[.undef], 1, .constGlobal),
  -- 40: Io.failingDirReadLink
  (#[.undef], 1, .constGlobal),
  -- 41: Io.failingDirSetOwner
  (#[.undef], 1, .constGlobal),
  -- 42: Io.failingDirSetFileOwner
  (#[.undef], 1, .constGlobal),
  -- 43: Io.failingDirSetPermissions
  (#[.undef], 1, .constGlobal),
  -- 44: Io.failingDirSetFilePermissions
  (#[.undef], 1, .constGlobal),
  -- 45: Io.noDirSetTimestamps
  (#[.undef], 1, .constGlobal),
  -- 46: Io.failingDirHardLink
  (#[.undef], 1, .constGlobal),
  -- 47: Io.failingFileStat
  (#[.undef], 1, .constGlobal),
  -- 48: Io.failingFileLength
  (#[.undef], 1, .constGlobal),
  -- 49: Io.unreachableFileClose
  (#[.undef], 1, .constGlobal),
  -- 50: Io.failingFileWritePositional
  (#[.undef], 1, .constGlobal),
  -- 51: Io.noFileWriteFileStreaming
  (#[.undef], 1, .constGlobal),
  -- 52: Io.noFileWriteFilePositional
  (#[.undef], 1, .constGlobal),
  -- 53: Io.failingFileReadPositional
  (#[.undef], 1, .constGlobal),
  -- 54: Io.failingFileSeekBy
  (#[.undef], 1, .constGlobal),
  -- 55: Io.failingFileSeekTo
  (#[.undef], 1, .constGlobal),
  -- 56: Io.failingFileSync
  (#[.undef], 1, .constGlobal),
  -- 57: Io.unreachableFileIsTty
  (#[.undef], 1, .constGlobal),
  -- 58: Io.unreachableFileEnableAnsiEscapeCodes
  (#[.undef], 1, .constGlobal),
  -- 59: Io.unreachableFileSupportsAnsiEscapeCodes
  (#[.undef], 1, .constGlobal),
  -- 60: Io.failingFileSetLength
  (#[.undef], 1, .constGlobal),
  -- 61: Io.failingFileSetOwner
  (#[.undef], 1, .constGlobal),
  -- 62: Io.failingFileSetPermissions
  (#[.undef], 1, .constGlobal),
  -- 63: Io.noFileSetTimestamps
  (#[.undef], 1, .constGlobal),
  -- 64: Io.failingFileLock
  (#[.undef], 1, .constGlobal),
  -- 65: Io.failingFileTryLock
  (#[.undef], 1, .constGlobal),
  -- 66: Io.unreachableFileUnlock
  (#[.undef], 1, .constGlobal),
  -- 67: Io.failingFileDowngradeLock
  (#[.undef], 1, .constGlobal),
  -- 68: Io.failingFileRealPath
  (#[.undef], 1, .constGlobal),
  -- 69: Io.failingFileHardLink
  (#[.undef], 1, .constGlobal),
  -- 70: Io.failingFileMemoryMapCreate
  (#[.undef], 1, .constGlobal),
  -- 71: Io.unreachableFileMemoryMapDestroy
  (#[.undef], 1, .constGlobal),
  -- 72: Io.unreachableFileMemoryMapSetLength
  (#[.undef], 1, .constGlobal),
  -- 73: Io.unreachableFileMemoryMapRead
  (#[.undef], 1, .constGlobal),
  -- 74: Io.unreachableFileMemoryMapWrite
  (#[.undef], 1, .constGlobal),
  -- 75: Io.failingProcessExecutableOpen
  (#[.undef], 1, .constGlobal),
  -- 76: Io.failingProcessExecutablePath
  (#[.undef], 1, .constGlobal),
  -- 77: Io.unreachableLockStderr
  (#[.undef], 1, .constGlobal),
  -- 78: Io.noTryLockStderr
  (#[.undef], 1, .constGlobal),
  -- 79: Io.unreachableUnlockStderr
  (#[.undef], 1, .constGlobal),
  -- 80: Io.failingProcessCurrentPath
  (#[.undef], 1, .constGlobal),
  -- 81: Io.failingProcessSetCurrentDir
  (#[.undef], 1, .constGlobal),
  -- 82: Io.failingProcessSetCurrentPath
  (#[.undef], 1, .constGlobal),
  -- 83: Io.failingProcessReplace
  (#[.undef], 1, .constGlobal),
  -- 84: Io.failingProcessSpawn
  (#[.undef], 1, .constGlobal),
  -- 85: Io.unreachableChildWait
  (#[.undef], 1, .constGlobal),
  -- 86: Io.unreachableChildKill
  (#[.undef], 1, .constGlobal),
  -- 87: Io.failingProgressParentFile
  (#[.undef], 1, .constGlobal),
  -- 88: Io.failingInheritParentDir
  (#[.undef], 1, .constGlobal),
  -- 89: Io.failingInheritParentFile
  (#[.undef], 1, .constGlobal),
  -- 90: deadline_budget.tickNow
  (#[.undef], 1, .constGlobal),
  -- 91: Io.failingClockResolution
  (#[.undef], 1, .constGlobal),
  -- 92: Io.noSleep
  (#[.undef], 1, .constGlobal),
  -- 93: Io.noRandom
  (#[.undef], 1, .constGlobal),
  -- 94: Io.failingRandomSecure
  (#[.undef], 1, .constGlobal),
  -- 95: Io.failingNetListenIp
  (#[.undef], 1, .constGlobal),
  -- 96: Io.failingNetAccept
  (#[.undef], 1, .constGlobal),
  -- 97: Io.failingNetBindIp
  (#[.undef], 1, .constGlobal),
  -- 98: Io.failingNetConnectIp
  (#[.undef], 1, .constGlobal),
  -- 99: Io.failingNetListenUnix
  (#[.undef], 1, .constGlobal),
  -- 100: Io.failingNetConnectUnix
  (#[.undef], 1, .constGlobal),
  -- 101: Io.failingNetSocketCreatePair
  (#[.undef], 1, .constGlobal),
  -- 102: Io.failingNetWriteFile
  (#[.undef], 1, .constGlobal),
  -- 103: Io.unreachableNetClose
  (#[.undef], 1, .constGlobal),
  -- 104: Io.failingNetShutdown
  (#[.undef], 1, .constGlobal),
  -- 105: Io.failingNetInterfaceNameResolve
  (#[.undef], 1, .constGlobal),
  -- 106: Io.unreachableNetInterfaceName
  (#[.undef], 1, .constGlobal),
  -- 107: Io.failingNetLookup
  (#[.undef], 1, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program. -/
inductive Tgt where

/-- The environment's implementations of the open interfaces (`docs/interfaces.md`,
premise EXT-05): `call<i> f args` runs the environment's function at `f`, a pointer that is no
function of the program. -/
class Ext where
  /-- `fn (?*anyopaque, Io.Clock) Io.Timestamp` -/
  call0 : Zig.Ptr → (Option (Zig.Ptr)) → (Io_Clock) → Zig.ConcM Tgt (Io_Timestamp)
  /-- `fn (?*anyopaque) bool` -/
  call1 : Zig.Ptr → (Option (Zig.Ptr)) → Zig.ConcM Tgt (Bool)

/-- The closed program's environment: no function besides the program's. -/
@[reducible] def Ext.closed : Ext where
  call0 _ _ _ := throw .illegal
  call1 _ _ := throw .illegal

structure tickNowLocals where
  local21 : Io_Timestamp
  deriving Inhabited

inductive tickNowExit where
  | ret (v : Io_Timestamp)
  | br3
  | br12

def tickNow (p0 : Option (Zig.Ptr)) (p1 : Io_Clock) : Zig.MemM (Io_Timestamp) := do
  let e ← ((do
    let i2 ← Zig.callR (Zig.optPtrIsSome p0)
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw (.site tickNowLocals 6 .panic))) : Zig.MM tickNowLocals tickNowExit) with
    | .br3 => (do
      let i8 ← Zig.optPayload p0
      let i9 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i8)))
      let i10 ← pure (i9 &&& (3 : BitVec 64))
      let i11 ← pure (i10 == (0 : BitVec 64))
      match ← ((do
        if i11 then (do
          pure .br12)
        else (do
          throw (.site tickNowLocals 15 .panic))) : Zig.MM tickNowLocals tickNowExit) with
      | .br12 => (do
        let i17 ← Zig.callM (Zig.checkAlign 4 i8 >>= fun _ => pure i8)
        let i18 ← Zig.load (BitVec 32) 4 i17
        let i19 ← pure (Zig.addSat false i18 (1 : BitVec 32))
        let _i20 ← Zig.store (α := BitVec 32) 4 i17 i19
        let i23 ← Zig.load (BitVec 32) 4 i17
        let i24 ← Zig.intCast false true 96 i23 (safe := false)
        let _i25 ← modify (fun s => { s with local21 := { s.local21 with nanoseconds := i24 } })
        pure (.ret (← get).local21))
      | e => pure e)
    | e => pure e) : Zig.MM tickNowLocals tickNowExit).run' (default : tickNowLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] tickNow

structure Io_Clock_nowLocals where
  deriving Inhabited

inductive Io_Clock_nowExit where
  | ret (v : Io_Timestamp)

def Io_Clock_now [Ext] (p0 : Io_Clock) (p1 : Io) : Zig.ConcM Tgt (Io_Timestamp) := do
  let e ← ((do
    let i2 ← pure ((p1).vtable)
    let i3 ← Zig.callMC (Zig.ptrProject i2 (·.add 704))
    let i4 ← Zig.load (Zig.Ptr) 8 i3
    let i5 ← pure ((p1).userdata)
    let i6 ← (if i4 == (⟨some 90, 0⟩ : Zig.Ptr) then Zig.callMC (tickNow i5 p0) else Zig.callC (Zig.extCall (Ext.call0 i4 i5 p0)))
    pure (.ret i6)) : Zig.CM Tgt Io_Clock_nowLocals Io_Clock_nowExit).run' (default : Io_Clock_nowLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Clock_now

structure Io_Timestamp_addDurationLocals where
  local2 : Io_Timestamp
  deriving Inhabited

inductive Io_Timestamp_addDurationExit where
  | ret (v : Io_Timestamp)

def Io_Timestamp_addDuration (p0 : Io_Timestamp) (p1 : Io_Duration) : Zig.Result (Io_Timestamp) := do
  let e ← ((do
    let i4 ← pure ((p0).nanoseconds)
    let i5 ← pure ((p1).nanoseconds)
    let i6 ← Zig.add true i4 i5
    let _i7 ← modify (fun s => { s with local2 := { s.local2 with nanoseconds := i6 } })
    pure (.ret (← get).local2)) : Zig.M Io_Timestamp_addDurationLocals Io_Timestamp_addDurationExit).run' (default : Io_Timestamp_addDurationLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Timestamp_addDuration

structure Io_failingOperateLocals where
  local2 : Zig.Ptr
  deriving Inhabited

inductive Io_failingOperateExit where
  | ret (v : Except Zig.ErrName (Io_Operation_Result__union_1))
  | br4

def Io_failingOperate (p0 : Option (Zig.Ptr)) (p1 : Io_Operation) : Zig.MemM (Except Zig.ErrName (Io_Operation_Result__union_1)) := do
  let s2 ← Zig.allocStack 48 8
  let e ← ((do
    let i2 ← pure (← get).local2
    let i3 ← pure (Io_Operation.tag p1)
    match ← ((do
      match i3 with
      | .file_read_streaming => (do
        let i8 ← Zig.errSetOk (Io_Operation_Result__union_1) 8 i2
        let _i9 ← Zig.store (α := Io_OperationTag) 1 (i8.add 32) Io_OperationTag.file_read_streaming
        let i10 ← pure i8
        let _i11 ← (letI : Zig.Enc (Except Zig.ErrName (BitVec 64)) := Zig.errorUnionEnc (⟨#["AccessDenied", "ConnectionResetByPeer", "EndOfStream", "InputOutput", "IsDir", "LockViolation", "NotOpenForReading", "SocketUnconnected", "SystemResources", "Unexpected", "WouldBlock"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 64))); Zig.store (α := Except Zig.ErrName (BitVec 64)) 8 i10 (.error "InputOutput" : Except Zig.ErrName (BitVec 64)))
        pure .br4)
      | .file_write_streaming => (do
        let i13 ← Zig.errSetOk (Io_Operation_Result__union_1) 8 i2
        let _i14 ← Zig.store (α := Io_OperationTag) 1 (i13.add 32) Io_OperationTag.file_write_streaming
        let i15 ← pure i13
        let _i16 ← (letI : Zig.Enc (Except Zig.ErrName (BitVec 64)) := Zig.errorUnionEnc (⟨#["AccessDenied", "BrokenPipe", "DeviceBusy", "DiskQuota", "FileBusy", "FileTooBig", "InputOutput", "LockViolation", "NoDevice", "NoSpaceLeft", "NotOpenForWriting", "PermissionDenied", "SystemResources", "Unexpected", "WouldBlock"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 64))); Zig.store (α := Except Zig.ErrName (BitVec 64)) 8 i15 (.error "InputOutput" : Except Zig.ErrName (BitVec 64)))
        pure .br4)
      | .device_io_control => (do
        throw (.site Io_failingOperateLocals 18 .unreachable))
      | .net_receive => (do
        let i20 ← Zig.errSetOk (Io_Operation_Result__union_1) 8 i2
        let _i21 ← Zig.store (α := Io_OperationTag) 1 (i20.add 32) Io_OperationTag.net_receive
        let i22 ← pure i20
        let i23 ← pure i22
        let _i24 ← (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEnc (⟨#["Canceled", "ConnectionResetByPeer", "ConnectionTimedOut", "MessageOversize", "NetworkDown", "PortUnreachable", "ProcessFdQuotaExceeded", "SocketUnconnected", "SystemFdQuotaExceeded", "SystemResources", "Unexpected"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.store (α := Option (Zig.ErrName)) 2 i23 (some "NetworkDown"))
        let i25 ← Zig.callM (Zig.ptrProject i22 (·.add 8))
        let _i26 ← Zig.store (α := BitVec 64) 8 i25 (0 : BitVec 64)
        pure .br4)
      | .net_send => (do
        let i28 ← Zig.errSetOk (Io_Operation_Result__union_1) 8 i2
        let _i29 ← Zig.store (α := Io_OperationTag) 1 (i28.add 32) Io_OperationTag.net_send
        let i30 ← pure i28
        let i31 ← pure i30
        let _i32 ← (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEnc (⟨#["AccessDenied", "AddressFamilyUnsupported", "Canceled", "ConnectionRefused", "ConnectionResetByPeer", "ConnectionTimedOut", "FastOpenAlreadyInProgress", "HostUnreachable", "MessageOversize", "NetworkDown", "NetworkUnreachable", "SocketUnconnected", "SystemResources", "Unexpected"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.store (α := Option (Zig.ErrName)) 2 i31 (some "NetworkDown"))
        let i33 ← Zig.callM (Zig.ptrProject i30 (·.add 8))
        let _i34 ← Zig.store (α := BitVec 64) 8 i33 (0 : BitVec 64)
        pure .br4)
      | .net_read => (do
        let i36 ← Zig.errSetOk (Io_Operation_Result__union_1) 8 i2
        let _i37 ← Zig.store (α := Io_OperationTag) 1 (i36.add 32) Io_OperationTag.net_read
        let i38 ← pure i36
        let _i39 ← (letI : Zig.Enc (Except Zig.ErrName (Io_net_Stream_ReadResult)) := Zig.errorUnionEnc (⟨#["AccessDenied", "ConnectionResetByPeer", "ConnectionTimedOut", "NetworkDown", "SocketUnconnected", "SystemResources", "Unexpected"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Io_net_Stream_ReadResult))); Zig.store (α := Except Zig.ErrName (Io_net_Stream_ReadResult)) 8 i38 (.error "NetworkDown" : Except Zig.ErrName (Io_net_Stream_ReadResult)))
        pure .br4)
      | .net_write => (do
        let i41 ← Zig.errSetOk (Io_Operation_Result__union_1) 8 i2
        let _i42 ← Zig.store (α := Io_OperationTag) 1 (i41.add 32) Io_OperationTag.net_write
        let i43 ← pure i41
        let _i44 ← (letI : Zig.Enc (Except Zig.ErrName (BitVec 64)) := Zig.errorUnionEnc (⟨#["AddressFamilyUnsupported", "ConnectionRefused", "ConnectionResetByPeer", "ConnectionTimedOut", "FastOpenAlreadyInProgress", "HostUnreachable", "NetworkDown", "NetworkUnreachable", "SocketNotBound", "SocketUnconnected", "SystemResources", "Unexpected"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 64))); Zig.store (α := Except Zig.ErrName (BitVec 64)) 8 i43 (.error "NetworkDown" : Except Zig.ErrName (BitVec 64)))
        pure .br4)) : Zig.MM Io_failingOperateLocals Io_failingOperateExit) with
    | .br4 => (do
      let _i46 ← Zig.loadDiscardBytes 48 8 i2
      pure (.ret (← (letI : Zig.Enc (Except Zig.ErrName (Io_Operation_Result__union_1)) := Zig.errorUnionEnc (⟨#["Canceled"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Io_Operation_Result__union_1))); Zig.load (Except Zig.ErrName (Io_Operation_Result__union_1)) 8 i2))))
    | e => pure e) : Zig.MM Io_failingOperateLocals Io_failingOperateExit).run' { (default : Io_failingOperateLocals) with local2 := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_failingOperate

structure debug_assertLocals where
  deriving Inhabited

inductive debug_assertExit where
  | ret
  | br1

def debug_assert (p0 : Bool) : Zig.Result (Unit) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (!p0)
      if i2 then (do
        throw (.site debug_assertLocals 4 .unreachable))
      else (do
        pure .br1)) : Zig.M debug_assertLocals debug_assertExit) with
    | .br1 => (do
      pure .ret)
    | e => pure e) : Zig.M debug_assertLocals debug_assertExit).run' (default : debug_assertLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] debug_assert

structure Io_noFutexWaitLocals where
  deriving Inhabited

inductive Io_noFutexWaitExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br6 (v : Bool)

def Io_noFutexWait (p0 : Option (Zig.Ptr)) (p1 : Zig.Ptr) (p2 : BitVec 32) (p3 : Io_Timeout) : Zig.MemM (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i4 ← Zig.load (BitVec 32) 4 p1
    let i5 ← pure (i4 == p2)
    match ← ((do
      if i5 then (do
        pure (.br6 true))
      else (do
        let i9 ← pure (Io_Timeout.tag p3)
        let i10 ← pure (i9 != Io_TimeoutTag.none)
        pure (.br6 i10))) : Zig.MM Io_noFutexWaitLocals Io_noFutexWaitExit) with
    | .br6 v6 => (do
      let _i12 ← Zig.callR (debug_assert v6)
      pure (.ret (.ok () : Except Zig.ErrName (Unit))))
    | e => pure e) : Zig.MM Io_noFutexWaitLocals Io_noFutexWaitExit).run' (default : Io_noFutexWaitLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_noFutexWait

structure Io_noFutexWaitUncancelableLocals where
  deriving Inhabited

inductive Io_noFutexWaitUncancelableExit where
  | ret

def Io_noFutexWaitUncancelable (p0 : Option (Zig.Ptr)) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← Zig.load (BitVec 32) 4 p1
    let i4 ← pure (i3 == p2)
    let _i5 ← Zig.callR (debug_assert i4)
    pure .ret) : Zig.MM Io_noFutexWaitUncancelableLocals Io_noFutexWaitUncancelableExit).run' (default : Io_noFutexWaitUncancelableLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_noFutexWaitUncancelable

structure Io_noFutexWakeLocals where
  deriving Inhabited

inductive Io_noFutexWakeExit where
  | ret

def Io_noFutexWake (p0 : Option (Zig.Ptr)) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    pure .ret) : Zig.MM Io_noFutexWakeLocals Io_noFutexWakeExit).run' (default : Io_noFutexWakeLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_noFutexWake

structure Io_noRandomLocals where
  deriving Inhabited

inductive Io_noRandomExit where
  | ret

def Io_noRandom (p0 : Option (Zig.Ptr)) (p1 : Zig.Slice) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← pure p1.len
    let _i3 ← Zig.callM (Zig.memset (α := BitVec 8) 1 p1.ptr p1.len (some (0 : BitVec 8)))
    pure .ret) : Zig.MM Io_noRandomLocals Io_noRandomExit).run' (default : Io_noRandomLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_noRandom

structure Io_unreachableFileCloseLocals where
  deriving Inhabited

inductive Io_unreachableFileCloseExit where
  | ret

def Io_unreachableFileClose (p0 : Option (Zig.Ptr)) (p1 : Zig.Slice) : Zig.MemM (Unit) := do
  let e ← ((do
    throw (.site Io_unreachableFileCloseLocals 2 .unreachable)) : Zig.MM Io_unreachableFileCloseLocals Io_unreachableFileCloseExit).run' (default : Io_unreachableFileCloseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_unreachableFileClose

structure countStepLocals where
  deriving Inhabited

inductive countStepExit where
  | ret (v : Bool)
  | br2
  | br11
  | br17

def countStep (p0 : Option (Zig.Ptr)) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.callR (Zig.optPtrIsSome p0)
    match ← ((do
      if i1 then (do
        pure .br2)
      else (do
        throw (.site countStepLocals 5 .panic))) : Zig.MM countStepLocals countStepExit) with
    | .br2 => (do
      let i7 ← Zig.optPayload p0
      let i8 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i7)))
      let i9 ← pure (i8 &&& (3 : BitVec 64))
      let i10 ← pure (i9 == (0 : BitVec 64))
      match ← ((do
        if i10 then (do
          pure .br11)
        else (do
          throw (.site countStepLocals 14 .panic))) : Zig.MM countStepLocals countStepExit) with
      | .br11 => (do
        let i16 ← Zig.callM (Zig.checkAlign 4 i7 >>= fun _ => pure i7)
        match ← ((do
          let i18 ← Zig.load (BitVec 32) 4 i16
          let i19 ← pure (i18 == (0 : BitVec 32))
          if i19 then (do
            pure (.ret true))
          else (do
            pure .br17)) : Zig.MM countStepLocals countStepExit) with
        | .br17 => (do
          let i23 ← Zig.load (BitVec 32) 4 i16
          let i24 ← Zig.sub false i23 (1 : BitVec 32)
          let _i25 ← Zig.store (α := BitVec 32) 4 i16 i24
          pure (.ret false))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM countStepLocals countStepExit).run' (default : countStepLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] countStep

structure solveUntilLocals where
  i : BitVec 32
  deriving Inhabited

inductive solveUntilExit where
  | ret (v : Verdict)
  | br14
  | br21
  | br12
  | br8
  | br6
  | rep7

def solveUntil.again7 : solveUntilExit → Bool
  | .rep7 => true
  | _ => false

def solveUntil.loop7 [Ext] (p0 : Io) (p1 : Solver) (p2 : Io_Timestamp) (p3 : BitVec 32) : Zig.CM Tgt solveUntilLocals solveUntilExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i9 ← pure ((← get).i)
    let i10 ← pure (Zig.lt false i9 p3)
    if i10 then (do
      match ← ((do
        let i13 ← Zig.callC (Io_Clock_now Io_Clock.awake p0)
        match ← ((do
          let i15 ← pure ((i13).nanoseconds)
          let i16 ← pure ((p2).nanoseconds)
          let i17 ← pure (Zig.ge true i15 i16)
          if i17 then (do
            pure (.ret Verdict.expired))
          else (do
            pure .br14)) : Zig.CM Tgt solveUntilLocals solveUntilExit) with
        | .br14 => (do
          match ← ((do
            let i22 ← pure ((p1).step)
            let i23 ← pure ((p1).ctx)
            let i24 ← (if i22 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callMC (countStep i23) else Zig.callC (Zig.extCall (Ext.call1 i22 i23)))
            if i24 then (do
              pure (.ret Verdict.solved))
            else (do
              pure .br21)) : Zig.CM Tgt solveUntilLocals solveUntilExit) with
          | .br21 => (do
            pure .br12)
          | e => pure e)
        | e => pure e) : Zig.CM Tgt solveUntilLocals solveUntilExit) with
      | .br12 => (do
        let i29 ← pure ((← get).i)
        let i30 ← Zig.add false i29 (1 : BitVec 32)
        let _i31 ← modify (fun s => { s with i := i30 })
        pure .br8)
      | e => pure e)
    else (do
      pure .br6)) : Zig.CM Tgt solveUntilLocals solveUntilExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def solveUntil [Ext] (p0 : Io) (p1 : Solver) (p2 : Io_Timestamp) (p3 : BitVec 32) : Zig.ConcM Tgt (Verdict) := do
  let e ← ((do
    let _i5 ← modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (solveUntil.loop7 p0 p1 p2 p3) solveUntil.again7) : Zig.CM Tgt solveUntilLocals solveUntilExit) with
    | .br6 => (do
      pure (.ret Verdict.capped))
    | e => pure e) : Zig.CM Tgt solveUntilLocals solveUntilExit).run' (default : solveUntilLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] solveUntil.loop7 solveUntil

structure solveWithinLocals where
  deriving Inhabited

inductive solveWithinExit where
  | ret (v : Verdict)

def solveWithin [Ext] (p0 : Io) (p1 : Solver) (p2 : Io_Duration) (p3 : BitVec 32) : Zig.ConcM Tgt (Verdict) := do
  let e ← ((do
    let i4 ← Zig.callC (Io_Clock_now Io_Clock.awake p0)
    let i5 ← Zig.callRC (Io_Timestamp_addDuration i4 p2)
    let i6 ← Zig.callC (solveUntil p0 p1 i5 p3)
    pure (.ret i6)) : Zig.CM Tgt solveWithinLocals solveWithinExit).run' (default : solveWithinLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] solveWithin

structure countWithinLocals where
  local4 : Io
  deriving Inhabited

inductive countWithinExit where
  | ret (v : Verdict)

def countWithin [Ext] (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 32) (p3 : BitVec 32) : Zig.ConcM Tgt (Verdict) := do
  let e ← ((do
    let i6 ← pure (p0)
    let i7 ← pure (some i6)
    let _i8 ← modify (fun s => { s with local4 := { s.local4 with userdata := i7 } })
    let _i10 ← modify (fun s => { s with local4 := { s.local4 with vtable := (⟨some 0, 0⟩ : Zig.Ptr) } })
    let i12 ← pure ((← get).local4)
    let i13 ← pure (p1)
    let i14 ← pure (some i13)
    let i15 ← pure { ctx := i14, step := (⟨some 1, 0⟩ : Zig.Ptr) : Solver }
    let i16 ← Zig.intCast false true 96 p2 (safe := false)
    let i17 ← pure { nanoseconds := i16 : Io_Duration }
    let i18 ← Zig.callC (solveWithin i12 i15 i17 p3)
    pure (.ret i18)) : Zig.CM Tgt countWithinLocals countWithinExit).run' (default : countWithinLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] countWithin

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Ext] : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end DeadlineBudget