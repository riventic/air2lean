-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","io_model":"translated","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (?*anyopaque, Io.Operation) error{Canceled}!Io.Operation.Result__union_1"},{"field":"call1","type":"fn (?*anyopaque, []const Io.File) void"}],"interfaces":[{"contract":"Zig.randomFillPre","interface":"std.Io","premise":"EXT-05","struct":"Io.VTable"}]}
import ZigLean


namespace IoOpen.IoFile

structure Halted where
  calls : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Halted :=
  Zig.Enc.record 8 8 (fun (v : Halted) => (v.calls)) (fun t => ({ calls := t } : Halted)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 64)))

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
def errorTable : Array Zig.ErrName := #["Canceled", "InputOutput", "SystemResources", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "Unexpected", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "ConcurrencyUnavailable", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "OutOfMemory", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "WriteFailed", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "ThreadQuotaExceeded", "SizeTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: iofile.Halted.vtable
  (Zig.Enc.encode (({ crashHandler := (⟨some 1, 0⟩ : Zig.Ptr), async := (⟨some 2, 0⟩ : Zig.Ptr), concurrent := (⟨some 3, 0⟩ : Zig.Ptr), await := (⟨some 4, 0⟩ : Zig.Ptr), cancel := (⟨some 5, 0⟩ : Zig.Ptr), groupAsync := (⟨some 6, 0⟩ : Zig.Ptr), groupConcurrent := (⟨some 7, 0⟩ : Zig.Ptr), groupAwait := (⟨some 8, 0⟩ : Zig.Ptr), groupCancel := (⟨some 9, 0⟩ : Zig.Ptr), recancel := (⟨some 10, 0⟩ : Zig.Ptr), swapCancelProtection := (⟨some 11, 0⟩ : Zig.Ptr), checkCancel := (⟨some 12, 0⟩ : Zig.Ptr), futexWait := (⟨some 13, 0⟩ : Zig.Ptr), futexWaitUncancelable := (⟨some 14, 0⟩ : Zig.Ptr), futexWake := (⟨some 15, 0⟩ : Zig.Ptr), operate := (⟨some 16, 0⟩ : Zig.Ptr), batchAwaitAsync := (⟨some 17, 0⟩ : Zig.Ptr), batchAwaitConcurrent := (⟨some 18, 0⟩ : Zig.Ptr), batchCancel := (⟨some 19, 0⟩ : Zig.Ptr), dirCreateDir := (⟨some 20, 0⟩ : Zig.Ptr), dirCreateDirPath := (⟨some 21, 0⟩ : Zig.Ptr), dirCreateDirPathOpen := (⟨some 22, 0⟩ : Zig.Ptr), dirOpenDir := (⟨some 23, 0⟩ : Zig.Ptr), dirStat := (⟨some 24, 0⟩ : Zig.Ptr), dirStatFile := (⟨some 25, 0⟩ : Zig.Ptr), dirAccess := (⟨some 26, 0⟩ : Zig.Ptr), dirCreateFile := (⟨some 27, 0⟩ : Zig.Ptr), dirCreateFileAtomic := (⟨some 28, 0⟩ : Zig.Ptr), dirOpenFile := (⟨some 29, 0⟩ : Zig.Ptr), dirClose := (⟨some 30, 0⟩ : Zig.Ptr), dirRead := (⟨some 31, 0⟩ : Zig.Ptr), dirRealPath := (⟨some 32, 0⟩ : Zig.Ptr), dirRealPathFile := (⟨some 33, 0⟩ : Zig.Ptr), dirDeleteFile := (⟨some 34, 0⟩ : Zig.Ptr), dirDeleteDir := (⟨some 35, 0⟩ : Zig.Ptr), dirRename := (⟨some 36, 0⟩ : Zig.Ptr), dirRenamePreserve := (⟨some 37, 0⟩ : Zig.Ptr), dirSymLink := (⟨some 38, 0⟩ : Zig.Ptr), dirReadLink := (⟨some 39, 0⟩ : Zig.Ptr), dirSetOwner := (⟨some 40, 0⟩ : Zig.Ptr), dirSetFileOwner := (⟨some 41, 0⟩ : Zig.Ptr), dirSetPermissions := (⟨some 42, 0⟩ : Zig.Ptr), dirSetFilePermissions := (⟨some 43, 0⟩ : Zig.Ptr), dirSetTimestamps := (⟨some 44, 0⟩ : Zig.Ptr), dirHardLink := (⟨some 45, 0⟩ : Zig.Ptr), fileStat := (⟨some 46, 0⟩ : Zig.Ptr), fileLength := (⟨some 47, 0⟩ : Zig.Ptr), fileClose := (⟨some 48, 0⟩ : Zig.Ptr), fileWritePositional := (⟨some 49, 0⟩ : Zig.Ptr), fileWriteFileStreaming := (⟨some 50, 0⟩ : Zig.Ptr), fileWriteFilePositional := (⟨some 51, 0⟩ : Zig.Ptr), fileReadPositional := (⟨some 52, 0⟩ : Zig.Ptr), fileSeekBy := (⟨some 53, 0⟩ : Zig.Ptr), fileSeekTo := (⟨some 54, 0⟩ : Zig.Ptr), fileSync := (⟨some 55, 0⟩ : Zig.Ptr), fileIsTty := (⟨some 56, 0⟩ : Zig.Ptr), fileEnableAnsiEscapeCodes := (⟨some 57, 0⟩ : Zig.Ptr), fileSupportsAnsiEscapeCodes := (⟨some 58, 0⟩ : Zig.Ptr), fileSetLength := (⟨some 59, 0⟩ : Zig.Ptr), fileSetOwner := (⟨some 60, 0⟩ : Zig.Ptr), fileSetPermissions := (⟨some 61, 0⟩ : Zig.Ptr), fileSetTimestamps := (⟨some 62, 0⟩ : Zig.Ptr), fileLock := (⟨some 63, 0⟩ : Zig.Ptr), fileTryLock := (⟨some 64, 0⟩ : Zig.Ptr), fileUnlock := (⟨some 65, 0⟩ : Zig.Ptr), fileDowngradeLock := (⟨some 66, 0⟩ : Zig.Ptr), fileRealPath := (⟨some 67, 0⟩ : Zig.Ptr), fileHardLink := (⟨some 68, 0⟩ : Zig.Ptr), fileMemoryMapCreate := (⟨some 69, 0⟩ : Zig.Ptr), fileMemoryMapDestroy := (⟨some 70, 0⟩ : Zig.Ptr), fileMemoryMapSetLength := (⟨some 71, 0⟩ : Zig.Ptr), fileMemoryMapRead := (⟨some 72, 0⟩ : Zig.Ptr), fileMemoryMapWrite := (⟨some 73, 0⟩ : Zig.Ptr), processExecutableOpen := (⟨some 74, 0⟩ : Zig.Ptr), processExecutablePath := (⟨some 75, 0⟩ : Zig.Ptr), lockStderr := (⟨some 76, 0⟩ : Zig.Ptr), tryLockStderr := (⟨some 77, 0⟩ : Zig.Ptr), unlockStderr := (⟨some 78, 0⟩ : Zig.Ptr), processCurrentPath := (⟨some 79, 0⟩ : Zig.Ptr), processSetCurrentDir := (⟨some 80, 0⟩ : Zig.Ptr), processSetCurrentPath := (⟨some 81, 0⟩ : Zig.Ptr), processReplace := (⟨some 82, 0⟩ : Zig.Ptr), processSpawn := (⟨some 83, 0⟩ : Zig.Ptr), childWait := (⟨some 84, 0⟩ : Zig.Ptr), childKill := (⟨some 85, 0⟩ : Zig.Ptr), progressParentFile := (⟨some 86, 0⟩ : Zig.Ptr), inheritParentDir := (⟨some 87, 0⟩ : Zig.Ptr), inheritParentFile := (⟨some 88, 0⟩ : Zig.Ptr), now := (⟨some 89, 0⟩ : Zig.Ptr), clockResolution := (⟨some 90, 0⟩ : Zig.Ptr), sleep := (⟨some 91, 0⟩ : Zig.Ptr), random := (⟨some 92, 0⟩ : Zig.Ptr), randomSecure := (⟨some 93, 0⟩ : Zig.Ptr), netListenIp := (⟨some 94, 0⟩ : Zig.Ptr), netAccept := (⟨some 95, 0⟩ : Zig.Ptr), netBindIp := (⟨some 96, 0⟩ : Zig.Ptr), netConnectIp := (⟨some 97, 0⟩ : Zig.Ptr), netListenUnix := (⟨some 98, 0⟩ : Zig.Ptr), netConnectUnix := (⟨some 99, 0⟩ : Zig.Ptr), netSocketCreatePair := (⟨some 100, 0⟩ : Zig.Ptr), netWriteFile := (⟨some 101, 0⟩ : Zig.Ptr), netClose := (⟨some 102, 0⟩ : Zig.Ptr), netShutdown := (⟨some 103, 0⟩ : Zig.Ptr), netInterfaceNameResolve := (⟨some 104, 0⟩ : Zig.Ptr), netInterfaceName := (⟨some 105, 0⟩ : Zig.Ptr), netLookup := (⟨some 106, 0⟩ : Zig.Ptr) } : Io_VTable) : Io_VTable), 8, .constGlobal),
  -- 1: Io.noCrashHandler
  (#[.undef], 1, .constGlobal),
  -- 2: Io.noAsync
  (#[.undef], 1, .constGlobal),
  -- 3: Io.failingConcurrent
  (#[.undef], 1, .constGlobal),
  -- 4: Io.unreachableAwait
  (#[.undef], 1, .constGlobal),
  -- 5: Io.unreachableCancel
  (#[.undef], 1, .constGlobal),
  -- 6: Io.noGroupAsync
  (#[.undef], 1, .constGlobal),
  -- 7: Io.failingGroupConcurrent
  (#[.undef], 1, .constGlobal),
  -- 8: Io.unreachableGroupAwait
  (#[.undef], 1, .constGlobal),
  -- 9: Io.unreachableGroupCancel
  (#[.undef], 1, .constGlobal),
  -- 10: Io.unreachableRecancel
  (#[.undef], 1, .constGlobal),
  -- 11: Io.unreachableSwapCancelProtection
  (#[.undef], 1, .constGlobal),
  -- 12: Io.unreachableCheckCancel
  (#[.undef], 1, .constGlobal),
  -- 13: Io.noFutexWait
  (#[.undef], 1, .constGlobal),
  -- 14: Io.noFutexWaitUncancelable
  (#[.undef], 1, .constGlobal),
  -- 15: Io.noFutexWake
  (#[.undef], 1, .constGlobal),
  -- 16: iofile.Halted.operate
  (#[.undef], 1, .constGlobal),
  -- 17: Io.unreachableBatchAwaitAsync
  (#[.undef], 1, .constGlobal),
  -- 18: Io.unreachableBatchAwaitConcurrent
  (#[.undef], 1, .constGlobal),
  -- 19: Io.unreachableBatchCancel
  (#[.undef], 1, .constGlobal),
  -- 20: Io.failingDirCreateDir
  (#[.undef], 1, .constGlobal),
  -- 21: Io.failingDirCreateDirPath
  (#[.undef], 1, .constGlobal),
  -- 22: Io.failingDirCreateDirPathOpen
  (#[.undef], 1, .constGlobal),
  -- 23: Io.failingDirOpenDir
  (#[.undef], 1, .constGlobal),
  -- 24: Io.failingDirStat
  (#[.undef], 1, .constGlobal),
  -- 25: Io.failingDirStatFile
  (#[.undef], 1, .constGlobal),
  -- 26: Io.failingDirAccess
  (#[.undef], 1, .constGlobal),
  -- 27: Io.failingDirCreateFile
  (#[.undef], 1, .constGlobal),
  -- 28: Io.failingDirCreateFileAtomic
  (#[.undef], 1, .constGlobal),
  -- 29: Io.failingDirOpenFile
  (#[.undef], 1, .constGlobal),
  -- 30: Io.unreachableDirClose
  (#[.undef], 1, .constGlobal),
  -- 31: Io.noDirRead
  (#[.undef], 1, .constGlobal),
  -- 32: Io.failingDirRealPath
  (#[.undef], 1, .constGlobal),
  -- 33: Io.failingDirRealPathFile
  (#[.undef], 1, .constGlobal),
  -- 34: Io.failingDirDeleteFile
  (#[.undef], 1, .constGlobal),
  -- 35: Io.failingDirDeleteDir
  (#[.undef], 1, .constGlobal),
  -- 36: Io.failingDirRename
  (#[.undef], 1, .constGlobal),
  -- 37: Io.failingDirRenamePreserve
  (#[.undef], 1, .constGlobal),
  -- 38: Io.failingDirSymLink
  (#[.undef], 1, .constGlobal),
  -- 39: Io.failingDirReadLink
  (#[.undef], 1, .constGlobal),
  -- 40: Io.failingDirSetOwner
  (#[.undef], 1, .constGlobal),
  -- 41: Io.failingDirSetFileOwner
  (#[.undef], 1, .constGlobal),
  -- 42: Io.failingDirSetPermissions
  (#[.undef], 1, .constGlobal),
  -- 43: Io.failingDirSetFilePermissions
  (#[.undef], 1, .constGlobal),
  -- 44: Io.noDirSetTimestamps
  (#[.undef], 1, .constGlobal),
  -- 45: Io.failingDirHardLink
  (#[.undef], 1, .constGlobal),
  -- 46: Io.failingFileStat
  (#[.undef], 1, .constGlobal),
  -- 47: Io.failingFileLength
  (#[.undef], 1, .constGlobal),
  -- 48: iofile.Halted.fileClose
  (#[.undef], 1, .constGlobal),
  -- 49: Io.failingFileWritePositional
  (#[.undef], 1, .constGlobal),
  -- 50: Io.noFileWriteFileStreaming
  (#[.undef], 1, .constGlobal),
  -- 51: Io.noFileWriteFilePositional
  (#[.undef], 1, .constGlobal),
  -- 52: Io.failingFileReadPositional
  (#[.undef], 1, .constGlobal),
  -- 53: Io.failingFileSeekBy
  (#[.undef], 1, .constGlobal),
  -- 54: Io.failingFileSeekTo
  (#[.undef], 1, .constGlobal),
  -- 55: Io.failingFileSync
  (#[.undef], 1, .constGlobal),
  -- 56: Io.unreachableFileIsTty
  (#[.undef], 1, .constGlobal),
  -- 57: Io.unreachableFileEnableAnsiEscapeCodes
  (#[.undef], 1, .constGlobal),
  -- 58: Io.unreachableFileSupportsAnsiEscapeCodes
  (#[.undef], 1, .constGlobal),
  -- 59: Io.failingFileSetLength
  (#[.undef], 1, .constGlobal),
  -- 60: Io.failingFileSetOwner
  (#[.undef], 1, .constGlobal),
  -- 61: Io.failingFileSetPermissions
  (#[.undef], 1, .constGlobal),
  -- 62: Io.noFileSetTimestamps
  (#[.undef], 1, .constGlobal),
  -- 63: Io.failingFileLock
  (#[.undef], 1, .constGlobal),
  -- 64: Io.failingFileTryLock
  (#[.undef], 1, .constGlobal),
  -- 65: Io.unreachableFileUnlock
  (#[.undef], 1, .constGlobal),
  -- 66: Io.failingFileDowngradeLock
  (#[.undef], 1, .constGlobal),
  -- 67: Io.failingFileRealPath
  (#[.undef], 1, .constGlobal),
  -- 68: Io.failingFileHardLink
  (#[.undef], 1, .constGlobal),
  -- 69: Io.failingFileMemoryMapCreate
  (#[.undef], 1, .constGlobal),
  -- 70: Io.unreachableFileMemoryMapDestroy
  (#[.undef], 1, .constGlobal),
  -- 71: Io.unreachableFileMemoryMapSetLength
  (#[.undef], 1, .constGlobal),
  -- 72: Io.unreachableFileMemoryMapRead
  (#[.undef], 1, .constGlobal),
  -- 73: Io.unreachableFileMemoryMapWrite
  (#[.undef], 1, .constGlobal),
  -- 74: Io.failingProcessExecutableOpen
  (#[.undef], 1, .constGlobal),
  -- 75: Io.failingProcessExecutablePath
  (#[.undef], 1, .constGlobal),
  -- 76: Io.unreachableLockStderr
  (#[.undef], 1, .constGlobal),
  -- 77: Io.noTryLockStderr
  (#[.undef], 1, .constGlobal),
  -- 78: Io.unreachableUnlockStderr
  (#[.undef], 1, .constGlobal),
  -- 79: Io.failingProcessCurrentPath
  (#[.undef], 1, .constGlobal),
  -- 80: Io.failingProcessSetCurrentDir
  (#[.undef], 1, .constGlobal),
  -- 81: Io.failingProcessSetCurrentPath
  (#[.undef], 1, .constGlobal),
  -- 82: Io.failingProcessReplace
  (#[.undef], 1, .constGlobal),
  -- 83: Io.failingProcessSpawn
  (#[.undef], 1, .constGlobal),
  -- 84: Io.unreachableChildWait
  (#[.undef], 1, .constGlobal),
  -- 85: Io.unreachableChildKill
  (#[.undef], 1, .constGlobal),
  -- 86: Io.failingProgressParentFile
  (#[.undef], 1, .constGlobal),
  -- 87: Io.failingInheritParentDir
  (#[.undef], 1, .constGlobal),
  -- 88: Io.failingInheritParentFile
  (#[.undef], 1, .constGlobal),
  -- 89: Io.noNow
  (#[.undef], 1, .constGlobal),
  -- 90: Io.failingClockResolution
  (#[.undef], 1, .constGlobal),
  -- 91: Io.noSleep
  (#[.undef], 1, .constGlobal),
  -- 92: Io.noRandom
  (#[.undef], 1, .constGlobal),
  -- 93: Io.failingRandomSecure
  (#[.undef], 1, .constGlobal),
  -- 94: Io.failingNetListenIp
  (#[.undef], 1, .constGlobal),
  -- 95: Io.failingNetAccept
  (#[.undef], 1, .constGlobal),
  -- 96: Io.failingNetBindIp
  (#[.undef], 1, .constGlobal),
  -- 97: Io.failingNetConnectIp
  (#[.undef], 1, .constGlobal),
  -- 98: Io.failingNetListenUnix
  (#[.undef], 1, .constGlobal),
  -- 99: Io.failingNetConnectUnix
  (#[.undef], 1, .constGlobal),
  -- 100: Io.failingNetSocketCreatePair
  (#[.undef], 1, .constGlobal),
  -- 101: Io.failingNetWriteFile
  (#[.undef], 1, .constGlobal),
  -- 102: Io.unreachableNetClose
  (#[.undef], 1, .constGlobal),
  -- 103: Io.failingNetShutdown
  (#[.undef], 1, .constGlobal),
  -- 104: Io.failingNetInterfaceNameResolve
  (#[.undef], 1, .constGlobal),
  -- 105: Io.unreachableNetInterfaceName
  (#[.undef], 1, .constGlobal),
  -- 106: Io.failingNetLookup
  (#[.undef], 1, .constGlobal),
  -- 107: a constant
  (Zig.Enc.encode ((#v[] : Vector (BitVec 8) 0) : Vector (BitVec 8) 0), 1, .constGlobal),
  -- 108: a constant
  (Zig.Enc.encode ((#v[] : Vector (BitVec 8) 0) : Vector (BitVec 8) 0), 1, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program. -/
inductive Tgt where

/-- The environment's implementations of the open interfaces (`docs/interfaces.md`,
premise EXT-05): `call<i> f args` runs the environment's function at `f`, a pointer that is no
function of the program. -/
class Ext where
  /-- `fn (?*anyopaque, Io.Operation) error{Canceled}!Io.Operation.Result__union_1` -/
  call0 : Zig.Ptr → (Option (Zig.Ptr)) → (Io_Operation) → Zig.ConcM Tgt (Except Zig.ErrName (Io_Operation_Result__union_1))
  /-- `fn (?*anyopaque, []const Io.File) void` -/
  call1 : Zig.Ptr → (Option (Zig.Ptr)) → (Zig.Slice) → Zig.ConcM Tgt (Unit)

/-- The closed program's environment: no function besides the program's. -/
@[reducible] def Ext.closed : Ext where
  call0 _ _ _ := throw .illegal
  call1 _ _ _ := throw .illegal

structure Halted_fileCloseLocals where
  deriving Inhabited

inductive Halted_fileCloseExit where
  | ret

def Halted_fileClose (p0 : Option (Zig.Ptr)) (p1 : Zig.Slice) : Zig.MemM (Unit) := do
  let e ← ((do
    pure .ret) : Zig.MM Halted_fileCloseLocals Halted_fileCloseExit).run' (default : Halted_fileCloseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Halted_fileClose

structure Io_File_closeLocals where
  local2 : Zig.Ptr
  deriving Inhabited

inductive Io_File_closeExit where
  | ret

def Io_File_close [Ext] (p0 : Io_File) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let s2 ← Zig.allocStack 8 4
  let e ← ((do
    let i2 ← pure (← get).local2
    let _i3 ← Zig.store (α := Io_File) 4 i2 p0
    let i4 ← pure (i2)
    let i5 ← pure ((p1).vtable)
    let i6 ← Zig.callMC (Zig.ptrProject i5 (·.add 376))
    let i7 ← Zig.load (Zig.Ptr) 8 i6
    let i8 ← pure ((p1).userdata)
    let i9 ← pure (i4)
    let i10 ← pure i9
    let i11 ← pure (i10)
    let i12 ← pure (⟨i11, (1 : BitVec 64)⟩ : Zig.Slice)
    let _i13 ← (if i7 == (⟨some 48, 0⟩ : Zig.Ptr) then Zig.callMC (Halted_fileClose i8 i12) else Zig.callC (Zig.extCall (Ext.call1 i7 i8 i12)))
    pure .ret) : Zig.CM Tgt Io_File_closeLocals Io_File_closeExit).run' { (default : Io_File_closeLocals) with local2 := s2 }
  Zig.free s2
  match e with
  | .ret => pure ()

attribute [zig_run] Io_File_close

structure Halted_operateLocals where
  deriving Inhabited

inductive Halted_operateExit where
  | ret (v : Except Zig.ErrName (Io_Operation_Result__union_1))
  | br3
  | br12

def Halted_operate (p0 : Option (Zig.Ptr)) (p1 : Io_Operation) : Zig.MemM (Except Zig.ErrName (Io_Operation_Result__union_1)) := do
  let e ← ((do
    let i2 ← Zig.callR (Zig.optPtrIsSome p0)
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw (.site Halted_operateLocals 6 .panic))) : Zig.MM Halted_operateLocals Halted_operateExit) with
    | .br3 => (do
      let i8 ← Zig.optPayload p0
      let i9 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i8)))
      let i10 ← pure (i9 &&& (7 : BitVec 64))
      let i11 ← pure (i10 == (0 : BitVec 64))
      match ← ((do
        if i11 then (do
          pure .br12)
        else (do
          throw (.site Halted_operateLocals 15 .panic))) : Zig.MM Halted_operateLocals Halted_operateExit) with
      | .br12 => (do
        let i17 ← Zig.callM (Zig.checkAlign 8 i8 >>= fun _ => pure i8)
        let i18 ← pure i17
        let i19 ← Zig.load (BitVec 64) 8 i18
        let i20 ← pure (Zig.addWrap i19 (1 : BitVec 64))
        let _i21 ← Zig.store (α := BitVec 64) 8 i18 i20
        pure (.ret (.error "Canceled" : Except Zig.ErrName (Io_Operation_Result__union_1))))
      | e => pure e)
    | e => pure e) : Zig.MM Halted_operateLocals Halted_operateExit).run' (default : Halted_operateLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Halted_operate

structure Io_operateLocals where
  deriving Inhabited

inductive Io_operateExit where
  | ret (v : Except Zig.ErrName (Io_Operation_Result__union_1))

def Io_operate [Ext] (p0 : Io) (p1 : Io_Operation) : Zig.ConcM Tgt (Except Zig.ErrName (Io_Operation_Result__union_1)) := do
  let e ← ((do
    let i2 ← pure ((p0).vtable)
    let i3 ← Zig.callMC (Zig.ptrProject i2 (·.add 120))
    let i4 ← Zig.load (Zig.Ptr) 8 i3
    let i5 ← pure ((p0).userdata)
    let i6 ← (if i4 == (⟨some 16, 0⟩ : Zig.Ptr) then Zig.callMC (Halted_operate i5 p1) else Zig.callC (Zig.extCall (Ext.call0 i4 i5 p1)))
    pure (.ret i6)) : Zig.CM Tgt Io_operateLocals Io_operateExit).run' (default : Io_operateLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_operate

structure Io_File_readStreamingLocals where
  local6 : Zig.Ptr
  deriving Inhabited

inductive Io_File_readStreamingExit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br18

def Io_File_readStreaming [Ext] (p0 : Io_File) (p1 : Io) (p2 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 64)) := do
  let s6 ← Zig.allocStack 48 8
  let e ← ((do
    let i3 ← pure { file := p0, data := p2 : Io_Operation_FileReadStreaming }
    let i4 ← pure (Io_Operation.file_read_streaming i3)
    let i5 ← Zig.callC (Io_operate p1 i4)
    let i6 ← pure (← get).local6
    let _i7 ← (letI : Zig.Enc (Except Zig.ErrName (Io_Operation_Result__union_1)) := Zig.errorUnionEnc (⟨#["Canceled"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Io_Operation_Result__union_1))); Zig.store (α := Except Zig.ErrName (Io_Operation_Result__union_1)) 8 i6 i5)
    let i8 ← pure (i6)
    let _i9 ← Zig.loadDiscardBytes 48 8 i8
    match ← Zig.finiteTryPayloadPtr (⟨#["Canceled"], by decide, by decide⟩ : Zig.ErrorDomain) (Io_Operation_Result__union_1) 8 i8 with
    | .error _ => (do
      let i11 ← Zig.finiteErrCodeAt (⟨#["Canceled"], by decide, by decide⟩ : Zig.ErrorDomain) (Io_Operation_Result__union_1) 8 i8
      let i12 ← pure (i11)
      let i13 ← pure ((.error i12) : Except Zig.ErrName (BitVec 64))
      pure (.ret i13))
    | .ok v10 => (do
      let i15 ← Zig.load (Io_Operation_Result__union_1) 8 v10
      let i16 ← pure (Io_Operation_Result__union_1.tag i15)
      let i17 ← pure (i16 == Io_OperationTag.file_read_streaming)
      match ← ((do
        if i17 then (do
          pure .br18)
        else (do
          throw (.site Io_File_readStreamingLocals 21 .panic))) : Zig.CM Tgt Io_File_readStreamingLocals Io_File_readStreamingExit) with
      | .br18 => (do
        let i23 ← pure v10
        let i24 ← (letI : Zig.Enc (Except Zig.ErrName (BitVec 64)) := Zig.errorUnionEnc (⟨#["AccessDenied", "ConnectionResetByPeer", "EndOfStream", "InputOutput", "IsDir", "LockViolation", "NotOpenForReading", "SocketUnconnected", "SystemResources", "Unexpected", "WouldBlock"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 64))); Zig.load (Except Zig.ErrName (BitVec 64)) 8 i23)
        let i25 ← pure (i24)
        pure (.ret i25))
      | e => pure e)) : Zig.CM Tgt Io_File_readStreamingLocals Io_File_readStreamingExit).run' { (default : Io_File_readStreamingLocals) with local6 := s6 }
  Zig.free s6
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_File_readStreaming

structure Io_File_writeStreamingLocals where
  local8 : Zig.Ptr
  deriving Inhabited

inductive Io_File_writeStreamingExit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br20

def Io_File_writeStreaming [Ext] (p0 : Io_File) (p1 : Io) (p2 : Zig.Slice) (p3 : Zig.Slice) (p4 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 64)) := do
  let s8 ← Zig.allocStack 48 8
  let e ← ((do
    let i5 ← pure { file := p0, header := p2, data := p3, splat := p4 : Io_Operation_FileWriteStreaming }
    let i6 ← pure (Io_Operation.file_write_streaming i5)
    let i7 ← Zig.callC (Io_operate p1 i6)
    let i8 ← pure (← get).local8
    let _i9 ← (letI : Zig.Enc (Except Zig.ErrName (Io_Operation_Result__union_1)) := Zig.errorUnionEnc (⟨#["Canceled"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Io_Operation_Result__union_1))); Zig.store (α := Except Zig.ErrName (Io_Operation_Result__union_1)) 8 i8 i7)
    let i10 ← pure (i8)
    let _i11 ← Zig.loadDiscardBytes 48 8 i10
    match ← Zig.finiteTryPayloadPtr (⟨#["Canceled"], by decide, by decide⟩ : Zig.ErrorDomain) (Io_Operation_Result__union_1) 8 i10 with
    | .error _ => (do
      let i13 ← Zig.finiteErrCodeAt (⟨#["Canceled"], by decide, by decide⟩ : Zig.ErrorDomain) (Io_Operation_Result__union_1) 8 i10
      let i14 ← pure (i13)
      let i15 ← pure ((.error i14) : Except Zig.ErrName (BitVec 64))
      pure (.ret i15))
    | .ok v12 => (do
      let i17 ← Zig.load (Io_Operation_Result__union_1) 8 v12
      let i18 ← pure (Io_Operation_Result__union_1.tag i17)
      let i19 ← pure (i18 == Io_OperationTag.file_write_streaming)
      match ← ((do
        if i19 then (do
          pure .br20)
        else (do
          throw (.site Io_File_writeStreamingLocals 23 .panic))) : Zig.CM Tgt Io_File_writeStreamingLocals Io_File_writeStreamingExit) with
      | .br20 => (do
        let i25 ← pure v12
        let i26 ← (letI : Zig.Enc (Except Zig.ErrName (BitVec 64)) := Zig.errorUnionEnc (⟨#["AccessDenied", "BrokenPipe", "DeviceBusy", "DiskQuota", "FileBusy", "FileTooBig", "InputOutput", "LockViolation", "NoDevice", "NoSpaceLeft", "NotOpenForWriting", "PermissionDenied", "SystemResources", "Unexpected", "WouldBlock"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 64))); Zig.load (Except Zig.ErrName (BitVec 64)) 8 i25)
        let i27 ← pure (i26)
        pure (.ret i27))
      | e => pure e)) : Zig.CM Tgt Io_File_writeStreamingLocals Io_File_writeStreamingExit).run' { (default : Io_File_writeStreamingLocals) with local8 := s8 }
  Zig.free s8
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_File_writeStreaming

structure Io_File_writeStreamingAllLocals where
  index : BitVec 64
  local34 : Zig.Ptr
  deriving Inhabited

inductive Io_File_writeStreamingAllExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br20
  | br28
  | br7
  | br5
  | rep6

def Io_File_writeStreamingAll.again6 : Io_File_writeStreamingAllExit → Bool
  | .rep6 => true
  | _ => false

def Io_File_writeStreamingAll.loop6 [Ext] (p0 : Io_File) (p1 : Io) (p2 : Zig.Slice) : Zig.CM Tgt Io_File_writeStreamingAllLocals Io_File_writeStreamingAllExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i8 ← pure ((← get).index)
    let i9 ← pure p2.len
    let i10 ← pure (i8)
    let i11 ← pure (i9)
    let i12 ← pure (Zig.lt false i10 i11)
    if i12 then (do
      let i14 ← pure ((← get).index)
      let i15 ← pure ((← get).index)
      let i16 ← pure p2.ptr
      let i17 ← Zig.callMC (Zig.ptrProject i16 (·.elem 1 i15))
      let i18 ← pure p2.len
      let i19 ← pure (Zig.le false i15 i18)
      match ← ((do
        if i19 then (do
          pure .br20)
        else (do
          throw (.site Io_File_writeStreamingAllLocals 23 .outOfBounds))) : Zig.CM Tgt Io_File_writeStreamingAllLocals Io_File_writeStreamingAllExit) with
      | .br20 => (do
        let i25 ← Zig.sub false i18 i15 (safe := false)
        let i26 ← pure p2.len
        let i27 ← pure (Zig.le false i18 i26)
        match ← ((do
          if i27 then (do
            pure .br28)
          else (do
            throw (.site Io_File_writeStreamingAllLocals 31 .outOfBounds))) : Zig.CM Tgt Io_File_writeStreamingAllLocals Io_File_writeStreamingAllExit) with
        | .br28 => (do
          let i33 ← Zig.callMC (Zig.checkSliceEnd p2.len i15 i25 0 >>= fun _ => pure (⟨i17, i25⟩ : Zig.Slice))
          let i34 ← pure (← get).local34
          let i35 ← pure i34
          let _i36 ← Zig.store (α := Zig.Slice) 8 i35 i33
          let i37 ← pure (i34)
          let i38 ← pure (⟨i37, (1 : BitVec 64)⟩ : Zig.Slice)
          let i39 ← Zig.callC (Io_File_writeStreaming p0 p1 (⟨(⟨some 107, 0⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) i38 (1 : BitVec 64))
          match i39 with
          | .error _ => (do
            let i41 ← Zig.callRC (Zig.unwrapErr i39)
            let i42 ← pure ((.error i41) : Except Zig.ErrName (Unit))
            pure (.ret i42))
          | .ok v40 => (do
            let i44 ← Zig.add false i14 v40
            let _i45 ← modify (fun s => { s with index := i44 })
            pure .br7))
        | e => pure e)
      | e => pure e)
    else (do
      pure .br5)) : Zig.CM Tgt Io_File_writeStreamingAllLocals Io_File_writeStreamingAllExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def Io_File_writeStreamingAll [Ext] (p0 : Io_File) (p1 : Io) (p2 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let s34 ← Zig.allocStack 16 8
  let e ← ((do
    let _i4 ← modify (fun s => { s with index := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (Io_File_writeStreamingAll.loop6 p0 p1 p2) Io_File_writeStreamingAll.again6) : Zig.CM Tgt Io_File_writeStreamingAllLocals Io_File_writeStreamingAllExit) with
    | .br5 => (do
      pure (.ret (.ok () : Except Zig.ErrName (Unit))))
    | e => pure e) : Zig.CM Tgt Io_File_writeStreamingAllLocals Io_File_writeStreamingAllExit).run' { (default : Io_File_writeStreamingAllLocals) with local34 := s34 }
  Zig.free s34
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_File_writeStreamingAll.loop6 Io_File_writeStreamingAll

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

structure Io_noNowLocals where
  deriving Inhabited

inductive Io_noNowExit where
  | ret (v : Io_Timestamp)

def Io_noNow (p0 : Option (Zig.Ptr)) (p1 : Io_Clock) : Zig.MemM (Io_Timestamp) := do
  let e ← ((do
    pure (.ret ({ nanoseconds := (0 : BitVec 96) } : Io_Timestamp))) : Zig.MM Io_noNowLocals Io_noNowExit).run' (default : Io_noNowLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_noNow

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

structure Halted_ioLocals where
  local1 : Io
  deriving Inhabited

inductive Halted_ioExit where
  | ret (v : Io)

def Halted_io (p0 : Zig.Ptr) : Zig.MemM (Io) := do
  let e ← ((do
    let i3 ← pure (p0)
    let i4 ← pure (some i3)
    let _i5 ← modify (fun s => { s with local1 := { s.local1 with userdata := i4 } })
    let _i7 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 0, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM Halted_ioLocals Halted_ioExit).run' (default : Halted_ioLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Halted_io

structure closeOneLocals where
  deriving Inhabited

inductive closeOneExit where
  | ret
  | br2

def closeOne (p0 : Option (Zig.Ptr)) (p1 : Zig.Slice) : Zig.MemM (Unit) := do
  let e ← ((do
    match ← ((do
      let i3 ← pure p1.len
      let i4 ← pure (i3)
      let i5 ← pure (i4 != (1 : BitVec 64))
      if i5 then (do
        throw (.site closeOneLocals 7 .unreachable))
      else (do
        pure .br2)) : Zig.MM closeOneLocals closeOneExit) with
    | .br2 => (do
      pure .ret)
    | e => pure e) : Zig.MM closeOneLocals closeOneExit).run' (default : closeOneLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] closeOne

structure fetchLocals where
  local3 : Zig.Ptr
  deriving Inhabited

inductive fetchExit where
  | ret (v : Except Zig.ErrName (BitVec 64))

def fetch [Ext] (p0 : Io) (p1 : Io_File) (p2 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 64)) := do
  let s3 ← Zig.allocStack 16 8
  let e ← ((do
    let i3 ← pure (← get).local3
    let i4 ← pure i3
    let _i5 ← Zig.store (α := Zig.Slice) 8 i4 p2
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, (1 : BitVec 64)⟩ : Zig.Slice)
    let i8 ← Zig.callC (Io_File_readStreaming p1 p0 i7)
    let _i9 ← Zig.callC (Io_File_close p1 p0)
    pure (.ret i8)) : Zig.CM Tgt fetchLocals fetchExit).run' { (default : fetchLocals) with local3 := s3 }
  Zig.free s3
  match e with
  | .ret v => pure v

attribute [zig_run] fetch

structure offerLocals where
  local3 : Zig.Ptr
  deriving Inhabited

inductive offerExit where
  | ret (v : Except Zig.ErrName (Io_Operation_Result__union_1))

def offer [Ext] (p0 : Io) (p1 : Io_File) (p2 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (Io_Operation_Result__union_1)) := do
  let s3 ← Zig.allocStack 16 8
  let e ← ((do
    let i3 ← pure (← get).local3
    let i4 ← pure i3
    let _i5 ← Zig.store (α := Zig.Slice) 8 i4 p2
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, (1 : BitVec 64)⟩ : Zig.Slice)
    let i8 ← pure { file := p1, header := (⟨(⟨some 108, 0⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice), data := i7, splat := (1 : BitVec 64) : Io_Operation_FileWriteStreaming }
    let i9 ← pure (Io_Operation.file_write_streaming i8)
    let i10 ← Zig.callC (Io_operate p0 i9)
    let _i11 ← Zig.callC (Io_File_close p1 p0)
    pure (.ret i10)) : Zig.CM Tgt offerLocals offerExit).run' { (default : offerLocals) with local3 := s3 }
  Zig.free s3
  match e with
  | .ret v => pure v

attribute [zig_run] offer

structure offerHaltedLocals where
  deriving Inhabited

inductive offerHaltedExit where
  | ret (v : Except Zig.ErrName (Io_Operation_Result__union_1))

def offerHalted [Ext] (p0 : Zig.Ptr) (p1 : Io_File) (p2 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (Io_Operation_Result__union_1)) := do
  let e ← ((do
    let i3 ← Zig.callMC (Halted_io p0)
    let i4 ← Zig.callC (offer i3 p1 p2)
    pure (.ret i4)) : Zig.CM Tgt offerHaltedLocals offerHaltedExit).run' (default : offerHaltedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] offerHalted

structure saveLocals where
  deriving Inhabited

inductive saveExit where
  | ret (v : Except Zig.ErrName (Unit))

def save [Ext] (p0 : Io) (p1 : Io_File) (p2 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i3 ← Zig.callC (Io_File_writeStreamingAll p1 p0 p2)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let _i6 ← Zig.callC (Io_File_close p1 p0)
      let i7 ← pure ((.error i5) : Except Zig.ErrName (Unit))
      pure (.ret i7))
    | .ok _v4 => (do
      let _i9 ← Zig.callC (Io_File_close p1 p0)
      pure (.ret (.ok () : Except Zig.ErrName (Unit))))) : Zig.CM Tgt saveLocals saveExit).run' (default : saveLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] save

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Ext] : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end IoOpen.IoFile