-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"gnu","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-gnu.2.28","zig_version":"0.14.1"}}
import ZigLean


namespace Threadsync.Gen.V0_14_1.H_6c696e7578

structure os_linux_timespec__struct_1 where
  sec : BitVec 64
  nsec : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc os_linux_timespec__struct_1 :=
  Zig.Enc.record 16 8 (fun (v : os_linux_timespec__struct_1) => (v.sec, v.nsec)) (fun t => ({ sec := t.1, nsec := t.2 } : os_linux_timespec__struct_1)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (BitVec 64))))

structure time_Instant where
  timestamp : os_linux_timespec__struct_1
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc time_Instant :=
  Zig.Enc.record 16 8 (fun (v : time_Instant) => (v.timestamp)) (fun t => ({ timestamp := t } : time_Instant)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (os_linux_timespec__struct_1)))

structure time_Timer where
  started : time_Instant
  previous : time_Instant
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc time_Timer :=
  Zig.Enc.record 32 8 (fun (v : time_Timer) => (v.started, v.previous)) (fun t => ({ started := t.1, previous := t.2 } : time_Timer)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (time_Instant)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (time_Instant))))

structure atomic_Value_usize where
  raw : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_usize :=
  Zig.Enc.record 8 8 (fun (v : atomic_Value_usize) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_usize)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 64)))

structure atomic_Value_u32 where
  raw : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_u32 :=
  Zig.Enc.record 4 4 (fun (v : atomic_Value_u32) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_u32)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 32)))

structure Thread_ResetEvent_FutexImpl where
  state : atomic_Value_u32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Thread_ResetEvent_FutexImpl :=
  Zig.Enc.record 4 4 (fun (v : Thread_ResetEvent_FutexImpl) => (v.state)) (fun t => ({ state := t } : Thread_ResetEvent_FutexImpl)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (atomic_Value_u32)))

structure Thread_ResetEvent where
  impl : Thread_ResetEvent_FutexImpl
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Thread_ResetEvent :=
  Zig.Enc.record 4 4 (fun (v : Thread_ResetEvent) => (v.impl)) (fun t => ({ impl := t } : Thread_ResetEvent)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Thread_ResetEvent_FutexImpl)))

structure Thread_WaitGroup where
  state : atomic_Value_usize
  event : Thread_ResetEvent
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Thread_WaitGroup :=
  Zig.Enc.record 16 8 (fun (v : Thread_WaitGroup) => (v.state, v.event)) (fun t => ({ state := t.1, event := t.2 } : Thread_WaitGroup)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (atomic_Value_usize)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Thread_ResetEvent))))

structure Thread_Mutex_FutexImpl where
  state : atomic_Value_u32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Thread_Mutex_FutexImpl :=
  Zig.Enc.record 4 4 (fun (v : Thread_Mutex_FutexImpl) => (v.state)) (fun t => ({ state := t } : Thread_Mutex_FutexImpl)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (atomic_Value_u32)))

structure Thread_Mutex where
  impl : Thread_Mutex_FutexImpl
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Thread_Mutex :=
  Zig.Enc.record 4 4 (fun (v : Thread_Mutex) => (v.impl)) (fun t => ({ impl := t } : Thread_Mutex)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Thread_Mutex_FutexImpl)))

structure Tally where
  wg : Thread_WaitGroup
  m : Thread_Mutex
  n : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Tally :=
  Zig.Enc.record 24 8 (fun (v : Tally) => (v.wg, v.m, v.n)) (fun t => ({ wg := t.1, m := t.2.1, n := t.2.2 } : Tally)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Thread_WaitGroup)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Thread_Mutex)) (Zig.Enc.Parts.last 20 (inferInstance : Zig.Enc (BitVec 32)))))

structure Counter where
  m : Thread_Mutex
  n : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Counter :=
  Zig.Enc.record 8 4 (fun (v : Counter) => (v.m, v.n)) (fun t => ({ m := t.1, n := t.2 } : Counter)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Thread_Mutex)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (BitVec 32))))

structure Thread_Condition_FutexImpl where
  state : atomic_Value_u32
  epoch : atomic_Value_u32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Thread_Condition_FutexImpl :=
  Zig.Enc.record 8 4 (fun (v : Thread_Condition_FutexImpl) => (v.state, v.epoch)) (fun t => ({ state := t.1, epoch := t.2 } : Thread_Condition_FutexImpl)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (atomic_Value_u32)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (atomic_Value_u32))))

structure Thread_Condition where
  impl : Thread_Condition_FutexImpl
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Thread_Condition :=
  Zig.Enc.record 8 4 (fun (v : Thread_Condition) => (v.impl)) (fun t => ({ impl := t } : Thread_Condition)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Thread_Condition_FutexImpl)))

structure Box where
  m : Thread_Mutex
  c : Thread_Condition
  ready : Bool
  done : Thread_ResetEvent
  v : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Box :=
  Zig.Enc.record 24 4 (fun (v : Box) => (v.m, v.c, v.ready, v.done, v.v)) (fun t => ({ m := t.1, c := t.2.1, ready := t.2.2.1, done := t.2.2.2.1, v := t.2.2.2.2 } : Box)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Thread_Mutex)) (Zig.Enc.Parts.cons 4 (inferInstance : Zig.Enc (Thread_Condition)) (Zig.Enc.Parts.cons 20 (Zig.boolEncLoose) (Zig.Enc.Parts.cons 12 (inferInstance : Zig.Enc (Thread_ResetEvent)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (BitVec 32)))))))

structure os_linux_clockid_t where
  bits : BitVec 32
  deriving Repr, Inhabited, DecidableEq

def os_linux_clockid_t.REALTIME : os_linux_clockid_t := ⟨(0 : BitVec 32)⟩
def os_linux_clockid_t.MONOTONIC : os_linux_clockid_t := ⟨(1 : BitVec 32)⟩
def os_linux_clockid_t.PROCESS_CPUTIME_ID : os_linux_clockid_t := ⟨(2 : BitVec 32)⟩
def os_linux_clockid_t.THREAD_CPUTIME_ID : os_linux_clockid_t := ⟨(3 : BitVec 32)⟩
def os_linux_clockid_t.MONOTONIC_RAW : os_linux_clockid_t := ⟨(4 : BitVec 32)⟩
def os_linux_clockid_t.REALTIME_COARSE : os_linux_clockid_t := ⟨(5 : BitVec 32)⟩
def os_linux_clockid_t.MONOTONIC_COARSE : os_linux_clockid_t := ⟨(6 : BitVec 32)⟩
def os_linux_clockid_t.BOOTTIME : os_linux_clockid_t := ⟨(7 : BitVec 32)⟩
def os_linux_clockid_t.REALTIME_ALARM : os_linux_clockid_t := ⟨(8 : BitVec 32)⟩
def os_linux_clockid_t.BOOTTIME_ALARM : os_linux_clockid_t := ⟨(9 : BitVec 32)⟩

def os_linux_clockid_t.toBits (e : os_linux_clockid_t) : BitVec 32 := e.bits

def os_linux_clockid_t.ofInt? (v : Int) : Option os_linux_clockid_t :=
  if 0 ≤ v ∧ v ≤ 4294967295 then Option.some ⟨BitVec.ofInt 32 v⟩ else Option.none

def os_linux_clockid_t.tags : Zig.TagTree os_linux_clockid_t :=
  (.node (.node (.node (.node .nil 0 .REALTIME .nil) 1 .MONOTONIC .nil) 2 .PROCESS_CPUTIME_ID (.node (.node .nil 3 .THREAD_CPUTIME_ID .nil) 4 .MONOTONIC_RAW .nil)) 5 .REALTIME_COARSE (.node (.node (.node .nil 6 .MONOTONIC_COARSE .nil) 7 .BOOTTIME .nil) 8 .REALTIME_ALARM (.node .nil 9 .BOOTTIME_ALARM .nil)))

def os_linux_clockid_t.isNamed (e : os_linux_clockid_t) : Bool :=
  (Zig.TagTree.find? os_linux_clockid_t.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed os_linux_clockid_t 32 where
  toBits := os_linux_clockid_t.toBits
  ofBits b := ⟨b⟩

structure os_linux_E__enum_1 where
  bits : BitVec 16
  deriving Repr, Inhabited, DecidableEq

def os_linux_E__enum_1.SUCCESS : os_linux_E__enum_1 := ⟨(0 : BitVec 16)⟩
def os_linux_E__enum_1.PERM : os_linux_E__enum_1 := ⟨(1 : BitVec 16)⟩
def os_linux_E__enum_1.NOENT : os_linux_E__enum_1 := ⟨(2 : BitVec 16)⟩
def os_linux_E__enum_1.SRCH : os_linux_E__enum_1 := ⟨(3 : BitVec 16)⟩
def os_linux_E__enum_1.INTR : os_linux_E__enum_1 := ⟨(4 : BitVec 16)⟩
def os_linux_E__enum_1.IO : os_linux_E__enum_1 := ⟨(5 : BitVec 16)⟩
def os_linux_E__enum_1.NXIO : os_linux_E__enum_1 := ⟨(6 : BitVec 16)⟩
def os_linux_E__enum_1.«2BIG» : os_linux_E__enum_1 := ⟨(7 : BitVec 16)⟩
def os_linux_E__enum_1.NOEXEC : os_linux_E__enum_1 := ⟨(8 : BitVec 16)⟩
def os_linux_E__enum_1.BADF : os_linux_E__enum_1 := ⟨(9 : BitVec 16)⟩
def os_linux_E__enum_1.CHILD : os_linux_E__enum_1 := ⟨(10 : BitVec 16)⟩
def os_linux_E__enum_1.AGAIN : os_linux_E__enum_1 := ⟨(11 : BitVec 16)⟩
def os_linux_E__enum_1.NOMEM : os_linux_E__enum_1 := ⟨(12 : BitVec 16)⟩
def os_linux_E__enum_1.ACCES : os_linux_E__enum_1 := ⟨(13 : BitVec 16)⟩
def os_linux_E__enum_1.FAULT : os_linux_E__enum_1 := ⟨(14 : BitVec 16)⟩
def os_linux_E__enum_1.NOTBLK : os_linux_E__enum_1 := ⟨(15 : BitVec 16)⟩
def os_linux_E__enum_1.BUSY : os_linux_E__enum_1 := ⟨(16 : BitVec 16)⟩
def os_linux_E__enum_1.EXIST : os_linux_E__enum_1 := ⟨(17 : BitVec 16)⟩
def os_linux_E__enum_1.XDEV : os_linux_E__enum_1 := ⟨(18 : BitVec 16)⟩
def os_linux_E__enum_1.NODEV : os_linux_E__enum_1 := ⟨(19 : BitVec 16)⟩
def os_linux_E__enum_1.NOTDIR : os_linux_E__enum_1 := ⟨(20 : BitVec 16)⟩
def os_linux_E__enum_1.ISDIR : os_linux_E__enum_1 := ⟨(21 : BitVec 16)⟩
def os_linux_E__enum_1.INVAL : os_linux_E__enum_1 := ⟨(22 : BitVec 16)⟩
def os_linux_E__enum_1.NFILE : os_linux_E__enum_1 := ⟨(23 : BitVec 16)⟩
def os_linux_E__enum_1.MFILE : os_linux_E__enum_1 := ⟨(24 : BitVec 16)⟩
def os_linux_E__enum_1.NOTTY : os_linux_E__enum_1 := ⟨(25 : BitVec 16)⟩
def os_linux_E__enum_1.TXTBSY : os_linux_E__enum_1 := ⟨(26 : BitVec 16)⟩
def os_linux_E__enum_1.FBIG : os_linux_E__enum_1 := ⟨(27 : BitVec 16)⟩
def os_linux_E__enum_1.NOSPC : os_linux_E__enum_1 := ⟨(28 : BitVec 16)⟩
def os_linux_E__enum_1.SPIPE : os_linux_E__enum_1 := ⟨(29 : BitVec 16)⟩
def os_linux_E__enum_1.ROFS : os_linux_E__enum_1 := ⟨(30 : BitVec 16)⟩
def os_linux_E__enum_1.MLINK : os_linux_E__enum_1 := ⟨(31 : BitVec 16)⟩
def os_linux_E__enum_1.PIPE : os_linux_E__enum_1 := ⟨(32 : BitVec 16)⟩
def os_linux_E__enum_1.DOM : os_linux_E__enum_1 := ⟨(33 : BitVec 16)⟩
def os_linux_E__enum_1.RANGE : os_linux_E__enum_1 := ⟨(34 : BitVec 16)⟩
def os_linux_E__enum_1.DEADLK : os_linux_E__enum_1 := ⟨(35 : BitVec 16)⟩
def os_linux_E__enum_1.NAMETOOLONG : os_linux_E__enum_1 := ⟨(36 : BitVec 16)⟩
def os_linux_E__enum_1.NOLCK : os_linux_E__enum_1 := ⟨(37 : BitVec 16)⟩
def os_linux_E__enum_1.NOSYS : os_linux_E__enum_1 := ⟨(38 : BitVec 16)⟩
def os_linux_E__enum_1.NOTEMPTY : os_linux_E__enum_1 := ⟨(39 : BitVec 16)⟩
def os_linux_E__enum_1.LOOP : os_linux_E__enum_1 := ⟨(40 : BitVec 16)⟩
def os_linux_E__enum_1.NOMSG : os_linux_E__enum_1 := ⟨(42 : BitVec 16)⟩
def os_linux_E__enum_1.IDRM : os_linux_E__enum_1 := ⟨(43 : BitVec 16)⟩
def os_linux_E__enum_1.CHRNG : os_linux_E__enum_1 := ⟨(44 : BitVec 16)⟩
def os_linux_E__enum_1.L2NSYNC : os_linux_E__enum_1 := ⟨(45 : BitVec 16)⟩
def os_linux_E__enum_1.L3HLT : os_linux_E__enum_1 := ⟨(46 : BitVec 16)⟩
def os_linux_E__enum_1.L3RST : os_linux_E__enum_1 := ⟨(47 : BitVec 16)⟩
def os_linux_E__enum_1.LNRNG : os_linux_E__enum_1 := ⟨(48 : BitVec 16)⟩
def os_linux_E__enum_1.UNATCH : os_linux_E__enum_1 := ⟨(49 : BitVec 16)⟩
def os_linux_E__enum_1.NOCSI : os_linux_E__enum_1 := ⟨(50 : BitVec 16)⟩
def os_linux_E__enum_1.L2HLT : os_linux_E__enum_1 := ⟨(51 : BitVec 16)⟩
def os_linux_E__enum_1.BADE : os_linux_E__enum_1 := ⟨(52 : BitVec 16)⟩
def os_linux_E__enum_1.BADR : os_linux_E__enum_1 := ⟨(53 : BitVec 16)⟩
def os_linux_E__enum_1.XFULL : os_linux_E__enum_1 := ⟨(54 : BitVec 16)⟩
def os_linux_E__enum_1.NOANO : os_linux_E__enum_1 := ⟨(55 : BitVec 16)⟩
def os_linux_E__enum_1.BADRQC : os_linux_E__enum_1 := ⟨(56 : BitVec 16)⟩
def os_linux_E__enum_1.BADSLT : os_linux_E__enum_1 := ⟨(57 : BitVec 16)⟩
def os_linux_E__enum_1.BFONT : os_linux_E__enum_1 := ⟨(59 : BitVec 16)⟩
def os_linux_E__enum_1.NOSTR : os_linux_E__enum_1 := ⟨(60 : BitVec 16)⟩
def os_linux_E__enum_1.NODATA : os_linux_E__enum_1 := ⟨(61 : BitVec 16)⟩
def os_linux_E__enum_1.TIME : os_linux_E__enum_1 := ⟨(62 : BitVec 16)⟩
def os_linux_E__enum_1.NOSR : os_linux_E__enum_1 := ⟨(63 : BitVec 16)⟩
def os_linux_E__enum_1.NONET : os_linux_E__enum_1 := ⟨(64 : BitVec 16)⟩
def os_linux_E__enum_1.NOPKG : os_linux_E__enum_1 := ⟨(65 : BitVec 16)⟩
def os_linux_E__enum_1.REMOTE : os_linux_E__enum_1 := ⟨(66 : BitVec 16)⟩
def os_linux_E__enum_1.NOLINK : os_linux_E__enum_1 := ⟨(67 : BitVec 16)⟩
def os_linux_E__enum_1.ADV : os_linux_E__enum_1 := ⟨(68 : BitVec 16)⟩
def os_linux_E__enum_1.SRMNT : os_linux_E__enum_1 := ⟨(69 : BitVec 16)⟩
def os_linux_E__enum_1.COMM : os_linux_E__enum_1 := ⟨(70 : BitVec 16)⟩
def os_linux_E__enum_1.PROTO : os_linux_E__enum_1 := ⟨(71 : BitVec 16)⟩
def os_linux_E__enum_1.MULTIHOP : os_linux_E__enum_1 := ⟨(72 : BitVec 16)⟩
def os_linux_E__enum_1.DOTDOT : os_linux_E__enum_1 := ⟨(73 : BitVec 16)⟩
def os_linux_E__enum_1.BADMSG : os_linux_E__enum_1 := ⟨(74 : BitVec 16)⟩
def os_linux_E__enum_1.OVERFLOW : os_linux_E__enum_1 := ⟨(75 : BitVec 16)⟩
def os_linux_E__enum_1.NOTUNIQ : os_linux_E__enum_1 := ⟨(76 : BitVec 16)⟩
def os_linux_E__enum_1.BADFD : os_linux_E__enum_1 := ⟨(77 : BitVec 16)⟩
def os_linux_E__enum_1.REMCHG : os_linux_E__enum_1 := ⟨(78 : BitVec 16)⟩
def os_linux_E__enum_1.LIBACC : os_linux_E__enum_1 := ⟨(79 : BitVec 16)⟩
def os_linux_E__enum_1.LIBBAD : os_linux_E__enum_1 := ⟨(80 : BitVec 16)⟩
def os_linux_E__enum_1.LIBSCN : os_linux_E__enum_1 := ⟨(81 : BitVec 16)⟩
def os_linux_E__enum_1.LIBMAX : os_linux_E__enum_1 := ⟨(82 : BitVec 16)⟩
def os_linux_E__enum_1.LIBEXEC : os_linux_E__enum_1 := ⟨(83 : BitVec 16)⟩
def os_linux_E__enum_1.ILSEQ : os_linux_E__enum_1 := ⟨(84 : BitVec 16)⟩
def os_linux_E__enum_1.RESTART : os_linux_E__enum_1 := ⟨(85 : BitVec 16)⟩
def os_linux_E__enum_1.STRPIPE : os_linux_E__enum_1 := ⟨(86 : BitVec 16)⟩
def os_linux_E__enum_1.USERS : os_linux_E__enum_1 := ⟨(87 : BitVec 16)⟩
def os_linux_E__enum_1.NOTSOCK : os_linux_E__enum_1 := ⟨(88 : BitVec 16)⟩
def os_linux_E__enum_1.DESTADDRREQ : os_linux_E__enum_1 := ⟨(89 : BitVec 16)⟩
def os_linux_E__enum_1.MSGSIZE : os_linux_E__enum_1 := ⟨(90 : BitVec 16)⟩
def os_linux_E__enum_1.PROTOTYPE : os_linux_E__enum_1 := ⟨(91 : BitVec 16)⟩
def os_linux_E__enum_1.NOPROTOOPT : os_linux_E__enum_1 := ⟨(92 : BitVec 16)⟩
def os_linux_E__enum_1.PROTONOSUPPORT : os_linux_E__enum_1 := ⟨(93 : BitVec 16)⟩
def os_linux_E__enum_1.SOCKTNOSUPPORT : os_linux_E__enum_1 := ⟨(94 : BitVec 16)⟩
def os_linux_E__enum_1.OPNOTSUPP : os_linux_E__enum_1 := ⟨(95 : BitVec 16)⟩
def os_linux_E__enum_1.PFNOSUPPORT : os_linux_E__enum_1 := ⟨(96 : BitVec 16)⟩
def os_linux_E__enum_1.AFNOSUPPORT : os_linux_E__enum_1 := ⟨(97 : BitVec 16)⟩
def os_linux_E__enum_1.ADDRINUSE : os_linux_E__enum_1 := ⟨(98 : BitVec 16)⟩
def os_linux_E__enum_1.ADDRNOTAVAIL : os_linux_E__enum_1 := ⟨(99 : BitVec 16)⟩
def os_linux_E__enum_1.NETDOWN : os_linux_E__enum_1 := ⟨(100 : BitVec 16)⟩
def os_linux_E__enum_1.NETUNREACH : os_linux_E__enum_1 := ⟨(101 : BitVec 16)⟩
def os_linux_E__enum_1.NETRESET : os_linux_E__enum_1 := ⟨(102 : BitVec 16)⟩
def os_linux_E__enum_1.CONNABORTED : os_linux_E__enum_1 := ⟨(103 : BitVec 16)⟩
def os_linux_E__enum_1.CONNRESET : os_linux_E__enum_1 := ⟨(104 : BitVec 16)⟩
def os_linux_E__enum_1.NOBUFS : os_linux_E__enum_1 := ⟨(105 : BitVec 16)⟩
def os_linux_E__enum_1.ISCONN : os_linux_E__enum_1 := ⟨(106 : BitVec 16)⟩
def os_linux_E__enum_1.NOTCONN : os_linux_E__enum_1 := ⟨(107 : BitVec 16)⟩
def os_linux_E__enum_1.SHUTDOWN : os_linux_E__enum_1 := ⟨(108 : BitVec 16)⟩
def os_linux_E__enum_1.TOOMANYREFS : os_linux_E__enum_1 := ⟨(109 : BitVec 16)⟩
def os_linux_E__enum_1.TIMEDOUT : os_linux_E__enum_1 := ⟨(110 : BitVec 16)⟩
def os_linux_E__enum_1.CONNREFUSED : os_linux_E__enum_1 := ⟨(111 : BitVec 16)⟩
def os_linux_E__enum_1.HOSTDOWN : os_linux_E__enum_1 := ⟨(112 : BitVec 16)⟩
def os_linux_E__enum_1.HOSTUNREACH : os_linux_E__enum_1 := ⟨(113 : BitVec 16)⟩
def os_linux_E__enum_1.ALREADY : os_linux_E__enum_1 := ⟨(114 : BitVec 16)⟩
def os_linux_E__enum_1.INPROGRESS : os_linux_E__enum_1 := ⟨(115 : BitVec 16)⟩
def os_linux_E__enum_1.STALE : os_linux_E__enum_1 := ⟨(116 : BitVec 16)⟩
def os_linux_E__enum_1.UCLEAN : os_linux_E__enum_1 := ⟨(117 : BitVec 16)⟩
def os_linux_E__enum_1.NOTNAM : os_linux_E__enum_1 := ⟨(118 : BitVec 16)⟩
def os_linux_E__enum_1.NAVAIL : os_linux_E__enum_1 := ⟨(119 : BitVec 16)⟩
def os_linux_E__enum_1.ISNAM : os_linux_E__enum_1 := ⟨(120 : BitVec 16)⟩
def os_linux_E__enum_1.REMOTEIO : os_linux_E__enum_1 := ⟨(121 : BitVec 16)⟩
def os_linux_E__enum_1.DQUOT : os_linux_E__enum_1 := ⟨(122 : BitVec 16)⟩
def os_linux_E__enum_1.NOMEDIUM : os_linux_E__enum_1 := ⟨(123 : BitVec 16)⟩
def os_linux_E__enum_1.MEDIUMTYPE : os_linux_E__enum_1 := ⟨(124 : BitVec 16)⟩
def os_linux_E__enum_1.CANCELED : os_linux_E__enum_1 := ⟨(125 : BitVec 16)⟩
def os_linux_E__enum_1.NOKEY : os_linux_E__enum_1 := ⟨(126 : BitVec 16)⟩
def os_linux_E__enum_1.KEYEXPIRED : os_linux_E__enum_1 := ⟨(127 : BitVec 16)⟩
def os_linux_E__enum_1.KEYREVOKED : os_linux_E__enum_1 := ⟨(128 : BitVec 16)⟩
def os_linux_E__enum_1.KEYREJECTED : os_linux_E__enum_1 := ⟨(129 : BitVec 16)⟩
def os_linux_E__enum_1.OWNERDEAD : os_linux_E__enum_1 := ⟨(130 : BitVec 16)⟩
def os_linux_E__enum_1.NOTRECOVERABLE : os_linux_E__enum_1 := ⟨(131 : BitVec 16)⟩
def os_linux_E__enum_1.RFKILL : os_linux_E__enum_1 := ⟨(132 : BitVec 16)⟩
def os_linux_E__enum_1.HWPOISON : os_linux_E__enum_1 := ⟨(133 : BitVec 16)⟩
def os_linux_E__enum_1.NSRNODATA : os_linux_E__enum_1 := ⟨(160 : BitVec 16)⟩
def os_linux_E__enum_1.NSRFORMERR : os_linux_E__enum_1 := ⟨(161 : BitVec 16)⟩
def os_linux_E__enum_1.NSRSERVFAIL : os_linux_E__enum_1 := ⟨(162 : BitVec 16)⟩
def os_linux_E__enum_1.NSRNOTFOUND : os_linux_E__enum_1 := ⟨(163 : BitVec 16)⟩
def os_linux_E__enum_1.NSRNOTIMP : os_linux_E__enum_1 := ⟨(164 : BitVec 16)⟩
def os_linux_E__enum_1.NSRREFUSED : os_linux_E__enum_1 := ⟨(165 : BitVec 16)⟩
def os_linux_E__enum_1.NSRBADQUERY : os_linux_E__enum_1 := ⟨(166 : BitVec 16)⟩
def os_linux_E__enum_1.NSRBADNAME : os_linux_E__enum_1 := ⟨(167 : BitVec 16)⟩
def os_linux_E__enum_1.NSRBADFAMILY : os_linux_E__enum_1 := ⟨(168 : BitVec 16)⟩
def os_linux_E__enum_1.NSRBADRESP : os_linux_E__enum_1 := ⟨(169 : BitVec 16)⟩
def os_linux_E__enum_1.NSRCONNREFUSED : os_linux_E__enum_1 := ⟨(170 : BitVec 16)⟩
def os_linux_E__enum_1.NSRTIMEOUT : os_linux_E__enum_1 := ⟨(171 : BitVec 16)⟩
def os_linux_E__enum_1.NSROF : os_linux_E__enum_1 := ⟨(172 : BitVec 16)⟩
def os_linux_E__enum_1.NSRFILE : os_linux_E__enum_1 := ⟨(173 : BitVec 16)⟩
def os_linux_E__enum_1.NSRNOMEM : os_linux_E__enum_1 := ⟨(174 : BitVec 16)⟩
def os_linux_E__enum_1.NSRDESTRUCTION : os_linux_E__enum_1 := ⟨(175 : BitVec 16)⟩
def os_linux_E__enum_1.NSRQUERYDOMAINTOOLONG : os_linux_E__enum_1 := ⟨(176 : BitVec 16)⟩
def os_linux_E__enum_1.NSRCNAMELOOP : os_linux_E__enum_1 := ⟨(177 : BitVec 16)⟩

def os_linux_E__enum_1.toBits (e : os_linux_E__enum_1) : BitVec 16 := e.bits

def os_linux_E__enum_1.ofInt? (v : Int) : Option os_linux_E__enum_1 :=
  if 0 ≤ v ∧ v ≤ 65535 then Option.some ⟨BitVec.ofInt 16 v⟩ else Option.none

def os_linux_E__enum_1.tags : Zig.TagTree os_linux_E__enum_1 :=
  (.node (.node (.node (.node (.node (.node (.node (.node .nil 0 .SUCCESS .nil) 1 .PERM .nil) 2 .NOENT (.node .nil 3 .SRCH .nil)) 4 .INTR (.node (.node (.node .nil 5 .IO .nil) 6 .NXIO .nil) 7 .«2BIG» (.node .nil 8 .NOEXEC .nil))) 9 .BADF (.node (.node (.node (.node .nil 10 .CHILD .nil) 11 .AGAIN .nil) 12 .NOMEM (.node .nil 13 .ACCES .nil)) 14 .FAULT (.node (.node .nil 15 .NOTBLK .nil) 16 .BUSY (.node .nil 17 .EXIST .nil)))) 18 .XDEV (.node (.node (.node (.node (.node .nil 19 .NODEV .nil) 20 .NOTDIR .nil) 21 .ISDIR (.node .nil 22 .INVAL .nil)) 23 .NFILE (.node (.node (.node .nil 24 .MFILE .nil) 25 .NOTTY .nil) 26 .TXTBSY (.node .nil 27 .FBIG .nil))) 28 .NOSPC (.node (.node (.node (.node .nil 29 .SPIPE .nil) 30 .ROFS .nil) 31 .MLINK (.node .nil 32 .PIPE .nil)) 33 .DOM (.node (.node .nil 34 .RANGE .nil) 35 .DEADLK (.node .nil 36 .NAMETOOLONG .nil))))) 37 .NOLCK (.node (.node (.node (.node (.node (.node .nil 38 .NOSYS .nil) 39 .NOTEMPTY .nil) 40 .LOOP (.node .nil 42 .NOMSG .nil)) 43 .IDRM (.node (.node (.node .nil 44 .CHRNG .nil) 45 .L2NSYNC .nil) 46 .L3HLT (.node .nil 47 .L3RST .nil))) 48 .LNRNG (.node (.node (.node (.node .nil 49 .UNATCH .nil) 50 .NOCSI .nil) 51 .L2HLT (.node .nil 52 .BADE .nil)) 53 .BADR (.node (.node .nil 54 .XFULL .nil) 55 .NOANO (.node .nil 56 .BADRQC .nil)))) 57 .BADSLT (.node (.node (.node (.node (.node .nil 59 .BFONT .nil) 60 .NOSTR .nil) 61 .NODATA (.node .nil 62 .TIME .nil)) 63 .NOSR (.node (.node (.node .nil 64 .NONET .nil) 65 .NOPKG .nil) 66 .REMOTE (.node .nil 67 .NOLINK .nil))) 68 .ADV (.node (.node (.node (.node .nil 69 .SRMNT .nil) 70 .COMM .nil) 71 .PROTO (.node .nil 72 .MULTIHOP .nil)) 73 .DOTDOT (.node (.node .nil 74 .BADMSG .nil) 75 .OVERFLOW (.node .nil 76 .NOTUNIQ .nil)))))) 77 .BADFD (.node (.node (.node (.node (.node (.node (.node .nil 78 .REMCHG .nil) 79 .LIBACC .nil) 80 .LIBBAD (.node .nil 81 .LIBSCN .nil)) 82 .LIBMAX (.node (.node (.node .nil 83 .LIBEXEC .nil) 84 .ILSEQ .nil) 85 .RESTART (.node .nil 86 .STRPIPE .nil))) 87 .USERS (.node (.node (.node (.node .nil 88 .NOTSOCK .nil) 89 .DESTADDRREQ .nil) 90 .MSGSIZE (.node .nil 91 .PROTOTYPE .nil)) 92 .NOPROTOOPT (.node (.node .nil 93 .PROTONOSUPPORT .nil) 94 .SOCKTNOSUPPORT (.node .nil 95 .OPNOTSUPP .nil)))) 96 .PFNOSUPPORT (.node (.node (.node (.node (.node .nil 97 .AFNOSUPPORT .nil) 98 .ADDRINUSE .nil) 99 .ADDRNOTAVAIL (.node .nil 100 .NETDOWN .nil)) 101 .NETUNREACH (.node (.node (.node .nil 102 .NETRESET .nil) 103 .CONNABORTED .nil) 104 .CONNRESET (.node .nil 105 .NOBUFS .nil))) 106 .ISCONN (.node (.node (.node (.node .nil 107 .NOTCONN .nil) 108 .SHUTDOWN .nil) 109 .TOOMANYREFS (.node .nil 110 .TIMEDOUT .nil)) 111 .CONNREFUSED (.node (.node .nil 112 .HOSTDOWN .nil) 113 .HOSTUNREACH (.node .nil 114 .ALREADY .nil))))) 115 .INPROGRESS (.node (.node (.node (.node (.node (.node .nil 116 .STALE .nil) 117 .UCLEAN .nil) 118 .NOTNAM (.node .nil 119 .NAVAIL .nil)) 120 .ISNAM (.node (.node (.node .nil 121 .REMOTEIO .nil) 122 .DQUOT .nil) 123 .NOMEDIUM (.node .nil 124 .MEDIUMTYPE .nil))) 125 .CANCELED (.node (.node (.node (.node .nil 126 .NOKEY .nil) 127 .KEYEXPIRED .nil) 128 .KEYREVOKED (.node .nil 129 .KEYREJECTED .nil)) 130 .OWNERDEAD (.node (.node .nil 131 .NOTRECOVERABLE .nil) 132 .RFKILL (.node .nil 133 .HWPOISON .nil)))) 160 .NSRNODATA (.node (.node (.node (.node (.node .nil 161 .NSRFORMERR .nil) 162 .NSRSERVFAIL .nil) 163 .NSRNOTFOUND (.node .nil 164 .NSRNOTIMP .nil)) 165 .NSRREFUSED (.node (.node .nil 166 .NSRBADQUERY .nil) 167 .NSRBADNAME (.node .nil 168 .NSRBADFAMILY .nil))) 169 .NSRBADRESP (.node (.node (.node (.node .nil 170 .NSRCONNREFUSED .nil) 171 .NSRTIMEOUT .nil) 172 .NSROF (.node .nil 173 .NSRFILE .nil)) 174 .NSRNOMEM (.node (.node .nil 175 .NSRDESTRUCTION .nil) 176 .NSRQUERYDOMAINTOOLONG (.node .nil 177 .NSRCNAMELOOP .nil)))))))

def os_linux_E__enum_1.isNamed (e : os_linux_E__enum_1) : Bool :=
  (Zig.TagTree.find? os_linux_E__enum_1.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed os_linux_E__enum_1 16 where
  toBits := os_linux_E__enum_1.toBits
  ofBits b := ⟨b⟩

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

inductive math_Order where
  | gt
  | lt
  | eq
  deriving Repr, Inhabited, DecidableEq

def math_Order.toBits : math_Order → BitVec 2
  | .gt => (0 : BitVec 2)
  | .lt => (1 : BitVec 2)
  | .eq => (2 : BitVec 2)

def math_Order.tags : Zig.TagTree math_Order :=
  (.node (.node .nil 0 .gt .nil) 1 .lt (.node .nil 2 .eq .nil))

def math_Order.ofInt? (v : Int) : Option math_Order := Zig.TagTree.find? math_Order.tags v

def math_Order.isNamed (_ : math_Order) : Bool := true

instance : Zig.Packed math_Order 2 where
  toBits := math_Order.toBits
  ofBits b := (math_Order.ofInt? (Zig.val false b)).getD default
  valid b := (math_Order.ofInt? (Zig.val false b)).isSome

structure Thread_SpawnConfig where
  stack_size : BitVec 64
  allocator : Option (mem_Allocator)
  deriving Repr, Inhabited, DecidableEq

structure Thread_Futex_Deadline where
  timeout : Option (BitVec 64)
  started : time_Timer
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Thread_Futex_Deadline :=
  Zig.Enc.record 48 8 (fun (v : Thread_Futex_Deadline) => (v.timeout, v.started)) (fun t => ({ timeout := t.1, started := t.2 } : Thread_Futex_Deadline)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (BitVec 64))) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (time_Timer))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program. -/
inductive Tgt where
  | producer (a : Zig.Ptr)
  | producerAll (a : Zig.Ptr)
  | work (a : Zig.Ptr)
  | task (a : Zig.Ptr)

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

structure math_cast__anon_a53e37896042Locals where
  deriving Inhabited

inductive math_cast__anon_a53e37896042Exit where
  | ret (v : Option (BitVec 32))

def math_cast__anon_a53e37896042 (p0 : BitVec 32) : Zig.Result (Option (BitVec 32)) := do
  let e ← ((do
    let i1 ← pure (Zig.gt false p0 (2147483647 : BitVec 32))
    if i1 then (do
      pure (.ret none))
    else (do
      let i4 ← Zig.intCast false true 32 p0
      let i5 ← pure (some i4)
      pure (.ret i5))) : Zig.M math_cast__anon_a53e37896042Locals math_cast__anon_a53e37896042Exit).run' (default : math_cast__anon_a53e37896042Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_cast__anon_a53e37896042

structure os_linux_errnoFromSyscallLocals where
  deriving Inhabited

inductive os_linux_errnoFromSyscallExit where
  | ret (v : os_linux_E__enum_1)
  | br5 (v : Bool)
  | br2 (v : BitVec 64)

def os_linux_errnoFromSyscall (p0 : BitVec 64) : Zig.Result (os_linux_E__enum_1) := do
  let e ← ((do
    let i1 ← pure (p0)
    match ← ((do
      let i3 ← pure (i1)
      let i4 ← pure (Zig.gt true i3 (-(4096 : BitVec 64)))
      match ← ((do
        if i4 then (do
          let i7 ← pure (i1)
          let i8 ← pure (Zig.lt true i7 (0 : BitVec 64))
          pure (.br5 i8))
        else (do
          pure (.br5 false))) : Zig.M os_linux_errnoFromSyscallLocals os_linux_errnoFromSyscallExit) with
      | .br5 v5 => (do
        if v5 then (do
          let i12 ← Zig.sub true (0 : BitVec 64) i1
          pure (.br2 i12))
        else (do
          pure (.br2 (0 : BitVec 64))))
      | e => pure e) : Zig.M os_linux_errnoFromSyscallLocals os_linux_errnoFromSyscallExit) with
    | .br2 v2 => (do
      let i15 ← Zig.enumOf (os_linux_E__enum_1.ofInt? (Zig.val true v2))
      pure (.ret i15))
    | e => pure e) : Zig.M os_linux_errnoFromSyscallLocals os_linux_errnoFromSyscallExit).run' (default : os_linux_errnoFromSyscallLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] os_linux_errnoFromSyscall

structure Thread_Futex_LinuxImpl_wakeLocals where
  deriving Inhabited

inductive Thread_Futex_LinuxImpl_wakeExit where
  | ret
  | br4 (v : BitVec 32)
  | br13

def Thread_Futex_LinuxImpl_wake (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← pure (i2)
    match ← ((do
      let i5 ← Zig.callRC (math_cast__anon_a53e37896042 p1)
      let i6 ← pure ((i5).isSome)
      if i6 then (do
        let i8 ← Zig.optPayload i5
        pure (.br4 i8))
      else (do
        pure (.br4 (2147483647 : BitVec 32)))) : Zig.CM Tgt Thread_Futex_LinuxImpl_wakeLocals Thread_Futex_LinuxImpl_wakeExit) with
    | .br4 v4 => (do
      let i11 ← Zig.callC (Zig.Os.Linux.futex_3arg i3 (129 : BitVec 32) v4)
      let i12 ← Zig.callRC (os_linux_errnoFromSyscall i11)
      match ← ((do
        if i12 == os_linux_E__enum_1.SUCCESS then (do
          pure .br13)
        else (do
          if i12 == os_linux_E__enum_1.INVAL then (do
            pure .br13)
          else (do
            if i12 == os_linux_E__enum_1.FAULT then (do
              pure .br13)
            else (do
              throw (.site Thread_Futex_LinuxImpl_wakeLocals 15 .unreachable))))) : Zig.CM Tgt Thread_Futex_LinuxImpl_wakeLocals Thread_Futex_LinuxImpl_wakeExit) with
      | .br13 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Thread_Futex_LinuxImpl_wakeLocals Thread_Futex_LinuxImpl_wakeExit).run' (default : Thread_Futex_LinuxImpl_wakeLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_Futex_LinuxImpl_wake

structure Thread_Futex_wakeLocals where
  deriving Inhabited

inductive Thread_Futex_wakeExit where
  | ret
  | br2

def Thread_Futex_wake (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i3 ← pure (p1 == (0 : BitVec 32))
      if i3 then (do
        pure .ret)
      else (do
        pure .br2)) : Zig.CM Tgt Thread_Futex_wakeLocals Thread_Futex_wakeExit) with
    | .br2 => (do
      let _i7 ← Zig.callC (Thread_Futex_LinuxImpl_wake p0 p1)
      pure .ret)
    | e => pure e) : Zig.CM Tgt Thread_Futex_wakeLocals Thread_Futex_wakeExit).run' (default : Thread_Futex_wakeLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_Futex_wake

structure Thread_Mutex_FutexImpl_unlockLocals where
  deriving Inhabited

inductive Thread_Mutex_FutexImpl_unlockExit where
  | ret
  | br2 (v : BitVec 32)
  | br8

def Thread_Mutex_FutexImpl_unlock (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  Zig.mutexOwnerCheck p0
  let e ← ((do
    let i1 ← pure p0
    match ← ((do
      let i3 ← pure i1
      let i4 ← Zig.atomicRmwC Zig.RmwOp.xchg false Zig.AtomicOrder.release 4 i3 (0 : BitVec 32)
      pure (.br2 i4)) : Zig.CM Tgt Thread_Mutex_FutexImpl_unlockLocals Thread_Mutex_FutexImpl_unlockExit) with
    | .br2 v2 => (do
      let i6 ← pure (v2 != (0 : BitVec 32))
      let _i7 ← Zig.callRC (debug_assert i6)
      match ← ((do
        let i9 ← pure (v2 == (3 : BitVec 32))
        if i9 then (do
          let i11 ← pure p0
          let i12 ← pure (i11)
          let _i13 ← Zig.callC (Thread_Futex_wake i12 (1 : BitVec 32))
          pure .br8)
        else (do
          pure .br8)) : Zig.CM Tgt Thread_Mutex_FutexImpl_unlockLocals Thread_Mutex_FutexImpl_unlockExit) with
      | .br8 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Thread_Mutex_FutexImpl_unlockLocals Thread_Mutex_FutexImpl_unlockExit).run' (default : Thread_Mutex_FutexImpl_unlockLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_Mutex_FutexImpl_unlock

structure Thread_Mutex_unlockLocals where
  deriving Inhabited

inductive Thread_Mutex_unlockExit where
  | ret

def Thread_Mutex_unlock (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.callC (Thread_Mutex_FutexImpl_unlock i1)
    pure .ret) : Zig.CM Tgt Thread_Mutex_unlockLocals Thread_Mutex_unlockExit).run' (default : Thread_Mutex_unlockLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Thread_Mutex_unlock

structure posix_errno__anon_c57b4435c781Locals where
  deriving Inhabited

inductive posix_errno__anon_c57b4435c781Exit where
  | ret (v : os_linux_E__enum_1)
  | br5 (v : Bool)
  | br2 (v : BitVec 64)

def posix_errno__anon_c57b4435c781 (p0 : BitVec 64) : Zig.Result (os_linux_E__enum_1) := do
  let e ← ((do
    let i1 ← pure (p0)
    match ← ((do
      let i3 ← pure (i1)
      let i4 ← pure (Zig.gt true i3 (-(4096 : BitVec 64)))
      match ← ((do
        if i4 then (do
          let i7 ← pure (i1)
          let i8 ← pure (Zig.lt true i7 (0 : BitVec 64))
          pure (.br5 i8))
        else (do
          pure (.br5 false))) : Zig.M posix_errno__anon_c57b4435c781Locals posix_errno__anon_c57b4435c781Exit) with
      | .br5 v5 => (do
        if v5 then (do
          let i12 ← Zig.sub true (0 : BitVec 64) i1
          pure (.br2 i12))
        else (do
          pure (.br2 (0 : BitVec 64))))
      | e => pure e) : Zig.M posix_errno__anon_c57b4435c781Locals posix_errno__anon_c57b4435c781Exit) with
    | .br2 v2 => (do
      let i15 ← Zig.enumOf (os_linux_E__enum_1.ofInt? (Zig.val true v2))
      pure (.ret i15))
    | e => pure e) : Zig.M posix_errno__anon_c57b4435c781Locals posix_errno__anon_c57b4435c781Exit).run' (default : posix_errno__anon_c57b4435c781Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] posix_errno__anon_c57b4435c781

structure posix_unexpectedErrnoLocals where
  deriving Inhabited

inductive posix_unexpectedErrnoExit where
  | ret (v : Zig.ErrName)

def posix_unexpectedErrno (p0 : os_linux_E__enum_1) : Zig.Result (Zig.ErrName) := do
  let e ← ((do
    pure (.ret "Unexpected")) : Zig.M posix_unexpectedErrnoLocals posix_unexpectedErrnoExit).run' (default : posix_unexpectedErrnoLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] posix_unexpectedErrno

structure posix_clock_gettimeLocals where
  tp : Zig.Ptr
  deriving Inhabited

inductive posix_clock_gettimeExit where
  | ret (v : Except Zig.ErrName (os_linux_timespec__struct_1))

def posix_clock_gettime [Zig.Os.HasEnv] (p0 : os_linux_clockid_t) : Zig.ConcM Tgt (Except Zig.ErrName (os_linux_timespec__struct_1)) := do
  let s1 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← pure (← get).tp
    let _i2 ← Zig.storeUndef (os_linux_timespec__struct_1) 8 i1
    let i3 ← Zig.callC (Zig.Os.Linux.clock_gettime Zig.Os.HasEnv.env (os_linux_clockid_t.toBits p0) i1)
    let i4 ← Zig.callRC (posix_errno__anon_c57b4435c781 i3)
    if i4 == os_linux_E__enum_1.SUCCESS then (do
      let i10 ← Zig.load (os_linux_timespec__struct_1) 8 i1
      let i11 ← pure ((.ok i10) : Except Zig.ErrName (os_linux_timespec__struct_1))
      pure (.ret i11))
    else (do
      if i4 == os_linux_E__enum_1.FAULT then (do
        throw (.site posix_clock_gettimeLocals 13 .unreachable))
      else (do
        if i4 == os_linux_E__enum_1.INVAL then (do
          pure (.ret (.error "UnsupportedClock" : Except Zig.ErrName (os_linux_timespec__struct_1))))
        else (do
          let i6 ← Zig.callRC (posix_unexpectedErrno i4)
          let i7 ← pure (i6)
          let i8 ← pure ((.error i7) : Except Zig.ErrName (os_linux_timespec__struct_1))
          pure (.ret i8))))) : Zig.CM Tgt posix_clock_gettimeLocals posix_clock_gettimeExit).run' { (default : posix_clock_gettimeLocals) with tp := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] posix_clock_gettime

structure time_Instant_nowLocals where
  local8 : Zig.Ptr
  deriving Inhabited

inductive time_Instant_nowExit where
  | ret (v : Except Zig.ErrName (time_Instant))
  | br0 (v : os_linux_timespec__struct_1)

def time_Instant_now [Zig.Os.HasEnv]  : Zig.ConcM Tgt (Except Zig.ErrName (time_Instant)) := do
  let s8 ← Zig.allocStack 24 8
  let e ← ((do
    match ← ((do
      let i1 ← Zig.callC (posix_clock_gettime os_linux_clockid_t.BOOTTIME)
      let i2 ← pure (Zig.isNonErr i1)
      if i2 then (do
        let i4 ← Zig.callRC (Zig.unwrapPayload i1)
        pure (.br0 i4))
      else (do
        let _i6 ← Zig.callRC (Zig.unwrapErr i1)
        pure (.ret (.error "Unsupported" : Except Zig.ErrName (time_Instant))))) : Zig.CM Tgt time_Instant_nowLocals time_Instant_nowExit) with
    | .br0 v0 => (do
      let i8 ← pure (← get).local8
      let i9 ← Zig.errSetOk (time_Instant) 8 i8
      let i10 ← pure i9
      let _i11 ← Zig.store (α := os_linux_timespec__struct_1) 8 i10 v0
      pure (.ret (← (letI : Zig.Enc (Except Zig.ErrName (time_Instant)) := Zig.errorUnionEnc (⟨#["Unsupported"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (time_Instant))); Zig.load (Except Zig.ErrName (time_Instant)) 8 i8))))
    | e => pure e) : Zig.CM Tgt time_Instant_nowLocals time_Instant_nowExit).run' { (default : time_Instant_nowLocals) with local8 := s8 }
  Zig.free s8
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] time_Instant_now

structure time_Timer_startLocals where
  deriving Inhabited

inductive time_Timer_startExit where
  | ret (v : Except Zig.ErrName (time_Timer))
  | br0 (v : time_Instant)

def time_Timer_start [Zig.Os.HasEnv]  : Zig.ConcM Tgt (Except Zig.ErrName (time_Timer)) := do
  let e ← ((do
    match ← ((do
      let i1 ← Zig.callC (time_Instant_now )
      let i2 ← pure (Zig.isNonErr i1)
      if i2 then (do
        let i4 ← Zig.callRC (Zig.unwrapPayload i1)
        pure (.br0 i4))
      else (do
        let _i6 ← Zig.callRC (Zig.unwrapErr i1)
        pure (.ret (.error "TimerUnsupported" : Except Zig.ErrName (time_Timer))))) : Zig.CM Tgt time_Timer_startLocals time_Timer_startExit) with
    | .br0 v0 => (do
      let i8 ← pure { started := v0, previous := v0 : time_Timer }
      let i9 ← pure ((.ok i8) : Except Zig.ErrName (time_Timer))
      pure (.ret i9))
    | e => pure e) : Zig.CM Tgt time_Timer_startLocals time_Timer_startExit).run' (default : time_Timer_startLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] time_Timer_start

structure Thread_Futex_Deadline_initLocals where
  deadline : Zig.Bytes (Thread_Futex_Deadline)
  deriving Inhabited

inductive Thread_Futex_Deadline_initExit where
  | ret (v : Zig.Bytes (Thread_Futex_Deadline))
  | br11 (v : time_Timer)
  | br5

def Thread_Futex_Deadline_init [Zig.Os.HasEnv] (p0 : Option (BitVec 64)) : Zig.ConcM Tgt (Zig.Bytes (Thread_Futex_Deadline)) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with deadline := Zig.Bytes.setUndef (Thread_Futex_Deadline) s.deadline 0 })
    let _i4 ← modify (fun s => { s with deadline := Zig.Bytes.set s.deadline 0 (p0 : Option (BitVec 64)) })
    match ← ((do
      let i6 ← pure (← get).deadline
      let i7 ← Zig.Bytes.get (Option (BitVec 64)) i6 0
      let i8 ← pure ((i7).isSome)
      if i8 then (do
        match ← ((do
          let i12 ← Zig.callC (time_Timer_start )
          let i13 ← pure (Zig.isNonErr i12)
          if i13 then (do
            let i15 ← Zig.callRC (Zig.unwrapPayload i12)
            pure (.br11 i15))
          else (do
            let i17 ← Zig.callRC (Zig.unwrapErr i12)
            let _i18 ← pure (i17)
            throw (.site Thread_Futex_Deadline_initLocals 19 .panic))) : Zig.CM Tgt Thread_Futex_Deadline_initLocals Thread_Futex_Deadline_initExit) with
        | .br11 v11 => (do
          let _i21 ← modify (fun s => { s with deadline := Zig.Bytes.set s.deadline 16 (v11 : time_Timer) })
          pure .br5)
        | e => pure e)
      else (do
        pure .br5)) : Zig.CM Tgt Thread_Futex_Deadline_initLocals Thread_Futex_Deadline_initExit) with
    | .br5 => (do
      let i24 ← pure (← get).deadline
      pure (.ret i24))
    | e => pure e) : Zig.CM Tgt Thread_Futex_Deadline_initLocals Thread_Futex_Deadline_initExit).run' { (default : Thread_Futex_Deadline_initLocals) with deadline := Zig.Bytes.undef (Thread_Futex_Deadline) }
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Thread_Futex_Deadline_init

structure Thread_Futex_LinuxImpl_waitLocals where
  ts : Zig.Ptr
  deriving Inhabited

inductive Thread_Futex_LinuxImpl_waitExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br5
  | br22 (v : Option (Zig.Ptr))
  | br30

def Thread_Futex_LinuxImpl_wait (p0 : Zig.Ptr) (p1 : BitVec 32) (p2 : Option (BitVec 64)) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let s3 ← Zig.allocStack 16 8
  let e ← ((do
    let i3 ← pure (← get).ts
    let _i4 ← Zig.storeUndef (os_linux_timespec__struct_1) 8 i3
    match ← ((do
      let i6 ← pure ((p2).isSome)
      if i6 then (do
        let i8 ← Zig.optPayload p2
        let i9 ← pure i3
        let i10 ← Zig.divTrunc false i8 (1000000000 : BitVec 64)
        let i11 ← Zig.intCast false true 64 i10
        let _i12 ← Zig.store (α := BitVec 64) 8 i9 i11
        let i13 ← Zig.callMC (Zig.ptrProject i3 (·.add 8))
        let i14 ← Zig.rem false i8 (1000000000 : BitVec 64)
        let i15 ← Zig.intCast false true 64 i14
        let _i16 ← Zig.store (α := BitVec 64) 8 i13 i15
        pure .br5)
      else (do
        pure .br5)) : Zig.CM Tgt Thread_Futex_LinuxImpl_waitLocals Thread_Futex_LinuxImpl_waitExit) with
    | .br5 => (do
      let i19 ← pure p0
      let i20 ← pure (i19)
      let i21 ← pure (p1)
      match ← ((do
        let i23 ← pure ((p2).isSome)
        if i23 then (do
          let i25 ← pure (some i3)
          pure (.br22 i25))
        else (do
          pure (.br22 none))) : Zig.CM Tgt Thread_Futex_LinuxImpl_waitLocals Thread_Futex_LinuxImpl_waitExit) with
      | .br22 v22 => (do
        let i28 ← Zig.callC (Zig.Os.Linux.futex_4arg i20 (128 : BitVec 32) i21 v22)
        let i29 ← Zig.callRC (os_linux_errnoFromSyscall i28)
        match ← ((do
          if i29 == os_linux_E__enum_1.SUCCESS then (do
            pure .br30)
          else (do
            if i29 == os_linux_E__enum_1.INTR then (do
              pure .br30)
            else (do
              if i29 == os_linux_E__enum_1.AGAIN then (do
                pure .br30)
              else (do
                if i29 == os_linux_E__enum_1.TIMEDOUT then (do
                  let i37 ← pure ((p2).isSome)
                  let _i38 ← Zig.callRC (debug_assert i37)
                  pure (.ret (.error "Timeout" : Except Zig.ErrName (Unit))))
                else (do
                  if i29 == os_linux_E__enum_1.INVAL then (do
                    pure .br30)
                  else (do
                    if i29 == os_linux_E__enum_1.FAULT then (do
                      throw (.site Thread_Futex_LinuxImpl_waitLocals 41 .unreachable))
                    else (do
                      throw (.site Thread_Futex_LinuxImpl_waitLocals 32 .unreachable)))))))) : Zig.CM Tgt Thread_Futex_LinuxImpl_waitLocals Thread_Futex_LinuxImpl_waitExit) with
        | .br30 => (do
          pure (.ret (.ok () : Except Zig.ErrName (Unit))))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Thread_Futex_LinuxImpl_waitLocals Thread_Futex_LinuxImpl_waitExit).run' { (default : Thread_Futex_LinuxImpl_waitLocals) with ts := s3 }
  Zig.free s3
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Thread_Futex_LinuxImpl_wait

structure Thread_Futex_waitLocals where
  deriving Inhabited

inductive Thread_Futex_waitExit where
  | ret
  | br4

def Thread_Futex_wait (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callC (Thread_Futex_LinuxImpl_wait p0 p1 none)
    let i3 ← pure (Zig.isNonErr i2)
    match ← ((do
      if i3 then (do
        let _i6 ← Zig.callRC (Zig.unwrapPayload i2)
        pure .br4)
      else (do
        let i8 ← Zig.callRC (Zig.unwrapErr i2)
        if i8 == "Timeout" then (do
          let _i12 ← pure (i8)
          throw (.site Thread_Futex_waitLocals 13 .panic))
        else (do
          throw (.site Thread_Futex_waitLocals 10 .panic)))) : Zig.CM Tgt Thread_Futex_waitLocals Thread_Futex_waitExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt Thread_Futex_waitLocals Thread_Futex_waitExit).run' (default : Thread_Futex_waitLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_Futex_wait

structure math_order__anon_2e4ff451439dLocals where
  deriving Inhabited

inductive math_order__anon_2e4ff451439dExit where
  | ret (v : math_Order)

def math_order__anon_2e4ff451439d (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (math_Order) := do
  let e ← ((do
    let i2 ← pure (p0)
    let i3 ← pure (p1)
    let i4 ← pure (i2 == i3)
    if i4 then (do
      pure (.ret math_Order.eq))
    else (do
      let i7 ← pure (p0)
      let i8 ← pure (p1)
      let i9 ← pure (Zig.lt true i7 i8)
      if i9 then (do
        pure (.ret math_Order.lt))
      else (do
        let i12 ← pure (p0)
        let i13 ← pure (p1)
        let i14 ← pure (Zig.gt true i12 i13)
        if i14 then (do
          pure (.ret math_Order.gt))
        else (do
          throw (.site math_order__anon_2e4ff451439dLocals 17 .unreachable))))) : Zig.M math_order__anon_2e4ff451439dLocals math_order__anon_2e4ff451439dExit).run' (default : math_order__anon_2e4ff451439dLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_order__anon_2e4ff451439d

structure time_Instant_orderLocals where
  ord : math_Order
  deriving Inhabited

inductive time_Instant_orderExit where
  | ret (v : math_Order)
  | br9

def time_Instant_order (p0 : time_Instant) (p1 : time_Instant) : Zig.Result (math_Order) := do
  let e ← ((do
    let i3 ← pure ((p0).timestamp)
    let i4 ← pure ((i3).sec)
    let i5 ← pure ((p1).timestamp)
    let i6 ← pure ((i5).sec)
    let i7 ← Zig.call (math_order__anon_2e4ff451439d i4 i6)
    let _i8 ← modify (fun s => { s with ord := i7 })
    match ← ((do
      let i10 ← pure ((← get).ord)
      let i11 ← pure (i10 == math_Order.eq)
      if i11 then (do
        let i13 ← pure ((p0).timestamp)
        let i14 ← pure ((i13).nsec)
        let i15 ← pure ((p1).timestamp)
        let i16 ← pure ((i15).nsec)
        let i17 ← Zig.call (math_order__anon_2e4ff451439d i14 i16)
        let _i18 ← modify (fun s => { s with ord := i17 })
        pure .br9)
      else (do
        pure .br9)) : Zig.M time_Instant_orderLocals time_Instant_orderExit) with
    | .br9 => (do
      let i21 ← pure ((← get).ord)
      pure (.ret i21))
    | e => pure e) : Zig.M time_Instant_orderLocals time_Instant_orderExit).run' (default : time_Instant_orderLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] time_Instant_order

structure time_Timer_sampleLocals where
  deriving Inhabited

inductive time_Timer_sampleExit where
  | ret (v : time_Instant)
  | br1 (v : time_Instant)
  | br11

def time_Timer_sample [Zig.Os.HasEnv] (p0 : Zig.Ptr) : Zig.ConcM Tgt (time_Instant) := do
  let e ← ((do
    match ← ((do
      let i2 ← Zig.callC (time_Instant_now )
      let i3 ← pure (Zig.isNonErr i2)
      if i3 then (do
        let i5 ← Zig.callRC (Zig.unwrapPayload i2)
        pure (.br1 i5))
      else (do
        let i7 ← Zig.callRC (Zig.unwrapErr i2)
        let _i8 ← pure (i7)
        throw (.site time_Timer_sampleLocals 9 .panic))) : Zig.CM Tgt time_Timer_sampleLocals time_Timer_sampleExit) with
    | .br1 v1 => (do
      match ← ((do
        let i12 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
        let i13 ← Zig.load (time_Instant) 8 i12
        let i14 ← Zig.callRC (time_Instant_order v1 i13)
        let i15 ← pure (i14 == math_Order.gt)
        if i15 then (do
          let i17 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
          let _i18 ← Zig.store (α := time_Instant) 8 i17 v1
          pure .br11)
        else (do
          pure .br11)) : Zig.CM Tgt time_Timer_sampleLocals time_Timer_sampleExit) with
      | .br11 => (do
        let i21 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
        let i22 ← Zig.load (time_Instant) 8 i21
        pure (.ret i22))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt time_Timer_sampleLocals time_Timer_sampleExit).run' (default : time_Timer_sampleLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] time_Timer_sample

structure time_Instant_sinceLocals where
  deriving Inhabited

inductive time_Instant_sinceExit where
  | ret (v : BitVec 64)

def time_Instant_since (p0 : time_Instant) (p1 : time_Instant) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i2 ← pure ((p0).timestamp)
    let i3 ← pure ((i2).sec)
    let i4 ← pure ((p1).timestamp)
    let i5 ← pure ((i4).sec)
    let i6 ← Zig.sub true i3 i5
    let i7 ← Zig.intCast true false 64 i6
    let i8 ← Zig.mul false i7 (1000000000 : BitVec 64)
    let i9 ← pure ((p0).timestamp)
    let i10 ← pure ((i9).nsec)
    let i11 ← Zig.intCast true false 32 i10
    let i12 ← Zig.intCast false false 64 i11 (safe := false)
    let i13 ← Zig.add false i8 i12
    let i14 ← pure ((p1).timestamp)
    let i15 ← pure ((i14).nsec)
    let i16 ← Zig.intCast true false 32 i15
    let i17 ← Zig.intCast false false 64 i16 (safe := false)
    let i18 ← Zig.sub false i13 i17
    pure (.ret i18)) : Zig.M time_Instant_sinceLocals time_Instant_sinceExit).run' (default : time_Instant_sinceLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] time_Instant_since

structure time_Timer_readLocals where
  deriving Inhabited

inductive time_Timer_readExit where
  | ret (v : BitVec 64)

def time_Timer_read [Zig.Os.HasEnv] (p0 : Zig.Ptr) : Zig.ConcM Tgt (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callC (time_Timer_sample p0)
    let i2 ← pure p0
    let i3 ← Zig.load (time_Instant) 8 i2
    let i4 ← Zig.callRC (time_Instant_since i1 i3)
    pure (.ret i4)) : Zig.CM Tgt time_Timer_readLocals time_Timer_readExit).run' (default : time_Timer_readLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] time_Timer_read

structure math_sub__anon_85a035d52c51Locals where
  deriving Inhabited

inductive math_sub__anon_85a035d52c51Exit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br3

def math_sub__anon_85a035d52c51 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (Except Zig.ErrName (BitVec 64)) := do
  let e ← ((do
    let i2 ← pure (Zig.subWithOverflow false p0 p1)
    match ← ((do
      let i4 ← pure ((i2).2)
      let i5 ← pure (i4 != (0 : BitVec 1))
      if i5 then (do
        pure (.ret (.error "Overflow" : Except Zig.ErrName (BitVec 64))))
      else (do
        pure .br3)) : Zig.M math_sub__anon_85a035d52c51Locals math_sub__anon_85a035d52c51Exit) with
    | .br3 => (do
      let i9 ← pure ((i2).1)
      let i10 ← pure ((.ok i9) : Except Zig.ErrName (BitVec 64))
      pure (.ret i10))
    | e => pure e) : Zig.M math_sub__anon_85a035d52c51Locals math_sub__anon_85a035d52c51Exit).run' (default : math_sub__anon_85a035d52c51Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] math_sub__anon_85a035d52c51

structure Thread_Futex_timedWaitLocals where
  deriving Inhabited

inductive Thread_Futex_timedWaitExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br7 (v : BitVec 32)
  | br6
  | br3

def Thread_Futex_timedWait (p0 : Zig.Ptr) (p1 : BitVec 32) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p2 == (0 : BitVec 64))
      if i4 then (do
        match ← ((do
          match ← ((do
            let i8 ← pure p0
            let i9 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.seqCst 4 i8
            pure (.br7 i9)) : Zig.CM Tgt Thread_Futex_timedWaitLocals Thread_Futex_timedWaitExit) with
          | .br7 v7 => (do
            let i11 ← pure (v7 != p1)
            if i11 then (do
              pure (.ret (.ok () : Except Zig.ErrName (Unit))))
            else (do
              pure .br6))
          | e => pure e) : Zig.CM Tgt Thread_Futex_timedWaitLocals Thread_Futex_timedWaitExit) with
        | .br6 => (do
          pure (.ret (.error "Timeout" : Except Zig.ErrName (Unit))))
        | e => pure e)
      else (do
        pure .br3)) : Zig.CM Tgt Thread_Futex_timedWaitLocals Thread_Futex_timedWaitExit) with
    | .br3 => (do
      let i17 ← pure (some p2)
      let i18 ← Zig.callC (Thread_Futex_LinuxImpl_wait p0 p1 i17)
      pure (.ret i18))
    | e => pure e) : Zig.CM Tgt Thread_Futex_timedWaitLocals Thread_Futex_timedWaitExit).run' (default : Thread_Futex_timedWaitLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Thread_Futex_timedWait

structure Thread_Futex_Deadline_waitLocals where
  deriving Inhabited

inductive Thread_Futex_Deadline_waitExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br3 (v : BitVec 64)
  | br14 (v : BitVec 64)

def Thread_Futex_Deadline_wait [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure p0
      let i5 ← Zig.load (Option (BitVec 64)) 8 i4
      let i6 ← pure ((i5).isSome)
      if i6 then (do
        let i8 ← Zig.optPayload i5
        pure (.br3 i8))
      else (do
        let _i10 ← Zig.callC (Thread_Futex_wait p1 p2)
        pure (.ret (.ok () : Except Zig.ErrName (Unit))))) : Zig.CM Tgt Thread_Futex_Deadline_waitLocals Thread_Futex_Deadline_waitExit) with
    | .br3 v3 => (do
      let i12 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i13 ← Zig.callC (time_Timer_read i12)
      match ← ((do
        let i15 ← Zig.callRC (math_sub__anon_85a035d52c51 v3 i13)
        let i16 ← pure (Zig.isNonErr i15)
        if i16 then (do
          let i18 ← Zig.callRC (Zig.unwrapPayload i15)
          pure (.br14 i18))
        else (do
          let _i20 ← Zig.callRC (Zig.unwrapErr i15)
          pure (.br14 (0 : BitVec 64)))) : Zig.CM Tgt Thread_Futex_Deadline_waitLocals Thread_Futex_Deadline_waitExit) with
      | .br14 v14 => (do
        let i22 ← Zig.callC (Thread_Futex_timedWait p1 p2 v14)
        pure (.ret i22))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Thread_Futex_Deadline_waitLocals Thread_Futex_Deadline_waitExit).run' (default : Thread_Futex_Deadline_waitLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Thread_Futex_Deadline_wait

structure Thread_Mutex_FutexImpl_tryLockLocals where
  deriving Inhabited

inductive Thread_Mutex_FutexImpl_tryLockExit where
  | ret (v : Bool)
  | br1
  | br5 (v : BitVec 32)
  | br4 (v : BitVec 1)

def Thread_Mutex_FutexImpl_tryLock (p0 : Zig.Ptr) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    match ← ((do
      pure .br1) : Zig.CM Tgt Thread_Mutex_FutexImpl_tryLockLocals Thread_Mutex_FutexImpl_tryLockExit) with
    | .br1 => (do
      let i3 ← pure p0
      match ← ((do
        match ← ((do
          let i6 ← pure i3
          let i7 ← Zig.atomicRmwC Zig.RmwOp.or false Zig.AtomicOrder.acquire 4 i6 (1 : BitVec 32)
          pure (.br5 i7)) : Zig.CM Tgt Thread_Mutex_FutexImpl_tryLockLocals Thread_Mutex_FutexImpl_tryLockExit) with
        | .br5 v5 => (do
          let i9 ← pure (v5 &&& (1 : BitVec 32))
          let i10 ← pure (i9 != (0 : BitVec 32))
          let i11 ← pure (if i10 then 1 else 0 : BitVec 1)
          pure (.br4 i11))
        | e => pure e) : Zig.CM Tgt Thread_Mutex_FutexImpl_tryLockLocals Thread_Mutex_FutexImpl_tryLockExit) with
      | .br4 v4 => (do
        let i13 ← pure (v4 == (0 : BitVec 1))
        pure (.ret i13))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Thread_Mutex_FutexImpl_tryLockLocals Thread_Mutex_FutexImpl_tryLockExit).run' (default : Thread_Mutex_FutexImpl_tryLockLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Thread_Mutex_FutexImpl_tryLock

structure Thread_Mutex_FutexImpl_lockSlowLocals where
  deriving Inhabited

inductive Thread_Mutex_FutexImpl_lockSlowExit where
  | ret
  | br4 (v : BitVec 32)
  | br1
  | br19 (v : BitVec 32)
  | br17
  | br15
  | rep16

def Thread_Mutex_FutexImpl_lockSlow.again16 : Thread_Mutex_FutexImpl_lockSlowExit → Bool
  | .rep16 => true
  | _ => false

def Thread_Mutex_FutexImpl_lockSlow.loop16 (p0 : Zig.Ptr) : Zig.CM Tgt Thread_Mutex_FutexImpl_lockSlowLocals Thread_Mutex_FutexImpl_lockSlowExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i18 ← pure p0
    match ← ((do
      let i20 ← pure i18
      let i21 ← Zig.atomicRmwC Zig.RmwOp.xchg false Zig.AtomicOrder.acquire 4 i20 (3 : BitVec 32)
      pure (.br19 i21)) : Zig.CM Tgt Thread_Mutex_FutexImpl_lockSlowLocals Thread_Mutex_FutexImpl_lockSlowExit) with
    | .br19 v19 => (do
      let i23 ← pure (v19 != (0 : BitVec 32))
      if i23 then (do
        let i25 ← pure p0
        let i26 ← pure (i25)
        let _i27 ← Zig.callC (Thread_Futex_wait i26 (3 : BitVec 32))
        pure .br17)
      else (do
        pure .br15))
    | e => pure e) : Zig.CM Tgt Thread_Mutex_FutexImpl_lockSlowLocals Thread_Mutex_FutexImpl_lockSlowExit) with
  | .br17 => (do
    pure .rep16)
  | e => pure e

def Thread_Mutex_FutexImpl_lockSlow (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure p0
      let i3 ← pure (i2)
      match ← ((do
        let i5 ← pure i3
        let i6 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.relaxed 4 i5
        pure (.br4 i6)) : Zig.CM Tgt Thread_Mutex_FutexImpl_lockSlowLocals Thread_Mutex_FutexImpl_lockSlowExit) with
      | .br4 v4 => (do
        let i8 ← pure (v4 == (3 : BitVec 32))
        if i8 then (do
          let i10 ← pure p0
          let i11 ← pure (i10)
          let _i12 ← Zig.callC (Thread_Futex_wait i11 (3 : BitVec 32))
          pure .br1)
        else (do
          pure .br1))
      | e => pure e) : Zig.CM Tgt Thread_Mutex_FutexImpl_lockSlowLocals Thread_Mutex_FutexImpl_lockSlowExit) with
    | .br1 => (do
      match ← ((do
        Zig.loop (Thread_Mutex_FutexImpl_lockSlow.loop16 p0) Thread_Mutex_FutexImpl_lockSlow.again16) : Zig.CM Tgt Thread_Mutex_FutexImpl_lockSlowLocals Thread_Mutex_FutexImpl_lockSlowExit) with
      | .br15 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Thread_Mutex_FutexImpl_lockSlowLocals Thread_Mutex_FutexImpl_lockSlowExit).run' (default : Thread_Mutex_FutexImpl_lockSlowLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_Mutex_FutexImpl_lockSlow.loop16 Thread_Mutex_FutexImpl_lockSlow

structure Thread_Mutex_FutexImpl_lockLocals where
  deriving Inhabited

inductive Thread_Mutex_FutexImpl_lockExit where
  | ret
  | br1

def Thread_Mutex_FutexImpl_lock (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i2 ← Zig.callC (Thread_Mutex_FutexImpl_tryLock p0)
      let i3 ← pure (!i2)
      if i3 then (do
        let _i5 ← Zig.callC (Thread_Mutex_FutexImpl_lockSlow p0)
        pure .br1)
      else (do
        pure .br1)) : Zig.CM Tgt Thread_Mutex_FutexImpl_lockLocals Thread_Mutex_FutexImpl_lockExit) with
    | .br1 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt Thread_Mutex_FutexImpl_lockLocals Thread_Mutex_FutexImpl_lockExit).run' (default : Thread_Mutex_FutexImpl_lockLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_Mutex_FutexImpl_lock

structure Thread_Mutex_lockLocals where
  deriving Inhabited

inductive Thread_Mutex_lockExit where
  | ret

def Thread_Mutex_lock (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.callC (Thread_Mutex_FutexImpl_lock i1)
    pure .ret) : Zig.CM Tgt Thread_Mutex_lockLocals Thread_Mutex_lockExit).run' (default : Thread_Mutex_lockLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Thread_Mutex_lock

structure Thread_Condition_FutexImpl_waitLocals where
  epoch : BitVec 32
  state : BitVec 32
  futex_deadline : Zig.Ptr
  deriving Inhabited

inductive Thread_Condition_FutexImpl_waitExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br6 (v : BitVec 32)
  | br13 (v : BitVec 32)
  | br35
  | br59 (v : Option (BitVec 32))
  | br56 (v : BitVec 32)
  | br52
  | br47
  | br45
  | br79 (v : Option (BitVec 32))
  | br76 (v : BitVec 32)
  | br44
  | br95 (v : BitVec 32)
  | br102 (v : BitVec 32)
  | br121 (v : Option (BitVec 32))
  | br118 (v : BitVec 32)
  | br114
  | br109
  | br107
  | rep46
  | rep43
  | rep108
  | rep29

def Thread_Condition_FutexImpl_wait.again108 : Thread_Condition_FutexImpl_waitExit → Bool
  | .rep108 => true
  | _ => false

def Thread_Condition_FutexImpl_wait.again46 : Thread_Condition_FutexImpl_waitExit → Bool
  | .rep46 => true
  | _ => false

def Thread_Condition_FutexImpl_wait.again43 : Thread_Condition_FutexImpl_waitExit → Bool
  | .rep43 => true
  | _ => false

def Thread_Condition_FutexImpl_wait.again29 : Thread_Condition_FutexImpl_waitExit → Bool
  | .rep29 => true
  | _ => false

def Thread_Condition_FutexImpl_wait.loop108 [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i110 ← pure ((← get).state)
    let i111 ← pure (i110 &&& (4294901760 : BitVec 32))
    let i112 ← pure (i111 != (0 : BitVec 32))
    if i112 then (do
      match ← ((do
        let i115 ← pure ((← get).state)
        let i116 ← Zig.sub false i115 (1 : BitVec 32)
        let i117 ← Zig.sub false i116 (65536 : BitVec 32)
        match ← ((do
          let i119 ← pure p0
          let i120 ← pure ((← get).state)
          match ← ((do
            let i122 ← pure i119
            let i123 ← Zig.cmpxchgWeakC Zig.AtomicOrder.acquire Zig.AtomicOrder.relaxed 4 i122 i120 i117
            pure (.br121 i123)) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
          | .br121 v121 => (do
            let i125 ← pure ((v121).isSome)
            if i125 then (do
              let i127 ← Zig.optPayload v121
              pure (.br118 i127))
            else (do
              let _i129 ← Zig.callC (Thread_Mutex_lock p1)
              pure (.ret (.ok () : Except Zig.ErrName (Unit)))))
          | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
        | .br118 v118 => (do
          let _i131 ← modify (fun s => { s with state := v118 })
          pure .br114)
        | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
      | .br114 => (do
        pure .br109)
      | e => pure e)
    else (do
      pure .br107)) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
  | .br109 => (do
    pure .rep108)
  | e => pure e

def Thread_Condition_FutexImpl_wait.loop46 [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i48 ← pure ((← get).state)
    let i49 ← pure (i48 &&& (4294901760 : BitVec 32))
    let i50 ← pure (i49 != (0 : BitVec 32))
    if i50 then (do
      match ← ((do
        let i53 ← pure ((← get).state)
        let i54 ← Zig.sub false i53 (1 : BitVec 32)
        let i55 ← Zig.sub false i54 (65536 : BitVec 32)
        match ← ((do
          let i57 ← pure p0
          let i58 ← pure ((← get).state)
          match ← ((do
            let i60 ← pure i57
            let i61 ← Zig.cmpxchgWeakC Zig.AtomicOrder.acquire Zig.AtomicOrder.relaxed 4 i60 i58 i55
            pure (.br59 i61)) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
          | .br59 v59 => (do
            let i63 ← pure ((v59).isSome)
            if i63 then (do
              let i65 ← Zig.optPayload v59
              pure (.br56 i65))
            else (do
              let _i67 ← Zig.callC (Thread_Mutex_lock p1)
              pure (.ret (.ok () : Except Zig.ErrName (Unit)))))
          | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
        | .br56 v56 => (do
          let _i69 ← modify (fun s => { s with state := v56 })
          pure .br52)
        | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
      | .br52 => (do
        pure .br47)
      | e => pure e)
    else (do
      pure .br45)) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
  | .br47 => (do
    pure .rep46)
  | e => pure e

def Thread_Condition_FutexImpl_wait.loop43 [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Zig.Ptr) (i39 : Zig.ErrName) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit := do
  Zig.callMC Zig.tick
  match ← ((do
    match ← ((do
      Zig.loop (Thread_Condition_FutexImpl_wait.loop46 p0 p1) Thread_Condition_FutexImpl_wait.again46) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
    | .br45 => (do
      let i74 ← pure ((← get).state)
      let i75 ← Zig.sub false i74 (1 : BitVec 32)
      match ← ((do
        let i77 ← pure p0
        let i78 ← pure ((← get).state)
        match ← ((do
          let i80 ← pure i77
          let i81 ← Zig.cmpxchgWeakC Zig.AtomicOrder.relaxed Zig.AtomicOrder.relaxed 4 i80 i78 i75
          pure (.br79 i81)) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
        | .br79 v79 => (do
          let i83 ← pure ((v79).isSome)
          if i83 then (do
            let i85 ← Zig.optPayload v79
            pure (.br76 i85))
          else (do
            let _i87 ← Zig.callC (Thread_Mutex_lock p1)
            let i88 ← pure ((.error i39) : Except Zig.ErrName (Unit))
            pure (.ret i88)))
        | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
      | .br76 v76 => (do
        let _i90 ← modify (fun s => { s with state := v76 })
        pure .br44)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
  | .br44 => (do
    pure .rep43)
  | e => pure e

def Thread_Condition_FutexImpl_wait.loop29 [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Zig.Ptr) (i26 : Zig.Ptr) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit := do
  Zig.callMC Zig.tick
  let i30 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
  let i31 ← pure (i30)
  let i32 ← pure ((← get).epoch)
  let i33 ← Zig.callC (Thread_Futex_Deadline_wait i26 i31 i32)
  let i34 ← pure (Zig.isNonErr i33)
  match ← ((do
    if i34 then (do
      let _i37 ← Zig.callRC (Zig.unwrapPayload i33)
      pure .br35)
    else (do
      let i39 ← Zig.callRC (Zig.unwrapErr i33)
      if i39 == "Timeout" then (do
        Zig.loop (Thread_Condition_FutexImpl_wait.loop43 p0 p1 i39) Thread_Condition_FutexImpl_wait.again43)
      else (do
        throw (.site Thread_Condition_FutexImpl_waitLocals 41 .panic)))) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
  | .br35 => (do
    let i93 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let i94 ← pure (i93)
    match ← ((do
      let i96 ← pure i94
      let i97 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i96
      pure (.br95 i97)) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
    | .br95 v95 => (do
      let _i99 ← modify (fun s => { s with epoch := v95 })
      let i100 ← pure p0
      let i101 ← pure (i100)
      match ← ((do
        let i103 ← pure i101
        let i104 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.relaxed 4 i103
        pure (.br102 i104)) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
      | .br102 v102 => (do
        let _i106 ← modify (fun s => { s with state := v102 })
        match ← ((do
          Zig.loop (Thread_Condition_FutexImpl_wait.loop108 p0 p1) Thread_Condition_FutexImpl_wait.again108) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
        | .br107 => (do
          pure .rep29)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def Thread_Condition_FutexImpl_wait [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Option (BitVec 64)) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let s26 ← Zig.allocStack 48 8
  let e ← ((do
    let i4 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let i5 ← pure (i4)
    match ← ((do
      let i7 ← pure i5
      let i8 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i7
      pure (.br6 i8)) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
    | .br6 v6 => (do
      let _i10 ← modify (fun s => { s with epoch := v6 })
      let i12 ← pure p0
      match ← ((do
        let i14 ← pure i12
        let i15 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.relaxed 4 i14 (1 : BitVec 32)
        pure (.br13 i15)) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
      | .br13 v13 => (do
        let _i17 ← modify (fun s => { s with state := v13 })
        let i18 ← pure ((← get).state)
        let i19 ← pure (i18 &&& (65535 : BitVec 32))
        let i20 ← pure (i19 != (65535 : BitVec 32))
        let _i21 ← Zig.callRC (debug_assert i20)
        let i22 ← pure ((← get).state)
        let i23 ← Zig.add false i22 (1 : BitVec 32)
        let _i24 ← modify (fun s => { s with state := i23 })
        let _i25 ← Zig.callC (Thread_Mutex_unlock p1)
        let i26 ← pure (← get).futex_deadline
        let i27 ← Zig.callC (Thread_Futex_Deadline_init p2)
        let _i28 ← Zig.storeBytes i26 8 i27
        Zig.loop (Thread_Condition_FutexImpl_wait.loop29 p0 p1 i26) Thread_Condition_FutexImpl_wait.again29)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit).run' { (default : Thread_Condition_FutexImpl_waitLocals) with futex_deadline := s26 }
  Zig.free s26
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Thread_Condition_FutexImpl_wait.loop108 Thread_Condition_FutexImpl_wait.loop46 Thread_Condition_FutexImpl_wait.loop43 Thread_Condition_FutexImpl_wait.loop29 Thread_Condition_FutexImpl_wait

structure Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals where
  state : BitVec 32
  deriving Inhabited

inductive Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Exit where
  | ret
  | br4 (v : BitVec 32)
  | br18
  | br29 (v : Option (BitVec 32))
  | br26 (v : BitVec 32)
  | br38 (v : BitVec 32)
  | br10
  | rep9

def Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.again9 : Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Exit → Bool
  | .rep9 => true
  | _ => false

def Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.loop9 (p0 : Zig.Ptr) : Zig.CM Tgt Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Exit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i11 ← pure ((← get).state)
    let i12 ← pure (i11 &&& (65535 : BitVec 32))
    let i13 ← Zig.divTrunc false i12 (1 : BitVec 32)
    let i14 ← pure ((← get).state)
    let i15 ← pure (i14 &&& (4294901760 : BitVec 32))
    let i16 ← Zig.divTrunc false i15 (65536 : BitVec 32)
    let i17 ← Zig.sub false i13 i16
    match ← ((do
      let i19 ← pure (i17 == (0 : BitVec 32))
      if i19 then (do
        pure .ret)
      else (do
        pure .br18)) : Zig.CM Tgt Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Exit) with
    | .br18 => (do
      let i23 ← pure ((← get).state)
      let i24 ← Zig.mul false (65536 : BitVec 32) i17
      let i25 ← Zig.add false i23 i24
      match ← ((do
        let i27 ← pure p0
        let i28 ← pure ((← get).state)
        match ← ((do
          let i30 ← pure i27
          let i31 ← Zig.cmpxchgWeakC Zig.AtomicOrder.release Zig.AtomicOrder.relaxed 4 i30 i28 i25
          pure (.br29 i31)) : Zig.CM Tgt Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Exit) with
        | .br29 v29 => (do
          let i33 ← pure ((v29).isSome)
          if i33 then (do
            let i35 ← Zig.optPayload v29
            pure (.br26 i35))
          else (do
            let i37 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
            match ← ((do
              let i39 ← pure i37
              let i40 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.release 4 i39 (1 : BitVec 32)
              pure (.br38 i40)) : Zig.CM Tgt Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Exit) with
            | .br38 _v38 => (do
              let i42 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
              let i43 ← pure (i42)
              let _i44 ← Zig.callC (Thread_Futex_wake i43 i17)
              pure .ret)
            | e => pure e))
        | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Exit) with
      | .br26 v26 => (do
        let _i46 ← modify (fun s => { s with state := v26 })
        pure .br10)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Exit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6 (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← pure (i2)
    match ← ((do
      let i5 ← pure i3
      let i6 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.relaxed 4 i5
      pure (.br4 i6)) : Zig.CM Tgt Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Exit) with
    | .br4 v4 => (do
      let _i8 ← modify (fun s => { s with state := v4 })
      Zig.loop (Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.loop9 p0) Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.again9)
    | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Exit).run' (default : Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6.loop9 Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6

structure Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals where
  state : BitVec 32
  deriving Inhabited

inductive Thread_Condition_FutexImpl_wake__anon_b3c587c57789Exit where
  | ret
  | br4 (v : BitVec 32)
  | br18
  | br28 (v : Option (BitVec 32))
  | br25 (v : BitVec 32)
  | br37 (v : BitVec 32)
  | br10
  | rep9

def Thread_Condition_FutexImpl_wake__anon_b3c587c57789.again9 : Thread_Condition_FutexImpl_wake__anon_b3c587c57789Exit → Bool
  | .rep9 => true
  | _ => false

def Thread_Condition_FutexImpl_wake__anon_b3c587c57789.loop9 (p0 : Zig.Ptr) : Zig.CM Tgt Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals Thread_Condition_FutexImpl_wake__anon_b3c587c57789Exit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i11 ← pure ((← get).state)
    let i12 ← pure (i11 &&& (65535 : BitVec 32))
    let i13 ← Zig.divTrunc false i12 (1 : BitVec 32)
    let i14 ← pure ((← get).state)
    let i15 ← pure (i14 &&& (4294901760 : BitVec 32))
    let i16 ← Zig.divTrunc false i15 (65536 : BitVec 32)
    let i17 ← Zig.sub false i13 i16
    match ← ((do
      let i19 ← pure (i17 == (0 : BitVec 32))
      if i19 then (do
        pure .ret)
      else (do
        pure .br18)) : Zig.CM Tgt Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals Thread_Condition_FutexImpl_wake__anon_b3c587c57789Exit) with
    | .br18 => (do
      let i23 ← pure ((← get).state)
      let i24 ← Zig.add false i23 (65536 : BitVec 32)
      match ← ((do
        let i26 ← pure p0
        let i27 ← pure ((← get).state)
        match ← ((do
          let i29 ← pure i26
          let i30 ← Zig.cmpxchgWeakC Zig.AtomicOrder.release Zig.AtomicOrder.relaxed 4 i29 i27 i24
          pure (.br28 i30)) : Zig.CM Tgt Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals Thread_Condition_FutexImpl_wake__anon_b3c587c57789Exit) with
        | .br28 v28 => (do
          let i32 ← pure ((v28).isSome)
          if i32 then (do
            let i34 ← Zig.optPayload v28
            pure (.br25 i34))
          else (do
            let i36 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
            match ← ((do
              let i38 ← pure i36
              let i39 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.release 4 i38 (1 : BitVec 32)
              pure (.br37 i39)) : Zig.CM Tgt Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals Thread_Condition_FutexImpl_wake__anon_b3c587c57789Exit) with
            | .br37 _v37 => (do
              let i41 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
              let i42 ← pure (i41)
              let _i43 ← Zig.callC (Thread_Futex_wake i42 (1 : BitVec 32))
              pure .ret)
            | e => pure e))
        | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals Thread_Condition_FutexImpl_wake__anon_b3c587c57789Exit) with
      | .br25 v25 => (do
        let _i45 ← modify (fun s => { s with state := v25 })
        pure .br10)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals Thread_Condition_FutexImpl_wake__anon_b3c587c57789Exit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def Thread_Condition_FutexImpl_wake__anon_b3c587c57789 (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← pure (i2)
    match ← ((do
      let i5 ← pure i3
      let i6 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.relaxed 4 i5
      pure (.br4 i6)) : Zig.CM Tgt Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals Thread_Condition_FutexImpl_wake__anon_b3c587c57789Exit) with
    | .br4 v4 => (do
      let _i8 ← modify (fun s => { s with state := v4 })
      Zig.loop (Thread_Condition_FutexImpl_wake__anon_b3c587c57789.loop9 p0) Thread_Condition_FutexImpl_wake__anon_b3c587c57789.again9)
    | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals Thread_Condition_FutexImpl_wake__anon_b3c587c57789Exit).run' (default : Thread_Condition_FutexImpl_wake__anon_b3c587c57789Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_Condition_FutexImpl_wake__anon_b3c587c57789.loop9 Thread_Condition_FutexImpl_wake__anon_b3c587c57789

structure Thread_Condition_broadcastLocals where
  deriving Inhabited

inductive Thread_Condition_broadcastExit where
  | ret

def Thread_Condition_broadcast (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.callC (Thread_Condition_FutexImpl_wake__anon_2a7d9bbe22f6 i1)
    pure .ret) : Zig.CM Tgt Thread_Condition_broadcastLocals Thread_Condition_broadcastExit).run' (default : Thread_Condition_broadcastLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Thread_Condition_broadcast

structure Thread_Condition_signalLocals where
  deriving Inhabited

inductive Thread_Condition_signalExit where
  | ret

def Thread_Condition_signal (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.callC (Thread_Condition_FutexImpl_wake__anon_b3c587c57789 i1)
    pure .ret) : Zig.CM Tgt Thread_Condition_signalLocals Thread_Condition_signalExit).run' (default : Thread_Condition_signalLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Thread_Condition_signal

structure Thread_Condition_waitLocals where
  deriving Inhabited

inductive Thread_Condition_waitExit where
  | ret
  | br5

def Thread_Condition_wait [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.callC (Thread_Condition_FutexImpl_wait i2 p1 none)
    let i4 ← pure (Zig.isNonErr i3)
    match ← ((do
      if i4 then (do
        let _i7 ← Zig.callRC (Zig.unwrapPayload i3)
        pure .br5)
      else (do
        let i9 ← Zig.callRC (Zig.unwrapErr i3)
        if i9 == "Timeout" then (do
          let _i13 ← pure (i9)
          throw (.site Thread_Condition_waitLocals 14 .panic))
        else (do
          throw (.site Thread_Condition_waitLocals 11 .panic)))) : Zig.CM Tgt Thread_Condition_waitLocals Thread_Condition_waitExit) with
    | .br5 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt Thread_Condition_waitLocals Thread_Condition_waitExit).run' (default : Thread_Condition_waitLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_Condition_wait

structure Thread_ResetEvent_FutexImpl_isSetLocals where
  deriving Inhabited

inductive Thread_ResetEvent_FutexImpl_isSetExit where
  | ret (v : Bool)
  | br2 (v : BitVec 32)

def Thread_ResetEvent_FutexImpl_isSet (p0 : Zig.Ptr) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    let i1 ← pure p0
    match ← ((do
      let i3 ← pure i1
      let i4 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i3
      pure (.br2 i4)) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_isSetLocals Thread_ResetEvent_FutexImpl_isSetExit) with
    | .br2 v2 => (do
      let i6 ← pure (v2 == (2 : BitVec 32))
      pure (.ret i6))
    | e => pure e) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_isSetLocals Thread_ResetEvent_FutexImpl_isSetExit).run' (default : Thread_ResetEvent_FutexImpl_isSetLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Thread_ResetEvent_FutexImpl_isSet

structure Thread_ResetEvent_FutexImpl_setLocals where
  deriving Inhabited

inductive Thread_ResetEvent_FutexImpl_setExit where
  | ret
  | br4 (v : BitVec 32)
  | br1
  | br14 (v : BitVec 32)
  | br12

def Thread_ResetEvent_FutexImpl_set (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure p0
      let i3 ← pure (i2)
      match ← ((do
        let i5 ← pure i3
        let i6 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.relaxed 4 i5
        pure (.br4 i6)) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_setLocals Thread_ResetEvent_FutexImpl_setExit) with
      | .br4 v4 => (do
        let i8 ← pure (v4 == (2 : BitVec 32))
        if i8 then (do
          pure .ret)
        else (do
          pure .br1))
      | e => pure e) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_setLocals Thread_ResetEvent_FutexImpl_setExit) with
    | .br1 => (do
      match ← ((do
        let i13 ← pure p0
        match ← ((do
          let i15 ← pure i13
          let i16 ← Zig.atomicRmwC Zig.RmwOp.xchg false Zig.AtomicOrder.release 4 i15 (2 : BitVec 32)
          pure (.br14 i16)) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_setLocals Thread_ResetEvent_FutexImpl_setExit) with
        | .br14 v14 => (do
          let i18 ← pure (v14 == (1 : BitVec 32))
          if i18 then (do
            let i20 ← pure p0
            let i21 ← pure (i20)
            let _i22 ← Zig.callC (Thread_Futex_wake i21 (4294967295 : BitVec 32))
            pure .br12)
          else (do
            pure .br12))
        | e => pure e) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_setLocals Thread_ResetEvent_FutexImpl_setExit) with
      | .br12 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_setLocals Thread_ResetEvent_FutexImpl_setExit).run' (default : Thread_ResetEvent_FutexImpl_setLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_ResetEvent_FutexImpl_set

structure Thread_ResetEvent_FutexImpl_waitUntilSetLocals where
  state : BitVec 32
  futex_deadline : Zig.Ptr
  deriving Inhabited

inductive Thread_ResetEvent_FutexImpl_waitUntilSetExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br5 (v : BitVec 32)
  | br17 (v : Option (BitVec 32))
  | br14 (v : BitVec 32)
  | br10
  | br44 (v : BitVec 32)
  | br36
  | br49
  | br38
  | br29
  | rep37

def Thread_ResetEvent_FutexImpl_waitUntilSet.again37 : Thread_ResetEvent_FutexImpl_waitUntilSetExit → Bool
  | .rep37 => true
  | _ => false

def Thread_ResetEvent_FutexImpl_waitUntilSet.loop37 [Zig.Os.HasEnv] (p0 : Zig.Ptr) (i33 : Zig.Ptr) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_waitUntilSetLocals Thread_ResetEvent_FutexImpl_waitUntilSetExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i39 ← pure p0
    let i40 ← pure (i39)
    let i41 ← Zig.callC (Thread_Futex_Deadline_wait i33 i40 (1 : BitVec 32))
    let i42 ← pure p0
    let i43 ← pure (i42)
    match ← ((do
      let i45 ← pure i43
      let i46 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i45
      pure (.br44 i46)) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_waitUntilSetLocals Thread_ResetEvent_FutexImpl_waitUntilSetExit) with
    | .br44 v44 => (do
      let _i48 ← modify (fun s => { s with state := v44 })
      match ← ((do
        let i50 ← pure ((← get).state)
        let i51 ← pure (i50 != (1 : BitVec 32))
        if i51 then (do
          pure .br36)
        else (do
          pure .br49)) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_waitUntilSetLocals Thread_ResetEvent_FutexImpl_waitUntilSetExit) with
      | .br49 => (do
        match i41 with
        | .error _ => (do
          let i56 ← Zig.callRC (Zig.unwrapErr i41)
          let i57 ← pure ((.error i56) : Except Zig.ErrName (Unit))
          pure (.ret i57))
        | .ok _v55 => (do
          pure .br38))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_waitUntilSetLocals Thread_ResetEvent_FutexImpl_waitUntilSetExit) with
  | .br38 => (do
    pure .rep37)
  | e => pure e

def Thread_ResetEvent_FutexImpl_waitUntilSet [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Option (BitVec 64)) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let s33 ← Zig.allocStack 48 8
  let e ← ((do
    let i3 ← pure p0
    let i4 ← pure (i3)
    match ← ((do
      let i6 ← pure i4
      let i7 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i6
      pure (.br5 i7)) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_waitUntilSetLocals Thread_ResetEvent_FutexImpl_waitUntilSetExit) with
    | .br5 v5 => (do
      let _i9 ← modify (fun s => { s with state := v5 })
      match ← ((do
        let i11 ← pure ((← get).state)
        let i12 ← pure (i11 == (0 : BitVec 32))
        if i12 then (do
          match ← ((do
            let i15 ← pure p0
            let i16 ← pure ((← get).state)
            match ← ((do
              let i18 ← pure i15
              let i19 ← Zig.cmpxchgC Zig.AtomicOrder.acquire Zig.AtomicOrder.acquire 4 i18 i16 (1 : BitVec 32)
              pure (.br17 i19)) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_waitUntilSetLocals Thread_ResetEvent_FutexImpl_waitUntilSetExit) with
            | .br17 v17 => (do
              let i21 ← pure ((v17).isSome)
              if i21 then (do
                let i23 ← Zig.optPayload v17
                pure (.br14 i23))
              else (do
                pure (.br14 (1 : BitVec 32))))
            | e => pure e) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_waitUntilSetLocals Thread_ResetEvent_FutexImpl_waitUntilSetExit) with
          | .br14 v14 => (do
            let _i26 ← modify (fun s => { s with state := v14 })
            pure .br10)
          | e => pure e)
        else (do
          pure .br10)) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_waitUntilSetLocals Thread_ResetEvent_FutexImpl_waitUntilSetExit) with
      | .br10 => (do
        match ← ((do
          let i30 ← pure ((← get).state)
          let i31 ← pure (i30 == (1 : BitVec 32))
          if i31 then (do
            let i33 ← pure (← get).futex_deadline
            let i34 ← Zig.callC (Thread_Futex_Deadline_init p1)
            let _i35 ← Zig.storeBytes i33 8 i34
            match ← ((do
              Zig.loop (Thread_ResetEvent_FutexImpl_waitUntilSet.loop37 p0 i33) Thread_ResetEvent_FutexImpl_waitUntilSet.again37) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_waitUntilSetLocals Thread_ResetEvent_FutexImpl_waitUntilSetExit) with
            | .br36 => (do
              pure .br29)
            | e => pure e)
          else (do
            pure .br29)) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_waitUntilSetLocals Thread_ResetEvent_FutexImpl_waitUntilSetExit) with
        | .br29 => (do
          let i63 ← pure ((← get).state)
          let i64 ← pure (i63 == (2 : BitVec 32))
          let _i65 ← Zig.callRC (debug_assert i64)
          pure (.ret (.ok () : Except Zig.ErrName (Unit))))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_waitUntilSetLocals Thread_ResetEvent_FutexImpl_waitUntilSetExit).run' { (default : Thread_ResetEvent_FutexImpl_waitUntilSetLocals) with futex_deadline := s33 }
  Zig.free s33
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Thread_ResetEvent_FutexImpl_waitUntilSet.loop37 Thread_ResetEvent_FutexImpl_waitUntilSet

structure Thread_ResetEvent_FutexImpl_waitLocals where
  deriving Inhabited

inductive Thread_ResetEvent_FutexImpl_waitExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br2

def Thread_ResetEvent_FutexImpl_wait [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Option (BitVec 64)) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    match ← ((do
      let i3 ← pure (p0)
      let i4 ← Zig.callC (Thread_ResetEvent_FutexImpl_isSet i3)
      let i5 ← pure (!i4)
      if i5 then (do
        let i7 ← Zig.callC (Thread_ResetEvent_FutexImpl_waitUntilSet p0 p1)
        pure (.ret i7))
      else (do
        pure .br2)) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_waitLocals Thread_ResetEvent_FutexImpl_waitExit) with
    | .br2 => (do
      pure (.ret (.ok () : Except Zig.ErrName (Unit))))
    | e => pure e) : Zig.CM Tgt Thread_ResetEvent_FutexImpl_waitLocals Thread_ResetEvent_FutexImpl_waitExit).run' (default : Thread_ResetEvent_FutexImpl_waitLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Thread_ResetEvent_FutexImpl_wait

structure Thread_ResetEvent_setLocals where
  deriving Inhabited

inductive Thread_ResetEvent_setExit where
  | ret

def Thread_ResetEvent_set (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.callC (Thread_ResetEvent_FutexImpl_set i1)
    pure .ret) : Zig.CM Tgt Thread_ResetEvent_setLocals Thread_ResetEvent_setExit).run' (default : Thread_ResetEvent_setLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Thread_ResetEvent_set

structure Thread_ResetEvent_waitLocals where
  deriving Inhabited

inductive Thread_ResetEvent_waitExit where
  | ret
  | br4

def Thread_ResetEvent_wait [Zig.Os.HasEnv] (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.callC (Thread_ResetEvent_FutexImpl_wait i1 none)
    let i3 ← pure (Zig.isNonErr i2)
    match ← ((do
      if i3 then (do
        let _i6 ← Zig.callRC (Zig.unwrapPayload i2)
        pure .br4)
      else (do
        let i8 ← Zig.callRC (Zig.unwrapErr i2)
        if i8 == "Timeout" then (do
          let _i12 ← pure (i8)
          throw (.site Thread_ResetEvent_waitLocals 13 .panic))
        else (do
          throw (.site Thread_ResetEvent_waitLocals 10 .panic)))) : Zig.CM Tgt Thread_ResetEvent_waitLocals Thread_ResetEvent_waitExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt Thread_ResetEvent_waitLocals Thread_ResetEvent_waitExit).run' (default : Thread_ResetEvent_waitLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_ResetEvent_wait

structure Thread_WaitGroup_finishLocals where
  deriving Inhabited

inductive Thread_WaitGroup_finishExit where
  | ret
  | br2 (v : BitVec 64)
  | br10

def Thread_WaitGroup_finish (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    match ← ((do
      let i3 ← pure i1
      let i4 ← Zig.atomicRmwC Zig.RmwOp.sub false Zig.AtomicOrder.acqRel 8 i3 (2 : BitVec 64)
      pure (.br2 i4)) : Zig.CM Tgt Thread_WaitGroup_finishLocals Thread_WaitGroup_finishExit) with
    | .br2 v2 => (do
      let i6 ← Zig.divTrunc false v2 (2 : BitVec 64)
      let i7 ← pure (i6)
      let i8 ← pure (Zig.gt false i7 (0 : BitVec 64))
      let _i9 ← Zig.callRC (debug_assert i8)
      match ← ((do
        let i11 ← pure (v2)
        let i12 ← pure (i11 == (3 : BitVec 64))
        if i12 then (do
          let i14 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
          let _i15 ← Zig.callC (Thread_ResetEvent_set i14)
          pure .br10)
        else (do
          pure .br10)) : Zig.CM Tgt Thread_WaitGroup_finishLocals Thread_WaitGroup_finishExit) with
      | .br10 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Thread_WaitGroup_finishLocals Thread_WaitGroup_finishExit).run' (default : Thread_WaitGroup_finishLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_WaitGroup_finish

structure Thread_WaitGroup_startManyLocals where
  deriving Inhabited

inductive Thread_WaitGroup_startManyExit where
  | ret
  | br4 (v : BitVec 64)

def Thread_WaitGroup_startMany (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.mul false (2 : BitVec 64) p1
    match ← ((do
      let i5 ← pure i2
      let i6 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.relaxed 8 i5 i3
      pure (.br4 i6)) : Zig.CM Tgt Thread_WaitGroup_startManyLocals Thread_WaitGroup_startManyExit) with
    | .br4 v4 => (do
      let i8 ← Zig.divTrunc false v4 (2 : BitVec 64)
      let i9 ← pure (i8)
      let i10 ← pure (Zig.lt false i9 (9223372036854775807 : BitVec 64))
      let _i11 ← Zig.callRC (debug_assert i10)
      pure .ret)
    | e => pure e) : Zig.CM Tgt Thread_WaitGroup_startManyLocals Thread_WaitGroup_startManyExit).run' (default : Thread_WaitGroup_startManyLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_WaitGroup_startMany

structure Thread_WaitGroup_waitLocals where
  deriving Inhabited

inductive Thread_WaitGroup_waitExit where
  | ret
  | br2 (v : BitVec 64)
  | br10

def Thread_WaitGroup_wait [Zig.Os.HasEnv] (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    match ← ((do
      let i3 ← pure i1
      let i4 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.acquire 8 i3 (1 : BitVec 64)
      pure (.br2 i4)) : Zig.CM Tgt Thread_WaitGroup_waitLocals Thread_WaitGroup_waitExit) with
    | .br2 v2 => (do
      let i6 ← pure (v2 &&& (1 : BitVec 64))
      let i7 ← pure (i6)
      let i8 ← pure (i7 == (0 : BitVec 64))
      let _i9 ← Zig.callRC (debug_assert i8)
      match ← ((do
        let i11 ← Zig.divTrunc false v2 (2 : BitVec 64)
        let i12 ← pure (i11)
        let i13 ← pure (Zig.gt false i12 (0 : BitVec 64))
        if i13 then (do
          let i15 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
          let _i16 ← Zig.callC (Thread_ResetEvent_wait i15)
          pure .br10)
        else (do
          pure .br10)) : Zig.CM Tgt Thread_WaitGroup_waitLocals Thread_WaitGroup_waitExit) with
      | .br10 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Thread_WaitGroup_waitLocals Thread_WaitGroup_waitExit).run' (default : Thread_WaitGroup_waitLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_WaitGroup_wait

structure math_cast__anon_2b9567ead782Locals where
  deriving Inhabited

inductive math_cast__anon_2b9567ead782Exit where
  | ret (v : Option (BitVec 64))

def math_cast__anon_2b9567ead782 (p0 : BitVec 64) : Zig.Result (Option (BitVec 64)) := do
  let e ← ((do
    let i1 ← Zig.intCast false false 64 p0
    let i2 ← pure (some i1)
    pure (.ret i2)) : Zig.M math_cast__anon_2b9567ead782Locals math_cast__anon_2b9567ead782Exit).run' (default : math_cast__anon_2b9567ead782Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_cast__anon_2b9567ead782

structure math_cast__anon_2f5a3df7df5eLocals where
  deriving Inhabited

inductive math_cast__anon_2f5a3df7df5eExit where
  | ret (v : Option (BitVec 64))

def math_cast__anon_2f5a3df7df5e (p0 : BitVec 64) : Zig.Result (Option (BitVec 64)) := do
  let e ← ((do
    let i1 ← Zig.intCast false false 64 p0
    let i2 ← pure (some i1)
    pure (.ret i2)) : Zig.M math_cast__anon_2f5a3df7df5eLocals math_cast__anon_2f5a3df7df5eExit).run' (default : math_cast__anon_2f5a3df7df5eLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_cast__anon_2f5a3df7df5e

structure math_cast__anon_4376e7868860Locals where
  deriving Inhabited

inductive math_cast__anon_4376e7868860Exit where
  | ret (v : Option (BitVec 64))

def math_cast__anon_4376e7868860 (p0 : BitVec 64) : Zig.Result (Option (BitVec 64)) := do
  let e ← ((do
    let i1 ← pure (Zig.lt true p0 (0 : BitVec 64))
    if i1 then (do
      pure (.ret none))
    else (do
      let i4 ← Zig.intCast true false 64 p0
      let i5 ← pure (some i4)
      pure (.ret i5))) : Zig.M math_cast__anon_4376e7868860Locals math_cast__anon_4376e7868860Exit).run' (default : math_cast__anon_4376e7868860Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_cast__anon_4376e7868860

structure math_cast__anon_6cb80e012849Locals where
  deriving Inhabited

inductive math_cast__anon_6cb80e012849Exit where
  | ret (v : Option (BitVec 32))

def math_cast__anon_6cb80e012849 (p0 : BitVec 64) : Zig.Result (Option (BitVec 32)) := do
  let e ← ((do
    let i1 ← pure (Zig.gt false p0 (4294967295 : BitVec 64))
    if i1 then (do
      pure (.ret none))
    else (do
      let i4 ← Zig.intCast false false 32 p0
      let i5 ← pure (some i4)
      pure (.ret i5))) : Zig.M math_cast__anon_6cb80e012849Locals math_cast__anon_6cb80e012849Exit).run' (default : math_cast__anon_6cb80e012849Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_cast__anon_6cb80e012849

structure math_cast__anon_7b3bcc53abd1Locals where
  deriving Inhabited

inductive math_cast__anon_7b3bcc53abd1Exit where
  | ret (v : Option (BitVec 64))

def math_cast__anon_7b3bcc53abd1 (p0 : BitVec 64) : Zig.Result (Option (BitVec 64)) := do
  let e ← ((do
    let i1 ← Zig.intCast false false 64 p0
    let i2 ← pure (some i1)
    pure (.ret i2)) : Zig.M math_cast__anon_7b3bcc53abd1Locals math_cast__anon_7b3bcc53abd1Exit).run' (default : math_cast__anon_7b3bcc53abd1Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_cast__anon_7b3bcc53abd1

structure math_cast__anon_8cd0f41354afLocals where
  deriving Inhabited

inductive math_cast__anon_8cd0f41354afExit where
  | ret (v : Option (BitVec 64))

def math_cast__anon_8cd0f41354af (p0 : BitVec 64) : Zig.Result (Option (BitVec 64)) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← pure (Zig.lt true i1 (0 : BitVec 64))
    if i2 then (do
      pure (.ret none))
    else (do
      let i5 ← Zig.intCast true false 64 p0
      let i6 ← pure (some i5)
      pure (.ret i6))) : Zig.M math_cast__anon_8cd0f41354afLocals math_cast__anon_8cd0f41354afExit).run' (default : math_cast__anon_8cd0f41354afLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_cast__anon_8cd0f41354af

structure math_cast__anon_a441fe5c00bfLocals where
  deriving Inhabited

inductive math_cast__anon_a441fe5c00bfExit where
  | ret (v : Option (BitVec 32))

def math_cast__anon_a441fe5c00bf (p0 : BitVec 64) : Zig.Result (Option (BitVec 32)) := do
  let e ← ((do
    let i1 ← pure (Zig.gt true p0 (4294967295 : BitVec 64))
    if i1 then (do
      pure (.ret none))
    else (do
      let i4 ← pure (Zig.lt true p0 (0 : BitVec 64))
      if i4 then (do
        pure (.ret none))
      else (do
        let i7 ← Zig.intCast true false 32 p0
        let i8 ← pure (some i7)
        pure (.ret i8)))) : Zig.M math_cast__anon_a441fe5c00bfLocals math_cast__anon_a441fe5c00bfExit).run' (default : math_cast__anon_a441fe5c00bfLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_cast__anon_a441fe5c00bf

structure math_cast__anon_d01f993b9105Locals where
  deriving Inhabited

inductive math_cast__anon_d01f993b9105Exit where
  | ret (v : Option (BitVec 64))

def math_cast__anon_d01f993b9105 (p0 : BitVec 64) : Zig.Result (Option (BitVec 64)) := do
  let e ← ((do
    let i1 ← pure (Zig.lt true p0 (0 : BitVec 64))
    if i1 then (do
      pure (.ret none))
    else (do
      let i4 ← Zig.intCast true false 64 p0
      let i5 ← pure (some i4)
      pure (.ret i5))) : Zig.M math_cast__anon_d01f993b9105Locals math_cast__anon_d01f993b9105Exit).run' (default : math_cast__anon_d01f993b9105Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_cast__anon_d01f993b9105

structure math_cast__anon_dba67a79ed10Locals where
  deriving Inhabited

inductive math_cast__anon_dba67a79ed10Exit where
  | ret (v : Option (BitVec 32))

def math_cast__anon_dba67a79ed10 (p0 : BitVec 64) : Zig.Result (Option (BitVec 32)) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← pure (Zig.gt false i1 (4294967295 : BitVec 64))
    if i2 then (do
      pure (.ret none))
    else (do
      let i5 ← Zig.intCast false false 32 p0
      let i6 ← pure (some i5)
      pure (.ret i6))) : Zig.M math_cast__anon_dba67a79ed10Locals math_cast__anon_dba67a79ed10Exit).run' (default : math_cast__anon_dba67a79ed10Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_cast__anon_dba67a79ed10

structure math_cast__anon_ef02deb41d7fLocals where
  deriving Inhabited

inductive math_cast__anon_ef02deb41d7fExit where
  | ret (v : Option (BitVec 7))

def math_cast__anon_ef02deb41d7f (p0 : BitVec 64) : Zig.Result (Option (BitVec 7)) := do
  let e ← ((do
    let i1 ← pure (Zig.gt false p0 (127 : BitVec 64))
    if i1 then (do
      pure (.ret none))
    else (do
      let i4 ← Zig.intCast false false 7 p0
      let i5 ← pure (some i4)
      pure (.ret i5))) : Zig.M math_cast__anon_ef02deb41d7fLocals math_cast__anon_ef02deb41d7fExit).run' (default : math_cast__anon_ef02deb41d7fLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_cast__anon_ef02deb41d7f

structure math_order__anon_88b814a058f5Locals where
  deriving Inhabited

inductive math_order__anon_88b814a058f5Exit where
  | ret (v : math_Order)

def math_order__anon_88b814a058f5 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (math_Order) := do
  let e ← ((do
    let i2 ← pure (p0 == p1)
    if i2 then (do
      pure (.ret math_Order.eq))
    else (do
      let i5 ← pure (Zig.lt false p0 p1)
      if i5 then (do
        pure (.ret math_Order.lt))
      else (do
        let i8 ← pure (Zig.gt false p0 p1)
        if i8 then (do
          pure (.ret math_Order.gt))
        else (do
          throw (.site math_order__anon_88b814a058f5Locals 11 .unreachable))))) : Zig.M math_order__anon_88b814a058f5Locals math_order__anon_88b814a058f5Exit).run' (default : math_order__anon_88b814a058f5Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_order__anon_88b814a058f5

structure math_sub__anon_2645c921d0aaLocals where
  deriving Inhabited

inductive math_sub__anon_2645c921d0aaExit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br3

def math_sub__anon_2645c921d0aa (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (Except Zig.ErrName (BitVec 64)) := do
  let e ← ((do
    let i2 ← pure (Zig.subWithOverflow true p0 p1)
    match ← ((do
      let i4 ← pure ((i2).2)
      let i5 ← pure (i4 != (0 : BitVec 1))
      if i5 then (do
        pure (.ret (.error "Overflow" : Except Zig.ErrName (BitVec 64))))
      else (do
        pure .br3)) : Zig.M math_sub__anon_2645c921d0aaLocals math_sub__anon_2645c921d0aaExit) with
    | .br3 => (do
      let i9 ← pure ((i2).1)
      let i10 ← pure ((.ok i9) : Except Zig.ErrName (BitVec 64))
      pure (.ret i10))
    | e => pure e) : Zig.M math_sub__anon_2645c921d0aaLocals math_sub__anon_2645c921d0aaExit).run' (default : math_sub__anon_2645c921d0aaLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] math_sub__anon_2645c921d0aa

structure math_sub__anon_b9091a243743Locals where
  deriving Inhabited

inductive math_sub__anon_b9091a243743Exit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br3

def math_sub__anon_b9091a243743 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (Except Zig.ErrName (BitVec 64)) := do
  let e ← ((do
    let i2 ← pure (Zig.subWithOverflow false p0 p1)
    match ← ((do
      let i4 ← pure ((i2).2)
      let i5 ← pure (i4 != (0 : BitVec 1))
      if i5 then (do
        pure (.ret (.error "Overflow" : Except Zig.ErrName (BitVec 64))))
      else (do
        pure .br3)) : Zig.M math_sub__anon_b9091a243743Locals math_sub__anon_b9091a243743Exit) with
    | .br3 => (do
      let i9 ← pure ((i2).1)
      let i10 ← pure ((.ok i9) : Except Zig.ErrName (BitVec 64))
      pure (.ret i10))
    | e => pure e) : Zig.M math_sub__anon_b9091a243743Locals math_sub__anon_b9091a243743Exit).run' (default : math_sub__anon_b9091a243743Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] math_sub__anon_b9091a243743

structure producerLocals where
  deriving Inhabited

inductive producerExit where
  | ret

def producer (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.callC (Thread_Mutex_lock i1)
    let i3 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let _i4 ← Zig.store (α := BitVec 32) 4 i3 (7 : BitVec 32)
    let i5 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
    let _i6 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i5 true)
    let i7 ← pure p0
    let _i8 ← Zig.callC (Thread_Mutex_unlock i7)
    let i9 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let _i10 ← Zig.callC (Thread_Condition_signal i9)
    let i11 ← Zig.callMC (Zig.ptrProject p0 (·.add 12))
    let _i12 ← Zig.callC (Thread_ResetEvent_set i11)
    pure .ret) : Zig.CM Tgt producerLocals producerExit).run' (default : producerLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] producer

structure handoffLocals where
  b : Zig.Ptr
  deriving Inhabited

inductive handoffExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br13
  | br11
  | rep12

def handoff.again12 : handoffExit → Bool
  | .rep12 => true
  | _ => false

def handoff.loop12 [Zig.Os.HasEnv] (i0 : Zig.Ptr) : Zig.CM Tgt handoffLocals handoffExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i14 ← Zig.callMC (Zig.ptrProject i0 (·.add 20))
    let i15 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 i14)
    let i16 ← pure (!i15)
    if i16 then (do
      let i18 ← Zig.callMC (Zig.ptrProject i0 (·.add 4))
      let i19 ← pure i0
      let _i20 ← Zig.callC (Thread_Condition_wait i18 i19)
      pure .br13)
    else (do
      pure .br11)) : Zig.CM Tgt handoffLocals handoffExit) with
  | .br13 => (do
    pure .rep12)
  | e => pure e

def handoff [Zig.Os.HasEnv]  : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s0 ← Zig.allocStack 24 4
  let e ← ((do
    let i0 ← pure (← get).b
    let _i1 ← Zig.store (α := Box) 4 i0 ({ m := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Mutex_FutexImpl) } : Thread_Mutex), c := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Condition_FutexImpl) } : Thread_Condition), ready := false, done := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_ResetEvent_FutexImpl) } : Thread_ResetEvent), v := (0 : BitVec 32) } : Box)
    let i2 ← pure (i0)
    let i3 ← Zig.spawnC (Tgt.producer i2)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure (i5)
      let i7 ← pure ((.error i6) : Except Zig.ErrName (BitVec 32))
      pure (.ret i7))
    | .ok v4 => (do
      let i9 ← pure i0
      let _i10 ← Zig.callC (Thread_Mutex_lock i9)
      match ← ((do
        Zig.loop (handoff.loop12 i0) handoff.again12) : Zig.CM Tgt handoffLocals handoffExit) with
      | .br11 => (do
        let i24 ← Zig.callMC (Zig.ptrProject i0 (·.add 16))
        let i25 ← Zig.load (BitVec 32) 4 i24
        let i26 ← pure i0
        let _i27 ← Zig.callC (Thread_Mutex_unlock i26)
        let i28 ← Zig.callMC (Zig.ptrProject i0 (·.add 12))
        let _i29 ← Zig.callC (Thread_ResetEvent_wait i28)
        let _i30 ← Zig.joinC v4
        let i31 ← pure ((.ok i25) : Except Zig.ErrName (BitVec 32))
        pure (.ret i31))
      | e => pure e)) : Zig.CM Tgt handoffLocals handoffExit).run' { (default : handoffLocals) with b := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] handoff.loop12 handoff

structure producerAllLocals where
  deriving Inhabited

inductive producerAllExit where
  | ret

def producerAll (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.callC (Thread_Mutex_lock i1)
    let i3 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let _i4 ← Zig.store (α := BitVec 32) 4 i3 (7 : BitVec 32)
    let i5 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
    let _i6 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.store (α := Bool) 1 i5 true)
    let i7 ← pure p0
    let _i8 ← Zig.callC (Thread_Mutex_unlock i7)
    let i9 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let _i10 ← Zig.callC (Thread_Condition_broadcast i9)
    let i11 ← Zig.callMC (Zig.ptrProject p0 (·.add 12))
    let _i12 ← Zig.callC (Thread_ResetEvent_set i11)
    pure .ret) : Zig.CM Tgt producerAllLocals producerAllExit).run' (default : producerAllLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] producerAll

structure handoffAllLocals where
  b : Zig.Ptr
  deriving Inhabited

inductive handoffAllExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br13
  | br11
  | rep12

def handoffAll.again12 : handoffAllExit → Bool
  | .rep12 => true
  | _ => false

def handoffAll.loop12 [Zig.Os.HasEnv] (i0 : Zig.Ptr) : Zig.CM Tgt handoffAllLocals handoffAllExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i14 ← Zig.callMC (Zig.ptrProject i0 (·.add 20))
    let i15 ← (letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.load (Bool) 1 i14)
    let i16 ← pure (!i15)
    if i16 then (do
      let i18 ← Zig.callMC (Zig.ptrProject i0 (·.add 4))
      let i19 ← pure i0
      let _i20 ← Zig.callC (Thread_Condition_wait i18 i19)
      pure .br13)
    else (do
      pure .br11)) : Zig.CM Tgt handoffAllLocals handoffAllExit) with
  | .br13 => (do
    pure .rep12)
  | e => pure e

def handoffAll [Zig.Os.HasEnv]  : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s0 ← Zig.allocStack 24 4
  let e ← ((do
    let i0 ← pure (← get).b
    let _i1 ← Zig.store (α := Box) 4 i0 ({ m := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Mutex_FutexImpl) } : Thread_Mutex), c := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Condition_FutexImpl) } : Thread_Condition), ready := false, done := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_ResetEvent_FutexImpl) } : Thread_ResetEvent), v := (0 : BitVec 32) } : Box)
    let i2 ← pure (i0)
    let i3 ← Zig.spawnC (Tgt.producerAll i2)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure (i5)
      let i7 ← pure ((.error i6) : Except Zig.ErrName (BitVec 32))
      pure (.ret i7))
    | .ok v4 => (do
      let i9 ← pure i0
      let _i10 ← Zig.callC (Thread_Mutex_lock i9)
      match ← ((do
        Zig.loop (handoffAll.loop12 i0) handoffAll.again12) : Zig.CM Tgt handoffAllLocals handoffAllExit) with
      | .br11 => (do
        let i24 ← Zig.callMC (Zig.ptrProject i0 (·.add 16))
        let i25 ← Zig.load (BitVec 32) 4 i24
        let i26 ← pure i0
        let _i27 ← Zig.callC (Thread_Mutex_unlock i26)
        let i28 ← Zig.callMC (Zig.ptrProject i0 (·.add 12))
        let _i29 ← Zig.callC (Thread_ResetEvent_wait i28)
        let _i30 ← Zig.joinC v4
        let i31 ← pure ((.ok i25) : Except Zig.ErrName (BitVec 32))
        pure (.ret i31))
      | e => pure e)) : Zig.CM Tgt handoffAllLocals handoffAllExit).run' { (default : handoffAllLocals) with b := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] handoffAll.loop12 handoffAll

structure workLocals where
  local1 : BitVec 64
  deriving Inhabited

inductive workExit where
  | ret
  | br6
  | br3
  | rep4

def work.again4 : workExit → Bool
  | .rep4 => true
  | _ => false

def work.loop4 (p0 : Zig.Ptr) : Zig.CM Tgt workLocals workExit := do
  Zig.callMC Zig.tick
  let i5 ← pure ((← get).local1)
  match ← ((do
    let i7 ← pure (i5)
    let i8 ← pure (Zig.lt false i7 (2 : BitVec 64))
    if i8 then (do
      let i10 ← pure p0
      let _i11 ← Zig.callC (Thread_Mutex_lock i10)
      let i12 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
      let i13 ← Zig.load (BitVec 32) 4 i12
      let i14 ← Zig.add false i13 (1 : BitVec 32)
      let _i15 ← Zig.store (α := BitVec 32) 4 i12 i14
      let i16 ← pure p0
      let _i17 ← Zig.callC (Thread_Mutex_unlock i16)
      pure .br6)
    else (do
      pure .br3)) : Zig.CM Tgt workLocals workExit) with
  | .br6 => (do
    let i20 ← Zig.add false i5 (1 : BitVec 64) (safe := false)
    let _i21 ← modify (fun s => { s with local1 := i20 })
    pure .rep4)
  | e => pure e

def work (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (work.loop4 p0) work.again4) : Zig.CM Tgt workLocals workExit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt workLocals workExit).run' (default : workLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] work.loop4 work

structure mutexCounterLocals where
  c : Zig.Ptr
  deriving Inhabited

inductive mutexCounterExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def mutexCounter  : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s0 ← Zig.allocStack 8 4
  let e ← ((do
    let i0 ← pure (← get).c
    let _i1 ← Zig.store (α := Counter) 4 i0 ({ m := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Mutex_FutexImpl) } : Thread_Mutex), n := (0 : BitVec 32) } : Counter)
    let i2 ← pure (i0)
    let i3 ← Zig.spawnC (Tgt.work i2)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure (i5)
      let i7 ← pure ((.error i6) : Except Zig.ErrName (BitVec 32))
      pure (.ret i7))
    | .ok v4 => (do
      let _i9 ← Zig.callC (work i0)
      let _i10 ← Zig.joinC v4
      let i11 ← Zig.load (Counter) 4 i0
      let i12 ← pure ((i11).n)
      let i13 ← pure ((.ok i12) : Except Zig.ErrName (BitVec 32))
      pure (.ret i13))) : Zig.CM Tgt mutexCounterLocals mutexCounterExit).run' { (default : mutexCounterLocals) with c := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] mutexCounter

structure taskLocals where
  deriving Inhabited

inductive taskExit where
  | ret

def task (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let _i2 ← Zig.callC (Thread_Mutex_lock i1)
    let i3 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
    let i4 ← Zig.load (BitVec 32) 4 i3
    let i5 ← Zig.add false i4 (1 : BitVec 32)
    let _i6 ← Zig.store (α := BitVec 32) 4 i3 i5
    let i7 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let _i8 ← Zig.callC (Thread_Mutex_unlock i7)
    let i9 ← pure p0
    let _i10 ← Zig.callC (Thread_WaitGroup_finish i9)
    pure .ret) : Zig.CM Tgt taskLocals taskExit).run' (default : taskLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] task

structure waitGroupLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive waitGroupExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def waitGroup [Zig.Os.HasEnv]  : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s0 ← Zig.allocStack 24 8
  let e ← ((do
    let i0 ← pure (← get).s
    let _i1 ← Zig.store (α := Tally) 8 i0 ({ wg := ({ state := ({ raw := (0 : BitVec 64) } : atomic_Value_usize), event := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_ResetEvent_FutexImpl) } : Thread_ResetEvent) } : Thread_WaitGroup), m := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Mutex_FutexImpl) } : Thread_Mutex), n := (0 : BitVec 32) } : Tally)
    let i2 ← pure i0
    let _i3 ← Zig.callC (Thread_WaitGroup_startMany i2 (2 : BitVec 64))
    let i4 ← pure (i0)
    let i5 ← Zig.spawnC (Tgt.task i4)
    match i5 with
    | .error _ => (do
      let i7 ← Zig.callRC (Zig.unwrapErr i5)
      let i8 ← pure (i7)
      let i9 ← pure ((.error i8) : Except Zig.ErrName (BitVec 32))
      pure (.ret i9))
    | .ok v6 => (do
      let i11 ← pure (i0)
      let i12 ← Zig.spawnC (Tgt.task i11)
      match i12 with
      | .error _ => (do
        let i14 ← Zig.callRC (Zig.unwrapErr i12)
        let _i15 ← Zig.joinC v6
        let i16 ← pure (i14)
        let i17 ← pure ((.error i16) : Except Zig.ErrName (BitVec 32))
        pure (.ret i17))
      | .ok v13 => (do
        let i19 ← pure i0
        let _i20 ← Zig.callC (Thread_WaitGroup_wait i19)
        let i21 ← Zig.load (Tally) 8 i0
        let i22 ← pure ((i21).n)
        let _i23 ← Zig.joinC v6
        let _i24 ← Zig.joinC v13
        let i25 ← pure ((.ok i22) : Except Zig.ErrName (BitVec 32))
        pure (.ret i25)))) : Zig.CM Tgt waitGroupLocals waitGroupExit).run' { (default : waitGroupLocals) with s := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] waitGroup

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit
  | .producer a => discard (producer a)
  | .producerAll a => discard (producerAll a)
  | .work a => discard (work a)
  | .task a => discard (task a)

attribute [zig_run] dispatch

end Threadsync.Gen.V0_14_1.H_6c696e7578