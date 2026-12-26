-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.16-musl","zig_version":"0.15.2"}}
import ZigLean


namespace ThreadRwLock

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

structure atomic_Value_u32 where
  raw : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_u32 :=
  Zig.Enc.record 4 4 (fun (v : atomic_Value_u32) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_u32)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 32)))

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

structure Thread_Semaphore where
  mutex : Thread_Mutex
  cond : Thread_Condition
  permits : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Thread_Semaphore :=
  Zig.Enc.record 24 8 (fun (v : Thread_Semaphore) => (v.mutex, v.cond, v.permits)) (fun t => ({ mutex := t.1, cond := t.2.1, permits := t.2.2 } : Thread_Semaphore)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Thread_Mutex)) (Zig.Enc.Parts.cons 12 (inferInstance : Zig.Enc (Thread_Condition)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 64)))))

structure Thread_RwLock_DefaultRwLock where
  state : BitVec 64
  mutex : Thread_Mutex
  semaphore : Thread_Semaphore
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Thread_RwLock_DefaultRwLock :=
  Zig.Enc.record 40 8 (fun (v : Thread_RwLock_DefaultRwLock) => (v.state, v.mutex, v.semaphore)) (fun t => ({ state := t.1, mutex := t.2.1, semaphore := t.2.2 } : Thread_RwLock_DefaultRwLock)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 32 (inferInstance : Zig.Enc (Thread_Mutex)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Thread_Semaphore)))))

structure Thread_RwLock where
  impl : Thread_RwLock_DefaultRwLock
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Thread_RwLock :=
  Zig.Enc.record 40 8 (fun (v : Thread_RwLock) => (v.impl)) (fun t => ({ impl := t } : Thread_RwLock)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Thread_RwLock_DefaultRwLock)))

structure Shared where
  l : Thread_RwLock
  n : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Shared :=
  Zig.Enc.record 48 8 (fun (v : Shared) => (v.l, v.n)) (fun t => ({ l := t.1, n := t.2 } : Shared)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Thread_RwLock)) (Zig.Enc.Parts.last 40 (inferInstance : Zig.Enc (BitVec 32))))

structure SemCounter where
  s : Thread_Semaphore
  n : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc SemCounter :=
  Zig.Enc.record 32 8 (fun (v : SemCounter) => (v.s, v.n)) (fun t => ({ s := t.1, n := t.2 } : SemCounter)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Thread_Semaphore)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (BitVec 32))))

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

inductive os_linux_FUTEX_COMMAND where
  | WAIT
  | WAKE
  | FD
  | REQUEUE
  | CMP_REQUEUE
  | WAKE_OP
  | LOCK_PI
  | UNLOCK_PI
  | TRYLOCK_PI
  | WAIT_BITSET
  | WAKE_BITSET
  | WAIT_REQUEUE_PI
  | CMP_REQUEUE_PI
  deriving Repr, Inhabited, DecidableEq

def os_linux_FUTEX_COMMAND.toBits : os_linux_FUTEX_COMMAND → BitVec 7
  | .WAIT => (0 : BitVec 7)
  | .WAKE => (1 : BitVec 7)
  | .FD => (2 : BitVec 7)
  | .REQUEUE => (3 : BitVec 7)
  | .CMP_REQUEUE => (4 : BitVec 7)
  | .WAKE_OP => (5 : BitVec 7)
  | .LOCK_PI => (6 : BitVec 7)
  | .UNLOCK_PI => (7 : BitVec 7)
  | .TRYLOCK_PI => (8 : BitVec 7)
  | .WAIT_BITSET => (9 : BitVec 7)
  | .WAKE_BITSET => (10 : BitVec 7)
  | .WAIT_REQUEUE_PI => (11 : BitVec 7)
  | .CMP_REQUEUE_PI => (12 : BitVec 7)

def os_linux_FUTEX_COMMAND.tags : Zig.TagTree os_linux_FUTEX_COMMAND :=
  (.node (.node (.node (.node .nil 0 .WAIT .nil) 1 .WAKE (.node .nil 2 .FD .nil)) 3 .REQUEUE (.node (.node .nil 4 .CMP_REQUEUE .nil) 5 .WAKE_OP .nil)) 6 .LOCK_PI (.node (.node (.node .nil 7 .UNLOCK_PI .nil) 8 .TRYLOCK_PI (.node .nil 9 .WAIT_BITSET .nil)) 10 .WAKE_BITSET (.node (.node .nil 11 .WAIT_REQUEUE_PI .nil) 12 .CMP_REQUEUE_PI .nil)))

def os_linux_FUTEX_COMMAND.ofInt? (v : Int) : Option os_linux_FUTEX_COMMAND := Zig.TagTree.find? os_linux_FUTEX_COMMAND.tags v

def os_linux_FUTEX_COMMAND.isNamed (_ : os_linux_FUTEX_COMMAND) : Bool := true

instance : Zig.Packed os_linux_FUTEX_COMMAND 7 where
  toBits := os_linux_FUTEX_COMMAND.toBits
  ofBits b := (os_linux_FUTEX_COMMAND.ofInt? (Zig.val false b)).getD default
  valid b := (os_linux_FUTEX_COMMAND.ofInt? (Zig.val false b)).isSome

structure os_linux_FUTEX_OP where
  cmd : os_linux_FUTEX_COMMAND
  «private» : Bool
  realtime : Bool
  _reserved : BitVec 23
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed os_linux_FUTEX_OP 32 where
  toBits v := ((Zig.Packed.toBits v.cmd).setWidth 32 <<< 0) ||| ((Zig.Packed.toBits v.«private»).setWidth 32 <<< 7) ||| ((Zig.Packed.toBits v.realtime).setWidth 32 <<< 8) ||| ((Zig.Packed.toBits v._reserved).setWidth 32 <<< 9)
  ofBits b := { cmd := Zig.Packed.get b 0, «private» := Zig.Packed.get b 7, realtime := Zig.Packed.get b 8, _reserved := Zig.Packed.get b 9 }
  valid b := Zig.Packed.validAt (os_linux_FUTEX_COMMAND) b 0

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
  | writer (a : Zig.Ptr)
  | semWork (a : Zig.Ptr)
  | tryWriter (a : Zig.Ptr)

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
  | br9

def Thread_Futex_LinuxImpl_wake (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← pure (i2)
    let i4 ← pure (Zig.min false (2147483647 : BitVec 32) p1)
    let i5 ← Zig.intCast false false 31 i4 (safe := false)
    let i6 ← Zig.intCast false false 32 i5 (safe := false)
    let i7 ← Zig.callC (Zig.Os.Linux.futex_3arg i3 (Zig.Packed.toBits ({ cmd := os_linux_FUTEX_COMMAND.WAKE, «private» := true, realtime := false, _reserved := (0 : BitVec 23) } : os_linux_FUTEX_OP)) i6)
    let i8 ← Zig.callRC (os_linux_errnoFromSyscall i7)
    match ← ((do
      if i8 == os_linux_E__enum_1.SUCCESS then (do
        pure .br9)
      else (do
        if i8 == os_linux_E__enum_1.INVAL then (do
          pure .br9)
        else (do
          if i8 == os_linux_E__enum_1.FAULT then (do
            pure .br9)
          else (do
            throw (.site Thread_Futex_LinuxImpl_wakeLocals 11 .unreachable))))) : Zig.CM Tgt Thread_Futex_LinuxImpl_wakeLocals Thread_Futex_LinuxImpl_wakeExit) with
    | .br9 => (do
      pure .ret)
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
  | br21 (v : Option (Zig.Ptr))
  | br29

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
      match ← ((do
        let i22 ← pure ((p2).isSome)
        if i22 then (do
          let i24 ← pure (some i3)
          pure (.br21 i24))
        else (do
          pure (.br21 none))) : Zig.CM Tgt Thread_Futex_LinuxImpl_waitLocals Thread_Futex_LinuxImpl_waitExit) with
      | .br21 v21 => (do
        let i27 ← Zig.callC (Zig.Os.Linux.futex_4arg i20 (Zig.Packed.toBits ({ cmd := os_linux_FUTEX_COMMAND.WAIT, «private» := true, realtime := false, _reserved := (0 : BitVec 23) } : os_linux_FUTEX_OP)) p1 v21)
        let i28 ← Zig.callRC (os_linux_errnoFromSyscall i27)
        match ← ((do
          if i28 == os_linux_E__enum_1.SUCCESS then (do
            pure .br29)
          else (do
            if i28 == os_linux_E__enum_1.INTR then (do
              pure .br29)
            else (do
              if i28 == os_linux_E__enum_1.AGAIN then (do
                pure .br29)
              else (do
                if i28 == os_linux_E__enum_1.TIMEDOUT then (do
                  let i36 ← pure ((p2).isSome)
                  let _i37 ← Zig.callRC (debug_assert i36)
                  pure (.ret (.error "Timeout" : Except Zig.ErrName (Unit))))
                else (do
                  if i28 == os_linux_E__enum_1.INVAL then (do
                    pure .br29)
                  else (do
                    if i28 == os_linux_E__enum_1.FAULT then (do
                      throw (.site Thread_Futex_LinuxImpl_waitLocals 40 .unreachable))
                    else (do
                      throw (.site Thread_Futex_LinuxImpl_waitLocals 31 .unreachable)))))))) : Zig.CM Tgt Thread_Futex_LinuxImpl_waitLocals Thread_Futex_LinuxImpl_waitExit) with
        | .br29 => (do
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
        pure .br4)
      else (do
        let i7 ← Zig.callRC (Zig.unwrapErr i2)
        if i7 == "Timeout" then (do
          let _i11 ← pure (i7)
          throw (.site Thread_Futex_waitLocals 12 .panic))
        else (do
          throw (.site Thread_Futex_waitLocals 9 .panic)))) : Zig.CM Tgt Thread_Futex_waitLocals Thread_Futex_waitExit) with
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
  | br58 (v : Option (BitVec 32))
  | br55 (v : BitVec 32)
  | br51
  | br46
  | br44
  | br78 (v : Option (BitVec 32))
  | br75 (v : BitVec 32)
  | br43
  | br94 (v : BitVec 32)
  | br101 (v : BitVec 32)
  | br120 (v : Option (BitVec 32))
  | br117 (v : BitVec 32)
  | br113
  | br108
  | br106
  | rep45
  | rep42
  | rep107
  | rep29

def Thread_Condition_FutexImpl_wait.again107 : Thread_Condition_FutexImpl_waitExit → Bool
  | .rep107 => true
  | _ => false

def Thread_Condition_FutexImpl_wait.again45 : Thread_Condition_FutexImpl_waitExit → Bool
  | .rep45 => true
  | _ => false

def Thread_Condition_FutexImpl_wait.again42 : Thread_Condition_FutexImpl_waitExit → Bool
  | .rep42 => true
  | _ => false

def Thread_Condition_FutexImpl_wait.again29 : Thread_Condition_FutexImpl_waitExit → Bool
  | .rep29 => true
  | _ => false

def Thread_Condition_FutexImpl_wait.loop107 [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i109 ← pure ((← get).state)
    let i110 ← pure (i109 &&& (4294901760 : BitVec 32))
    let i111 ← pure (i110 != (0 : BitVec 32))
    if i111 then (do
      match ← ((do
        let i114 ← pure ((← get).state)
        let i115 ← Zig.sub false i114 (1 : BitVec 32)
        let i116 ← Zig.sub false i115 (65536 : BitVec 32)
        match ← ((do
          let i118 ← pure p0
          let i119 ← pure ((← get).state)
          match ← ((do
            let i121 ← pure i118
            let i122 ← Zig.cmpxchgWeakC Zig.AtomicOrder.acquire Zig.AtomicOrder.relaxed 4 i121 i119 i116
            pure (.br120 i122)) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
          | .br120 v120 => (do
            let i124 ← pure ((v120).isSome)
            if i124 then (do
              let i126 ← Zig.optPayload v120
              pure (.br117 i126))
            else (do
              let _i128 ← Zig.callC (Thread_Mutex_lock p1)
              pure (.ret (.ok () : Except Zig.ErrName (Unit)))))
          | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
        | .br117 v117 => (do
          let _i130 ← modify (fun s => { s with state := v117 })
          pure .br113)
        | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
      | .br113 => (do
        pure .br108)
      | e => pure e)
    else (do
      pure .br106)) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
  | .br108 => (do
    pure .rep107)
  | e => pure e

def Thread_Condition_FutexImpl_wait.loop45 [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i47 ← pure ((← get).state)
    let i48 ← pure (i47 &&& (4294901760 : BitVec 32))
    let i49 ← pure (i48 != (0 : BitVec 32))
    if i49 then (do
      match ← ((do
        let i52 ← pure ((← get).state)
        let i53 ← Zig.sub false i52 (1 : BitVec 32)
        let i54 ← Zig.sub false i53 (65536 : BitVec 32)
        match ← ((do
          let i56 ← pure p0
          let i57 ← pure ((← get).state)
          match ← ((do
            let i59 ← pure i56
            let i60 ← Zig.cmpxchgWeakC Zig.AtomicOrder.acquire Zig.AtomicOrder.relaxed 4 i59 i57 i54
            pure (.br58 i60)) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
          | .br58 v58 => (do
            let i62 ← pure ((v58).isSome)
            if i62 then (do
              let i64 ← Zig.optPayload v58
              pure (.br55 i64))
            else (do
              let _i66 ← Zig.callC (Thread_Mutex_lock p1)
              pure (.ret (.ok () : Except Zig.ErrName (Unit)))))
          | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
        | .br55 v55 => (do
          let _i68 ← modify (fun s => { s with state := v55 })
          pure .br51)
        | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
      | .br51 => (do
        pure .br46)
      | e => pure e)
    else (do
      pure .br44)) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
  | .br46 => (do
    pure .rep45)
  | e => pure e

def Thread_Condition_FutexImpl_wait.loop42 [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Zig.Ptr) (i38 : Zig.ErrName) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit := do
  Zig.callMC Zig.tick
  match ← ((do
    match ← ((do
      Zig.loop (Thread_Condition_FutexImpl_wait.loop45 p0 p1) Thread_Condition_FutexImpl_wait.again45) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
    | .br44 => (do
      let i73 ← pure ((← get).state)
      let i74 ← Zig.sub false i73 (1 : BitVec 32)
      match ← ((do
        let i76 ← pure p0
        let i77 ← pure ((← get).state)
        match ← ((do
          let i79 ← pure i76
          let i80 ← Zig.cmpxchgWeakC Zig.AtomicOrder.relaxed Zig.AtomicOrder.relaxed 4 i79 i77 i74
          pure (.br78 i80)) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
        | .br78 v78 => (do
          let i82 ← pure ((v78).isSome)
          if i82 then (do
            let i84 ← Zig.optPayload v78
            pure (.br75 i84))
          else (do
            let _i86 ← Zig.callC (Thread_Mutex_lock p1)
            let i87 ← pure ((.error i38) : Except Zig.ErrName (Unit))
            pure (.ret i87)))
        | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
      | .br75 v75 => (do
        let _i89 ← modify (fun s => { s with state := v75 })
        pure .br43)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
  | .br43 => (do
    pure .rep42)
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
      pure .br35)
    else (do
      let i38 ← Zig.callRC (Zig.unwrapErr i33)
      if i38 == "Timeout" then (do
        Zig.loop (Thread_Condition_FutexImpl_wait.loop42 p0 p1 i38) Thread_Condition_FutexImpl_wait.again42)
      else (do
        throw (.site Thread_Condition_FutexImpl_waitLocals 40 .panic)))) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
  | .br35 => (do
    let i92 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let i93 ← pure (i92)
    match ← ((do
      let i95 ← pure i93
      let i96 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i95
      pure (.br94 i96)) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
    | .br94 v94 => (do
      let _i98 ← modify (fun s => { s with epoch := v94 })
      let i99 ← pure p0
      let i100 ← pure (i99)
      match ← ((do
        let i102 ← pure i100
        let i103 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.relaxed 4 i102
        pure (.br101 i103)) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
      | .br101 v101 => (do
        let _i105 ← modify (fun s => { s with state := v101 })
        match ← ((do
          Zig.loop (Thread_Condition_FutexImpl_wait.loop107 p0 p1) Thread_Condition_FutexImpl_wait.again107) : Zig.CM Tgt Thread_Condition_FutexImpl_waitLocals Thread_Condition_FutexImpl_waitExit) with
        | .br106 => (do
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

attribute [zig_run] Thread_Condition_FutexImpl_wait.loop107 Thread_Condition_FutexImpl_wait.loop45 Thread_Condition_FutexImpl_wait.loop42 Thread_Condition_FutexImpl_wait.loop29 Thread_Condition_FutexImpl_wait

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
        pure .br5)
      else (do
        let i8 ← Zig.callRC (Zig.unwrapErr i3)
        if i8 == "Timeout" then (do
          let _i12 ← pure (i8)
          throw (.site Thread_Condition_waitLocals 13 .panic))
        else (do
          throw (.site Thread_Condition_waitLocals 10 .panic)))) : Zig.CM Tgt Thread_Condition_waitLocals Thread_Condition_waitExit) with
    | .br5 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt Thread_Condition_waitLocals Thread_Condition_waitExit).run' (default : Thread_Condition_waitLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_Condition_wait

structure Thread_Mutex_tryLockLocals where
  deriving Inhabited

inductive Thread_Mutex_tryLockExit where
  | ret (v : Bool)

def Thread_Mutex_tryLock (p0 : Zig.Ptr) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.callC (Thread_Mutex_FutexImpl_tryLock i1)
    pure (.ret i2)) : Zig.CM Tgt Thread_Mutex_tryLockLocals Thread_Mutex_tryLockExit).run' (default : Thread_Mutex_tryLockLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Thread_Mutex_tryLock

structure Thread_Semaphore_waitLocals where
  deriving Inhabited

inductive Thread_Semaphore_waitExit where
  | ret
  | br5
  | br3
  | br21
  | rep4

def Thread_Semaphore_wait.again4 : Thread_Semaphore_waitExit → Bool
  | .rep4 => true
  | _ => false

def Thread_Semaphore_wait.loop4 [Zig.Os.HasEnv] (p0 : Zig.Ptr) : Zig.CM Tgt Thread_Semaphore_waitLocals Thread_Semaphore_waitExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i6 ← pure p0
    let i7 ← Zig.load (BitVec 64) 8 i6
    let i8 ← pure (i7)
    let i9 ← pure (i8 == (0 : BitVec 64))
    if i9 then (do
      let i11 ← Zig.callMC (Zig.ptrProject p0 (·.add 12))
      let i12 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
      let _i13 ← Zig.callC (Thread_Condition_wait i11 i12)
      pure .br5)
    else (do
      pure .br3)) : Zig.CM Tgt Thread_Semaphore_waitLocals Thread_Semaphore_waitExit) with
  | .br5 => (do
    pure .rep4)
  | e => pure e

def Thread_Semaphore_wait [Zig.Os.HasEnv] (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
    let _i2 ← Zig.callC (Thread_Mutex_lock i1)
    match ← ((do
      Zig.loop (Thread_Semaphore_wait.loop4 p0) Thread_Semaphore_wait.again4) : Zig.CM Tgt Thread_Semaphore_waitLocals Thread_Semaphore_waitExit) with
    | .br3 => (do
      let i17 ← pure p0
      let i18 ← Zig.load (BitVec 64) 8 i17
      let i19 ← Zig.sub false i18 (1 : BitVec 64)
      let _i20 ← Zig.store (α := BitVec 64) 8 i17 i19
      match ← ((do
        let i22 ← pure p0
        let i23 ← Zig.load (BitVec 64) 8 i22
        let i24 ← pure (i23)
        let i25 ← pure (Zig.gt false i24 (0 : BitVec 64))
        if i25 then (do
          let i27 ← Zig.callMC (Zig.ptrProject p0 (·.add 12))
          let _i28 ← Zig.callC (Thread_Condition_signal i27)
          pure .br21)
        else (do
          pure .br21)) : Zig.CM Tgt Thread_Semaphore_waitLocals Thread_Semaphore_waitExit) with
      | .br21 => (do
        let i31 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
        let _i32 ← Zig.callC (Thread_Mutex_unlock i31)
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Thread_Semaphore_waitLocals Thread_Semaphore_waitExit).run' (default : Thread_Semaphore_waitLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_Semaphore_wait.loop4 Thread_Semaphore_wait

structure Thread_RwLock_DefaultRwLock_lockLocals where
  deriving Inhabited

inductive Thread_RwLock_DefaultRwLock_lockExit where
  | ret
  | br7

def Thread_RwLock_DefaultRwLock_lock [Zig.Os.HasEnv] (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.seqCst 8 i1 (2 : BitVec 64)
    let i3 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
    let _i4 ← Zig.callC (Thread_Mutex_lock i3)
    let i5 ← pure p0
    let i6 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.seqCst 8 i5 (18446744073709551615 : BitVec 64)
    match ← ((do
      let i8 ← pure (i6 &&& (9223372032559808512 : BitVec 64))
      let i9 ← pure (i8)
      let i10 ← pure (i9 != (0 : BitVec 64))
      if i10 then (do
        let i12 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
        let _i13 ← Zig.callC (Thread_Semaphore_wait i12)
        pure .br7)
      else (do
        pure .br7)) : Zig.CM Tgt Thread_RwLock_DefaultRwLock_lockLocals Thread_RwLock_DefaultRwLock_lockExit) with
    | .br7 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt Thread_RwLock_DefaultRwLock_lockLocals Thread_RwLock_DefaultRwLock_lockExit).run' (default : Thread_RwLock_DefaultRwLock_lockLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_RwLock_DefaultRwLock_lock

structure Thread_RwLock_DefaultRwLock_lockSharedLocals where
  state : BitVec 64
  deriving Inhabited

inductive Thread_RwLock_DefaultRwLock_lockSharedExit where
  | ret
  | br14 (v : BitVec 64)
  | br8
  | br6
  | rep7

def Thread_RwLock_DefaultRwLock_lockShared.again7 : Thread_RwLock_DefaultRwLock_lockSharedExit → Bool
  | .rep7 => true
  | _ => false

def Thread_RwLock_DefaultRwLock_lockShared.loop7 (p0 : Zig.Ptr) : Zig.CM Tgt Thread_RwLock_DefaultRwLock_lockSharedLocals Thread_RwLock_DefaultRwLock_lockSharedExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i9 ← pure ((← get).state)
    let i10 ← pure (i9 &&& (4294967295 : BitVec 64))
    let i11 ← pure (i10)
    let i12 ← pure (i11 == (0 : BitVec 64))
    if i12 then (do
      match ← ((do
        let i15 ← pure p0
        let i16 ← pure ((← get).state)
        let i17 ← pure ((← get).state)
        let i18 ← Zig.add false i17 (4294967296 : BitVec 64)
        let i19 ← Zig.cmpxchgWeakC Zig.AtomicOrder.seqCst Zig.AtomicOrder.seqCst 8 i15 i16 i18
        let i20 ← pure ((i19).isSome)
        if i20 then (do
          let i22 ← Zig.optPayload i19
          pure (.br14 i22))
        else (do
          pure .ret)) : Zig.CM Tgt Thread_RwLock_DefaultRwLock_lockSharedLocals Thread_RwLock_DefaultRwLock_lockSharedExit) with
      | .br14 v14 => (do
        let _i25 ← modify (fun s => { s with state := v14 })
        pure .br8)
      | e => pure e)
    else (do
      pure .br6)) : Zig.CM Tgt Thread_RwLock_DefaultRwLock_lockSharedLocals Thread_RwLock_DefaultRwLock_lockSharedExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def Thread_RwLock_DefaultRwLock_lockShared (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← pure (i2)
    let i4 ← Zig.atomicLoadC (n := 64) Zig.AtomicOrder.seqCst 8 i3
    let _i5 ← modify (fun s => { s with state := i4 })
    match ← ((do
      Zig.loop (Thread_RwLock_DefaultRwLock_lockShared.loop7 p0) Thread_RwLock_DefaultRwLock_lockShared.again7) : Zig.CM Tgt Thread_RwLock_DefaultRwLock_lockSharedLocals Thread_RwLock_DefaultRwLock_lockSharedExit) with
    | .br6 => (do
      let i29 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
      let _i30 ← Zig.callC (Thread_Mutex_lock i29)
      let i31 ← pure p0
      let _i32 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.seqCst 8 i31 (4294967296 : BitVec 64)
      let i33 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
      let _i34 ← Zig.callC (Thread_Mutex_unlock i33)
      pure .ret)
    | e => pure e) : Zig.CM Tgt Thread_RwLock_DefaultRwLock_lockSharedLocals Thread_RwLock_DefaultRwLock_lockSharedExit).run' (default : Thread_RwLock_DefaultRwLock_lockSharedLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_RwLock_DefaultRwLock_lockShared.loop7 Thread_RwLock_DefaultRwLock_lockShared

structure Thread_RwLock_DefaultRwLock_tryLockLocals where
  deriving Inhabited

inductive Thread_RwLock_DefaultRwLock_tryLockExit where
  | ret (v : Bool)
  | br8
  | br1

def Thread_RwLock_DefaultRwLock_tryLock (p0 : Zig.Ptr) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    match ← ((do
      let i2 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
      let i3 ← Zig.callC (Thread_Mutex_tryLock i2)
      if i3 then (do
        let i5 ← pure p0
        let i6 ← pure (i5)
        let i7 ← Zig.atomicLoadC (n := 64) Zig.AtomicOrder.seqCst 8 i6
        match ← ((do
          let i9 ← pure (i7 &&& (9223372032559808512 : BitVec 64))
          let i10 ← pure (i9)
          let i11 ← pure (i10 == (0 : BitVec 64))
          if i11 then (do
            let i13 ← pure p0
            let _i14 ← Zig.atomicRmwC Zig.RmwOp.or false Zig.AtomicOrder.seqCst 8 i13 (1 : BitVec 64)
            pure (.ret true))
          else (do
            pure .br8)) : Zig.CM Tgt Thread_RwLock_DefaultRwLock_tryLockLocals Thread_RwLock_DefaultRwLock_tryLockExit) with
        | .br8 => (do
          let i17 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
          let _i18 ← Zig.callC (Thread_Mutex_unlock i17)
          pure .br1)
        | e => pure e)
      else (do
        pure .br1)) : Zig.CM Tgt Thread_RwLock_DefaultRwLock_tryLockLocals Thread_RwLock_DefaultRwLock_tryLockExit) with
    | .br1 => (do
      pure (.ret false))
    | e => pure e) : Zig.CM Tgt Thread_RwLock_DefaultRwLock_tryLockLocals Thread_RwLock_DefaultRwLock_tryLockExit).run' (default : Thread_RwLock_DefaultRwLock_tryLockLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Thread_RwLock_DefaultRwLock_tryLock

structure Thread_RwLock_DefaultRwLock_tryLockSharedLocals where
  deriving Inhabited

inductive Thread_RwLock_DefaultRwLock_tryLockSharedExit where
  | ret (v : Bool)
  | br9
  | br4
  | br20

def Thread_RwLock_DefaultRwLock_tryLockShared (p0 : Zig.Ptr) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← pure (i1)
    let i3 ← Zig.atomicLoadC (n := 64) Zig.AtomicOrder.seqCst 8 i2
    match ← ((do
      let i5 ← pure (i3 &&& (4294967295 : BitVec 64))
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        match ← ((do
          let i10 ← pure p0
          let i11 ← Zig.add false i3 (4294967296 : BitVec 64)
          let i12 ← Zig.cmpxchgC Zig.AtomicOrder.seqCst Zig.AtomicOrder.seqCst 8 i10 i3 i11
          let i13 ← pure ((i12).isSome)
          if i13 then (do
            let _i15 ← Zig.optPayload i12
            pure .br9)
          else (do
            pure (.ret true))) : Zig.CM Tgt Thread_RwLock_DefaultRwLock_tryLockSharedLocals Thread_RwLock_DefaultRwLock_tryLockSharedExit) with
        | .br9 => (do
          pure .br4)
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt Thread_RwLock_DefaultRwLock_tryLockSharedLocals Thread_RwLock_DefaultRwLock_tryLockSharedExit) with
    | .br4 => (do
      match ← ((do
        let i21 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
        let i22 ← Zig.callC (Thread_Mutex_tryLock i21)
        if i22 then (do
          let i24 ← pure p0
          let _i25 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.seqCst 8 i24 (4294967296 : BitVec 64)
          let i26 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
          let _i27 ← Zig.callC (Thread_Mutex_unlock i26)
          pure (.ret true))
        else (do
          pure .br20)) : Zig.CM Tgt Thread_RwLock_DefaultRwLock_tryLockSharedLocals Thread_RwLock_DefaultRwLock_tryLockSharedExit) with
      | .br20 => (do
        pure (.ret false))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Thread_RwLock_DefaultRwLock_tryLockSharedLocals Thread_RwLock_DefaultRwLock_tryLockSharedExit).run' (default : Thread_RwLock_DefaultRwLock_tryLockSharedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Thread_RwLock_DefaultRwLock_tryLockShared

structure Thread_RwLock_DefaultRwLock_unlockLocals where
  deriving Inhabited

inductive Thread_RwLock_DefaultRwLock_unlockExit where
  | ret

def Thread_RwLock_DefaultRwLock_unlock (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.atomicRmwC Zig.RmwOp.and false Zig.AtomicOrder.seqCst 8 i1 (18446744073709551614 : BitVec 64)
    let i3 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
    let _i4 ← Zig.callC (Thread_Mutex_unlock i3)
    pure .ret) : Zig.CM Tgt Thread_RwLock_DefaultRwLock_unlockLocals Thread_RwLock_DefaultRwLock_unlockExit).run' (default : Thread_RwLock_DefaultRwLock_unlockLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Thread_RwLock_DefaultRwLock_unlock

structure Thread_Semaphore_postLocals where
  deriving Inhabited

inductive Thread_Semaphore_postExit where
  | ret

def Thread_Semaphore_post (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
    let _i2 ← Zig.callC (Thread_Mutex_lock i1)
    let i3 ← pure p0
    let i4 ← Zig.load (BitVec 64) 8 i3
    let i5 ← Zig.add false i4 (1 : BitVec 64)
    let _i6 ← Zig.store (α := BitVec 64) 8 i3 i5
    let i7 ← Zig.callMC (Zig.ptrProject p0 (·.add 12))
    let _i8 ← Zig.callC (Thread_Condition_signal i7)
    let i9 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
    let _i10 ← Zig.callC (Thread_Mutex_unlock i9)
    pure .ret) : Zig.CM Tgt Thread_Semaphore_postLocals Thread_Semaphore_postExit).run' (default : Thread_Semaphore_postLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Thread_Semaphore_post

structure Thread_RwLock_DefaultRwLock_unlockSharedLocals where
  deriving Inhabited

inductive Thread_RwLock_DefaultRwLock_unlockSharedExit where
  | ret
  | br7 (v : Bool)
  | br3

def Thread_RwLock_DefaultRwLock_unlockShared (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.atomicRmwC Zig.RmwOp.sub false Zig.AtomicOrder.seqCst 8 i1 (4294967296 : BitVec 64)
    match ← ((do
      let i4 ← pure (i2 &&& (9223372032559808512 : BitVec 64))
      let i5 ← pure (i4)
      let i6 ← pure (i5 == (4294967296 : BitVec 64))
      match ← ((do
        if i6 then (do
          let i9 ← pure (i2 &&& (1 : BitVec 64))
          let i10 ← pure (i9)
          let i11 ← pure (i10 != (0 : BitVec 64))
          pure (.br7 i11))
        else (do
          pure (.br7 false))) : Zig.CM Tgt Thread_RwLock_DefaultRwLock_unlockSharedLocals Thread_RwLock_DefaultRwLock_unlockSharedExit) with
      | .br7 v7 => (do
        if v7 then (do
          let i15 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
          let _i16 ← Zig.callC (Thread_Semaphore_post i15)
          pure .br3)
        else (do
          pure .br3))
      | e => pure e) : Zig.CM Tgt Thread_RwLock_DefaultRwLock_unlockSharedLocals Thread_RwLock_DefaultRwLock_unlockSharedExit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt Thread_RwLock_DefaultRwLock_unlockSharedLocals Thread_RwLock_DefaultRwLock_unlockSharedExit).run' (default : Thread_RwLock_DefaultRwLock_unlockSharedLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Thread_RwLock_DefaultRwLock_unlockShared

structure Thread_RwLock_lockLocals where
  deriving Inhabited

inductive Thread_RwLock_lockExit where
  | ret

def Thread_RwLock_lock [Zig.Os.HasEnv] (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.callC (Thread_RwLock_DefaultRwLock_lock i1)
    pure .ret) : Zig.CM Tgt Thread_RwLock_lockLocals Thread_RwLock_lockExit).run' (default : Thread_RwLock_lockLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Thread_RwLock_lock

structure Thread_RwLock_lockSharedLocals where
  deriving Inhabited

inductive Thread_RwLock_lockSharedExit where
  | ret

def Thread_RwLock_lockShared (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.callC (Thread_RwLock_DefaultRwLock_lockShared i1)
    pure .ret) : Zig.CM Tgt Thread_RwLock_lockSharedLocals Thread_RwLock_lockSharedExit).run' (default : Thread_RwLock_lockSharedLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Thread_RwLock_lockShared

structure Thread_RwLock_tryLockLocals where
  deriving Inhabited

inductive Thread_RwLock_tryLockExit where
  | ret (v : Bool)

def Thread_RwLock_tryLock (p0 : Zig.Ptr) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.callC (Thread_RwLock_DefaultRwLock_tryLock i1)
    pure (.ret i2)) : Zig.CM Tgt Thread_RwLock_tryLockLocals Thread_RwLock_tryLockExit).run' (default : Thread_RwLock_tryLockLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Thread_RwLock_tryLock

structure Thread_RwLock_tryLockSharedLocals where
  deriving Inhabited

inductive Thread_RwLock_tryLockSharedExit where
  | ret (v : Bool)

def Thread_RwLock_tryLockShared (p0 : Zig.Ptr) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.callC (Thread_RwLock_DefaultRwLock_tryLockShared i1)
    pure (.ret i2)) : Zig.CM Tgt Thread_RwLock_tryLockSharedLocals Thread_RwLock_tryLockSharedExit).run' (default : Thread_RwLock_tryLockSharedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Thread_RwLock_tryLockShared

structure Thread_RwLock_unlockLocals where
  deriving Inhabited

inductive Thread_RwLock_unlockExit where
  | ret

def Thread_RwLock_unlock (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.callC (Thread_RwLock_DefaultRwLock_unlock i1)
    pure .ret) : Zig.CM Tgt Thread_RwLock_unlockLocals Thread_RwLock_unlockExit).run' (default : Thread_RwLock_unlockLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Thread_RwLock_unlock

structure Thread_RwLock_unlockSharedLocals where
  deriving Inhabited

inductive Thread_RwLock_unlockSharedExit where
  | ret

def Thread_RwLock_unlockShared (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.callC (Thread_RwLock_DefaultRwLock_unlockShared i1)
    pure .ret) : Zig.CM Tgt Thread_RwLock_unlockSharedLocals Thread_RwLock_unlockSharedExit).run' (default : Thread_RwLock_unlockSharedLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Thread_RwLock_unlockShared

structure writerLocals where
  local1 : BitVec 64
  deriving Inhabited

inductive writerExit where
  | ret
  | br6
  | br3
  | rep4

def writer.again4 : writerExit → Bool
  | .rep4 => true
  | _ => false

def writer.loop4 [Zig.Os.HasEnv] (p0 : Zig.Ptr) : Zig.CM Tgt writerLocals writerExit := do
  Zig.callMC Zig.tick
  let i5 ← pure ((← get).local1)
  match ← ((do
    let i7 ← pure (i5)
    let i8 ← pure (Zig.lt false i7 (2 : BitVec 64))
    if i8 then (do
      let i10 ← pure p0
      let _i11 ← Zig.callC (Thread_RwLock_lock i10)
      let i12 ← Zig.callMC (Zig.ptrProject p0 (·.add 40))
      let i13 ← Zig.load (BitVec 32) 4 i12
      let i14 ← Zig.add false i13 (1 : BitVec 32)
      let _i15 ← Zig.store (α := BitVec 32) 4 i12 i14
      let i16 ← pure p0
      let _i17 ← Zig.callC (Thread_RwLock_unlock i16)
      pure .br6)
    else (do
      pure .br3)) : Zig.CM Tgt writerLocals writerExit) with
  | .br6 => (do
    let i20 ← Zig.add false i5 (1 : BitVec 64) (safe := false)
    let _i21 ← modify (fun s => { s with local1 := i20 })
    pure .rep4)
  | e => pure e

def writer [Zig.Os.HasEnv] (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (writer.loop4 p0) writer.again4) : Zig.CM Tgt writerLocals writerExit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt writerLocals writerExit).run' (default : writerLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] writer.loop4 writer

structure readBareLocals where
  deriving Inhabited

inductive readBareExit where
  | ret (v : BitVec 32)

def readBare (p0 : Zig.Ptr) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 40))
    let i2 ← Zig.load (BitVec 32) 4 i1
    let i3 ← pure p0
    let _i4 ← Zig.callC (Thread_RwLock_lockShared i3)
    let i5 ← pure p0
    let _i6 ← Zig.callC (Thread_RwLock_unlockShared i5)
    pure (.ret i2)) : Zig.CM Tgt readBareLocals readBareExit).run' (default : readBareLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] readBare

structure bareReadLocals where
  sh : Zig.Ptr
  deriving Inhabited

inductive bareReadExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def bareRead [Zig.Os.HasEnv]  : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s0 ← Zig.allocStack 48 8
  let e ← ((do
    let i0 ← pure (← get).sh
    let _i1 ← Zig.store (α := Shared) 8 i0 ({ l := ({ impl := ({ state := (0 : BitVec 64), mutex := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Mutex_FutexImpl) } : Thread_Mutex), semaphore := ({ mutex := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Mutex_FutexImpl) } : Thread_Mutex), cond := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Condition_FutexImpl) } : Thread_Condition), permits := (0 : BitVec 64) } : Thread_Semaphore) } : Thread_RwLock_DefaultRwLock) } : Thread_RwLock), n := (0 : BitVec 32) } : Shared)
    let i2 ← pure (i0)
    let i3 ← Zig.spawnC (Tgt.writer i2)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure (i5)
      let i7 ← pure ((.error i6) : Except Zig.ErrName (BitVec 32))
      pure (.ret i7))
    | .ok v4 => (do
      let i9 ← Zig.callC (readBare i0)
      let _i10 ← Zig.joinC v4
      let i11 ← pure ((.ok i9) : Except Zig.ErrName (BitVec 32))
      pure (.ret i11))) : Zig.CM Tgt bareReadLocals bareReadExit).run' { (default : bareReadLocals) with sh := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] bareRead

structure readLeakyLocals where
  deriving Inhabited

inductive readLeakyExit where
  | ret (v : BitVec 32)

def readLeaky (p0 : Zig.Ptr) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.callC (Thread_RwLock_lockShared i1)
    let i3 ← Zig.callMC (Zig.ptrProject p0 (·.add 40))
    let i4 ← Zig.load (BitVec 32) 4 i3
    pure (.ret i4)) : Zig.CM Tgt readLeakyLocals readLeakyExit).run' (default : readLeakyLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] readLeaky

structure leakyReadLocals where
  sh : Zig.Ptr
  deriving Inhabited

inductive leakyReadExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def leakyRead [Zig.Os.HasEnv]  : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s0 ← Zig.allocStack 48 8
  let e ← ((do
    let i0 ← pure (← get).sh
    let _i1 ← Zig.store (α := Shared) 8 i0 ({ l := ({ impl := ({ state := (0 : BitVec 64), mutex := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Mutex_FutexImpl) } : Thread_Mutex), semaphore := ({ mutex := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Mutex_FutexImpl) } : Thread_Mutex), cond := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Condition_FutexImpl) } : Thread_Condition), permits := (0 : BitVec 64) } : Thread_Semaphore) } : Thread_RwLock_DefaultRwLock) } : Thread_RwLock), n := (0 : BitVec 32) } : Shared)
    let i2 ← pure (i0)
    let i3 ← Zig.spawnC (Tgt.writer i2)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure (i5)
      let i7 ← pure ((.error i6) : Except Zig.ErrName (BitVec 32))
      pure (.ret i7))
    | .ok v4 => (do
      let i9 ← Zig.callC (readLeaky i0)
      let _i10 ← Zig.joinC v4
      let i11 ← pure ((.ok i9) : Except Zig.ErrName (BitVec 32))
      pure (.ret i11))) : Zig.CM Tgt leakyReadLocals leakyReadExit).run' { (default : leakyReadLocals) with sh := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] leakyRead

structure semWorkLocals where
  local1 : BitVec 64
  deriving Inhabited

inductive semWorkExit where
  | ret
  | br6
  | br3
  | rep4

def semWork.again4 : semWorkExit → Bool
  | .rep4 => true
  | _ => false

def semWork.loop4 [Zig.Os.HasEnv] (p0 : Zig.Ptr) : Zig.CM Tgt semWorkLocals semWorkExit := do
  Zig.callMC Zig.tick
  let i5 ← pure ((← get).local1)
  match ← ((do
    let i7 ← pure (i5)
    let i8 ← pure (Zig.lt false i7 (2 : BitVec 64))
    if i8 then (do
      let i10 ← pure p0
      let _i11 ← Zig.callC (Thread_Semaphore_wait i10)
      let i12 ← Zig.callMC (Zig.ptrProject p0 (·.add 24))
      let i13 ← Zig.load (BitVec 32) 4 i12
      let i14 ← Zig.add false i13 (1 : BitVec 32)
      let _i15 ← Zig.store (α := BitVec 32) 4 i12 i14
      let i16 ← pure p0
      let _i17 ← Zig.callC (Thread_Semaphore_post i16)
      pure .br6)
    else (do
      pure .br3)) : Zig.CM Tgt semWorkLocals semWorkExit) with
  | .br6 => (do
    let i20 ← Zig.add false i5 (1 : BitVec 64) (safe := false)
    let _i21 ← modify (fun s => { s with local1 := i20 })
    pure .rep4)
  | e => pure e

def semWork [Zig.Os.HasEnv] (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (semWork.loop4 p0) semWork.again4) : Zig.CM Tgt semWorkLocals semWorkExit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt semWorkLocals semWorkExit).run' (default : semWorkLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] semWork.loop4 semWork

structure leakyWaitLocals where
  c : Zig.Ptr
  deriving Inhabited

inductive leakyWaitExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def leakyWait [Zig.Os.HasEnv]  : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s0 ← Zig.allocStack 32 8
  let e ← ((do
    let i0 ← pure (← get).c
    let _i1 ← Zig.store (α := SemCounter) 8 i0 ({ s := ({ mutex := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Mutex_FutexImpl) } : Thread_Mutex), cond := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Condition_FutexImpl) } : Thread_Condition), permits := (1 : BitVec 64) } : Thread_Semaphore), n := (0 : BitVec 32) } : SemCounter)
    let i2 ← pure (i0)
    let i3 ← Zig.spawnC (Tgt.semWork i2)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure (i5)
      let i7 ← pure ((.error i6) : Except Zig.ErrName (BitVec 32))
      pure (.ret i7))
    | .ok v4 => (do
      let i9 ← pure i0
      let _i10 ← Zig.callC (Thread_Semaphore_wait i9)
      let i11 ← Zig.callMC (Zig.ptrProject i0 (·.add 24))
      let i12 ← Zig.load (BitVec 32) 4 i11
      let _i13 ← Zig.joinC v4
      let i14 ← pure ((.ok i12) : Except Zig.ErrName (BitVec 32))
      pure (.ret i14))) : Zig.CM Tgt leakyWaitLocals leakyWaitExit).run' { (default : leakyWaitLocals) with c := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] leakyWait

structure readSharedLocals where
  deriving Inhabited

inductive readSharedExit where
  | ret (v : BitVec 32)

def readShared (p0 : Zig.Ptr) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.callC (Thread_RwLock_lockShared i1)
    let i3 ← Zig.callMC (Zig.ptrProject p0 (·.add 40))
    let i4 ← Zig.load (BitVec 32) 4 i3
    let i5 ← pure p0
    let _i6 ← Zig.callC (Thread_RwLock_unlockShared i5)
    pure (.ret i4)) : Zig.CM Tgt readSharedLocals readSharedExit).run' (default : readSharedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] readShared

structure rwLockReadLocals where
  sh : Zig.Ptr
  deriving Inhabited

inductive rwLockReadExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def rwLockRead [Zig.Os.HasEnv]  : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s0 ← Zig.allocStack 48 8
  let e ← ((do
    let i0 ← pure (← get).sh
    let _i1 ← Zig.store (α := Shared) 8 i0 ({ l := ({ impl := ({ state := (0 : BitVec 64), mutex := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Mutex_FutexImpl) } : Thread_Mutex), semaphore := ({ mutex := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Mutex_FutexImpl) } : Thread_Mutex), cond := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Condition_FutexImpl) } : Thread_Condition), permits := (0 : BitVec 64) } : Thread_Semaphore) } : Thread_RwLock_DefaultRwLock) } : Thread_RwLock), n := (0 : BitVec 32) } : Shared)
    let i2 ← pure (i0)
    let i3 ← Zig.spawnC (Tgt.writer i2)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure (i5)
      let i7 ← pure ((.error i6) : Except Zig.ErrName (BitVec 32))
      pure (.ret i7))
    | .ok v4 => (do
      let i9 ← Zig.callC (readShared i0)
      let _i10 ← Zig.joinC v4
      let i11 ← Zig.mul false (10 : BitVec 32) i9
      let i12 ← Zig.callC (readShared i0)
      let i13 ← Zig.add false i11 i12
      let i14 ← pure ((.ok i13) : Except Zig.ErrName (BitVec 32))
      pure (.ret i14))) : Zig.CM Tgt rwLockReadLocals rwLockReadExit).run' { (default : rwLockReadLocals) with sh := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] rwLockRead

structure rwLockSnapshotPairLocals where
  sh : Zig.Ptr
  deriving Inhabited

inductive rwLockSnapshotPairExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def rwLockSnapshotPair [Zig.Os.HasEnv]  : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s0 ← Zig.allocStack 48 8
  let e ← ((do
    let i0 ← pure (← get).sh
    let _i1 ← Zig.store (α := Shared) 8 i0 ({ l := ({ impl := ({ state := (0 : BitVec 64), mutex := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Mutex_FutexImpl) } : Thread_Mutex), semaphore := ({ mutex := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Mutex_FutexImpl) } : Thread_Mutex), cond := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Condition_FutexImpl) } : Thread_Condition), permits := (0 : BitVec 64) } : Thread_Semaphore) } : Thread_RwLock_DefaultRwLock) } : Thread_RwLock), n := (0 : BitVec 32) } : Shared)
    let i2 ← pure (i0)
    let i3 ← Zig.spawnC (Tgt.writer i2)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure (i5)
      let i7 ← pure ((.error i6) : Except Zig.ErrName (BitVec 32))
      pure (.ret i7))
    | .ok v4 => (do
      let i9 ← pure i0
      let _i10 ← Zig.callC (Thread_RwLock_lockShared i9)
      let i11 ← Zig.callMC (Zig.ptrProject i0 (·.add 40))
      let i12 ← Zig.load (BitVec 32) 4 i11
      let i13 ← Zig.callMC (Zig.ptrProject i0 (·.add 40))
      let i14 ← Zig.load (BitVec 32) 4 i13
      let i15 ← pure i0
      let _i16 ← Zig.callC (Thread_RwLock_unlockShared i15)
      let _i17 ← Zig.joinC v4
      let i18 ← Zig.mul false (10 : BitVec 32) i12
      let i19 ← Zig.add false i18 i14
      let i20 ← pure ((.ok i19) : Except Zig.ErrName (BitVec 32))
      pure (.ret i20))) : Zig.CM Tgt rwLockSnapshotPairLocals rwLockSnapshotPairExit).run' { (default : rwLockSnapshotPairLocals) with sh := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] rwLockSnapshotPair

structure tryReadLocals where
  deriving Inhabited

inductive tryReadExit where
  | ret (v : Option (BitVec 32))
  | br1

def tryRead (p0 : Zig.Ptr) : Zig.ConcM Tgt (Option (BitVec 32)) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure p0
      let i3 ← Zig.callC (Thread_RwLock_tryLockShared i2)
      let i4 ← pure (!i3)
      if i4 then (do
        pure (.ret none))
      else (do
        pure .br1)) : Zig.CM Tgt tryReadLocals tryReadExit) with
    | .br1 => (do
      let i8 ← Zig.callMC (Zig.ptrProject p0 (·.add 40))
      let i9 ← Zig.load (BitVec 32) 4 i8
      let i10 ← pure p0
      let _i11 ← Zig.callC (Thread_RwLock_unlockShared i10)
      let i12 ← pure (some i9)
      pure (.ret i12))
    | e => pure e) : Zig.CM Tgt tryReadLocals tryReadExit).run' (default : tryReadLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] tryRead

structure rwLockTryReadLocals where
  sh : Zig.Ptr
  deriving Inhabited

inductive rwLockTryReadExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br9 (v : BitVec 32)

def rwLockTryRead [Zig.Os.HasEnv]  : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s0 ← Zig.allocStack 48 8
  let e ← ((do
    let i0 ← pure (← get).sh
    let _i1 ← Zig.store (α := Shared) 8 i0 ({ l := ({ impl := ({ state := (0 : BitVec 64), mutex := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Mutex_FutexImpl) } : Thread_Mutex), semaphore := ({ mutex := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Mutex_FutexImpl) } : Thread_Mutex), cond := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Condition_FutexImpl) } : Thread_Condition), permits := (0 : BitVec 64) } : Thread_Semaphore) } : Thread_RwLock_DefaultRwLock) } : Thread_RwLock), n := (0 : BitVec 32) } : Shared)
    let i2 ← pure (i0)
    let i3 ← Zig.spawnC (Tgt.writer i2)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure (i5)
      let i7 ← pure ((.error i6) : Except Zig.ErrName (BitVec 32))
      pure (.ret i7))
    | .ok v4 => (do
      match ← ((do
        let i10 ← Zig.callC (tryRead i0)
        let i11 ← pure ((i10).isSome)
        if i11 then (do
          let i13 ← Zig.optPayload i10
          pure (.br9 i13))
        else (do
          pure (.br9 (3 : BitVec 32)))) : Zig.CM Tgt rwLockTryReadLocals rwLockTryReadExit) with
      | .br9 v9 => (do
        let _i16 ← Zig.joinC v4
        let i17 ← Zig.mul false (10 : BitVec 32) v9
        let i18 ← Zig.callC (readShared i0)
        let i19 ← Zig.add false i17 i18
        let i20 ← pure ((.ok i19) : Except Zig.ErrName (BitVec 32))
        pure (.ret i20))
      | e => pure e)) : Zig.CM Tgt rwLockTryReadLocals rwLockTryReadExit).run' { (default : rwLockTryReadLocals) with sh := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] rwLockTryRead

structure semaphoreCounterLocals where
  c : Zig.Ptr
  deriving Inhabited

inductive semaphoreCounterExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def semaphoreCounter [Zig.Os.HasEnv]  : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s0 ← Zig.allocStack 32 8
  let e ← ((do
    let i0 ← pure (← get).c
    let _i1 ← Zig.store (α := SemCounter) 8 i0 ({ s := ({ mutex := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Mutex_FutexImpl) } : Thread_Mutex), cond := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Condition_FutexImpl) } : Thread_Condition), permits := (1 : BitVec 64) } : Thread_Semaphore), n := (0 : BitVec 32) } : SemCounter)
    let i2 ← pure (i0)
    let i3 ← Zig.spawnC (Tgt.semWork i2)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure (i5)
      let i7 ← pure ((.error i6) : Except Zig.ErrName (BitVec 32))
      pure (.ret i7))
    | .ok v4 => (do
      let _i9 ← Zig.callC (semWork i0)
      let _i10 ← Zig.joinC v4
      let i11 ← Zig.callMC (Zig.ptrProject i0 (·.add 24))
      let i12 ← Zig.load (BitVec 32) 4 i11
      let i13 ← pure ((.ok i12) : Except Zig.ErrName (BitVec 32))
      pure (.ret i13))) : Zig.CM Tgt semaphoreCounterLocals semaphoreCounterExit).run' { (default : semaphoreCounterLocals) with c := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] semaphoreCounter

structure tryWriteLocals where
  deriving Inhabited

inductive tryWriteExit where
  | ret (v : Bool)
  | br1

def tryWrite (p0 : Zig.Ptr) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure p0
      let i3 ← Zig.callC (Thread_RwLock_tryLock i2)
      let i4 ← pure (!i3)
      if i4 then (do
        pure (.ret false))
      else (do
        pure .br1)) : Zig.CM Tgt tryWriteLocals tryWriteExit) with
    | .br1 => (do
      let i8 ← Zig.callMC (Zig.ptrProject p0 (·.add 40))
      let i9 ← Zig.load (BitVec 32) 4 i8
      let i10 ← Zig.add false i9 (1 : BitVec 32)
      let _i11 ← Zig.store (α := BitVec 32) 4 i8 i10
      let i12 ← pure p0
      let _i13 ← Zig.callC (Thread_RwLock_unlock i12)
      pure (.ret true))
    | e => pure e) : Zig.CM Tgt tryWriteLocals tryWriteExit).run' (default : tryWriteLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] tryWrite

structure tryWriterLocals where
  deriving Inhabited

inductive tryWriterExit where
  | ret

def tryWriter (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i1 ← Zig.callC (tryWrite p0)
    pure .ret) : Zig.CM Tgt tryWriterLocals tryWriterExit).run' (default : tryWriterLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] tryWriter

structure tryLockRaceLocals where
  sh : Zig.Ptr
  deriving Inhabited

inductive tryLockRaceExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def tryLockRace  : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s0 ← Zig.allocStack 48 8
  let e ← ((do
    let i0 ← pure (← get).sh
    let _i1 ← Zig.store (α := Shared) 8 i0 ({ l := ({ impl := ({ state := (0 : BitVec 64), mutex := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Mutex_FutexImpl) } : Thread_Mutex), semaphore := ({ mutex := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Mutex_FutexImpl) } : Thread_Mutex), cond := ({ impl := ({ state := ({ raw := (0 : BitVec 32) } : atomic_Value_u32), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Thread_Condition_FutexImpl) } : Thread_Condition), permits := (0 : BitVec 64) } : Thread_Semaphore) } : Thread_RwLock_DefaultRwLock) } : Thread_RwLock), n := (0 : BitVec 32) } : Shared)
    let i2 ← pure (i0)
    let i3 ← Zig.spawnC (Tgt.tryWriter i2)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure (i5)
      let i7 ← pure ((.error i6) : Except Zig.ErrName (BitVec 32))
      pure (.ret i7))
    | .ok v4 => (do
      let i9 ← Zig.callC (readShared i0)
      let _i10 ← Zig.joinC v4
      let i11 ← pure ((.ok i9) : Except Zig.ErrName (BitVec 32))
      pure (.ret i11))) : Zig.CM Tgt tryLockRaceLocals tryLockRaceExit).run' { (default : tryLockRaceLocals) with sh := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] tryLockRace

structure wakeAllLocals where
  deriving Inhabited

inductive wakeAllExit where
  | ret

def wakeAll (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i1 ← Zig.callC (Thread_Condition_broadcast p0)
    pure .ret) : Zig.CM Tgt wakeAllLocals wakeAllExit).run' (default : wakeAllLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] wakeAll

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Zig.Os.HasEnv] : Tgt → Zig.ConcM Tgt Unit
  | .writer a => discard (writer a)
  | .semWork a => discard (semWork a)
  | .tryWriter a => discard (tryWriter a)

attribute [zig_run] dispatch

end ThreadRwLock