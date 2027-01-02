-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","io_model":"translated","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace IoThreaded.Slots

structure process_Environ_PosixBlock where
  slice : Zig.Slice
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc process_Environ_PosixBlock :=
  Zig.Enc.record 16 8 (fun (v : process_Environ_PosixBlock) => (v.slice)) (fun t => ({ slice := t } : process_Environ_PosixBlock)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Zig.Slice)))

structure process_Environ where
  block : process_Environ_PosixBlock
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc process_Environ :=
  Zig.Enc.record 16 8 (fun (v : process_Environ) => (v.block)) (fun t => ({ block := t } : process_Environ)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (process_Environ_PosixBlock)))

structure os_linux_timespec__struct_1 where
  sec : BitVec 64
  nsec : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc os_linux_timespec__struct_1 :=
  Zig.Enc.record 16 8 (fun (v : os_linux_timespec__struct_1) => (v.sec, v.nsec)) (fun t => ({ sec := t.1, nsec := t.2 } : os_linux_timespec__struct_1)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (BitVec 64))))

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

structure os_linux_Sigaction__union_1 where
  bytes : Vector Zig.Byte 8
  deriving Repr, Inhabited, DecidableEq

def os_linux_Sigaction__union_1.get_handler (u : os_linux_Sigaction__union_1) : Zig.Result (Option (Zig.Ptr)) := Zig.Raw.get (Option (Zig.Ptr)) u.bytes

def os_linux_Sigaction__union_1.set_handler (v : Option (Zig.Ptr)) (u : os_linux_Sigaction__union_1) : os_linux_Sigaction__union_1 :=
  ⟨Zig.Raw.set u.bytes v⟩

def os_linux_Sigaction__union_1.get_sigaction (u : os_linux_Sigaction__union_1) : Zig.Result (Option (Zig.Ptr)) := Zig.Raw.get (Option (Zig.Ptr)) u.bytes

def os_linux_Sigaction__union_1.set_sigaction (v : Option (Zig.Ptr)) (u : os_linux_Sigaction__union_1) : os_linux_Sigaction__union_1 :=
  ⟨Zig.Raw.set u.bytes v⟩

instance : Zig.Enc os_linux_Sigaction__union_1 where
  size := 8
  align := 8
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 8 bs⟩

structure os_linux_Sigaction where
  handler : os_linux_Sigaction__union_1
  mask : Vector (BitVec 64) 1
  flags : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc os_linux_Sigaction :=
  Zig.Enc.record 24 8 (fun (v : os_linux_Sigaction) => (v.handler, v.mask, v.flags)) (fun t => ({ handler := t.1, mask := t.2.1, flags := t.2.2 } : os_linux_Sigaction)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (os_linux_Sigaction__union_1)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Vector (BitVec 64) 1)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (BitVec 64)))))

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

instance : Zig.Enc mem_Allocator :=
  Zig.Enc.record 16 8 (fun (v : mem_Allocator) => (v.ptr, v.vtable)) (fun t => ({ ptr := t.1, vtable := t.2 } : mem_Allocator)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Ptr))))

inductive Io_Mutex_State where
  | unlocked
  | locked_once
  | contended
  deriving Repr, Inhabited, DecidableEq

def Io_Mutex_State.toBits : Io_Mutex_State → BitVec 32
  | .unlocked => (0 : BitVec 32)
  | .locked_once => (1 : BitVec 32)
  | .contended => (2 : BitVec 32)

def Io_Mutex_State.tags : Zig.TagTree Io_Mutex_State :=
  (.node (.node .nil 0 .unlocked .nil) 1 .locked_once (.node .nil 2 .contended .nil))

def Io_Mutex_State.ofInt? (v : Int) : Option Io_Mutex_State := Zig.TagTree.find? Io_Mutex_State.tags v

def Io_Mutex_State.isNamed (_ : Io_Mutex_State) : Bool := true

instance : Zig.Packed Io_Mutex_State 32 where
  toBits := Io_Mutex_State.toBits
  ofBits b := (Io_Mutex_State.ofInt? (Zig.val false b)).getD default
  valid b := (Io_Mutex_State.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Io_Mutex_State where
  size := 4
  align := 4
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    match Io_Mutex_State.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure atomic_Value_Io_Mutex_State where
  raw : Io_Mutex_State
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_Io_Mutex_State :=
  Zig.Enc.record 4 4 (fun (v : atomic_Value_Io_Mutex_State) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_Io_Mutex_State)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Io_Mutex_State)))

structure Io_Mutex where
  state : atomic_Value_Io_Mutex_State
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Mutex :=
  Zig.Enc.record 4 4 (fun (v : Io_Mutex) => (v.state)) (fun t => ({ state := t } : Io_Mutex)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (atomic_Value_Io_Mutex_State)))

structure Io_Condition_State where
  waiters : BitVec 16
  signals : BitVec 16
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Io_Condition_State 32 where
  toBits v := ((Zig.Packed.toBits v.waiters).setWidth 32 <<< 0) ||| ((Zig.Packed.toBits v.signals).setWidth 32 <<< 16)
  ofBits b := { waiters := Zig.Packed.get b 0, signals := Zig.Packed.get b 16 }

instance : Zig.Enc Io_Condition_State where
  size := 4
  align := 4
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure atomic_Value_Io_Condition_State where
  raw : Io_Condition_State
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_Io_Condition_State :=
  Zig.Enc.record 4 4 (fun (v : atomic_Value_Io_Condition_State) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_Io_Condition_State)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Io_Condition_State)))

structure atomic_Value_u32 where
  raw : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_u32 :=
  Zig.Enc.record 4 4 (fun (v : atomic_Value_u32) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_u32)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 32)))

structure Io_Condition where
  state : atomic_Value_Io_Condition_State
  epoch : atomic_Value_u32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Condition :=
  Zig.Enc.record 8 4 (fun (v : Io_Condition) => (v.state, v.epoch)) (fun t => ({ state := t.1, epoch := t.2 } : Io_Condition)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (atomic_Value_Io_Condition_State)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (atomic_Value_u32))))

inductive Io_Event where
  | unset
  | waiting
  | is_set
  deriving Repr, Inhabited, DecidableEq

def Io_Event.toBits : Io_Event → BitVec 32
  | .unset => (0 : BitVec 32)
  | .waiting => (1 : BitVec 32)
  | .is_set => (2 : BitVec 32)

def Io_Event.tags : Zig.TagTree Io_Event :=
  (.node (.node .nil 0 .unset .nil) 1 .waiting (.node .nil 2 .is_set .nil))

def Io_Event.ofInt? (v : Int) : Option Io_Event := Zig.TagTree.find? Io_Event.tags v

def Io_Event.isNamed (_ : Io_Event) : Bool := true

instance : Zig.Packed Io_Event 32 where
  toBits := Io_Event.toBits
  ofBits b := (Io_Event.ofInt? (Zig.val false b)).getD default
  valid b := (Io_Event.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Io_Event where
  size := 4
  align := 4
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    match Io_Event.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure iothreaded_Parcel where
  m : Io_Mutex
  c : Io_Condition
  done : Io_Event
  v : BitVec 32
  ready : Bool
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc iothreaded_Parcel :=
  Zig.Enc.record 24 4 (fun (v : iothreaded_Parcel) => (v.m, v.c, v.done, v.v, v.ready)) (fun t => ({ m := t.1, c := t.2.1, done := t.2.2.1, v := t.2.2.2.1, ready := t.2.2.2.2 } : iothreaded_Parcel)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Io_Mutex)) (Zig.Enc.Parts.cons 4 (inferInstance : Zig.Enc (Io_Condition)) (Zig.Enc.Parts.cons 12 (inferInstance : Zig.Enc (Io_Event)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 20 (inferInstance : Zig.Enc (Bool)))))))

structure Io where
  userdata : Option (Zig.Ptr)
  vtable : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io :=
  Zig.Enc.record 16 8 (fun (v : Io) => (v.userdata, v.vtable)) (fun t => ({ userdata := t.1, vtable := t.2 } : Io)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Ptr))))

structure iothreaded_Counter where
  io : Io
  m : Io_Mutex
  n : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc iothreaded_Counter :=
  Zig.Enc.record 24 8 (fun (v : iothreaded_Counter) => (v.io, v.m, v.n)) (fun t => ({ io := t.1, m := t.2.1, n := t.2.2 } : iothreaded_Counter)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Io)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Io_Mutex)) (Zig.Enc.Parts.last 20 (inferInstance : Zig.Enc (BitVec 32)))))

structure iothreaded_Box where
  m : Io_Mutex
  ev : Io_Event
  v : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc iothreaded_Box :=
  Zig.Enc.record 12 4 (fun (v : iothreaded_Box) => (v.m, v.ev, v.v)) (fun t => ({ m := t.1, ev := t.2.1, v := t.2.2 } : iothreaded_Box)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Io_Mutex)) (Zig.Enc.Parts.cons 4 (inferInstance : Zig.Enc (Io_Event)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (BitVec 32)))))

structure atomic_Value_usize where
  raw : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_usize :=
  Zig.Enc.record 8 8 (fun (v : atomic_Value_usize) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_usize)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 64)))

inductive Io_Threaded_Thread_Status__enum_1 where
  | none
  | parked
  | blocked
  | blocked_alertable
  | canceling
  | canceled
  | blocked_canceling
  | blocked_alertable_canceling
  deriving Repr, Inhabited, DecidableEq

def Io_Threaded_Thread_Status__enum_1.toBits : Io_Threaded_Thread_Status__enum_1 → BitVec 3
  | .none => (0 : BitVec 3)
  | .parked => (1 : BitVec 3)
  | .blocked => (3 : BitVec 3)
  | .blocked_alertable => (2 : BitVec 3)
  | .canceling => (6 : BitVec 3)
  | .canceled => (7 : BitVec 3)
  | .blocked_canceling => (5 : BitVec 3)
  | .blocked_alertable_canceling => (4 : BitVec 3)

def Io_Threaded_Thread_Status__enum_1.tags : Zig.TagTree Io_Threaded_Thread_Status__enum_1 :=
  (.node (.node (.node (.node .nil 0 .none .nil) 1 .parked .nil) 2 .blocked_alertable (.node .nil 3 .blocked .nil)) 4 .blocked_alertable_canceling (.node (.node .nil 5 .blocked_canceling .nil) 6 .canceling (.node .nil 7 .canceled .nil)))

def Io_Threaded_Thread_Status__enum_1.ofInt? (v : Int) : Option Io_Threaded_Thread_Status__enum_1 := Zig.TagTree.find? Io_Threaded_Thread_Status__enum_1.tags v

def Io_Threaded_Thread_Status__enum_1.isNamed (_ : Io_Threaded_Thread_Status__enum_1) : Bool := true

instance : Zig.Packed Io_Threaded_Thread_Status__enum_1 3 where
  toBits := Io_Threaded_Thread_Status__enum_1.toBits
  ofBits b := (Io_Threaded_Thread_Status__enum_1.ofInt? (Zig.val false b)).getD default
  valid b := (Io_Threaded_Thread_Status__enum_1.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Io_Threaded_Thread_Status__enum_1 where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 3).encode v.toBits
  decode bs := do
    let b : BitVec 3 ← (Zig.intEncExt .little false 3).decode bs
    match Io_Threaded_Thread_Status__enum_1.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure Io_Threaded_AwaitableId where
  bits : BitVec 61
  deriving Repr, Inhabited, DecidableEq

def Io_Threaded_AwaitableId.null : Io_Threaded_AwaitableId := ⟨(0 : BitVec 61)⟩
def Io_Threaded_AwaitableId.all_ones : Io_Threaded_AwaitableId := ⟨(2305843009213693951 : BitVec 61)⟩

def Io_Threaded_AwaitableId.toBits (e : Io_Threaded_AwaitableId) : BitVec 61 := e.bits

def Io_Threaded_AwaitableId.ofInt? (v : Int) : Option Io_Threaded_AwaitableId :=
  if 0 ≤ v ∧ v ≤ 2305843009213693951 then Option.some ⟨BitVec.ofInt 61 v⟩ else Option.none

def Io_Threaded_AwaitableId.tags : Zig.TagTree Io_Threaded_AwaitableId :=
  (.node (.node .nil 0 .null .nil) 2305843009213693951 .all_ones .nil)

def Io_Threaded_AwaitableId.isNamed (e : Io_Threaded_AwaitableId) : Bool :=
  (Zig.TagTree.find? Io_Threaded_AwaitableId.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed Io_Threaded_AwaitableId 61 where
  toBits := Io_Threaded_AwaitableId.toBits
  ofBits b := ⟨b⟩

instance : Zig.Enc Io_Threaded_AwaitableId where
  size := 8
  align := 8
  encode v := (Zig.intEncExt .little false 61).encode v.toBits
  decode bs := do
    let b : BitVec 61 ← (Zig.intEncExt .little false 61).decode bs
    pure ⟨b⟩

structure Io_Threaded_Thread_Status where
  cancelation : Io_Threaded_Thread_Status__enum_1
  awaitable : Io_Threaded_AwaitableId
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Io_Threaded_Thread_Status 64 where
  toBits v := ((Zig.Packed.toBits v.cancelation).setWidth 64 <<< 0) ||| ((Zig.Packed.toBits v.awaitable).setWidth 64 <<< 3)
  ofBits b := { cancelation := Zig.Packed.get b 0, awaitable := Zig.Packed.get b 3 }
  valid b := Zig.Packed.validAt (Io_Threaded_Thread_Status__enum_1) b 0 && Zig.Packed.validAt (Io_Threaded_AwaitableId) b 3

instance : Zig.Enc Io_Threaded_Thread_Status where
  size := 8
  align := 8
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 64 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure atomic_Value_Io_Threaded_Thread_Status where
  raw : Io_Threaded_Thread_Status
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_Io_Threaded_Thread_Status :=
  Zig.Enc.record 8 8 (fun (v : atomic_Value_Io_Threaded_Thread_Status) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_Io_Threaded_Thread_Status)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Io_Threaded_Thread_Status)))

structure atomic_Value___Io_Threaded_Thread where
  raw : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value___Io_Threaded_Thread :=
  Zig.Enc.record 8 8 (fun (v : atomic_Value___Io_Threaded_Thread) => (v.raw)) (fun t => ({ raw := t } : atomic_Value___Io_Threaded_Thread)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))))

structure Thread_SpawnConfig where
  stack_size : BitVec 64
  allocator : Option (mem_Allocator)
  deriving Repr, Inhabited, DecidableEq

structure SinglyLinkedList_Node where
  next : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc SinglyLinkedList_Node :=
  Zig.Enc.record 8 8 (fun (v : SinglyLinkedList_Node) => (v.next)) (fun t => ({ next := t } : SinglyLinkedList_Node)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))))

structure SinglyLinkedList where
  first : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc SinglyLinkedList :=
  Zig.Enc.record 8 8 (fun (v : SinglyLinkedList) => (v.first)) (fun t => ({ first := t } : SinglyLinkedList)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))))

structure Random_ChaCha where
  state : Vector (BitVec 8) 512
  offset : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Random_ChaCha :=
  Zig.Enc.record 520 8 (fun (v : Random_ChaCha) => (v.state, v.offset)) (fun t => ({ state := t.1, offset := t.2 } : Random_ChaCha)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Vector (BitVec 8) 512)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 64))))

structure Io_Writer_VTable where
  drain : Zig.Ptr
  sendFile : Zig.Ptr
  flush : Zig.Ptr
  rebase : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Writer_VTable :=
  Zig.Enc.record 32 8 (fun (v : Io_Writer_VTable) => (v.drain, v.sendFile, v.flush, v.rebase)) (fun t => ({ drain := t.1, sendFile := t.2.1, flush := t.2.2.1, rebase := t.2.2.2 } : Io_Writer_VTable)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (Zig.Ptr))))))

structure Io_Writer where
  vtable : Zig.Ptr
  buffer : Zig.Slice
  «end» : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Writer :=
  Zig.Enc.record 32 8 (fun (v : Io_Writer) => (v.vtable, v.buffer, v.«end»)) (fun t => ({ vtable := t.1, buffer := t.2.1, «end» := t.2.2 } : Io_Writer)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Zig.Slice)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (BitVec 64)))))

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

instance : Zig.Enc Io_TimeoutTag where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 2).encode v.toBits
  decode bs := do
    let b : BitVec 2 ← (Zig.intEncExt .little false 2).decode bs
    match Io_TimeoutTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure Io_Duration where
  nanoseconds : BitVec 96
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Duration :=
  Zig.Enc.record 16 16 (fun (v : Io_Duration) => (v.nanoseconds)) (fun t => ({ nanoseconds := t } : Io_Duration)) (Zig.Enc.Parts.last 0 (Zig.intEncExt .little true 96))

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

instance : Zig.Enc Io_Clock where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 3).encode v.toBits
  decode bs := do
    let b : BitVec 3 ← (Zig.intEncExt .little false 3).decode bs
    match Io_Clock.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure Io_Clock_Duration where
  raw : Io_Duration
  clock : Io_Clock
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Clock_Duration :=
  Zig.Enc.record 32 16 (fun (v : Io_Clock_Duration) => (v.raw, v.clock)) (fun t => ({ raw := t.1, clock := t.2 } : Io_Clock_Duration)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Io_Duration)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (Io_Clock))))

structure Io_Clock_Timestamp where
  raw : Io_Timestamp
  clock : Io_Clock
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Clock_Timestamp :=
  Zig.Enc.record 32 16 (fun (v : Io_Clock_Timestamp) => (v.raw, v.clock)) (fun t => ({ raw := t.1, clock := t.2 } : Io_Clock_Timestamp)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Io_Timestamp)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (Io_Clock))))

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

/-- The arms of `Io_Timeout`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def Io_Timeout.encArms (d₀ : Zig.Enc (Io_Clock_Duration)) (d₁ : Zig.Enc (Io_Clock_Timestamp)) : Zig.Enc.Arms Io_Timeout Io_TimeoutTag where
  parts v := match v with
    | .none => []
    | .duration x₀ => [(0, d₀.encode x₀)]
    | .deadline x₀ => [(0, d₁.encode x₀)]
    | .undef_duration _ _ => []
    | .undef_deadline _ _ => []
  decode t bs := match t with
    | .none => pure .none
    | .duration => do pure (.duration (← @Zig.Enc.decodeAt _ d₀ bs 0))
    | .deadline => do pure (.deadline (← @Zig.Enc.decodeAt _ d₁ bs 0))

instance : Zig.Enc Io_Timeout :=
  Zig.Enc.tagged 48 16 32 (inferInstance : Zig.Enc Io_TimeoutTag) Io_Timeout.tag (Io_Timeout.encArms (inferInstance : Zig.Enc (Io_Clock_Duration)) (inferInstance : Zig.Enc (Io_Clock_Timestamp)))

structure Io_Threaded_WaitGroup where
  state : atomic_Value_usize
  event : Io_Event
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Threaded_WaitGroup :=
  Zig.Enc.record 16 8 (fun (v : Io_Threaded_WaitGroup) => (v.state, v.event)) (fun t => ({ state := t.1, event := t.2 } : Io_Threaded_WaitGroup)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (atomic_Value_usize)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Io_Event))))

inductive Io_Threaded_UseSendfile__enum_1 where
  | enabled
  | disabled
  deriving Repr, Inhabited, DecidableEq

def Io_Threaded_UseSendfile__enum_1.toBits : Io_Threaded_UseSendfile__enum_1 → BitVec 1
  | .enabled => (0 : BitVec 1)
  | .disabled => (1 : BitVec 1)

def Io_Threaded_UseSendfile__enum_1.tags : Zig.TagTree Io_Threaded_UseSendfile__enum_1 :=
  (.node (.node .nil 0 .enabled .nil) 1 .disabled .nil)

def Io_Threaded_UseSendfile__enum_1.ofInt? (v : Int) : Option Io_Threaded_UseSendfile__enum_1 := Zig.TagTree.find? Io_Threaded_UseSendfile__enum_1.tags v

def Io_Threaded_UseSendfile__enum_1.isNamed (_ : Io_Threaded_UseSendfile__enum_1) : Bool := true

instance : Zig.Packed Io_Threaded_UseSendfile__enum_1 1 where
  toBits := Io_Threaded_UseSendfile__enum_1.toBits
  ofBits b := (Io_Threaded_UseSendfile__enum_1.ofInt? (Zig.val false b)).getD default
  valid b := (Io_Threaded_UseSendfile__enum_1.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Io_Threaded_UseSendfile__enum_1 where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 1).encode v.toBits
  decode bs := do
    let b : BitVec 1 ← (Zig.intEncExt .little false 1).decode bs
    match Io_Threaded_UseSendfile__enum_1.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive Io_Threaded_UseFcopyfile__enum_1 where
  | disabled
  deriving Repr, Inhabited, DecidableEq

def Io_Threaded_UseFcopyfile__enum_1.toBits : Io_Threaded_UseFcopyfile__enum_1 → BitVec 0
  | .disabled => (0 : BitVec 0)

def Io_Threaded_UseFcopyfile__enum_1.tags : Zig.TagTree Io_Threaded_UseFcopyfile__enum_1 :=
  (.node .nil 0 .disabled .nil)

def Io_Threaded_UseFcopyfile__enum_1.ofInt? (v : Int) : Option Io_Threaded_UseFcopyfile__enum_1 := Zig.TagTree.find? Io_Threaded_UseFcopyfile__enum_1.tags v

def Io_Threaded_UseFcopyfile__enum_1.isNamed (_ : Io_Threaded_UseFcopyfile__enum_1) : Bool := true

instance : Zig.Packed Io_Threaded_UseFcopyfile__enum_1 0 where
  toBits := Io_Threaded_UseFcopyfile__enum_1.toBits
  ofBits b := (Io_Threaded_UseFcopyfile__enum_1.ofInt? (Zig.val false b)).getD default
  valid b := (Io_Threaded_UseFcopyfile__enum_1.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Io_Threaded_UseFcopyfile__enum_1 where
  size := 0
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 0 ← Zig.Enc.decode bs
    match Io_Threaded_UseFcopyfile__enum_1.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive Io_Threaded_UseFchmodat2__enum_1 where
  | enabled
  | disabled
  deriving Repr, Inhabited, DecidableEq

def Io_Threaded_UseFchmodat2__enum_1.toBits : Io_Threaded_UseFchmodat2__enum_1 → BitVec 1
  | .enabled => (0 : BitVec 1)
  | .disabled => (1 : BitVec 1)

def Io_Threaded_UseFchmodat2__enum_1.tags : Zig.TagTree Io_Threaded_UseFchmodat2__enum_1 :=
  (.node (.node .nil 0 .enabled .nil) 1 .disabled .nil)

def Io_Threaded_UseFchmodat2__enum_1.ofInt? (v : Int) : Option Io_Threaded_UseFchmodat2__enum_1 := Zig.TagTree.find? Io_Threaded_UseFchmodat2__enum_1.tags v

def Io_Threaded_UseFchmodat2__enum_1.isNamed (_ : Io_Threaded_UseFchmodat2__enum_1) : Bool := true

instance : Zig.Packed Io_Threaded_UseFchmodat2__enum_1 1 where
  toBits := Io_Threaded_UseFchmodat2__enum_1.toBits
  ofBits b := (Io_Threaded_UseFchmodat2__enum_1.ofInt? (Zig.val false b)).getD default
  valid b := (Io_Threaded_UseFchmodat2__enum_1.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Io_Threaded_UseFchmodat2__enum_1 where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 1).encode v.toBits
  decode bs := do
    let b : BitVec 1 ← (Zig.intEncExt .little false 1).decode bs
    match Io_Threaded_UseFchmodat2__enum_1.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive Io_Threaded_UseCopyFileRange__enum_1 where
  | enabled
  | disabled
  deriving Repr, Inhabited, DecidableEq

def Io_Threaded_UseCopyFileRange__enum_1.toBits : Io_Threaded_UseCopyFileRange__enum_1 → BitVec 1
  | .enabled => (0 : BitVec 1)
  | .disabled => (1 : BitVec 1)

def Io_Threaded_UseCopyFileRange__enum_1.tags : Zig.TagTree Io_Threaded_UseCopyFileRange__enum_1 :=
  (.node (.node .nil 0 .enabled .nil) 1 .disabled .nil)

def Io_Threaded_UseCopyFileRange__enum_1.ofInt? (v : Int) : Option Io_Threaded_UseCopyFileRange__enum_1 := Zig.TagTree.find? Io_Threaded_UseCopyFileRange__enum_1.tags v

def Io_Threaded_UseCopyFileRange__enum_1.isNamed (_ : Io_Threaded_UseCopyFileRange__enum_1) : Bool := true

instance : Zig.Packed Io_Threaded_UseCopyFileRange__enum_1 1 where
  toBits := Io_Threaded_UseCopyFileRange__enum_1.toBits
  ofBits b := (Io_Threaded_UseCopyFileRange__enum_1.ofInt? (Zig.val false b)).getD default
  valid b := (Io_Threaded_UseCopyFileRange__enum_1.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Io_Threaded_UseCopyFileRange__enum_1 where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 1).encode v.toBits
  decode bs := do
    let b : BitVec 1 ← (Zig.intEncExt .little false 1).decode bs
    match Io_Threaded_UseCopyFileRange__enum_1.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive Io_CancelProtection where
  | unblocked
  | blocked
  deriving Repr, Inhabited, DecidableEq

def Io_CancelProtection.toBits : Io_CancelProtection → BitVec 1
  | .unblocked => (0 : BitVec 1)
  | .blocked => (1 : BitVec 1)

def Io_CancelProtection.tags : Zig.TagTree Io_CancelProtection :=
  (.node (.node .nil 0 .unblocked .nil) 1 .blocked .nil)

def Io_CancelProtection.ofInt? (v : Int) : Option Io_CancelProtection := Zig.TagTree.find? Io_CancelProtection.tags v

def Io_CancelProtection.isNamed (_ : Io_CancelProtection) : Bool := true

instance : Zig.Packed Io_CancelProtection 1 where
  toBits := Io_CancelProtection.toBits
  ofBits b := (Io_CancelProtection.ofInt? (Zig.val false b)).getD default
  valid b := (Io_CancelProtection.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Io_CancelProtection where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 1).encode v.toBits
  decode bs := do
    let b : BitVec 1 ← (Zig.intEncExt .little false 1).decode bs
    match Io_CancelProtection.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure Io_Threaded_Csprng where
  rng : Random_ChaCha
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Threaded_Csprng :=
  Zig.Enc.record 520 8 (fun (v : Io_Threaded_Csprng) => (v.rng)) (fun t => ({ rng := t } : Io_Threaded_Csprng)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Random_ChaCha)))

structure Io_Threaded_Thread where
  next : Option (Zig.Ptr)
  id_air2lean1 : BitVec 32
  handle : Unit
  status : atomic_Value_Io_Threaded_Thread_Status
  cancel_protection : Io_CancelProtection
  futex_waiter : Option (Empty)
  unpark_flag : Unit
  park_tid : Unit
  csprng : Io_Threaded_Csprng
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Threaded_Thread :=
  Zig.Enc.record 544 8 (fun (v : Io_Threaded_Thread) => (v.next, v.id_air2lean1, v.handle, v.status, v.cancel_protection, v.futex_waiter, v.unpark_flag, v.park_tid, v.csprng)) (fun t => ({ next := t.1, id_air2lean1 := t.2.1, handle := t.2.2.1, status := t.2.2.2.1, cancel_protection := t.2.2.2.2.1, futex_waiter := t.2.2.2.2.2.1, unpark_flag := t.2.2.2.2.2.2.1, park_tid := t.2.2.2.2.2.2.2.1, csprng := t.2.2.2.2.2.2.2.2 } : Io_Threaded_Thread)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.cons 536 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.cons 540 (inferInstance : Zig.Enc (Unit)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (atomic_Value_Io_Threaded_Thread_Status)) (Zig.Enc.Parts.cons 540 (inferInstance : Zig.Enc (Io_CancelProtection)) (Zig.Enc.Parts.cons 541 (inferInstance : Zig.Enc (Option (Empty))) (Zig.Enc.Parts.cons 541 (inferInstance : Zig.Enc (Unit)) (Zig.Enc.Parts.cons 541 (inferInstance : Zig.Enc (Unit)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (Io_Threaded_Csprng)))))))))))

structure Io_Threaded_SystemBasicInformation__struct_1 where
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Threaded_SystemBasicInformation__struct_1 where
  size := 0
  align := 1
  encode v := Zig.Enc.fields 0 []
  decode bs := do pure {}

structure Io_Threaded_Syscall where
  thread : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Threaded_Syscall :=
  Zig.Enc.record 8 8 (fun (v : Io_Threaded_Syscall) => (v.thread)) (fun t => ({ thread := t } : Io_Threaded_Syscall)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))))

structure Io_Threaded_RandomFile__struct_1 where
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Threaded_RandomFile__struct_1 where
  size := 0
  align := 1
  encode v := Zig.Enc.fields 0 []
  decode bs := do pure {}

structure Io_Threaded_PipeFile__struct_1 where
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Threaded_PipeFile__struct_1 where
  size := 0
  align := 1
  encode v := Zig.Enc.fields 0 []
  decode bs := do pure {}

structure Io_Threaded_Pid__enum_1 where
  bits : BitVec 32
  deriving Repr, Inhabited, DecidableEq

def Io_Threaded_Pid__enum_1.unknown : Io_Threaded_Pid__enum_1 := ⟨(0 : BitVec 32)⟩

def Io_Threaded_Pid__enum_1.toBits (e : Io_Threaded_Pid__enum_1) : BitVec 32 := e.bits

def Io_Threaded_Pid__enum_1.ofInt? (v : Int) : Option Io_Threaded_Pid__enum_1 :=
  if -2147483648 ≤ v ∧ v ≤ 2147483647 then Option.some ⟨BitVec.ofInt 32 v⟩ else Option.none

def Io_Threaded_Pid__enum_1.tags : Zig.TagTree Io_Threaded_Pid__enum_1 :=
  (.node .nil 0 .unknown .nil)

def Io_Threaded_Pid__enum_1.isNamed (e : Io_Threaded_Pid__enum_1) : Bool :=
  (Zig.TagTree.find? Io_Threaded_Pid__enum_1.tags (Zig.val true e.bits)).isSome

instance : Zig.Packed Io_Threaded_Pid__enum_1 32 where
  toBits := Io_Threaded_Pid__enum_1.toBits
  ofBits b := ⟨b⟩

instance : Zig.Enc Io_Threaded_Pid__enum_1 where
  size := 4
  align := 4
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    pure ⟨b⟩

structure Io_Threaded_NullFile__struct_1 where
  fd : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Threaded_NullFile__struct_1 :=
  Zig.Enc.record 4 4 (fun (v : Io_Threaded_NullFile__struct_1) => (v.fd)) (fun t => ({ fd := t } : Io_Threaded_NullFile__struct_1)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 32)))

structure Io_Threaded_Environ_String__struct_1 where
  PATH : Option (Zig.Slice)
  DEBUGINFOD_CACHE_PATH : Option (Zig.Slice)
  XDG_CACHE_HOME : Option (Zig.Slice)
  HOME : Option (Zig.Slice)
  TERM : Option (Zig.Slice)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Threaded_Environ_String__struct_1 :=
  Zig.Enc.record 80 8 (fun (v : Io_Threaded_Environ_String__struct_1) => (v.PATH, v.DEBUGINFOD_CACHE_PATH, v.XDG_CACHE_HOME, v.HOME, v.TERM)) (fun t => ({ PATH := t.1, DEBUGINFOD_CACHE_PATH := t.2.1, XDG_CACHE_HOME := t.2.2.1, HOME := t.2.2.2.1, TERM := t.2.2.2.2 } : Io_Threaded_Environ_String__struct_1)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Slice))) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Option (Zig.Slice))) (Zig.Enc.Parts.cons 32 (inferInstance : Zig.Enc (Option (Zig.Slice))) (Zig.Enc.Parts.cons 48 (inferInstance : Zig.Enc (Option (Zig.Slice))) (Zig.Enc.Parts.last 64 (inferInstance : Zig.Enc (Option (Zig.Slice))))))))

structure Io_Threaded_Environ_Exist where
  NO_COLOR : Bool
  CLICOLOR_FORCE : Bool
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Threaded_Environ_Exist :=
  Zig.Enc.record 2 1 (fun (v : Io_Threaded_Environ_Exist) => (v.NO_COLOR, v.CLICOLOR_FORCE)) (fun t => ({ NO_COLOR := t.1, CLICOLOR_FORCE := t.2 } : Io_Threaded_Environ_Exist)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Bool)) (Zig.Enc.Parts.last 1 (inferInstance : Zig.Enc (Bool))))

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

structure Io_Threaded_Environ where
  process_environ : process_Environ
  exist : Io_Threaded_Environ_Exist
  string : Io_Threaded_Environ_String__struct_1
  zig_progress_file : Except Zig.ErrName (Io_File)
  err : Option (Zig.ErrName)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Threaded_Environ :=
  Zig.Enc.record 112 8 (fun (v : Io_Threaded_Environ) => (v.process_environ, v.exist, v.string, v.zig_progress_file, v.err)) (fun t => ({ process_environ := t.1, exist := t.2.1, string := t.2.2.1, zig_progress_file := t.2.2.2.1, err := t.2.2.2.2 } : Io_Threaded_Environ)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (process_Environ)) (Zig.Enc.Parts.cons 110 (inferInstance : Zig.Enc (Io_Threaded_Environ_Exist)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Io_Threaded_Environ_String__struct_1)) (Zig.Enc.Parts.cons 96 (Zig.errorUnionEnc (⟨#["EnvironmentVariableMissing", "UnrecognizedFormat", "UnsupportedOperation"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Io_File)))) (Zig.Enc.Parts.last 108 (Zig.optionalErrorEnc (⟨#["OutOfMemory", "Unexpected"], by decide, by decide⟩ : Zig.ErrorDomain)))))))

structure Io_Threaded_Dl__struct_1 where
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Threaded_Dl__struct_1 where
  size := 0
  align := 1
  encode v := Zig.Enc.fields 0 []
  decode bs := do pure {}

structure Io_Threaded_Argv0__struct_1 where
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Threaded_Argv0__struct_1 where
  size := 0
  align := 1
  encode v := Zig.Enc.fields 0 []
  decode bs := do pure {}

structure Io_Limit where
  bits : BitVec 64
  deriving Repr, Inhabited, DecidableEq

def Io_Limit.nothing : Io_Limit := ⟨(0 : BitVec 64)⟩
def Io_Limit.unlimited : Io_Limit := ⟨(18446744073709551615 : BitVec 64)⟩

def Io_Limit.toBits (e : Io_Limit) : BitVec 64 := e.bits

def Io_Limit.ofInt? (v : Int) : Option Io_Limit :=
  if 0 ≤ v ∧ v ≤ 18446744073709551615 then Option.some ⟨BitVec.ofInt 64 v⟩ else Option.none

def Io_Limit.tags : Zig.TagTree Io_Limit :=
  (.node (.node .nil 0 .nothing .nil) 18446744073709551615 .unlimited .nil)

def Io_Limit.isNamed (e : Io_Limit) : Bool :=
  (Zig.TagTree.find? Io_Limit.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed Io_Limit 64 where
  toBits := Io_Limit.toBits
  ofBits b := ⟨b⟩

instance : Zig.Enc Io_Limit where
  size := 8
  align := 8
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 64 ← Zig.Enc.decode bs
    pure ⟨b⟩

inductive Io_File_Reader_Mode where
  | streaming
  | positional
  | streaming_simple
  | positional_simple
  | failure
  deriving Repr, Inhabited, DecidableEq

def Io_File_Reader_Mode.toBits : Io_File_Reader_Mode → BitVec 3
  | .streaming => (0 : BitVec 3)
  | .positional => (1 : BitVec 3)
  | .streaming_simple => (2 : BitVec 3)
  | .positional_simple => (3 : BitVec 3)
  | .failure => (4 : BitVec 3)

def Io_File_Reader_Mode.tags : Zig.TagTree Io_File_Reader_Mode :=
  (.node (.node (.node .nil 0 .streaming .nil) 1 .positional .nil) 2 .streaming_simple (.node (.node .nil 3 .positional_simple .nil) 4 .failure .nil))

def Io_File_Reader_Mode.ofInt? (v : Int) : Option Io_File_Reader_Mode := Zig.TagTree.find? Io_File_Reader_Mode.tags v

def Io_File_Reader_Mode.isNamed (_ : Io_File_Reader_Mode) : Bool := true

instance : Zig.Packed Io_File_Reader_Mode 3 where
  toBits := Io_File_Reader_Mode.toBits
  ofBits b := (Io_File_Reader_Mode.ofInt? (Zig.val false b)).getD default
  valid b := (Io_File_Reader_Mode.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Io_File_Reader_Mode where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 3).encode v.toBits
  decode bs := do
    let b : BitVec 3 ← (Zig.intEncExt .little false 3).decode bs
    match Io_File_Reader_Mode.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure Io_File_Writer where
  io : Io
  file : Io_File
  err : Option (Zig.ErrName)
  mode : Io_File_Reader_Mode
  pos : BitVec 64
  write_file_err : Option (Zig.ErrName)
  seek_err : Option (Zig.ErrName)
  interface : Io_Writer
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_File_Writer :=
  Zig.Enc.record 72 8 (fun (v : Io_File_Writer) => (v.io, v.file, v.err, v.mode, v.pos, v.write_file_err, v.seek_err, v.interface)) (fun t => ({ io := t.1, file := t.2.1, err := t.2.2.1, mode := t.2.2.2.1, pos := t.2.2.2.2.1, write_file_err := t.2.2.2.2.2.1, seek_err := t.2.2.2.2.2.2.1, interface := t.2.2.2.2.2.2.2 } : Io_File_Writer)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Io)) (Zig.Enc.Parts.cons 56 (inferInstance : Zig.Enc (Io_File)) (Zig.Enc.Parts.cons 64 (Zig.optionalErrorEnc (⟨#["AccessDenied", "BrokenPipe", "Canceled", "DeviceBusy", "DiskQuota", "FileBusy", "FileTooBig", "InputOutput", "LockViolation", "NoDevice", "NoSpaceLeft", "NotOpenForWriting", "PermissionDenied", "SystemResources", "Unexpected", "WouldBlock"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.Parts.cons 70 (inferInstance : Zig.Enc (Io_File_Reader_Mode)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 66 (Zig.optionalErrorEnc (⟨#["AccessDenied", "BrokenPipe", "Canceled", "CorruptedData", "DeviceBusy", "DiskQuota", "EndOfStream", "FileBusy", "FileTooBig", "InputOutput", "LockViolation", "NoDevice", "NoSpaceLeft", "NotOpenForWriting", "PermissionDenied", "ReadFailed", "SystemResources", "Unexpected", "Unimplemented", "WouldBlock"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.Parts.cons 68 (Zig.optionalErrorEnc (⟨#["AccessDenied", "Canceled", "Unexpected", "Unseekable"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (Io_Writer))))))))))

inductive Io_Terminal_ModeTag where
  | no_color
  | escape_codes
  | windows_api
  deriving Repr, Inhabited, DecidableEq

def Io_Terminal_ModeTag.toBits : Io_Terminal_ModeTag → BitVec 2
  | .no_color => (0 : BitVec 2)
  | .escape_codes => (1 : BitVec 2)
  | .windows_api => (2 : BitVec 2)

def Io_Terminal_ModeTag.tags : Zig.TagTree Io_Terminal_ModeTag :=
  (.node (.node .nil 0 .no_color .nil) 1 .escape_codes (.node .nil 2 .windows_api .nil))

def Io_Terminal_ModeTag.ofInt? (v : Int) : Option Io_Terminal_ModeTag := Zig.TagTree.find? Io_Terminal_ModeTag.tags v

def Io_Terminal_ModeTag.isNamed (_ : Io_Terminal_ModeTag) : Bool := true

instance : Zig.Packed Io_Terminal_ModeTag 2 where
  toBits := Io_Terminal_ModeTag.toBits
  ofBits b := (Io_Terminal_ModeTag.ofInt? (Zig.val false b)).getD default
  valid b := (Io_Terminal_ModeTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Io_Terminal_ModeTag where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 2).encode v.toBits
  decode bs := do
    let b : BitVec 2 ← (Zig.intEncExt .little false 2).decode bs
    match Io_Terminal_ModeTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive Io_Terminal_Mode where
  | no_color
  | escape_codes
  deriving Repr, Inhabited, DecidableEq

def Io_Terminal_Mode.tag : Io_Terminal_Mode → Io_Terminal_ModeTag
  | .no_color => .no_color
  | .escape_codes => .escape_codes

def Io_Terminal_Mode.get_no_color : Io_Terminal_Mode → Zig.Result (Unit)
  | .no_color => pure ()
  | _ => throw .illegal

def Io_Terminal_Mode.modify_no_color (_g : Unit → Unit) : Io_Terminal_Mode → Io_Terminal_Mode
  | .no_color => .no_color
  | _ => .no_color

def Io_Terminal_Mode.setTag_no_color : Io_Terminal_Mode → Io_Terminal_Mode
  | .no_color => .no_color
  | _ => .no_color

def Io_Terminal_Mode.get_escape_codes : Io_Terminal_Mode → Zig.Result (Unit)
  | .escape_codes => pure ()
  | _ => throw .illegal

def Io_Terminal_Mode.modify_escape_codes (_g : Unit → Unit) : Io_Terminal_Mode → Io_Terminal_Mode
  | .escape_codes => .escape_codes
  | _ => .escape_codes

def Io_Terminal_Mode.setTag_escape_codes : Io_Terminal_Mode → Io_Terminal_Mode
  | .escape_codes => .escape_codes
  | _ => .escape_codes

/-- The arms of `Io_Terminal_Mode`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def Io_Terminal_Mode.encArms : Zig.Enc.Arms Io_Terminal_Mode Io_Terminal_ModeTag where
  parts v := match v with
    | .no_color => []
    | .escape_codes => []
  decode t bs := match t with
    | .no_color => pure .no_color
    | .escape_codes => pure .escape_codes
    | .windows_api => throw .illegal

instance : Zig.Enc Io_Terminal_Mode :=
  Zig.Enc.tagged 1 1 0 (inferInstance : Zig.Enc Io_Terminal_ModeTag) Io_Terminal_Mode.tag (Io_Terminal_Mode.encArms)

structure Io_Threaded where
  allocator : mem_Allocator
  mutex : Io_Mutex
  cond : Io_Condition
  run_queue : SinglyLinkedList
  join_requested : Bool
  stack_size : BitVec 64
  wait_group : Io_Threaded_WaitGroup
  async_limit : Io_Limit
  concurrent_limit : Io_Limit
  cpu_count_error : Option (Zig.ErrName)
  busy_count : BitVec 64
  worker_threads : atomic_Value___Io_Threaded_Thread
  pid : Io_Threaded_Pid__enum_1
  have_signal_handler : Bool
  old_sig_io : os_linux_Sigaction
  old_sig_pipe : os_linux_Sigaction
  use_sendfile : Io_Threaded_UseSendfile__enum_1
  use_copy_file_range : Io_Threaded_UseCopyFileRange__enum_1
  use_fcopyfile : Io_Threaded_UseFcopyfile__enum_1
  use_fchmodat2 : Io_Threaded_UseFchmodat2__enum_1
  disable_memory_mapping : Bool
  stderr_writer : Io_File_Writer
  stderr_mode : Io_Terminal_Mode
  stderr_writer_initialized : Bool
  stderr_mutex : Io_Mutex
  stderr_mutex_locker : BitVec 32
  stderr_mutex_lock_count : BitVec 64
  argv0 : Io_Threaded_Argv0__struct_1
  environ_initialized : Bool
  environ : Io_Threaded_Environ
  dl : Io_Threaded_Dl__struct_1
  null_file : Io_Threaded_NullFile__struct_1
  random_file : Io_Threaded_RandomFile__struct_1
  pipe_file : Io_Threaded_PipeFile__struct_1
  csprng : Io_Threaded_Csprng
  system_basic_information : Io_Threaded_SystemBasicInformation__struct_1
  process_spawn_mutex : Unit
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Threaded :=
  Zig.Enc.record 880 8 (fun (v : Io_Threaded) => (v.allocator, v.mutex, v.cond, v.run_queue, v.join_requested, v.stack_size, v.wait_group, v.async_limit, v.concurrent_limit, v.cpu_count_error, v.busy_count, v.worker_threads, v.pid, v.have_signal_handler, v.old_sig_io, v.old_sig_pipe, v.use_sendfile, v.use_copy_file_range, v.use_fcopyfile, v.use_fchmodat2, v.disable_memory_mapping, v.stderr_writer, v.stderr_mode, v.stderr_writer_initialized, v.stderr_mutex, v.stderr_mutex_locker, v.stderr_mutex_lock_count, v.argv0, v.environ_initialized, v.environ, v.dl, v.null_file, v.random_file, v.pipe_file, v.csprng, v.system_basic_information, v.process_spawn_mutex)) (fun t => ({ allocator := t.1, mutex := t.2.1, cond := t.2.2.1, run_queue := t.2.2.2.1, join_requested := t.2.2.2.2.1, stack_size := t.2.2.2.2.2.1, wait_group := t.2.2.2.2.2.2.1, async_limit := t.2.2.2.2.2.2.2.1, concurrent_limit := t.2.2.2.2.2.2.2.2.1, cpu_count_error := t.2.2.2.2.2.2.2.2.2.1, busy_count := t.2.2.2.2.2.2.2.2.2.2.1, worker_threads := t.2.2.2.2.2.2.2.2.2.2.2.1, pid := t.2.2.2.2.2.2.2.2.2.2.2.2.1, have_signal_handler := t.2.2.2.2.2.2.2.2.2.2.2.2.2.1, old_sig_io := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, old_sig_pipe := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, use_sendfile := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, use_copy_file_range := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, use_fcopyfile := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, use_fchmodat2 := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, disable_memory_mapping := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, stderr_writer := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, stderr_mode := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, stderr_writer_initialized := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, stderr_mutex := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, stderr_mutex_locker := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, stderr_mutex_lock_count := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, argv0 := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, environ_initialized := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, environ := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dl := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, null_file := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, random_file := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, pipe_file := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, csprng := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, system_basic_information := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, process_spawn_mutex := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 } : Io_Threaded)) (Zig.Enc.Parts.cons 752 (inferInstance : Zig.Enc (mem_Allocator)) (Zig.Enc.Parts.cons 844 (inferInstance : Zig.Enc (Io_Mutex)) (Zig.Enc.Parts.cons 848 (inferInstance : Zig.Enc (Io_Condition)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (SinglyLinkedList)) (Zig.Enc.Parts.cons 878 (inferInstance : Zig.Enc (Bool)) (Zig.Enc.Parts.cons 528 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 536 (inferInstance : Zig.Enc (Io_Threaded_WaitGroup)) (Zig.Enc.Parts.cons 552 (inferInstance : Zig.Enc (Io_Limit)) (Zig.Enc.Parts.cons 560 (inferInstance : Zig.Enc (Io_Limit)) (Zig.Enc.Parts.cons 868 (Zig.optionalErrorEnc (⟨#["PermissionDenied", "SystemResources", "Unexpected", "Unsupported"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.Parts.cons 568 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 576 (inferInstance : Zig.Enc (atomic_Value___Io_Threaded_Thread)) (Zig.Enc.Parts.cons 856 (inferInstance : Zig.Enc (Io_Threaded_Pid__enum_1)) (Zig.Enc.Parts.cons 877 (inferInstance : Zig.Enc (Bool)) (Zig.Enc.Parts.cons 584 (inferInstance : Zig.Enc (os_linux_Sigaction)) (Zig.Enc.Parts.cons 608 (inferInstance : Zig.Enc (os_linux_Sigaction)) (Zig.Enc.Parts.cons 876 (inferInstance : Zig.Enc (Io_Threaded_UseSendfile__enum_1)) (Zig.Enc.Parts.cons 874 (inferInstance : Zig.Enc (Io_Threaded_UseCopyFileRange__enum_1)) (Zig.Enc.Parts.cons 870 (inferInstance : Zig.Enc (Io_Threaded_UseFcopyfile__enum_1)) (Zig.Enc.Parts.cons 873 (inferInstance : Zig.Enc (Io_Threaded_UseFchmodat2__enum_1)) (Zig.Enc.Parts.cons 872 (inferInstance : Zig.Enc (Bool)) (Zig.Enc.Parts.cons 768 (inferInstance : Zig.Enc (Io_File_Writer)) (Zig.Enc.Parts.cons 870 (inferInstance : Zig.Enc (Io_Terminal_Mode)) (Zig.Enc.Parts.cons 871 (inferInstance : Zig.Enc (Bool)) (Zig.Enc.Parts.cons 864 (inferInstance : Zig.Enc (Io_Mutex)) (Zig.Enc.Parts.cons 840 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.cons 744 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 875 (inferInstance : Zig.Enc (Io_Threaded_Argv0__struct_1)) (Zig.Enc.Parts.cons 875 (inferInstance : Zig.Enc (Bool)) (Zig.Enc.Parts.cons 632 (inferInstance : Zig.Enc (Io_Threaded_Environ)) (Zig.Enc.Parts.cons 877 (inferInstance : Zig.Enc (Io_Threaded_Dl__struct_1)) (Zig.Enc.Parts.cons 860 (inferInstance : Zig.Enc (Io_Threaded_NullFile__struct_1)) (Zig.Enc.Parts.cons 878 (inferInstance : Zig.Enc (Io_Threaded_RandomFile__struct_1)) (Zig.Enc.Parts.cons 878 (inferInstance : Zig.Enc (Io_Threaded_PipeFile__struct_1)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Io_Threaded_Csprng)) (Zig.Enc.Parts.cons 879 (inferInstance : Zig.Enc (Io_Threaded_SystemBasicInformation__struct_1)) (Zig.Enc.Parts.last 879 (inferInstance : Zig.Enc (Unit)))))))))))))))))))))))))))))))))))))))

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["Canceled", "PermissionDenied", "SystemResources", "Unsupported", "Unexpected", "DiskQuota", "FileTooBig", "InputOutput", "NoSpaceLeft", "DeviceBusy", "AccessDenied", "BrokenPipe", "NotOpenForWriting", "LockViolation", "WouldBlock", "NoDevice", "FileBusy", "Unimplemented", "CorruptedData", "EndOfStream", "ReadFailed", "Unseekable", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "OutOfMemory", "ConcurrencyUnavailable", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "WriteFailed", "ThreadQuotaExceeded", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "SizeTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: Io.Threaded.Thread.current (threadlocal: the main thread's instance)
  (Zig.Enc.encode (none : Option (Zig.Ptr)), 8, .global),
  -- 1: Io.Threaded.crashHandler
  (#[.undef], 1, .constGlobal),
  -- 2: Io.Threaded.async
  (#[.undef], 1, .constGlobal),
  -- 3: Io.Threaded.concurrent
  (#[.undef], 1, .constGlobal),
  -- 4: Io.Threaded.await
  (#[.undef], 1, .constGlobal),
  -- 5: Io.Threaded.cancel
  (#[.undef], 1, .constGlobal),
  -- 6: Io.Threaded.groupAsync
  (#[.undef], 1, .constGlobal),
  -- 7: Io.Threaded.groupConcurrent
  (#[.undef], 1, .constGlobal),
  -- 8: Io.Threaded.groupAwait
  (#[.undef], 1, .constGlobal),
  -- 9: Io.Threaded.groupCancel
  (#[.undef], 1, .constGlobal),
  -- 10: Io.Threaded.recancel
  (#[.undef], 1, .constGlobal),
  -- 11: Io.Threaded.swapCancelProtection
  (#[.undef], 1, .constGlobal),
  -- 12: Io.Threaded.checkCancel
  (#[.undef], 1, .constGlobal),
  -- 13: Io.Threaded.futexWait
  (#[.undef], 1, .constGlobal),
  -- 14: Io.Threaded.futexWaitUncancelable
  (#[.undef], 1, .constGlobal),
  -- 15: Io.Threaded.futexWake
  (#[.undef], 1, .constGlobal),
  -- 16: Io.Threaded.operate
  (#[.undef], 1, .constGlobal),
  -- 17: Io.Threaded.batchAwaitAsync
  (#[.undef], 1, .constGlobal),
  -- 18: Io.Threaded.batchAwaitConcurrent
  (#[.undef], 1, .constGlobal),
  -- 19: Io.Threaded.batchCancel
  (#[.undef], 1, .constGlobal),
  -- 20: Io.Threaded.dirCreateDirPosix
  (#[.undef], 1, .constGlobal),
  -- 21: Io.Threaded.dirCreateDirPath
  (#[.undef], 1, .constGlobal),
  -- 22: Io.Threaded.dirCreateDirPathOpenPosix
  (#[.undef], 1, .constGlobal),
  -- 23: Io.Threaded.dirOpenDirPosix
  (#[.undef], 1, .constGlobal),
  -- 24: Io.Threaded.dirStat
  (#[.undef], 1, .constGlobal),
  -- 25: Io.Threaded.dirStatFileLinux
  (#[.undef], 1, .constGlobal),
  -- 26: Io.Threaded.dirAccessPosix
  (#[.undef], 1, .constGlobal),
  -- 27: Io.Threaded.dirCreateFilePosix
  (#[.undef], 1, .constGlobal),
  -- 28: Io.Threaded.dirCreateFileAtomic
  (#[.undef], 1, .constGlobal),
  -- 29: Io.Threaded.dirOpenFilePosix
  (#[.undef], 1, .constGlobal),
  -- 30: Io.Threaded.dirClose
  (#[.undef], 1, .constGlobal),
  -- 31: Io.Threaded.dirReadLinux
  (#[.undef], 1, .constGlobal),
  -- 32: Io.Threaded.dirRealPathPosix
  (#[.undef], 1, .constGlobal),
  -- 33: Io.Threaded.dirRealPathFilePosix
  (#[.undef], 1, .constGlobal),
  -- 34: Io.Threaded.dirDeleteFilePosix
  (#[.undef], 1, .constGlobal),
  -- 35: Io.Threaded.dirDeleteDirPosix
  (#[.undef], 1, .constGlobal),
  -- 36: Io.Threaded.dirRenamePosix
  (#[.undef], 1, .constGlobal),
  -- 37: Io.Threaded.dirRenamePreserve
  (#[.undef], 1, .constGlobal),
  -- 38: Io.Threaded.dirSymLinkPosix
  (#[.undef], 1, .constGlobal),
  -- 39: Io.Threaded.dirReadLink
  (#[.undef], 1, .constGlobal),
  -- 40: Io.Threaded.dirSetOwnerPosix
  (#[.undef], 1, .constGlobal),
  -- 41: Io.Threaded.dirSetFileOwner
  (#[.undef], 1, .constGlobal),
  -- 42: Io.Threaded.dirSetPermissionsPosix
  (#[.undef], 1, .constGlobal),
  -- 43: Io.Threaded.dirSetFilePermissions
  (#[.undef], 1, .constGlobal),
  -- 44: Io.Threaded.dirSetTimestamps
  (#[.undef], 1, .constGlobal),
  -- 45: Io.Threaded.dirHardLink
  (#[.undef], 1, .constGlobal),
  -- 46: Io.Threaded.fileStatLinux
  (#[.undef], 1, .constGlobal),
  -- 47: Io.Threaded.fileLength
  (#[.undef], 1, .constGlobal),
  -- 48: Io.Threaded.fileClose
  (#[.undef], 1, .constGlobal),
  -- 49: Io.Threaded.fileWritePositional
  (#[.undef], 1, .constGlobal),
  -- 50: Io.Threaded.fileWriteFileStreaming
  (#[.undef], 1, .constGlobal),
  -- 51: Io.Threaded.fileWriteFilePositional
  (#[.undef], 1, .constGlobal),
  -- 52: Io.Threaded.fileReadPositional
  (#[.undef], 1, .constGlobal),
  -- 53: Io.Threaded.fileSeekBy
  (#[.undef], 1, .constGlobal),
  -- 54: Io.Threaded.fileSeekTo
  (#[.undef], 1, .constGlobal),
  -- 55: Io.Threaded.fileSyncPosix
  (#[.undef], 1, .constGlobal),
  -- 56: Io.Threaded.fileIsTty
  (#[.undef], 1, .constGlobal),
  -- 57: Io.Threaded.fileEnableAnsiEscapeCodes
  (#[.undef], 1, .constGlobal),
  -- 58: Io.Threaded.fileSupportsAnsiEscapeCodes
  (#[.undef], 1, .constGlobal),
  -- 59: Io.Threaded.fileSetLength
  (#[.undef], 1, .constGlobal),
  -- 60: Io.Threaded.fileSetOwner
  (#[.undef], 1, .constGlobal),
  -- 61: Io.Threaded.fileSetPermissions
  (#[.undef], 1, .constGlobal),
  -- 62: Io.Threaded.fileSetTimestamps
  (#[.undef], 1, .constGlobal),
  -- 63: Io.Threaded.fileLock
  (#[.undef], 1, .constGlobal),
  -- 64: Io.Threaded.fileTryLock
  (#[.undef], 1, .constGlobal),
  -- 65: Io.Threaded.fileUnlock
  (#[.undef], 1, .constGlobal),
  -- 66: Io.Threaded.fileDowngradeLock
  (#[.undef], 1, .constGlobal),
  -- 67: Io.Threaded.fileRealPathPosix
  (#[.undef], 1, .constGlobal),
  -- 68: Io.Threaded.fileHardLink
  (#[.undef], 1, .constGlobal),
  -- 69: Io.Threaded.fileMemoryMapCreate
  (#[.undef], 1, .constGlobal),
  -- 70: Io.Threaded.fileMemoryMapDestroy
  (#[.undef], 1, .constGlobal),
  -- 71: Io.Threaded.fileMemoryMapSetLength
  (#[.undef], 1, .constGlobal),
  -- 72: Io.Threaded.fileMemoryMapRead
  (#[.undef], 1, .constGlobal),
  -- 73: Io.Threaded.fileMemoryMapWrite
  (#[.undef], 1, .constGlobal),
  -- 74: Io.Threaded.processExecutableOpen
  (#[.undef], 1, .constGlobal),
  -- 75: Io.Threaded.processExecutablePath
  (#[.undef], 1, .constGlobal),
  -- 76: Io.Threaded.lockStderr
  (#[.undef], 1, .constGlobal),
  -- 77: Io.Threaded.tryLockStderr
  (#[.undef], 1, .constGlobal),
  -- 78: Io.Threaded.unlockStderr
  (#[.undef], 1, .constGlobal),
  -- 79: Io.Threaded.processCurrentPath
  (#[.undef], 1, .constGlobal),
  -- 80: Io.Threaded.processSetCurrentDir
  (#[.undef], 1, .constGlobal),
  -- 81: Io.Threaded.processSetCurrentPath
  (#[.undef], 1, .constGlobal),
  -- 82: Io.Threaded.processReplace
  (#[.undef], 1, .constGlobal),
  -- 83: Io.Threaded.processSpawnPosix
  (#[.undef], 1, .constGlobal),
  -- 84: Io.Threaded.childWait
  (#[.undef], 1, .constGlobal),
  -- 85: Io.Threaded.childKill
  (#[.undef], 1, .constGlobal),
  -- 86: Io.Threaded.progressParentFile
  (#[.undef], 1, .constGlobal),
  -- 87: Io.Threaded.inheritParentDir
  (#[.undef], 1, .constGlobal),
  -- 88: Io.Threaded.inheritParentFile
  (#[.undef], 1, .constGlobal),
  -- 89: Io.Threaded.now
  (#[.undef], 1, .constGlobal),
  -- 90: Io.Threaded.clockResolution
  (#[.undef], 1, .constGlobal),
  -- 91: Io.Threaded.sleep
  (#[.undef], 1, .constGlobal),
  -- 92: Io.Threaded.random
  (#[.undef], 1, .constGlobal),
  -- 93: Io.Threaded.randomSecure
  (#[.undef], 1, .constGlobal),
  -- 94: Io.Threaded.netListenIpPosix
  (#[.undef], 1, .constGlobal),
  -- 95: Io.Threaded.netAcceptPosix
  (#[.undef], 1, .constGlobal),
  -- 96: Io.Threaded.netBindIpPosix
  (#[.undef], 1, .constGlobal),
  -- 97: Io.Threaded.netConnectIpPosix
  (#[.undef], 1, .constGlobal),
  -- 98: Io.Threaded.netListenUnixPosix
  (#[.undef], 1, .constGlobal),
  -- 99: Io.Threaded.netConnectUnixPosix
  (#[.undef], 1, .constGlobal),
  -- 100: Io.Threaded.netSocketCreatePair
  (#[.undef], 1, .constGlobal),
  -- 101: Io.Threaded.netWriteFile
  (#[.undef], 1, .constGlobal),
  -- 102: Io.Threaded.netClose
  (#[.undef], 1, .constGlobal),
  -- 103: Io.Threaded.netShutdownPosix
  (#[.undef], 1, .constGlobal),
  -- 104: Io.Threaded.netInterfaceNameResolve
  (#[.undef], 1, .constGlobal),
  -- 105: Io.Threaded.netInterfaceName
  (#[.undef], 1, .constGlobal),
  -- 106: Io.Threaded.netLookup
  (#[.undef], 1, .constGlobal),
  -- 107: iothreaded.threaded
  ((Zig.writeBytes ((Zig.writeBytes ((Zig.writeBytes ((Zig.writeBytes ((Zig.writeBytes (Zig.Enc.encode (({ allocator := ({ ptr := default, vtable := (⟨some 120, 0⟩ : Zig.Ptr) } : mem_Allocator), mutex := ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex), cond := ({ state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } : atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Io_Condition), run_queue := ({ first := none } : SinglyLinkedList), join_requested := false, stack_size := (16777216 : BitVec 64), wait_group := ({ state := ({ raw := (0 : BitVec 64) } : atomic_Value_usize), event := Io_Event.unset } : Io_Threaded_WaitGroup), async_limit := Io_Limit.nothing, concurrent_limit := Io_Limit.nothing, cpu_count_error := none, busy_count := (0 : BitVec 64), worker_threads := ({ raw := none } : atomic_Value___Io_Threaded_Thread), pid := Io_Threaded_Pid__enum_1.unknown, have_signal_handler := false, old_sig_io := default, old_sig_pipe := default, use_sendfile := Io_Threaded_UseSendfile__enum_1.enabled, use_copy_file_range := Io_Threaded_UseCopyFileRange__enum_1.enabled, use_fcopyfile := Io_Threaded_UseFcopyfile__enum_1.disabled, use_fchmodat2 := Io_Threaded_UseFchmodat2__enum_1.enabled, disable_memory_mapping := false, stderr_writer := ({ io := default, file := ({ handle := (2 : BitVec 32), flags := ({ nonblocking := false } : Io_File_Flags) } : Io_File), err := none, mode := Io_File_Reader_Mode.streaming, pos := (0 : BitVec 64), write_file_err := none, seek_err := none, interface := ({ vtable := (⟨some 119, 0⟩ : Zig.Ptr), buffer := (⟨(⟨some 118, 0⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice), «end» := (0 : BitVec 64) } : Io_Writer) } : Io_File_Writer), stderr_mode := Io_Terminal_Mode.no_color, stderr_writer_initialized := false, stderr_mutex := ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex), stderr_mutex_locker := (4294967295 : BitVec 32), stderr_mutex_lock_count := (0 : BitVec 64), argv0 := ({  } : Io_Threaded_Argv0__struct_1), environ_initialized := true, environ := ({ process_environ := ({ block := ({ slice := (⟨(⟨some 117, 0⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) } : process_Environ_PosixBlock) } : process_Environ), exist := ({ NO_COLOR := false, CLICOLOR_FORCE := false } : Io_Threaded_Environ_Exist), string := ({ PATH := none, DEBUGINFOD_CACHE_PATH := none, XDG_CACHE_HOME := none, HOME := none, TERM := none } : Io_Threaded_Environ_String__struct_1), zig_progress_file := (.error "EnvironmentVariableMissing" : Except Zig.ErrName (Io_File)), err := none } : Io_Threaded_Environ), dl := ({  } : Io_Threaded_Dl__struct_1), null_file := ({ fd := (-(1 : BitVec 32)) } : Io_Threaded_NullFile__struct_1), random_file := ({  } : Io_Threaded_RandomFile__struct_1), pipe_file := ({  } : Io_Threaded_PipeFile__struct_1), csprng := ({ rng := ({ state := default, offset := (18446744073709551615 : BitVec 64) } : Random_ChaCha) } : Io_Threaded_Csprng), system_basic_information := ({  } : Io_Threaded_SystemBasicInformation__struct_1), process_spawn_mutex := () } : Io_Threaded) : Io_Threaded)) 752 (Array.replicate 8 .undef))) 584 (Array.replicate 24 .undef))) 608 (Array.replicate 24 .undef))) 768 (Array.replicate 16 .undef))) 16 (Array.replicate 512 .undef)), 8, .global),
  -- 108: mem.Allocator.noAlloc
  (#[.undef], 1, .constGlobal),
  -- 109: mem.Allocator.unreachableResize
  (#[.undef], 1, .constGlobal),
  -- 110: mem.Allocator.unreachableRemap
  (#[.undef], 1, .constGlobal),
  -- 111: mem.Allocator.unreachableFree
  (#[.undef], 1, .constGlobal),
  -- 112: Io.File.Writer.drain
  (#[.undef], 1, .constGlobal),
  -- 113: Io.File.Writer.sendFile
  (#[.undef], 1, .constGlobal),
  -- 114: Io.Writer.defaultFlush
  (#[.undef], 1, .constGlobal),
  -- 115: Io.Writer.defaultRebase
  (#[.undef], 1, .constGlobal),
  -- 116: a constant
  (Zig.Enc.encode (({ crashHandler := (⟨some 1, 0⟩ : Zig.Ptr), async := (⟨some 2, 0⟩ : Zig.Ptr), concurrent := (⟨some 3, 0⟩ : Zig.Ptr), await := (⟨some 4, 0⟩ : Zig.Ptr), cancel := (⟨some 5, 0⟩ : Zig.Ptr), groupAsync := (⟨some 6, 0⟩ : Zig.Ptr), groupConcurrent := (⟨some 7, 0⟩ : Zig.Ptr), groupAwait := (⟨some 8, 0⟩ : Zig.Ptr), groupCancel := (⟨some 9, 0⟩ : Zig.Ptr), recancel := (⟨some 10, 0⟩ : Zig.Ptr), swapCancelProtection := (⟨some 11, 0⟩ : Zig.Ptr), checkCancel := (⟨some 12, 0⟩ : Zig.Ptr), futexWait := (⟨some 13, 0⟩ : Zig.Ptr), futexWaitUncancelable := (⟨some 14, 0⟩ : Zig.Ptr), futexWake := (⟨some 15, 0⟩ : Zig.Ptr), operate := (⟨some 16, 0⟩ : Zig.Ptr), batchAwaitAsync := (⟨some 17, 0⟩ : Zig.Ptr), batchAwaitConcurrent := (⟨some 18, 0⟩ : Zig.Ptr), batchCancel := (⟨some 19, 0⟩ : Zig.Ptr), dirCreateDir := (⟨some 20, 0⟩ : Zig.Ptr), dirCreateDirPath := (⟨some 21, 0⟩ : Zig.Ptr), dirCreateDirPathOpen := (⟨some 22, 0⟩ : Zig.Ptr), dirOpenDir := (⟨some 23, 0⟩ : Zig.Ptr), dirStat := (⟨some 24, 0⟩ : Zig.Ptr), dirStatFile := (⟨some 25, 0⟩ : Zig.Ptr), dirAccess := (⟨some 26, 0⟩ : Zig.Ptr), dirCreateFile := (⟨some 27, 0⟩ : Zig.Ptr), dirCreateFileAtomic := (⟨some 28, 0⟩ : Zig.Ptr), dirOpenFile := (⟨some 29, 0⟩ : Zig.Ptr), dirClose := (⟨some 30, 0⟩ : Zig.Ptr), dirRead := (⟨some 31, 0⟩ : Zig.Ptr), dirRealPath := (⟨some 32, 0⟩ : Zig.Ptr), dirRealPathFile := (⟨some 33, 0⟩ : Zig.Ptr), dirDeleteFile := (⟨some 34, 0⟩ : Zig.Ptr), dirDeleteDir := (⟨some 35, 0⟩ : Zig.Ptr), dirRename := (⟨some 36, 0⟩ : Zig.Ptr), dirRenamePreserve := (⟨some 37, 0⟩ : Zig.Ptr), dirSymLink := (⟨some 38, 0⟩ : Zig.Ptr), dirReadLink := (⟨some 39, 0⟩ : Zig.Ptr), dirSetOwner := (⟨some 40, 0⟩ : Zig.Ptr), dirSetFileOwner := (⟨some 41, 0⟩ : Zig.Ptr), dirSetPermissions := (⟨some 42, 0⟩ : Zig.Ptr), dirSetFilePermissions := (⟨some 43, 0⟩ : Zig.Ptr), dirSetTimestamps := (⟨some 44, 0⟩ : Zig.Ptr), dirHardLink := (⟨some 45, 0⟩ : Zig.Ptr), fileStat := (⟨some 46, 0⟩ : Zig.Ptr), fileLength := (⟨some 47, 0⟩ : Zig.Ptr), fileClose := (⟨some 48, 0⟩ : Zig.Ptr), fileWritePositional := (⟨some 49, 0⟩ : Zig.Ptr), fileWriteFileStreaming := (⟨some 50, 0⟩ : Zig.Ptr), fileWriteFilePositional := (⟨some 51, 0⟩ : Zig.Ptr), fileReadPositional := (⟨some 52, 0⟩ : Zig.Ptr), fileSeekBy := (⟨some 53, 0⟩ : Zig.Ptr), fileSeekTo := (⟨some 54, 0⟩ : Zig.Ptr), fileSync := (⟨some 55, 0⟩ : Zig.Ptr), fileIsTty := (⟨some 56, 0⟩ : Zig.Ptr), fileEnableAnsiEscapeCodes := (⟨some 57, 0⟩ : Zig.Ptr), fileSupportsAnsiEscapeCodes := (⟨some 58, 0⟩ : Zig.Ptr), fileSetLength := (⟨some 59, 0⟩ : Zig.Ptr), fileSetOwner := (⟨some 60, 0⟩ : Zig.Ptr), fileSetPermissions := (⟨some 61, 0⟩ : Zig.Ptr), fileSetTimestamps := (⟨some 62, 0⟩ : Zig.Ptr), fileLock := (⟨some 63, 0⟩ : Zig.Ptr), fileTryLock := (⟨some 64, 0⟩ : Zig.Ptr), fileUnlock := (⟨some 65, 0⟩ : Zig.Ptr), fileDowngradeLock := (⟨some 66, 0⟩ : Zig.Ptr), fileRealPath := (⟨some 67, 0⟩ : Zig.Ptr), fileHardLink := (⟨some 68, 0⟩ : Zig.Ptr), fileMemoryMapCreate := (⟨some 69, 0⟩ : Zig.Ptr), fileMemoryMapDestroy := (⟨some 70, 0⟩ : Zig.Ptr), fileMemoryMapSetLength := (⟨some 71, 0⟩ : Zig.Ptr), fileMemoryMapRead := (⟨some 72, 0⟩ : Zig.Ptr), fileMemoryMapWrite := (⟨some 73, 0⟩ : Zig.Ptr), processExecutableOpen := (⟨some 74, 0⟩ : Zig.Ptr), processExecutablePath := (⟨some 75, 0⟩ : Zig.Ptr), lockStderr := (⟨some 76, 0⟩ : Zig.Ptr), tryLockStderr := (⟨some 77, 0⟩ : Zig.Ptr), unlockStderr := (⟨some 78, 0⟩ : Zig.Ptr), processCurrentPath := (⟨some 79, 0⟩ : Zig.Ptr), processSetCurrentDir := (⟨some 80, 0⟩ : Zig.Ptr), processSetCurrentPath := (⟨some 81, 0⟩ : Zig.Ptr), processReplace := (⟨some 82, 0⟩ : Zig.Ptr), processSpawn := (⟨some 83, 0⟩ : Zig.Ptr), childWait := (⟨some 84, 0⟩ : Zig.Ptr), childKill := (⟨some 85, 0⟩ : Zig.Ptr), progressParentFile := (⟨some 86, 0⟩ : Zig.Ptr), inheritParentDir := (⟨some 87, 0⟩ : Zig.Ptr), inheritParentFile := (⟨some 88, 0⟩ : Zig.Ptr), now := (⟨some 89, 0⟩ : Zig.Ptr), clockResolution := (⟨some 90, 0⟩ : Zig.Ptr), sleep := (⟨some 91, 0⟩ : Zig.Ptr), random := (⟨some 92, 0⟩ : Zig.Ptr), randomSecure := (⟨some 93, 0⟩ : Zig.Ptr), netListenIp := (⟨some 94, 0⟩ : Zig.Ptr), netAccept := (⟨some 95, 0⟩ : Zig.Ptr), netBindIp := (⟨some 96, 0⟩ : Zig.Ptr), netConnectIp := (⟨some 97, 0⟩ : Zig.Ptr), netListenUnix := (⟨some 98, 0⟩ : Zig.Ptr), netConnectUnix := (⟨some 99, 0⟩ : Zig.Ptr), netSocketCreatePair := (⟨some 100, 0⟩ : Zig.Ptr), netWriteFile := (⟨some 101, 0⟩ : Zig.Ptr), netClose := (⟨some 102, 0⟩ : Zig.Ptr), netShutdown := (⟨some 103, 0⟩ : Zig.Ptr), netInterfaceNameResolve := (⟨some 104, 0⟩ : Zig.Ptr), netInterfaceName := (⟨some 105, 0⟩ : Zig.Ptr), netLookup := (⟨some 106, 0⟩ : Zig.Ptr) } : Io_VTable) : Io_VTable), 8, .constGlobal),
  -- 117: a constant
  (Zig.Enc.encode ((#v[none] : Vector (Option (Zig.Ptr)) 1) : Vector (Option (Zig.Ptr)) 1), 8, .constGlobal),
  -- 118: a constant
  (Zig.Enc.encode ((#v[] : Vector (BitVec 8) 0) : Vector (BitVec 8) 0), 1, .constGlobal),
  -- 119: a constant
  (Zig.Enc.encode (({ drain := (⟨some 112, 0⟩ : Zig.Ptr), sendFile := (⟨some 113, 0⟩ : Zig.Ptr), flush := (⟨some 114, 0⟩ : Zig.Ptr), rebase := (⟨some 115, 0⟩ : Zig.Ptr) } : Io_Writer_VTable) : Io_Writer_VTable), 8, .constGlobal),
  -- 120: a constant
  (Zig.Enc.encode (({ alloc := (⟨some 108, 0⟩ : Zig.Ptr), resize := (⟨some 109, 0⟩ : Zig.Ptr), remap := (⟨some 110, 0⟩ : Zig.Ptr), free := (⟨some 111, 0⟩ : Zig.Ptr) } : mem_Allocator_VTable) : mem_Allocator_VTable), 8, .constGlobal),
  -- 121: a constant
  (Zig.Enc.encode ((#v[none] : Vector (Option (Zig.Ptr)) 1) : Vector (Option (Zig.Ptr)) 1), 8, .constGlobal),
  -- 122: a constant
  (Zig.Enc.encode ((#v[] : Vector (BitVec 8) 0) : Vector (BitVec 8) 0), 1, .constGlobal),
  -- 123: a constant
  (Zig.Enc.encode ((#v[none] : Vector (Option (Zig.Ptr)) 1) : Vector (Option (Zig.Ptr)) 1), 8, .constGlobal),
  -- 124: a constant
  (Zig.Enc.encode ((#v[] : Vector (BitVec 8) 0) : Vector (BitVec 8) 0), 1, .constGlobal),
  -- 125: a constant
  (Zig.Enc.encode ((#v[none] : Vector (Option (Zig.Ptr)) 1) : Vector (Option (Zig.Ptr)) 1), 8, .constGlobal),
  -- 126: a constant
  (Zig.Enc.encode ((#v[] : Vector (BitVec 8) 0) : Vector (BitVec 8) 0), 1, .constGlobal),
  -- 127: a constant
  (Zig.Enc.encode ((#v[none] : Vector (Option (Zig.Ptr)) 1) : Vector (Option (Zig.Ptr)) 1), 8, .constGlobal),
  -- 128: a constant
  (Zig.Enc.encode ((#v[] : Vector (BitVec 8) 0) : Vector (BitVec 8) 0), 1, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The main thread's instance of a `threadlocal` global is its block (its TLS key). -/
def mem0 (σ : Zig.Placement) : Zig.Mem := (Zig.Mem.ofGlobals σ globals0).mainTls #[0]

/-- The `threadlocal` globals: key, initial bytes and alignment. A spawned thread makes its own instance of each from these (`Zig.ConcM.tlsThread`). -/
def tlsInit : List (Zig.BlockId × Array Zig.Byte × Nat) := [
  -- Io.Threaded.Thread.current
  (0, Zig.Enc.encode (none : Option (Zig.Ptr)), 8)]

/-- The spawn targets of the program; fields are captured by value. -/
inductive Tgt where
  | iothreaded_producer (a : (Zig.Ptr) × (Io) × (Bool))
  | iothreaded_work (a : Zig.Ptr)
  | iothreaded_add (a : (Zig.Ptr) × (Io))

/-- The child protocol obligation for the complete captured tuple. Pointer
identities are copied; a proof must explicitly justify ownership transfer or sharing. -/
abbrev Tgt.spawnInit {γ : Type} (P : Zig.Conc.Proto Tgt γ) (target : Tgt) (ghost : γ) : Prop :=
  P.init target ghost

/-- Each captured field in source order. A value is copied and carries no ownership;
a pointer or slice copies only its identity, so a spawn proof must hand over or share its
region (`Zig.FCapture.grant`). An `other` field's obligation cannot be discharged. -/
def Tgt.captures : Tgt → List Zig.Conc.Capture
  | .iothreaded_producer (capture0, _, _) => [.ptr capture0, .other, .value]
  | .iothreaded_work a => [.ptr a]
  | .iothreaded_add (capture0, _) => [.ptr capture0, .other]

structure Io_Threaded_clockToPosixLocals where
  deriving Inhabited

inductive Io_Threaded_clockToPosixExit where
  | ret (v : os_linux_clockid_t)
  | br1 (v : os_linux_clockid_t)

def Io_Threaded_clockToPosix (p0 : Io_Clock) : Zig.Result (os_linux_clockid_t) := do
  let e ← ((do
    match ← ((do
      match p0 with
      | .real => (do
        pure (.br1 os_linux_clockid_t.REALTIME))
      | .awake => (do
        pure (.br1 os_linux_clockid_t.MONOTONIC))
      | .boot => (do
        pure (.br1 os_linux_clockid_t.BOOTTIME))
      | .cpu_process => (do
        pure (.br1 os_linux_clockid_t.PROCESS_CPUTIME_ID))
      | .cpu_thread => (do
        pure (.br1 os_linux_clockid_t.THREAD_CPUTIME_ID))) : Zig.M Io_Threaded_clockToPosixLocals Io_Threaded_clockToPosixExit) with
    | .br1 v1 => (do
      pure (.ret v1))
    | e => pure e) : Zig.M Io_Threaded_clockToPosixLocals Io_Threaded_clockToPosixExit).run' (default : Io_Threaded_clockToPosixLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Threaded_clockToPosix

structure os_linux_errno__anon_e364564323c2Locals where
  deriving Inhabited

inductive os_linux_errno__anon_e364564323c2Exit where
  | ret (v : os_linux_E__enum_1)
  | br4 (v : Bool)
  | br2 (v : BitVec 64)

def os_linux_errno__anon_e364564323c2 (p0 : BitVec 64) : Zig.Result (os_linux_E__enum_1) := do
  let e ← ((do
    let i1 ← pure (p0)
    match ← ((do
      let i3 ← pure (Zig.gt true i1 (-(4096 : BitVec 64)))
      match ← ((do
        if i3 then (do
          let i6 ← pure (Zig.lt true i1 (0 : BitVec 64))
          pure (.br4 i6))
        else (do
          pure (.br4 false))) : Zig.M os_linux_errno__anon_e364564323c2Locals os_linux_errno__anon_e364564323c2Exit) with
      | .br4 v4 => (do
        if v4 then (do
          let i10 ← Zig.sub true (0 : BitVec 64) i1
          pure (.br2 i10))
        else (do
          pure (.br2 (0 : BitVec 64))))
      | e => pure e) : Zig.M os_linux_errno__anon_e364564323c2Locals os_linux_errno__anon_e364564323c2Exit) with
    | .br2 v2 => (do
      let i13 ← Zig.intCast true false 16 v2
      let i14 ← Zig.enumOf (os_linux_E__enum_1.ofInt? (Zig.val false i13))
      pure (.ret i14))
    | e => pure e) : Zig.M os_linux_errno__anon_e364564323c2Locals os_linux_errno__anon_e364564323c2Exit).run' (default : os_linux_errno__anon_e364564323c2Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] os_linux_errno__anon_e364564323c2

structure Io_Threaded_nanosecondsFromPosixLocals where
  deriving Inhabited

inductive Io_Threaded_nanosecondsFromPosixExit where
  | ret (v : BitVec 96)

def Io_Threaded_nanosecondsFromPosix (p0 : Zig.Ptr) : Zig.MemM (BitVec 96) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.load (BitVec 64) 8 i1
    let i3 ← Zig.intCast true true 128 i2 (safe := false)
    let i4 ← Zig.mul true i3 (1000000000 : BitVec 128)
    let i5 ← Zig.callM (Zig.ptrProject p0 (·.add 8))
    let i6 ← Zig.load (BitVec 64) 8 i5
    let i7 ← Zig.intCast true true 128 i6 (safe := false)
    let i8 ← Zig.add true i4 i7
    let i9 ← Zig.intCast true true 96 i8
    pure (.ret i9)) : Zig.MM Io_Threaded_nanosecondsFromPosixLocals Io_Threaded_nanosecondsFromPosixExit).run' (default : Io_Threaded_nanosecondsFromPosixLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Threaded_nanosecondsFromPosix

structure Io_Threaded_timestampFromPosixLocals where
  local1 : Io_Timestamp
  deriving Inhabited

inductive Io_Threaded_timestampFromPosixExit where
  | ret (v : Io_Timestamp)

def Io_Threaded_timestampFromPosix (p0 : Zig.Ptr) : Zig.MemM (Io_Timestamp) := do
  let e ← ((do
    let i3 ← Zig.callM (Io_Threaded_nanosecondsFromPosix p0)
    let _i4 ← modify (fun s => { s with local1 := { s.local1 with nanoseconds := i3 } })
    pure (.ret (← get).local1)) : Zig.MM Io_Threaded_timestampFromPosixLocals Io_Threaded_timestampFromPosixExit).run' (default : Io_Threaded_timestampFromPosixLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Threaded_timestampFromPosix

structure Io_Threaded_nowPosixLocals where
  timespec : Zig.Ptr
  deriving Inhabited

inductive Io_Threaded_nowPosixExit where
  | ret (v : Io_Timestamp)

def Io_Threaded_nowPosix [Zig.Os.HasEnv] (p0 : Io_Clock) : Zig.ConcM Tgt (Io_Timestamp) := do
  let s2 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← Zig.callRC (Io_Threaded_clockToPosix p0)
    let i2 ← pure (← get).timespec
    let _i3 ← Zig.storeUndef (os_linux_timespec__struct_1) 8 i2
    let i4 ← Zig.callC (Zig.Os.Linux.clock_gettime Zig.Os.HasEnv.env (os_linux_clockid_t.toBits i1) i2)
    let i5 ← Zig.callRC (os_linux_errno__anon_e364564323c2 i4)
    if i5 == os_linux_E__enum_1.SUCCESS then (do
      let i8 ← pure (i2)
      let i9 ← Zig.callMC (Io_Threaded_timestampFromPosix i8)
      pure (.ret i9))
    else (do
      pure (.ret ({ nanoseconds := (0 : BitVec 96) } : Io_Timestamp)))) : Zig.CM Tgt Io_Threaded_nowPosixLocals Io_Threaded_nowPosixExit).run' { (default : Io_Threaded_nowPosixLocals) with timespec := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Threaded_nowPosix

structure Io_Threaded_nowLocals where
  deriving Inhabited

inductive Io_Threaded_nowExit where
  | ret (v : Io_Timestamp)
  | br4
  | br11

def Io_Threaded_now [Zig.Os.HasEnv] (p0 : Option (Zig.Ptr)) (p1 : Io_Clock) : Zig.ConcM Tgt (Io_Timestamp) := do
  let e ← ((do
    let i2 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr p0)))
    let i3 ← pure (i2 != (0 : BitVec 64))
    match ← ((do
      if i3 then (do
        pure .br4)
      else (do
        throw (.site Io_Threaded_nowLocals 7 .panic))) : Zig.CM Tgt Io_Threaded_nowLocals Io_Threaded_nowExit) with
    | .br4 => (do
      let i9 ← pure (i2 &&& (7 : BitVec 64))
      let i10 ← pure (i9 == (0 : BitVec 64))
      match ← ((do
        if i10 then (do
          pure .br11)
        else (do
          throw (.site Io_Threaded_nowLocals 14 .panic))) : Zig.CM Tgt Io_Threaded_nowLocals Io_Threaded_nowExit) with
      | .br11 => (do
        let _i16 ← (do Zig.callMC ((p0).forM (fun p => Zig.checkAlign 8 p)); Zig.optPtrUnwrap p0)
        let i17 ← Zig.callC (Io_Threaded_nowPosix p1)
        pure (.ret i17))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Threaded_nowLocals Io_Threaded_nowExit).run' (default : Io_Threaded_nowLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Threaded_now

structure Io_Clock_nowLocals where
  deriving Inhabited

inductive Io_Clock_nowExit where
  | ret (v : Io_Timestamp)

def Io_Clock_now [Zig.Os.HasEnv] (p0 : Io_Clock) (p1 : Io) : Zig.ConcM Tgt (Io_Timestamp) := do
  let e ← ((do
    let i2 ← pure ((p1).vtable)
    let i3 ← Zig.callMC (Zig.ptrProject i2 (·.add 704))
    let i4 ← Zig.load (Zig.Ptr) 8 i3
    let i5 ← pure ((p1).userdata)
    let i6 ← (if i4 == (⟨some 89, 0⟩ : Zig.Ptr) then Zig.callC (Io_Threaded_now i5 p0) else throw .illegal)
    pure (.ret i6)) : Zig.CM Tgt Io_Clock_nowLocals Io_Clock_nowExit).run' (default : Io_Clock_nowLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Clock_now

structure Io_Timestamp_durationToLocals where
  local2 : Io_Duration
  deriving Inhabited

inductive Io_Timestamp_durationToExit where
  | ret (v : Io_Duration)

def Io_Timestamp_durationTo (p0 : Io_Timestamp) (p1 : Io_Timestamp) : Zig.Result (Io_Duration) := do
  let e ← ((do
    let i4 ← pure ((p1).nanoseconds)
    let i5 ← pure ((p0).nanoseconds)
    let i6 ← Zig.sub true i4 i5
    let _i7 ← modify (fun s => { s with local2 := { s.local2 with nanoseconds := i6 } })
    pure (.ret (← get).local2)) : Zig.M Io_Timestamp_durationToLocals Io_Timestamp_durationToExit).run' (default : Io_Timestamp_durationToLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Timestamp_durationTo

structure Io_Clock_Timestamp_durationFromNowLocals where
  local4 : Io_Clock_Duration
  deriving Inhabited

inductive Io_Clock_Timestamp_durationFromNowExit where
  | ret (v : Io_Clock_Duration)

def Io_Clock_Timestamp_durationFromNow [Zig.Os.HasEnv] (p0 : Io_Clock_Timestamp) (p1 : Io) : Zig.ConcM Tgt (Io_Clock_Duration) := do
  let e ← ((do
    let i2 ← pure ((p0).clock)
    let i3 ← Zig.callC (Io_Clock_now i2 p1)
    let i6 ← pure ((p0).clock)
    let _i7 ← modify (fun s => { s with local4 := { s.local4 with clock := i6 } })
    let i9 ← pure ((p0).raw)
    let i10 ← Zig.callRC (Io_Timestamp_durationTo i3 i9)
    let _i11 ← modify (fun s => { s with local4 := { s.local4 with raw := i10 } })
    pure (.ret (← get).local4)) : Zig.CM Tgt Io_Clock_Timestamp_durationFromNowLocals Io_Clock_Timestamp_durationFromNowExit).run' (default : Io_Clock_Timestamp_durationFromNowLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Clock_Timestamp_durationFromNow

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

structure Io_Clock_Timestamp_durationToLocals where
  local6 : Io_Clock_Duration
  deriving Inhabited

inductive Io_Clock_Timestamp_durationToExit where
  | ret (v : Io_Clock_Duration)

def Io_Clock_Timestamp_durationTo (p0 : Io_Clock_Timestamp) (p1 : Io_Clock_Timestamp) : Zig.Result (Io_Clock_Duration) := do
  let e ← ((do
    let i2 ← pure ((p0).clock)
    let i3 ← pure ((p1).clock)
    let i4 ← pure (i2 == i3)
    let _i5 ← Zig.call (debug_assert i4)
    let i8 ← pure ((p0).raw)
    let i9 ← pure ((p1).raw)
    let i10 ← Zig.call (Io_Timestamp_durationTo i8 i9)
    let _i11 ← modify (fun s => { s with local6 := { s.local6 with raw := i10 } })
    let i13 ← pure ((p0).clock)
    let _i14 ← modify (fun s => { s with local6 := { s.local6 with clock := i13 } })
    pure (.ret (← get).local6)) : Zig.M Io_Clock_Timestamp_durationToLocals Io_Clock_Timestamp_durationToExit).run' (default : Io_Clock_Timestamp_durationToLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Clock_Timestamp_durationTo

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

structure Io_Clock_Timestamp_fromNowLocals where
  local2 : Io_Clock_Timestamp
  deriving Inhabited

inductive Io_Clock_Timestamp_fromNowExit where
  | ret (v : Io_Clock_Timestamp)

def Io_Clock_Timestamp_fromNow [Zig.Os.HasEnv] (p0 : Io) (p1 : Io_Clock_Duration) : Zig.ConcM Tgt (Io_Clock_Timestamp) := do
  let e ← ((do
    let i4 ← pure ((p1).clock)
    let _i5 ← modify (fun s => { s with local2 := { s.local2 with clock := i4 } })
    let i7 ← pure ((p1).clock)
    let i8 ← Zig.callC (Io_Clock_now i7 p0)
    let i9 ← pure ((p1).raw)
    let i10 ← Zig.callRC (Io_Timestamp_addDuration i8 i9)
    let _i11 ← modify (fun s => { s with local2 := { s.local2 with raw := i10 } })
    pure (.ret (← get).local2)) : Zig.CM Tgt Io_Clock_Timestamp_fromNowLocals Io_Clock_Timestamp_fromNowExit).run' (default : Io_Clock_Timestamp_fromNowLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Clock_Timestamp_fromNow

structure Io_Clock_Timestamp_nowLocals where
  local2 : Io_Clock_Timestamp
  deriving Inhabited

inductive Io_Clock_Timestamp_nowExit where
  | ret (v : Io_Clock_Timestamp)

def Io_Clock_Timestamp_now [Zig.Os.HasEnv] (p0 : Io) (p1 : Io_Clock) : Zig.ConcM Tgt (Io_Clock_Timestamp) := do
  let e ← ((do
    let i4 ← pure ((p0).vtable)
    let i5 ← Zig.callMC (Zig.ptrProject i4 (·.add 704))
    let i6 ← Zig.load (Zig.Ptr) 8 i5
    let i7 ← pure ((p0).userdata)
    let i8 ← (if i6 == (⟨some 89, 0⟩ : Zig.Ptr) then Zig.callC (Io_Threaded_now i7 p1) else throw .illegal)
    let _i9 ← modify (fun s => { s with local2 := { s.local2 with raw := i8 } })
    let _i11 ← modify (fun s => { s with local2 := { s.local2 with clock := p1 } })
    pure (.ret (← get).local2)) : Zig.CM Tgt Io_Clock_Timestamp_nowLocals Io_Clock_Timestamp_nowExit).run' (default : Io_Clock_Timestamp_nowLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Clock_Timestamp_now

structure Io_Clock_Timestamp_untilNowLocals where
  deriving Inhabited

inductive Io_Clock_Timestamp_untilNowExit where
  | ret (v : Io_Clock_Duration)

def Io_Clock_Timestamp_untilNow [Zig.Os.HasEnv] (p0 : Io_Clock_Timestamp) (p1 : Io) : Zig.ConcM Tgt (Io_Clock_Duration) := do
  let e ← ((do
    let i2 ← pure ((p0).clock)
    let i3 ← Zig.callC (Io_Clock_Timestamp_now p1 i2)
    let i4 ← Zig.callRC (Io_Clock_Timestamp_durationTo p0 i3)
    pure (.ret i4)) : Zig.CM Tgt Io_Clock_Timestamp_untilNowLocals Io_Clock_Timestamp_untilNowExit).run' (default : Io_Clock_Timestamp_untilNowLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Clock_Timestamp_untilNow

structure Io_Threaded_timestampToPosixLocals where
  local1 : os_linux_timespec__struct_1
  deriving Inhabited

inductive Io_Threaded_timestampToPosixExit where
  | ret (v : os_linux_timespec__struct_1)

def Io_Threaded_timestampToPosix (p0 : BitVec 96) : Zig.Result (os_linux_timespec__struct_1) := do
  let e ← ((do
    let i3 ← Zig.divFloor true p0 (1000000000 : BitVec 96)
    let i4 ← Zig.intCast true true 64 i3
    let _i5 ← modify (fun s => { s with local1 := { s.local1 with sec := i4 } })
    let i7 ← Zig.mod true p0 (1000000000 : BitVec 96)
    let i8 ← Zig.intCast true true 64 i7
    let _i9 ← modify (fun s => { s with local1 := { s.local1 with nsec := i8 } })
    pure (.ret (← get).local1)) : Zig.M Io_Threaded_timestampToPosixLocals Io_Threaded_timestampToPosixExit).run' (default : Io_Threaded_timestampToPosixLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Threaded_timestampToPosix

structure Io_Threaded_Syscall_startLocals where
  local7 : Zig.Ptr
  local18 : Zig.Ptr
  local43 : Zig.Ptr
  local50 : Zig.Ptr
  deriving Inhabited

inductive Io_Threaded_Syscall_startExit where
  | ret (v : Except Zig.ErrName (Io_Threaded_Syscall))
  | br0 (v : Zig.Ptr)
  | br14
  | br25 (v : Io_Threaded_Thread_Status)

def Io_Threaded_Syscall_start  : Zig.ConcM Tgt (Except Zig.ErrName (Io_Threaded_Syscall)) := do
  let s7 ← Zig.allocStack 16 8
  let s18 ← Zig.allocStack 16 8
  let s43 ← Zig.allocStack 16 8
  let s50 ← Zig.allocStack 16 8
  let e ← ((do
    match ← ((do
      let i1 ← Zig.tlsPtr 0
      let i2 ← Zig.load (Option (Zig.Ptr)) 8 i1
      let i3 ← Zig.callRC (Zig.optPtrIsSome i2)
      if i3 then (do
        let i5 ← Zig.optPayload i2
        pure (.br0 i5))
      else (do
        let i7 ← pure (← get).local7
        let i8 ← Zig.errSetOk (Io_Threaded_Syscall) 8 i7
        let i9 ← pure i8
        let _i10 ← Zig.store (α := Option (Zig.Ptr)) 8 i9 none
        pure (.ret (← (letI : Zig.Enc (Except Zig.ErrName (Io_Threaded_Syscall)) := Zig.errorUnionEnc (⟨#["Canceled"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Io_Threaded_Syscall))); Zig.load (Except Zig.ErrName (Io_Threaded_Syscall)) 8 i7))))) : Zig.CM Tgt Io_Threaded_Syscall_startLocals Io_Threaded_Syscall_startExit) with
    | .br0 v0 => (do
      let i12 ← Zig.callMC (Zig.ptrProject v0 (·.add 540))
      let i13 ← Zig.load (Io_CancelProtection) 1 i12
      match ← ((do
        match i13 with
        | .blocked => (do
          let i18 ← pure (← get).local18
          let i19 ← Zig.errSetOk (Io_Threaded_Syscall) 8 i18
          let i20 ← pure i19
          let _i21 ← Zig.store (α := Option (Zig.Ptr)) 8 i20 none
          pure (.ret (← (letI : Zig.Enc (Except Zig.ErrName (Io_Threaded_Syscall)) := Zig.errorUnionEnc (⟨#["Canceled"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Io_Threaded_Syscall))); Zig.load (Except Zig.ErrName (Io_Threaded_Syscall)) 8 i18))))
        | .unblocked => (do
          pure .br14)) : Zig.CM Tgt Io_Threaded_Syscall_startLocals Io_Threaded_Syscall_startExit) with
      | .br14 => (do
        let i24 ← Zig.callMC (Zig.ptrProject v0 (·.add 8))
        match ← ((do
          let i26 ← pure i24
          let i27 ← Zig.atomicRmwAsC Zig.RmwOp.or Zig.AtomicOrder.relaxed 8 i26 (Zig.Packed.ofBits (3 : BitVec 64) : Io_Threaded_Thread_Status)
          pure (.br25 i27)) : Zig.CM Tgt Io_Threaded_Syscall_startLocals Io_Threaded_Syscall_startExit) with
        | .br25 v25 => (do
          let i29 ← pure ((v25).cancelation)
          match i29 with
          | .parked => (do
            throw (.site Io_Threaded_Syscall_startLocals 33 .unreachable))
          | .blocked => (do
            throw (.site Io_Threaded_Syscall_startLocals 35 .unreachable))
          | .blocked_alertable => (do
            throw (.site Io_Threaded_Syscall_startLocals 37 .unreachable))
          | .blocked_alertable_canceling => (do
            throw (.site Io_Threaded_Syscall_startLocals 39 .unreachable))
          | .blocked_canceling => (do
            throw (.site Io_Threaded_Syscall_startLocals 41 .unreachable))
          | .none => (do
            let i43 ← pure (← get).local43
            let i44 ← Zig.errSetOk (Io_Threaded_Syscall) 8 i43
            let i45 ← pure i44
            let i46 ← pure (some v0)
            let _i47 ← Zig.store (α := Option (Zig.Ptr)) 8 i45 i46
            pure (.ret (← (letI : Zig.Enc (Except Zig.ErrName (Io_Threaded_Syscall)) := Zig.errorUnionEnc (⟨#["Canceled"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Io_Threaded_Syscall))); Zig.load (Except Zig.ErrName (Io_Threaded_Syscall)) 8 i43))))
          | .canceling => (do
            pure (.ret (.error "Canceled" : Except Zig.ErrName (Io_Threaded_Syscall))))
          | .canceled => (do
            let i50 ← pure (← get).local50
            let i51 ← Zig.errSetOk (Io_Threaded_Syscall) 8 i50
            let i52 ← pure i51
            let _i53 ← Zig.store (α := Option (Zig.Ptr)) 8 i52 none
            pure (.ret (← (letI : Zig.Enc (Except Zig.ErrName (Io_Threaded_Syscall)) := Zig.errorUnionEnc (⟨#["Canceled"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Io_Threaded_Syscall))); Zig.load (Except Zig.ErrName (Io_Threaded_Syscall)) 8 i50)))))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Threaded_Syscall_startLocals Io_Threaded_Syscall_startExit).run' { (default : Io_Threaded_Syscall_startLocals) with local7 := s7, local18 := s18, local43 := s43, local50 := s50 }
  Zig.free s50
  Zig.free s43
  Zig.free s18
  Zig.free s7
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Threaded_Syscall_start

structure Io_Threaded_Syscall_finishLocals where
  deriving Inhabited

inductive Io_Threaded_Syscall_finishExit where
  | ret
  | br1 (v : Zig.Ptr)
  | br9 (v : Io_Threaded_Thread_Status)
  | br14

def Io_Threaded_Syscall_finish (p0 : Io_Threaded_Syscall) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure ((p0).thread)
      let i3 ← Zig.callRC (Zig.optPtrIsSome i2)
      if i3 then (do
        let i5 ← Zig.optPayload i2
        pure (.br1 i5))
      else (do
        pure .ret)) : Zig.CM Tgt Io_Threaded_Syscall_finishLocals Io_Threaded_Syscall_finishExit) with
    | .br1 v1 => (do
      let i8 ← Zig.callMC (Zig.ptrProject v1 (·.add 8))
      match ← ((do
        let i10 ← pure i8
        let i11 ← Zig.atomicRmwAsC Zig.RmwOp.xor Zig.AtomicOrder.relaxed 8 i10 (Zig.Packed.ofBits (3 : BitVec 64) : Io_Threaded_Thread_Status)
        pure (.br9 i11)) : Zig.CM Tgt Io_Threaded_Syscall_finishLocals Io_Threaded_Syscall_finishExit) with
      | .br9 v9 => (do
        let i13 ← pure ((v9).cancelation)
        match ← ((do
          match i13 with
          | .none => (do
            throw (.site Io_Threaded_Syscall_finishLocals 18 .unreachable))
          | .parked => (do
            throw (.site Io_Threaded_Syscall_finishLocals 20 .unreachable))
          | .blocked_alertable => (do
            throw (.site Io_Threaded_Syscall_finishLocals 22 .unreachable))
          | .blocked_alertable_canceling => (do
            throw (.site Io_Threaded_Syscall_finishLocals 24 .unreachable))
          | .canceling => (do
            throw (.site Io_Threaded_Syscall_finishLocals 26 .unreachable))
          | .canceled => (do
            throw (.site Io_Threaded_Syscall_finishLocals 28 .unreachable))
          | .blocked => (do
            pure .br14)
          | .blocked_canceling => (do
            pure .br14)) : Zig.CM Tgt Io_Threaded_Syscall_finishLocals Io_Threaded_Syscall_finishExit) with
        | .br14 => (do
          pure .ret)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Threaded_Syscall_finishLocals Io_Threaded_Syscall_finishExit).run' (default : Io_Threaded_Syscall_finishLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Threaded_Syscall_finish

structure Io_Threaded_recoverableOsBugDetectedLocals where
  deriving Inhabited

inductive Io_Threaded_recoverableOsBugDetectedExit where
  | ret

def Io_Threaded_recoverableOsBugDetected  : Zig.Result (Unit) := do
  let e ← ((do
    pure .ret) : Zig.M Io_Threaded_recoverableOsBugDetectedLocals Io_Threaded_recoverableOsBugDetectedExit).run' (default : Io_Threaded_recoverableOsBugDetectedLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_Threaded_recoverableOsBugDetected

structure Io_Threaded_Thread_futexWaitInnerLocals where
  ts_buffer : Zig.Ptr
  local19 : Io_Threaded_Syscall
  deriving Inhabited

inductive Io_Threaded_Thread_futexWaitInnerExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br4
  | br9 (v : Option (Zig.Ptr))
  | br20
  | br39
  | br6

def Io_Threaded_Thread_futexWaitInner (p0 : Zig.Ptr) (p1 : BitVec 32) (p2 : Bool) (p3 : Option (BitVec 64)) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let s7 ← Zig.allocStack 16 8
  let e ← ((do
    match ← ((do
      pure .br4) : Zig.CM Tgt Io_Threaded_Thread_futexWaitInnerLocals Io_Threaded_Thread_futexWaitInnerExit) with
    | .br4 => (do
      match ← ((do
        let i7 ← pure (← get).ts_buffer
        let _i8 ← Zig.storeUndef (os_linux_timespec__struct_1) 8 i7
        match ← ((do
          let i10 ← pure ((p3).isSome)
          if i10 then (do
            let i12 ← Zig.optPayload p3
            let i13 ← Zig.intCast false true 96 i12 (safe := false)
            let i14 ← Zig.callRC (Io_Threaded_timestampToPosix i13)
            let _i15 ← Zig.store (α := os_linux_timespec__struct_1) 8 i7 i14
            let i16 ← pure (some i7)
            pure (.br9 i16))
          else (do
            pure (.br9 none))) : Zig.CM Tgt Io_Threaded_Thread_futexWaitInnerLocals Io_Threaded_Thread_futexWaitInnerExit) with
        | .br9 v9 => (do
          match ← ((do
            if p2 then (do
              let _i23 ← modify (fun s => { s with local19 := { s.local19 with thread := none } })
              pure .br20)
            else (do
              let i25 ← Zig.callC (Io_Threaded_Syscall_start )
              match i25 with
              | .error _ => (do
                let i27 ← Zig.callRC (Zig.unwrapErr i25)
                let i28 ← pure ((.error i27) : Except Zig.ErrName (Unit))
                pure (.ret i28))
              | .ok v26 => (do
                let _i30 ← modify (fun s => { s with local19 := v26 })
                pure .br20))) : Zig.CM Tgt Io_Threaded_Thread_futexWaitInnerLocals Io_Threaded_Thread_futexWaitInnerExit) with
          | .br20 => (do
            let i33 ← pure (p0)
            let i34 ← pure (v9)
            let i35 ← Zig.callC (Zig.Os.Linux.futex_4arg i33 (Zig.Packed.toBits (Zig.Packed.ofBits (128 : BitVec 32) : os_linux_FUTEX_OP)) p1 i34)
            let i36 ← pure ((← get).local19)
            let _i37 ← Zig.callC (Io_Threaded_Syscall_finish i36)
            let i38 ← Zig.callRC (os_linux_errno__anon_e364564323c2 i35)
            match ← ((do
              if i38 == os_linux_E__enum_1.SUCCESS then (do
                pure .br39)
              else (do
                if i38 == os_linux_E__enum_1.INTR then (do
                  pure .br39)
                else (do
                  if i38 == os_linux_E__enum_1.AGAIN then (do
                    pure .br39)
                  else (do
                    if i38 == os_linux_E__enum_1.INVAL then (do
                      pure .br39)
                    else (do
                      if i38 == os_linux_E__enum_1.TIMEDOUT then (do
                        pure .br39)
                      else (do
                        if i38 == os_linux_E__enum_1.FAULT then (do
                          let _i48 ← Zig.callRC (Io_Threaded_recoverableOsBugDetected )
                          pure .br39)
                        else (do
                          let _i41 ← Zig.callRC (Io_Threaded_recoverableOsBugDetected )
                          pure .br39))))))) : Zig.CM Tgt Io_Threaded_Thread_futexWaitInnerLocals Io_Threaded_Thread_futexWaitInnerExit) with
            | .br39 => (do
              pure .br6)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.CM Tgt Io_Threaded_Thread_futexWaitInnerLocals Io_Threaded_Thread_futexWaitInnerExit) with
      | .br6 => (do
        pure (.ret (.ok () : Except Zig.ErrName (Unit))))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Threaded_Thread_futexWaitInnerLocals Io_Threaded_Thread_futexWaitInnerExit).run' { (default : Io_Threaded_Thread_futexWaitInnerLocals) with ts_buffer := s7 }
  Zig.free s7
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Threaded_Thread_futexWaitInner

structure Io_Threaded_Thread_futexWaitUncancelableLocals where
  deriving Inhabited

inductive Io_Threaded_Thread_futexWaitUncancelableExit where
  | ret
  | br3

def Io_Threaded_Thread_futexWaitUncancelable (p0 : Zig.Ptr) (p1 : BitVec 32) (p2 : Option (BitVec 64)) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callC (Io_Threaded_Thread_futexWaitInner p0 p1 true p2)
      let i5 ← pure (Zig.isNonErr i4)
      if i5 then (do
        pure .br3)
      else (do
        let i8 ← Zig.callRC (Zig.unwrapErr i4)
        let _i9 ← pure (i8)
        throw (.site Io_Threaded_Thread_futexWaitUncancelableLocals 10 .panic))) : Zig.CM Tgt Io_Threaded_Thread_futexWaitUncancelableLocals Io_Threaded_Thread_futexWaitUncancelableExit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt Io_Threaded_Thread_futexWaitUncancelableLocals Io_Threaded_Thread_futexWaitUncancelableExit).run' (default : Io_Threaded_Thread_futexWaitUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Threaded_Thread_futexWaitUncancelable

structure Io_Threaded_futexWaitUncancelableLocals where
  deriving Inhabited

inductive Io_Threaded_futexWaitUncancelableExit where
  | ret
  | br5
  | br12

def Io_Threaded_futexWaitUncancelable (p0 : Option (Zig.Ptr)) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr p0)))
    let i4 ← pure (i3 != (0 : BitVec 64))
    match ← ((do
      if i4 then (do
        pure .br5)
      else (do
        throw (.site Io_Threaded_futexWaitUncancelableLocals 8 .panic))) : Zig.CM Tgt Io_Threaded_futexWaitUncancelableLocals Io_Threaded_futexWaitUncancelableExit) with
    | .br5 => (do
      let i10 ← pure (i3 &&& (7 : BitVec 64))
      let i11 ← pure (i10 == (0 : BitVec 64))
      match ← ((do
        if i11 then (do
          pure .br12)
        else (do
          throw (.site Io_Threaded_futexWaitUncancelableLocals 15 .panic))) : Zig.CM Tgt Io_Threaded_futexWaitUncancelableLocals Io_Threaded_futexWaitUncancelableExit) with
      | .br12 => (do
        let _i17 ← (do Zig.callMC ((p0).forM (fun p => Zig.checkAlign 8 p)); Zig.optPtrUnwrap p0)
        let _i18 ← Zig.callC (Io_Threaded_Thread_futexWaitUncancelable p1 p2 none)
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Threaded_futexWaitUncancelableLocals Io_Threaded_futexWaitUncancelableExit).run' (default : Io_Threaded_futexWaitUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Threaded_futexWaitUncancelable

structure Io_Threaded_Thread_futexWakeLocals where
  deriving Inhabited

inductive Io_Threaded_Thread_futexWakeExit where
  | ret
  | br4

def Io_Threaded_Thread_futexWake (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure (p1 != (0 : BitVec 32))
    let _i3 ← Zig.callRC (debug_assert i2)
    match ← ((do
      pure .br4) : Zig.CM Tgt Io_Threaded_Thread_futexWakeLocals Io_Threaded_Thread_futexWakeExit) with
    | .br4 => (do
      let i6 ← pure (p0)
      let i7 ← pure (Zig.min false (2147483647 : BitVec 32) p1)
      let i8 ← Zig.intCast false false 31 i7 (safe := false)
      let i9 ← Zig.intCast false false 32 i8 (safe := false)
      let i10 ← Zig.callC (Zig.Os.Linux.futex_3arg i6 (Zig.Packed.toBits (Zig.Packed.ofBits (129 : BitVec 32) : os_linux_FUTEX_OP)) i9)
      let i11 ← Zig.callRC (os_linux_errno__anon_e364564323c2 i10)
      if i11 == os_linux_E__enum_1.SUCCESS then (do
        pure .ret)
      else (do
        if i11 == os_linux_E__enum_1.INVAL then (do
          pure .ret)
        else (do
          if i11 == os_linux_E__enum_1.FAULT then (do
            pure .ret)
          else (do
            let _i13 ← Zig.callRC (Io_Threaded_recoverableOsBugDetected )
            pure .ret))))
    | e => pure e) : Zig.CM Tgt Io_Threaded_Thread_futexWakeLocals Io_Threaded_Thread_futexWakeExit).run' (default : Io_Threaded_Thread_futexWakeLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Threaded_Thread_futexWake

structure Io_Threaded_futexWakeLocals where
  deriving Inhabited

inductive Io_Threaded_futexWakeExit where
  | ret
  | br5
  | br12

def Io_Threaded_futexWake (p0 : Option (Zig.Ptr)) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr p0)))
    let i4 ← pure (i3 != (0 : BitVec 64))
    match ← ((do
      if i4 then (do
        pure .br5)
      else (do
        throw (.site Io_Threaded_futexWakeLocals 8 .panic))) : Zig.CM Tgt Io_Threaded_futexWakeLocals Io_Threaded_futexWakeExit) with
    | .br5 => (do
      let i10 ← pure (i3 &&& (7 : BitVec 64))
      let i11 ← pure (i10 == (0 : BitVec 64))
      match ← ((do
        if i11 then (do
          pure .br12)
        else (do
          throw (.site Io_Threaded_futexWakeLocals 15 .panic))) : Zig.CM Tgt Io_Threaded_futexWakeLocals Io_Threaded_futexWakeExit) with
      | .br12 => (do
        let _i17 ← (do Zig.callMC ((p0).forM (fun p => Zig.checkAlign 8 p)); Zig.optPtrUnwrap p0)
        let _i18 ← Zig.callC (Io_Threaded_Thread_futexWake p1 p2)
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Threaded_futexWakeLocals Io_Threaded_futexWakeExit).run' (default : Io_Threaded_futexWakeLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Threaded_futexWake

structure Io_futexWake__anon_61005c422fa7Locals where
  deriving Inhabited

inductive Io_futexWake__anon_61005c422fa7Exit where
  | ret
  | br3

def Io_futexWake__anon_61005c422fa7 (p0 : Io) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p2 == (0 : BitVec 32))
      if i4 then (do
        pure .ret)
      else (do
        pure .br3)) : Zig.CM Tgt Io_futexWake__anon_61005c422fa7Locals Io_futexWake__anon_61005c422fa7Exit) with
    | .br3 => (do
      let i8 ← pure ((p0).vtable)
      let i9 ← Zig.callMC (Zig.ptrProject i8 (·.add 112))
      let i10 ← Zig.load (Zig.Ptr) 8 i9
      let i11 ← pure ((p0).userdata)
      let i12 ← pure (p1)
      let _i13 ← (if i10 == (⟨some 14, 0⟩ : Zig.Ptr) then Zig.callC (Io_Threaded_futexWaitUncancelable i11 i12 p2) else if i10 == (⟨some 15, 0⟩ : Zig.Ptr) then Zig.callC (Io_Threaded_futexWake i11 i12 p2) else throw .illegal)
      pure .ret)
    | e => pure e) : Zig.CM Tgt Io_futexWake__anon_61005c422fa7Locals Io_futexWake__anon_61005c422fa7Exit).run' (default : Io_futexWake__anon_61005c422fa7Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_futexWake__anon_61005c422fa7

structure Io_Condition_broadcastLocals where
  prev_state : Io_Condition_State
  deriving Inhabited

inductive Io_Condition_broadcastExit where
  | ret
  | br5 (v : Io_Condition_State)
  | br27 (v : Option (Io_Condition_State))
  | br19 (v : Io_Condition_State)
  | br36 (v : BitVec 32)
  | br12
  | br10
  | rep11

def Io_Condition_broadcast.again11 : Io_Condition_broadcastExit → Bool
  | .rep11 => true
  | _ => false

def Io_Condition_broadcast.loop11 (p0 : Zig.Ptr) (p1 : Io) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i14 ← pure (((← get).prev_state).waiters)
    let i16 ← pure (((← get).prev_state).signals)
    let i17 ← pure (Zig.gt false i14 i16)
    if i17 then (do
      match ← ((do
        let i20 ← pure p0
        let i21 ← pure ((← get).prev_state)
        let i23 ← pure (((← get).prev_state).waiters)
        let i25 ← pure (((← get).prev_state).waiters)
        let i26 ← pure { waiters := i23, signals := i25 : Io_Condition_State }
        match ← ((do
          let i28 ← pure i20
          let i29 ← Zig.cmpxchgWeakAsC Zig.AtomicOrder.release Zig.AtomicOrder.relaxed 4 i28 i21 i26
          pure (.br27 i29)) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
        | .br27 v27 => (do
          let i31 ← pure ((v27).isSome)
          if i31 then (do
            let i33 ← Zig.optPayload v27
            pure (.br19 i33))
          else (do
            let i35 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
            match ← ((do
              let i37 ← pure i35
              let i38 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.release 4 i37 (1 : BitVec 32)
              pure (.br36 i38)) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
            | .br36 _v36 => (do
              let i40 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
              let i41 ← pure i40
              let i42 ← pure (i41)
              let i44 ← pure (((← get).prev_state).waiters)
              let i46 ← pure (((← get).prev_state).signals)
              let i47 ← Zig.sub false i44 i46
              let i48 ← Zig.intCast false false 32 i47 (safe := false)
              let _i49 ← Zig.callC (Io_futexWake__anon_61005c422fa7 p1 i42 i48)
              pure .ret)
            | e => pure e))
        | e => pure e) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
      | .br19 v19 => (do
        let _i51 ← modify (fun s => { s with prev_state := v19 })
        pure .br12)
      | e => pure e)
    else (do
      pure .br10)) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
  | .br12 => (do
    pure .rep11)
  | e => pure e

def Io_Condition_broadcast (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← pure (i3)
    match ← ((do
      let i6 ← pure i4
      let i7 ← Zig.atomicLoadAsC (Io_Condition_State) Zig.AtomicOrder.relaxed 4 i6
      pure (.br5 i7)) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
    | .br5 v5 => (do
      let _i9 ← modify (fun s => { s with prev_state := v5 })
      match ← ((do
        Zig.loop (Io_Condition_broadcast.loop11 p0 p1) Io_Condition_broadcast.again11) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
      | .br10 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit).run' (default : Io_Condition_broadcastLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Condition_broadcast.loop11 Io_Condition_broadcast

structure Io_Condition_deregisterLocals where
  prev_state : Io_Condition_State
  deriving Inhabited

inductive Io_Condition_deregisterExit where
  | ret
  | br5 (v : Io_Condition_State)
  | br25 (v : Option (Io_Condition_State))
  | br18 (v : Io_Condition_State)
  | br37 (v : Bool)
  | br48 (v : BitVec 32)
  | br33
  | br11
  | rep10

def Io_Condition_deregister.again10 : Io_Condition_deregisterExit → Bool
  | .rep10 => true
  | _ => false

def Io_Condition_deregister.loop10 (p0 : Zig.Ptr) (p1 : Io) : Zig.CM Tgt Io_Condition_deregisterLocals Io_Condition_deregisterExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i13 ← pure (((← get).prev_state).signals)
    let i15 ← pure (((← get).prev_state).waiters)
    let i16 ← Zig.sub false i15 (1 : BitVec 16)
    let i17 ← pure (Zig.min false i13 i16)
    match ← ((do
      let i19 ← pure p0
      let i20 ← pure ((← get).prev_state)
      let i22 ← pure (((← get).prev_state).waiters)
      let i23 ← Zig.sub false i22 (1 : BitVec 16)
      let i24 ← pure { waiters := i23, signals := i17 : Io_Condition_State }
      match ← ((do
        let i26 ← pure i19
        let i27 ← Zig.cmpxchgWeakAsC Zig.AtomicOrder.relaxed Zig.AtomicOrder.relaxed 4 i26 i20 i24
        pure (.br25 i27)) : Zig.CM Tgt Io_Condition_deregisterLocals Io_Condition_deregisterExit) with
      | .br25 v25 => (do
        let i29 ← pure ((v25).isSome)
        if i29 then (do
          let i31 ← Zig.optPayload v25
          pure (.br18 i31))
        else (do
          match ← ((do
            let i35 ← pure (((← get).prev_state).signals)
            let i36 ← pure (Zig.gt false i35 (0 : BitVec 16))
            match ← ((do
              if i36 then (do
                let i40 ← pure (((← get).prev_state).signals)
                let i42 ← pure (((← get).prev_state).waiters)
                let i43 ← pure (Zig.lt false i40 i42)
                pure (.br37 i43))
              else (do
                pure (.br37 false))) : Zig.CM Tgt Io_Condition_deregisterLocals Io_Condition_deregisterExit) with
            | .br37 v37 => (do
              if v37 then (do
                let i47 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
                match ← ((do
                  let i49 ← pure i47
                  let i50 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.release 4 i49 (1 : BitVec 32)
                  pure (.br48 i50)) : Zig.CM Tgt Io_Condition_deregisterLocals Io_Condition_deregisterExit) with
                | .br48 _v48 => (do
                  let i52 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
                  let i53 ← pure i52
                  let i54 ← pure (i53)
                  let _i55 ← Zig.callC (Io_futexWake__anon_61005c422fa7 p1 i54 (1 : BitVec 32))
                  pure .br33)
                | e => pure e)
              else (do
                pure .br33))
            | e => pure e) : Zig.CM Tgt Io_Condition_deregisterLocals Io_Condition_deregisterExit) with
          | .br33 => (do
            pure .ret)
          | e => pure e))
      | e => pure e) : Zig.CM Tgt Io_Condition_deregisterLocals Io_Condition_deregisterExit) with
    | .br18 v18 => (do
      let _i59 ← modify (fun s => { s with prev_state := v18 })
      pure .br11)
    | e => pure e) : Zig.CM Tgt Io_Condition_deregisterLocals Io_Condition_deregisterExit) with
  | .br11 => (do
    pure .rep10)
  | e => pure e

def Io_Condition_deregister (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← pure (i3)
    match ← ((do
      let i6 ← pure i4
      let i7 ← Zig.atomicLoadAsC (Io_Condition_State) Zig.AtomicOrder.relaxed 4 i6
      pure (.br5 i7)) : Zig.CM Tgt Io_Condition_deregisterLocals Io_Condition_deregisterExit) with
    | .br5 v5 => (do
      let _i9 ← modify (fun s => { s with prev_state := v5 })
      Zig.loop (Io_Condition_deregister.loop10 p0 p1) Io_Condition_deregister.again10)
    | e => pure e) : Zig.CM Tgt Io_Condition_deregisterLocals Io_Condition_deregisterExit).run' (default : Io_Condition_deregisterLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Condition_deregister.loop10 Io_Condition_deregister

structure Io_Condition_signalLocals where
  prev_state : Io_Condition_State
  deriving Inhabited

inductive Io_Condition_signalExit where
  | ret
  | br5 (v : Io_Condition_State)
  | br28 (v : Option (Io_Condition_State))
  | br19 (v : Io_Condition_State)
  | br37 (v : BitVec 32)
  | br12
  | br10
  | rep11

def Io_Condition_signal.again11 : Io_Condition_signalExit → Bool
  | .rep11 => true
  | _ => false

def Io_Condition_signal.loop11 (p0 : Zig.Ptr) (p1 : Io) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i14 ← pure (((← get).prev_state).waiters)
    let i16 ← pure (((← get).prev_state).signals)
    let i17 ← pure (Zig.gt false i14 i16)
    if i17 then (do
      match ← ((do
        let i20 ← pure p0
        let i21 ← pure ((← get).prev_state)
        let i23 ← pure (((← get).prev_state).waiters)
        let i25 ← pure (((← get).prev_state).signals)
        let i26 ← Zig.add false i25 (1 : BitVec 16)
        let i27 ← pure { waiters := i23, signals := i26 : Io_Condition_State }
        match ← ((do
          let i29 ← pure i20
          let i30 ← Zig.cmpxchgWeakAsC Zig.AtomicOrder.release Zig.AtomicOrder.relaxed 4 i29 i21 i27
          pure (.br28 i30)) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit) with
        | .br28 v28 => (do
          let i32 ← pure ((v28).isSome)
          if i32 then (do
            let i34 ← Zig.optPayload v28
            pure (.br19 i34))
          else (do
            let i36 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
            match ← ((do
              let i38 ← pure i36
              let i39 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.release 4 i38 (1 : BitVec 32)
              pure (.br37 i39)) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit) with
            | .br37 _v37 => (do
              let i41 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
              let i42 ← pure i41
              let i43 ← pure (i42)
              let _i44 ← Zig.callC (Io_futexWake__anon_61005c422fa7 p1 i43 (1 : BitVec 32))
              pure .ret)
            | e => pure e))
        | e => pure e) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit) with
      | .br19 v19 => (do
        let _i46 ← modify (fun s => { s with prev_state := v19 })
        pure .br12)
      | e => pure e)
    else (do
      pure .br10)) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit) with
  | .br12 => (do
    pure .rep11)
  | e => pure e

def Io_Condition_signal (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← pure (i3)
    match ← ((do
      let i6 ← pure i4
      let i7 ← Zig.atomicLoadAsC (Io_Condition_State) Zig.AtomicOrder.relaxed 4 i6
      pure (.br5 i7)) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit) with
    | .br5 v5 => (do
      let _i9 ← modify (fun s => { s with prev_state := v5 })
      match ← ((do
        Zig.loop (Io_Condition_signal.loop11 p0 p1) Io_Condition_signal.again11) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit) with
      | .br10 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit).run' (default : Io_Condition_signalLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Condition_signal.loop11 Io_Condition_signal

structure Io_Timeout_toDeadlineLocals where
  local2 : Io_Timeout
  deriving Inhabited

inductive Io_Timeout_toDeadlineExit where
  | ret (v : Io_Timeout)
  | br4

def Io_Timeout_toDeadline [Zig.Os.HasEnv] (p0 : Io_Timeout) (p1 : Io) : Zig.ConcM Tgt (Io_Timeout) := do
  let e ← ((do
    let i3 ← pure (Io_Timeout.tag p0)
    match ← ((do
      match i3 with
      | .none => (do
        let _i8 ← modify (fun s => { s with local2 := Io_Timeout.none })
        pure .br4)
      | .duration => (do
        let i10 ← Zig.callRC (Io_Timeout.get_duration p0)
        let _i11 ← modify (fun s => { s with local2 := (Io_Timeout.setTag_deadline s.local2) })
        let i13 ← Zig.callC (Io_Clock_Timestamp_fromNow p1 i10)
        let _i14 ← modify (fun s => { s with local2 := (Io_Timeout.set_deadline (i13) s.local2) })
        pure .br4)
      | .deadline => (do
        let i16 ← Zig.callRC (Io_Timeout.get_deadline p0)
        let _i17 ← modify (fun s => { s with local2 := (Io_Timeout.setTag_deadline s.local2) })
        let _i19 ← modify (fun s => { s with local2 := (Io_Timeout.set_deadline (i16) s.local2) })
        pure .br4)) : Zig.CM Tgt Io_Timeout_toDeadlineLocals Io_Timeout_toDeadlineExit) with
    | .br4 => (do
      let _i21 ← pure ((← get).local2)
      pure (.ret (← get).local2))
    | e => pure e) : Zig.CM Tgt Io_Timeout_toDeadlineLocals Io_Timeout_toDeadlineExit).run' (default : Io_Timeout_toDeadlineLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Timeout_toDeadline

structure Io_futexWake__anon_abb0e28be9a9Locals where
  deriving Inhabited

inductive Io_futexWake__anon_abb0e28be9a9Exit where
  | ret
  | br3

def Io_futexWake__anon_abb0e28be9a9 (p0 : Io) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p2 == (0 : BitVec 32))
      if i4 then (do
        pure .ret)
      else (do
        pure .br3)) : Zig.CM Tgt Io_futexWake__anon_abb0e28be9a9Locals Io_futexWake__anon_abb0e28be9a9Exit) with
    | .br3 => (do
      let i8 ← pure ((p0).vtable)
      let i9 ← Zig.callMC (Zig.ptrProject i8 (·.add 112))
      let i10 ← Zig.load (Zig.Ptr) 8 i9
      let i11 ← pure ((p0).userdata)
      let i12 ← pure (p1)
      let _i13 ← (if i10 == (⟨some 14, 0⟩ : Zig.Ptr) then Zig.callC (Io_Threaded_futexWaitUncancelable i11 i12 p2) else if i10 == (⟨some 15, 0⟩ : Zig.Ptr) then Zig.callC (Io_Threaded_futexWake i11 i12 p2) else throw .illegal)
      pure .ret)
    | e => pure e) : Zig.CM Tgt Io_futexWake__anon_abb0e28be9a9Locals Io_futexWake__anon_abb0e28be9a9Exit).run' (default : Io_futexWake__anon_abb0e28be9a9Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_futexWake__anon_abb0e28be9a9

structure Io_Mutex_unlockLocals where
  deriving Inhabited

inductive Io_Mutex_unlockExit where
  | ret
  | br3 (v : Io_Mutex_State)
  | br7

def Io_Mutex_unlock (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    match ← ((do
      let i4 ← pure i2
      let i5 ← Zig.atomicRmwAsC Zig.RmwOp.xchg Zig.AtomicOrder.release 4 i4 Io_Mutex_State.unlocked
      pure (.br3 i5)) : Zig.CM Tgt Io_Mutex_unlockLocals Io_Mutex_unlockExit) with
    | .br3 v3 => (do
      match ← ((do
        match v3 with
        | .unlocked => (do
          throw (.site Io_Mutex_unlockLocals 11 .unreachable))
        | .locked_once => (do
          pure .br7)
        | .contended => (do
          let i14 ← pure p0
          let i15 ← pure i14
          let i16 ← pure (i15)
          let _i17 ← Zig.callC (Io_futexWake__anon_abb0e28be9a9 p1 i16 (1 : BitVec 32))
          pure .br7)) : Zig.CM Tgt Io_Mutex_unlockLocals Io_Mutex_unlockExit) with
      | .br7 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Mutex_unlockLocals Io_Mutex_unlockExit).run' (default : Io_Mutex_unlockLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Mutex_unlock

structure Io_Threaded_ioLocals where
  local1 : Io
  deriving Inhabited

inductive Io_Threaded_ioExit where
  | ret (v : Io)

def Io_Threaded_io (p0 : Zig.Ptr) : Zig.MemM (Io) := do
  let e ← ((do
    let i3 ← pure (p0)
    let i4 ← pure (some i3)
    let _i5 ← modify (fun s => { s with local1 := { s.local1 with userdata := i4 } })
    let _i7 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 116, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM Io_Threaded_ioLocals Io_Threaded_ioExit).run' (default : Io_Threaded_ioLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Threaded_io

structure Io_Timeout_toDurationFromNowLocals where
  deriving Inhabited

inductive Io_Timeout_toDurationFromNowExit where
  | ret (v : Option (Io_Clock_Duration))
  | br3 (v : Option (Io_Clock_Duration))

def Io_Timeout_toDurationFromNow [Zig.Os.HasEnv] (p0 : Io_Timeout) (p1 : Io) : Zig.ConcM Tgt (Option (Io_Clock_Duration)) := do
  let e ← ((do
    let i2 ← pure (Io_Timeout.tag p0)
    match ← ((do
      match i2 with
      | .none => (do
        pure (.br3 none))
      | .duration => (do
        let i8 ← Zig.callRC (Io_Timeout.get_duration p0)
        let i9 ← pure (some i8)
        pure (.br3 i9))
      | .deadline => (do
        let i11 ← Zig.callRC (Io_Timeout.get_deadline p0)
        let i12 ← Zig.callC (Io_Clock_Timestamp_durationFromNow i11 p1)
        let i13 ← pure (some i12)
        pure (.br3 i13))) : Zig.CM Tgt Io_Timeout_toDurationFromNowLocals Io_Timeout_toDurationFromNowExit) with
    | .br3 v3 => (do
      pure (.ret v3))
    | e => pure e) : Zig.CM Tgt Io_Timeout_toDurationFromNowLocals Io_Timeout_toDurationFromNowExit).run' (default : Io_Timeout_toDurationFromNowLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Timeout_toDurationFromNow

structure Io_Duration_toNanosecondsLocals where
  deriving Inhabited

inductive Io_Duration_toNanosecondsExit where
  | ret (v : BitVec 96)

def Io_Duration_toNanoseconds (p0 : Io_Duration) : Zig.Result (BitVec 96) := do
  let e ← ((do
    let i1 ← pure ((p0).nanoseconds)
    pure (.ret i1)) : Zig.M Io_Duration_toNanosecondsLocals Io_Duration_toNanosecondsExit).run' (default : Io_Duration_toNanosecondsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Duration_toNanoseconds

structure math_lossyCast__anon_c41f1d46f166Locals where
  deriving Inhabited

inductive math_lossyCast__anon_c41f1d46f166Exit where
  | ret (v : BitVec 64)

def math_lossyCast__anon_c41f1d46f166 (p0 : BitVec 96) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (Zig.ge true p0 (18446744073709551615 : BitVec 96))
    if i1 then (do
      pure (.ret (18446744073709551615 : BitVec 64)))
    else (do
      let i4 ← pure (Zig.le true p0 (0 : BitVec 96))
      if i4 then (do
        pure (.ret (0 : BitVec 64)))
      else (do
        let i7 ← Zig.intCast true false 64 p0
        pure (.ret i7)))) : Zig.M math_lossyCast__anon_c41f1d46f166Locals math_lossyCast__anon_c41f1d46f166Exit).run' (default : math_lossyCast__anon_c41f1d46f166Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_lossyCast__anon_c41f1d46f166

structure Io_Threaded_Thread_futexWaitLocals where
  deriving Inhabited

inductive Io_Threaded_Thread_futexWaitExit where
  | ret (v : Except Zig.ErrName (Unit))

def Io_Threaded_Thread_futexWait (p0 : Zig.Ptr) (p1 : BitVec 32) (p2 : Option (BitVec 64)) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i3 ← Zig.callC (Io_Threaded_Thread_futexWaitInner p0 p1 false p2)
    pure (.ret i3)) : Zig.CM Tgt Io_Threaded_Thread_futexWaitLocals Io_Threaded_Thread_futexWaitExit).run' (default : Io_Threaded_Thread_futexWaitLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Threaded_Thread_futexWait

structure Io_Threaded_futexWaitLocals where
  deriving Inhabited

inductive Io_Threaded_futexWaitExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br6
  | br13
  | br21 (v : Io_Clock_Duration)
  | br20 (v : Option (BitVec 64))

def Io_Threaded_futexWait [Zig.Os.HasEnv] (p0 : Option (Zig.Ptr)) (p1 : Zig.Ptr) (p2 : BitVec 32) (p3 : Io_Timeout) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i4 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr p0)))
    let i5 ← pure (i4 != (0 : BitVec 64))
    match ← ((do
      if i5 then (do
        pure .br6)
      else (do
        throw (.site Io_Threaded_futexWaitLocals 9 .panic))) : Zig.CM Tgt Io_Threaded_futexWaitLocals Io_Threaded_futexWaitExit) with
    | .br6 => (do
      let i11 ← pure (i4 &&& (7 : BitVec 64))
      let i12 ← pure (i11 == (0 : BitVec 64))
      match ← ((do
        if i12 then (do
          pure .br13)
        else (do
          throw (.site Io_Threaded_futexWaitLocals 16 .panic))) : Zig.CM Tgt Io_Threaded_futexWaitLocals Io_Threaded_futexWaitExit) with
      | .br13 => (do
        let i18 ← (do Zig.callMC ((p0).forM (fun p => Zig.checkAlign 8 p)); Zig.optPtrUnwrap p0)
        let i19 ← Zig.callMC (Io_Threaded_io i18)
        match ← ((do
          match ← ((do
            let i22 ← Zig.callC (Io_Timeout_toDurationFromNow p3 i19)
            let i23 ← pure ((i22).isSome)
            if i23 then (do
              let i25 ← Zig.optPayload i22
              pure (.br21 i25))
            else (do
              pure (.br20 none))) : Zig.CM Tgt Io_Threaded_futexWaitLocals Io_Threaded_futexWaitExit) with
          | .br21 v21 => (do
            let i28 ← pure ((v21).raw)
            let i29 ← Zig.callRC (Io_Duration_toNanoseconds i28)
            let i30 ← Zig.callRC (math_lossyCast__anon_c41f1d46f166 i29)
            let i31 ← pure (some i30)
            pure (.br20 i31))
          | e => pure e) : Zig.CM Tgt Io_Threaded_futexWaitLocals Io_Threaded_futexWaitExit) with
        | .br20 v20 => (do
          let i33 ← Zig.callC (Io_Threaded_Thread_futexWait p1 p2 v20)
          pure (.ret i33))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Threaded_futexWaitLocals Io_Threaded_futexWaitExit).run' (default : Io_Threaded_futexWaitLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Threaded_futexWait

structure Io_futexWaitTimeout__anon_e7b2900e549dLocals where
  deriving Inhabited

inductive Io_futexWaitTimeout__anon_e7b2900e549dExit where
  | ret (v : Except Zig.ErrName (Unit))

def Io_futexWaitTimeout__anon_e7b2900e549d [Zig.Os.HasEnv] (p0 : Io) (p1 : Zig.Ptr) (p2 : BitVec 32) (p3 : Io_Timeout) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i4 ← pure (p2)
    let i5 ← pure ((p0).vtable)
    let i6 ← Zig.callMC (Zig.ptrProject i5 (·.add 96))
    let i7 ← Zig.load (Zig.Ptr) 8 i6
    let i8 ← pure ((p0).userdata)
    let i9 ← pure (p1)
    let i10 ← (if i7 == (⟨some 13, 0⟩ : Zig.Ptr) then Zig.callC (Io_Threaded_futexWait i8 i9 i4 p3) else throw .illegal)
    pure (.ret i10)) : Zig.CM Tgt Io_futexWaitTimeout__anon_e7b2900e549dLocals Io_futexWaitTimeout__anon_e7b2900e549dExit).run' (default : Io_futexWaitTimeout__anon_e7b2900e549dLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_futexWaitTimeout__anon_e7b2900e549d

structure Io_futexWaitUncancelable__anon_66142888cd0bLocals where
  deriving Inhabited

inductive Io_futexWaitUncancelable__anon_66142888cd0bExit where
  | ret

def Io_futexWaitUncancelable__anon_66142888cd0b (p0 : Io) (p1 : Zig.Ptr) (p2 : Io_Mutex_State) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure (Io_Mutex_State.toBits p2)
    let i4 ← pure (i3)
    let i5 ← pure ((p0).vtable)
    let i6 ← Zig.callMC (Zig.ptrProject i5 (·.add 104))
    let i7 ← Zig.load (Zig.Ptr) 8 i6
    let i8 ← pure ((p0).userdata)
    let i9 ← pure (p1)
    let _i10 ← (if i7 == (⟨some 14, 0⟩ : Zig.Ptr) then Zig.callC (Io_Threaded_futexWaitUncancelable i8 i9 i4) else if i7 == (⟨some 15, 0⟩ : Zig.Ptr) then Zig.callC (Io_Threaded_futexWake i8 i9 i4) else throw .illegal)
    pure .ret) : Zig.CM Tgt Io_futexWaitUncancelable__anon_66142888cd0bLocals Io_futexWaitUncancelable__anon_66142888cd0bExit).run' (default : Io_futexWaitUncancelable__anon_66142888cd0bLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_futexWaitUncancelable__anon_66142888cd0b

structure Io_Mutex_lockUncancelableLocals where
  deriving Inhabited

inductive Io_Mutex_lockUncancelableExit where
  | ret
  | br4 (v : Option (Io_Mutex_State))
  | br2 (v : Io_Mutex_State)
  | br13
  | br26 (v : Io_Mutex_State)
  | br24
  | br22
  | rep23

def Io_Mutex_lockUncancelable.again23 : Io_Mutex_lockUncancelableExit → Bool
  | .rep23 => true
  | _ => false

def Io_Mutex_lockUncancelable.loop23 (p0 : Zig.Ptr) (p1 : Io) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i25 ← pure p0
    match ← ((do
      let i27 ← pure i25
      let i28 ← Zig.atomicRmwAsC Zig.RmwOp.xchg Zig.AtomicOrder.acquire 4 i27 Io_Mutex_State.contended
      pure (.br26 i28)) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
    | .br26 v26 => (do
      let i30 ← pure (v26 != Io_Mutex_State.unlocked)
      if i30 then (do
        let i32 ← pure p0
        let i33 ← pure i32
        let i34 ← pure (i33)
        let _i35 ← Zig.callC (Io_futexWaitUncancelable__anon_66142888cd0b p1 i34 Io_Mutex_State.contended)
        pure .br24)
      else (do
        pure .br22))
    | e => pure e) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
  | .br24 => (do
    pure .rep23)
  | e => pure e

def Io_Mutex_lockUncancelable (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i3 ← pure p0
      match ← ((do
        let i5 ← pure i3
        let i6 ← Zig.cmpxchgAsC Zig.AtomicOrder.acquire Zig.AtomicOrder.relaxed 4 i5 Io_Mutex_State.unlocked Io_Mutex_State.locked_once
        pure (.br4 i6)) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
      | .br4 v4 => (do
        let i8 ← pure ((v4).isSome)
        if i8 then (do
          let i10 ← Zig.optPayload v4
          pure (.br2 i10))
        else (do
          pure .ret))
      | e => pure e) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
    | .br2 v2 => (do
      match ← ((do
        let i14 ← pure (v2 == Io_Mutex_State.contended)
        if i14 then (do
          let i16 ← pure p0
          let i17 ← pure i16
          let i18 ← pure (i17)
          let _i19 ← Zig.callC (Io_futexWaitUncancelable__anon_66142888cd0b p1 i18 Io_Mutex_State.contended)
          pure .br13)
        else (do
          pure .br13)) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
      | .br13 => (do
        match ← ((do
          Zig.loop (Io_Mutex_lockUncancelable.loop23 p0 p1) Io_Mutex_lockUncancelable.again23) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
        | .br22 => (do
          pure .ret)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit).run' (default : Io_Mutex_lockUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Mutex_lockUncancelable.loop23 Io_Mutex_lockUncancelable

structure Io_Condition_waitTimeoutLocals where
  epoch : BitVec 32
  prev_state : Io_Condition_State
  deriving Inhabited

inductive Io_Condition_waitTimeoutExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br8 (v : BitVec 32)
  | br15 (v : Io_Condition_State)
  | br13
  | br33 (v : BitVec 32)
  | br44 (v : Io_Condition_State)
  | br66 (v : Option (Io_Condition_State))
  | br56 (v : Io_Condition_State)
  | br51
  | br49
  | br38
  | br89
  | br95
  | br25
  | rep50
  | rep24

def Io_Condition_waitTimeout.again50 : Io_Condition_waitTimeoutExit → Bool
  | .rep50 => true
  | _ => false

def Io_Condition_waitTimeout.again24 : Io_Condition_waitTimeoutExit → Bool
  | .rep24 => true
  | _ => false

def Io_Condition_waitTimeout.loop50 [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Io) (p2 : Zig.Ptr) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i53 ← pure (((← get).prev_state).signals)
    let i54 ← pure (Zig.gt false i53 (0 : BitVec 16))
    if i54 then (do
      match ← ((do
        let i57 ← pure p0
        let i58 ← pure ((← get).prev_state)
        let i60 ← pure (((← get).prev_state).waiters)
        let i61 ← Zig.sub false i60 (1 : BitVec 16)
        let i63 ← pure (((← get).prev_state).signals)
        let i64 ← Zig.sub false i63 (1 : BitVec 16)
        let i65 ← pure { waiters := i61, signals := i64 : Io_Condition_State }
        match ← ((do
          let i67 ← pure i57
          let i68 ← Zig.cmpxchgWeakAsC Zig.AtomicOrder.acquire Zig.AtomicOrder.relaxed 4 i67 i58 i65
          pure (.br66 i68)) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
        | .br66 v66 => (do
          let i70 ← pure ((v66).isSome)
          if i70 then (do
            let i72 ← Zig.optPayload v66
            pure (.br56 i72))
          else (do
            let _i74 ← Zig.callC (Io_Mutex_lockUncancelable p2 p1)
            pure (.ret (.ok () : Except Zig.ErrName (Unit)))))
        | e => pure e) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
      | .br56 v56 => (do
        let _i76 ← modify (fun s => { s with prev_state := v56 })
        pure .br51)
      | e => pure e)
    else (do
      pure .br49)) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
  | .br51 => (do
    pure .rep50)
  | e => pure e

def Io_Condition_waitTimeout.loop24 [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Io) (p2 : Zig.Ptr) (i4 : Io_Timeout) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i26 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let i27 ← pure i26
    let i28 ← pure (i27)
    let i29 ← pure ((← get).epoch)
    let i30 ← Zig.callC (Io_futexWaitTimeout__anon_e7b2900e549d p1 i28 i29 i4)
    let i31 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let i32 ← pure (i31)
    match ← ((do
      let i34 ← pure i32
      let i35 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i34
      pure (.br33 i35)) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
    | .br33 v33 => (do
      let _i37 ← modify (fun s => { s with epoch := v33 })
      match ← ((do
        let i39 ← pure (Zig.isNonErr i30)
        if i39 then (do
          let i42 ← pure p0
          let i43 ← pure (i42)
          match ← ((do
            let i45 ← pure i43
            let i46 ← Zig.atomicLoadAsC (Io_Condition_State) Zig.AtomicOrder.relaxed 4 i45
            pure (.br44 i46)) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
          | .br44 v44 => (do
            let _i48 ← modify (fun s => { s with prev_state := v44 })
            match ← ((do
              Zig.loop (Io_Condition_waitTimeout.loop50 p0 p1 p2) Io_Condition_waitTimeout.again50) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
            | .br49 => (do
              pure .br38)
            | e => pure e)
          | e => pure e)
        else (do
          let _i81 ← Zig.callRC (Zig.unwrapErr i30)
          let i82 ← Zig.callRC (Zig.unwrapErr i30)
          let _i83 ← Zig.callC (Io_Condition_deregister p0 p1)
          let _i84 ← Zig.callC (Io_Mutex_lockUncancelable p2 p1)
          let i85 ← pure (i82)
          let i86 ← pure ((.error i85) : Except Zig.ErrName (Unit))
          pure (.ret i86))) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
      | .br38 => (do
        let i88 ← pure (Io_Timeout.tag i4)
        match ← ((do
          match i88 with
          | .none => (do
            pure .br89)
          | .deadline => (do
            let i94 ← Zig.callRC (Io_Timeout.get_deadline i4)
            match ← ((do
              let i96 ← Zig.callC (Io_Clock_Timestamp_untilNow i94 p1)
              let i97 ← pure ((i96).raw)
              let i98 ← pure ((i97).nanoseconds)
              let i99 ← pure (Zig.ge true i98 (0 : BitVec 96))
              if i99 then (do
                let _i101 ← Zig.callC (Io_Condition_deregister p0 p1)
                let _i102 ← Zig.callC (Io_Mutex_lockUncancelable p2 p1)
                pure (.ret (.error "Timeout" : Except Zig.ErrName (Unit))))
              else (do
                pure .br95)) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
            | .br95 => (do
              pure .br89)
            | e => pure e)
          | .duration => (do
            throw (.site Io_Condition_waitTimeoutLocals 106 .unreachable))) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
        | .br89 => (do
          pure .br25)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
  | .br25 => (do
    pure .rep24)
  | e => pure e

def Io_Condition_waitTimeout [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Io) (p2 : Zig.Ptr) (p3 : Io_Timeout) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i4 ← Zig.callC (Io_Timeout_toDeadline p3 p1)
    let i6 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let i7 ← pure (i6)
    match ← ((do
      let i9 ← pure i7
      let i10 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i9
      pure (.br8 i10)) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
    | .br8 v8 => (do
      let _i12 ← modify (fun s => { s with epoch := v8 })
      match ← ((do
        let i14 ← pure p0
        match ← ((do
          let i16 ← pure i14
          let i17 ← Zig.atomicRmwAsC Zig.RmwOp.add Zig.AtomicOrder.relaxed 4 i16 (Zig.Packed.ofBits (1 : BitVec 32) : Io_Condition_State)
          pure (.br15 i17)) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
        | .br15 v15 => (do
          let i19 ← pure ((v15).waiters)
          let i20 ← pure (Zig.lt false i19 (65535 : BitVec 16))
          let _i21 ← Zig.callRC (debug_assert i20)
          pure .br13)
        | e => pure e) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
      | .br13 => (do
        let _i23 ← Zig.callC (Io_Mutex_unlock p2 p1)
        Zig.loop (Io_Condition_waitTimeout.loop24 p0 p1 p2 i4) Io_Condition_waitTimeout.again24)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit).run' (default : Io_Condition_waitTimeoutLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Condition_waitTimeout.loop50 Io_Condition_waitTimeout.loop24 Io_Condition_waitTimeout

structure Io_Condition_waitLocals where
  deriving Inhabited

inductive Io_Condition_waitExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br5

def Io_Condition_wait [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Io) (p2 : Zig.Ptr) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i3 ← Zig.callC (Io_Condition_waitTimeout p0 p1 p2 Io_Timeout.none)
    let i4 ← pure (Zig.isNonErr i3)
    match ← ((do
      if i4 then (do
        pure .br5)
      else (do
        let i8 ← Zig.callRC (Zig.unwrapErr i3)
        if i8 == "Timeout" then (do
          let _i12 ← pure (i8)
          throw (.site Io_Condition_waitLocals 13 .panic))
        else (do
          if i8 == "Canceled" then (do
            pure (.ret (.error "Canceled" : Except Zig.ErrName (Unit))))
          else (do
            throw (.site Io_Condition_waitLocals 10 .panic))))) : Zig.CM Tgt Io_Condition_waitLocals Io_Condition_waitExit) with
    | .br5 => (do
      pure (.ret (.ok () : Except Zig.ErrName (Unit))))
    | e => pure e) : Zig.CM Tgt Io_Condition_waitLocals Io_Condition_waitExit).run' (default : Io_Condition_waitLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Condition_wait

structure Io_futexWaitUncancelable__anon_71adb1d04dcdLocals where
  deriving Inhabited

inductive Io_futexWaitUncancelable__anon_71adb1d04dcdExit where
  | ret

def Io_futexWaitUncancelable__anon_71adb1d04dcd (p0 : Io) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure (p2)
    let i4 ← pure ((p0).vtable)
    let i5 ← Zig.callMC (Zig.ptrProject i4 (·.add 104))
    let i6 ← Zig.load (Zig.Ptr) 8 i5
    let i7 ← pure ((p0).userdata)
    let i8 ← pure (p1)
    let _i9 ← (if i6 == (⟨some 14, 0⟩ : Zig.Ptr) then Zig.callC (Io_Threaded_futexWaitUncancelable i7 i8 i3) else if i6 == (⟨some 15, 0⟩ : Zig.Ptr) then Zig.callC (Io_Threaded_futexWake i7 i8 i3) else throw .illegal)
    pure .ret) : Zig.CM Tgt Io_futexWaitUncancelable__anon_71adb1d04dcdLocals Io_futexWaitUncancelable__anon_71adb1d04dcdExit).run' (default : Io_futexWaitUncancelable__anon_71adb1d04dcdLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_futexWaitUncancelable__anon_71adb1d04dcd

structure Io_Condition_waitUncancelableLocals where
  epoch : BitVec 32
  prev_state : Io_Condition_State
  deriving Inhabited

inductive Io_Condition_waitUncancelableExit where
  | ret
  | br6 (v : BitVec 32)
  | br13 (v : Io_Condition_State)
  | br11
  | br30 (v : BitVec 32)
  | br39 (v : Io_Condition_State)
  | br61 (v : Option (Io_Condition_State))
  | br51 (v : Io_Condition_State)
  | br46
  | br44
  | br35
  | rep45
  | rep22

def Io_Condition_waitUncancelable.again45 : Io_Condition_waitUncancelableExit → Bool
  | .rep45 => true
  | _ => false

def Io_Condition_waitUncancelable.again22 : Io_Condition_waitUncancelableExit → Bool
  | .rep22 => true
  | _ => false

def Io_Condition_waitUncancelable.loop45 (p0 : Zig.Ptr) (p1 : Io) (p2 : Zig.Ptr) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i48 ← pure (((← get).prev_state).signals)
    let i49 ← pure (Zig.gt false i48 (0 : BitVec 16))
    if i49 then (do
      match ← ((do
        let i52 ← pure p0
        let i53 ← pure ((← get).prev_state)
        let i55 ← pure (((← get).prev_state).waiters)
        let i56 ← Zig.sub false i55 (1 : BitVec 16)
        let i58 ← pure (((← get).prev_state).signals)
        let i59 ← Zig.sub false i58 (1 : BitVec 16)
        let i60 ← pure { waiters := i56, signals := i59 : Io_Condition_State }
        match ← ((do
          let i62 ← pure i52
          let i63 ← Zig.cmpxchgWeakAsC Zig.AtomicOrder.acquire Zig.AtomicOrder.relaxed 4 i62 i53 i60
          pure (.br61 i63)) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
        | .br61 v61 => (do
          let i65 ← pure ((v61).isSome)
          if i65 then (do
            let i67 ← Zig.optPayload v61
            pure (.br51 i67))
          else (do
            let _i69 ← Zig.callC (Io_Mutex_lockUncancelable p2 p1)
            pure .ret))
        | e => pure e) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
      | .br51 v51 => (do
        let _i71 ← modify (fun s => { s with prev_state := v51 })
        pure .br46)
      | e => pure e)
    else (do
      pure .br44)) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
  | .br46 => (do
    pure .rep45)
  | e => pure e

def Io_Condition_waitUncancelable.loop22 (p0 : Zig.Ptr) (p1 : Io) (p2 : Zig.Ptr) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit := do
  Zig.callMC Zig.tick
  let i23 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
  let i24 ← pure i23
  let i25 ← pure (i24)
  let i26 ← pure ((← get).epoch)
  let _i27 ← Zig.callC (Io_futexWaitUncancelable__anon_71adb1d04dcd p1 i25 i26)
  let i28 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
  let i29 ← pure (i28)
  match ← ((do
    let i31 ← pure i29
    let i32 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i31
    pure (.br30 i32)) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
  | .br30 v30 => (do
    let _i34 ← modify (fun s => { s with epoch := v30 })
    match ← ((do
      let i37 ← pure p0
      let i38 ← pure (i37)
      match ← ((do
        let i40 ← pure i38
        let i41 ← Zig.atomicLoadAsC (Io_Condition_State) Zig.AtomicOrder.relaxed 4 i40
        pure (.br39 i41)) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
      | .br39 v39 => (do
        let _i43 ← modify (fun s => { s with prev_state := v39 })
        match ← ((do
          Zig.loop (Io_Condition_waitUncancelable.loop45 p0 p1 p2) Io_Condition_waitUncancelable.again45) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
        | .br44 => (do
          pure .br35)
        | e => pure e)
      | e => pure e) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
    | .br35 => (do
      pure .rep22)
    | e => pure e)
  | e => pure e

def Io_Condition_waitUncancelable (p0 : Zig.Ptr) (p1 : Io) (p2 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i4 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let i5 ← pure (i4)
    match ← ((do
      let i7 ← pure i5
      let i8 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i7
      pure (.br6 i8)) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
    | .br6 v6 => (do
      let _i10 ← modify (fun s => { s with epoch := v6 })
      match ← ((do
        let i12 ← pure p0
        match ← ((do
          let i14 ← pure i12
          let i15 ← Zig.atomicRmwAsC Zig.RmwOp.add Zig.AtomicOrder.relaxed 4 i14 (Zig.Packed.ofBits (1 : BitVec 32) : Io_Condition_State)
          pure (.br13 i15)) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
        | .br13 v13 => (do
          let i17 ← pure ((v13).waiters)
          let i18 ← pure (Zig.lt false i17 (65535 : BitVec 16))
          let _i19 ← Zig.callRC (debug_assert i18)
          pure .br11)
        | e => pure e) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
      | .br11 => (do
        let _i21 ← Zig.callC (Io_Mutex_unlock p2 p1)
        Zig.loop (Io_Condition_waitUncancelable.loop22 p0 p1 p2) Io_Condition_waitUncancelable.again22)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit).run' (default : Io_Condition_waitUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Condition_waitUncancelable.loop45 Io_Condition_waitUncancelable.loop22 Io_Condition_waitUncancelable

structure Io_Event_isSetLocals where
  deriving Inhabited

inductive Io_Event_isSetExit where
  | ret (v : Bool)
  | br2 (v : Bool)

def Io_Event_isSet (p0 : Zig.Ptr) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    let i1 ← Zig.atomicLoadAsC (Io_Event) Zig.AtomicOrder.acquire 4 p0
    match ← ((do
      match i1 with
      | .is_set => (do
        pure (.br2 true))
      | .unset | .waiting => (do
        pure (.br2 false))) : Zig.CM Tgt Io_Event_isSetLocals Io_Event_isSetExit) with
    | .br2 v2 => (do
      pure (.ret v2))
    | e => pure e) : Zig.CM Tgt Io_Event_isSetLocals Io_Event_isSetExit).run' (default : Io_Event_isSetLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Event_isSet

structure Io_Event_resetLocals where
  deriving Inhabited

inductive Io_Event_resetExit where
  | ret

def Io_Event_reset (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i1 ← Zig.atomicStoreAsC Zig.AtomicOrder.relaxed 4 p0 Io_Event.unset
    pure .ret) : Zig.CM Tgt Io_Event_resetLocals Io_Event_resetExit).run' (default : Io_Event_resetLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_Event_reset

structure Io_futexWake__anon_4452949d4fe3Locals where
  deriving Inhabited

inductive Io_futexWake__anon_4452949d4fe3Exit where
  | ret
  | br3

def Io_futexWake__anon_4452949d4fe3 (p0 : Io) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p2 == (0 : BitVec 32))
      if i4 then (do
        pure .ret)
      else (do
        pure .br3)) : Zig.CM Tgt Io_futexWake__anon_4452949d4fe3Locals Io_futexWake__anon_4452949d4fe3Exit) with
    | .br3 => (do
      let i8 ← pure ((p0).vtable)
      let i9 ← Zig.callMC (Zig.ptrProject i8 (·.add 112))
      let i10 ← Zig.load (Zig.Ptr) 8 i9
      let i11 ← pure ((p0).userdata)
      let i12 ← pure (p1)
      let _i13 ← (if i10 == (⟨some 14, 0⟩ : Zig.Ptr) then Zig.callC (Io_Threaded_futexWaitUncancelable i11 i12 p2) else if i10 == (⟨some 15, 0⟩ : Zig.Ptr) then Zig.callC (Io_Threaded_futexWake i11 i12 p2) else throw .illegal)
      pure .ret)
    | e => pure e) : Zig.CM Tgt Io_futexWake__anon_4452949d4fe3Locals Io_futexWake__anon_4452949d4fe3Exit).run' (default : Io_futexWake__anon_4452949d4fe3Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_futexWake__anon_4452949d4fe3

structure Io_Event_setLocals where
  deriving Inhabited

inductive Io_Event_setExit where
  | ret
  | br3

def Io_Event_set (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.atomicRmwAsC Zig.RmwOp.xchg Zig.AtomicOrder.release 4 p0 Io_Event.is_set
    match ← ((do
      match i2 with
      | .waiting => (do
        let i7 ← pure (p0)
        let _i8 ← Zig.callC (Io_futexWake__anon_4452949d4fe3 p1 i7 (4294967295 : BitVec 32))
        pure .br3)
      | .unset | .is_set => (do
        pure .br3)) : Zig.CM Tgt Io_Event_setLocals Io_Event_setExit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt Io_Event_setLocals Io_Event_setExit).run' (default : Io_Event_setLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Event_set

structure Io_futexWaitTimeout__anon_789ef504e0d5Locals where
  deriving Inhabited

inductive Io_futexWaitTimeout__anon_789ef504e0d5Exit where
  | ret (v : Except Zig.ErrName (Unit))

def Io_futexWaitTimeout__anon_789ef504e0d5 [Zig.Os.HasEnv] (p0 : Io) (p1 : Zig.Ptr) (p2 : Io_Event) (p3 : Io_Timeout) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i4 ← pure (Io_Event.toBits p2)
    let i5 ← pure (i4)
    let i6 ← pure ((p0).vtable)
    let i7 ← Zig.callMC (Zig.ptrProject i6 (·.add 96))
    let i8 ← Zig.load (Zig.Ptr) 8 i7
    let i9 ← pure ((p0).userdata)
    let i10 ← pure (p1)
    let i11 ← (if i8 == (⟨some 13, 0⟩ : Zig.Ptr) then Zig.callC (Io_Threaded_futexWait i9 i10 i5 p3) else throw .illegal)
    pure (.ret i11)) : Zig.CM Tgt Io_futexWaitTimeout__anon_789ef504e0d5Locals Io_futexWaitTimeout__anon_789ef504e0d5Exit).run' (default : Io_futexWaitTimeout__anon_789ef504e0d5Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_futexWaitTimeout__anon_789ef504e0d5

structure Io_futexWait__anon_7262b9431169Locals where
  deriving Inhabited

inductive Io_futexWait__anon_7262b9431169Exit where
  | ret (v : Except Zig.ErrName (Unit))

def Io_futexWait__anon_7262b9431169 [Zig.Os.HasEnv] (p0 : Io) (p1 : Zig.Ptr) (p2 : Io_Event) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i3 ← Zig.callC (Io_futexWaitTimeout__anon_789ef504e0d5 p0 p1 p2 Io_Timeout.none)
    pure (.ret i3)) : Zig.CM Tgt Io_futexWait__anon_7262b9431169Locals Io_futexWait__anon_7262b9431169Exit).run' (default : Io_futexWait__anon_7262b9431169Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_futexWait__anon_7262b9431169

structure Io_Event_waitLocals where
  deriving Inhabited

inductive Io_Event_waitExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br7
  | br2
  | br18
  | rep17

def Io_Event_wait.again17 : Io_Event_waitExit → Bool
  | .rep17 => true
  | _ => false

def Io_Event_wait.loop17 [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Io) : Zig.CM Tgt Io_Event_waitLocals Io_Event_waitExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i19 ← pure (p0)
    let i20 ← Zig.callC (Io_futexWait__anon_7262b9431169 p1 i19 Io_Event.waiting)
    match i20 with
    | .error _ => (do
      let i22 ← Zig.callRC (Zig.unwrapErr i20)
      let i23 ← pure ((.error i22) : Except Zig.ErrName (Unit))
      pure (.ret i23))
    | .ok _v21 => (do
      let i25 ← pure (p0)
      let i26 ← Zig.atomicLoadAsC (Io_Event) Zig.AtomicOrder.acquire 4 i25
      match i26 with
      | .unset => (do
        throw (.site Io_Event_waitLocals 30 .unreachable))
      | .waiting => (do
        pure .br18)
      | .is_set => (do
        pure (.ret (.ok () : Except Zig.ErrName (Unit)))))) : Zig.CM Tgt Io_Event_waitLocals Io_Event_waitExit) with
  | .br18 => (do
    pure .rep17)
  | e => pure e

def Io_Event_wait [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    match ← ((do
      let i3 ← Zig.cmpxchgAsC Zig.AtomicOrder.acquire Zig.AtomicOrder.acquire 4 p0 Io_Event.unset Io_Event.waiting
      let i4 ← pure ((i3).isSome)
      if i4 then (do
        let i6 ← Zig.optPayload i3
        match ← ((do
          match i6 with
          | .unset => (do
            throw (.site Io_Event_waitLocals 11 .unreachable))
          | .waiting => (do
            pure .br7)
          | .is_set => (do
            pure (.ret (.ok () : Except Zig.ErrName (Unit))))) : Zig.CM Tgt Io_Event_waitLocals Io_Event_waitExit) with
        | .br7 => (do
          pure .br2)
        | e => pure e)
      else (do
        pure .br2)) : Zig.CM Tgt Io_Event_waitLocals Io_Event_waitExit) with
    | .br2 => (do
      Zig.loop (Io_Event_wait.loop17 p0 p1) Io_Event_wait.again17)
    | e => pure e) : Zig.CM Tgt Io_Event_waitLocals Io_Event_waitExit).run' (default : Io_Event_waitLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Event_wait.loop17 Io_Event_wait

structure Io_Event_waitTimeoutLocals where
  deriving Inhabited

inductive Io_Event_waitTimeoutExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br8
  | br3
  | br36 (v : Io_Clock_Duration)
  | br20
  | br43
  | br30
  | rep19

def Io_Event_waitTimeout.again19 : Io_Event_waitTimeoutExit → Bool
  | .rep19 => true
  | _ => false

def Io_Event_waitTimeout.loop19 [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Io) (p2 : Io_Timeout) (i18 : Io_Timeout) : Zig.CM Tgt Io_Event_waitTimeoutLocals Io_Event_waitTimeoutExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i21 ← pure (p0)
    let i22 ← Zig.callC (Io_futexWaitTimeout__anon_789ef504e0d5 p1 i21 Io_Event.waiting p2)
    match i22 with
    | .error _ => (do
      let i24 ← Zig.callRC (Zig.unwrapErr i22)
      let i25 ← pure (i24)
      let i26 ← pure ((.error i25) : Except Zig.ErrName (Unit))
      pure (.ret i26))
    | .ok _v23 => (do
      let i28 ← pure (p0)
      let i29 ← Zig.atomicLoadAsC (Io_Event) Zig.AtomicOrder.acquire 4 i28
      match ← ((do
        match i29 with
        | .unset => (do
          throw (.site Io_Event_waitTimeoutLocals 34 .unreachable))
        | .waiting => (do
          match ← ((do
            let i37 ← Zig.callC (Io_Timeout_toDurationFromNow i18 p1)
            let i38 ← pure ((i37).isSome)
            if i38 then (do
              let i40 ← Zig.optPayload i37
              pure (.br36 i40))
            else (do
              pure .br20)) : Zig.CM Tgt Io_Event_waitTimeoutLocals Io_Event_waitTimeoutExit) with
          | .br36 v36 => (do
            match ← ((do
              let i44 ← pure ((v36).raw)
              let i45 ← pure ((i44).nanoseconds)
              let i46 ← pure (Zig.le true i45 (0 : BitVec 96))
              if i46 then (do
                pure (.ret (.error "Timeout" : Except Zig.ErrName (Unit))))
              else (do
                pure .br43)) : Zig.CM Tgt Io_Event_waitTimeoutLocals Io_Event_waitTimeoutExit) with
            | .br43 => (do
              pure .br30)
            | e => pure e)
          | e => pure e)
        | .is_set => (do
          pure (.ret (.ok () : Except Zig.ErrName (Unit))))) : Zig.CM Tgt Io_Event_waitTimeoutLocals Io_Event_waitTimeoutExit) with
      | .br30 => (do
        pure .br20)
      | e => pure e)) : Zig.CM Tgt Io_Event_waitTimeoutLocals Io_Event_waitTimeoutExit) with
  | .br20 => (do
    pure .rep19)
  | e => pure e

def Io_Event_waitTimeout [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Io) (p2 : Io_Timeout) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.cmpxchgAsC Zig.AtomicOrder.acquire Zig.AtomicOrder.acquire 4 p0 Io_Event.unset Io_Event.waiting
      let i5 ← pure ((i4).isSome)
      if i5 then (do
        let i7 ← Zig.optPayload i4
        match ← ((do
          match i7 with
          | .unset => (do
            throw (.site Io_Event_waitTimeoutLocals 12 .unreachable))
          | .waiting => (do
            pure .br8)
          | .is_set => (do
            pure (.ret (.ok () : Except Zig.ErrName (Unit))))) : Zig.CM Tgt Io_Event_waitTimeoutLocals Io_Event_waitTimeoutExit) with
        | .br8 => (do
          pure .br3)
        | e => pure e)
      else (do
        pure .br3)) : Zig.CM Tgt Io_Event_waitTimeoutLocals Io_Event_waitTimeoutExit) with
    | .br3 => (do
      let i18 ← Zig.callC (Io_Timeout_toDeadline p2 p1)
      Zig.loop (Io_Event_waitTimeout.loop19 p0 p1 p2 i18) Io_Event_waitTimeout.again19)
    | e => pure e) : Zig.CM Tgt Io_Event_waitTimeoutLocals Io_Event_waitTimeoutExit).run' (default : Io_Event_waitTimeoutLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Event_waitTimeout.loop19 Io_Event_waitTimeout

structure Io_futexWaitUncancelable__anon_db8d73c2f746Locals where
  deriving Inhabited

inductive Io_futexWaitUncancelable__anon_db8d73c2f746Exit where
  | ret

def Io_futexWaitUncancelable__anon_db8d73c2f746 (p0 : Io) (p1 : Zig.Ptr) (p2 : Io_Event) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure (Io_Event.toBits p2)
    let i4 ← pure (i3)
    let i5 ← pure ((p0).vtable)
    let i6 ← Zig.callMC (Zig.ptrProject i5 (·.add 104))
    let i7 ← Zig.load (Zig.Ptr) 8 i6
    let i8 ← pure ((p0).userdata)
    let i9 ← pure (p1)
    let _i10 ← (if i7 == (⟨some 14, 0⟩ : Zig.Ptr) then Zig.callC (Io_Threaded_futexWaitUncancelable i8 i9 i4) else if i7 == (⟨some 15, 0⟩ : Zig.Ptr) then Zig.callC (Io_Threaded_futexWake i8 i9 i4) else throw .illegal)
    pure .ret) : Zig.CM Tgt Io_futexWaitUncancelable__anon_db8d73c2f746Locals Io_futexWaitUncancelable__anon_db8d73c2f746Exit).run' (default : Io_futexWaitUncancelable__anon_db8d73c2f746Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_futexWaitUncancelable__anon_db8d73c2f746

structure Io_Event_waitUncancelableLocals where
  deriving Inhabited

inductive Io_Event_waitUncancelableExit where
  | ret
  | br7
  | br2
  | br18
  | rep17

def Io_Event_waitUncancelable.again17 : Io_Event_waitUncancelableExit → Bool
  | .rep17 => true
  | _ => false

def Io_Event_waitUncancelable.loop17 (p0 : Zig.Ptr) (p1 : Io) : Zig.CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i19 ← pure (p0)
    let _i20 ← Zig.callC (Io_futexWaitUncancelable__anon_db8d73c2f746 p1 i19 Io_Event.waiting)
    let i21 ← pure (p0)
    let i22 ← Zig.atomicLoadAsC (Io_Event) Zig.AtomicOrder.acquire 4 i21
    match i22 with
    | .unset => (do
      throw (.site Io_Event_waitUncancelableLocals 26 .unreachable))
    | .waiting => (do
      pure .br18)
    | .is_set => (do
      pure .ret)) : Zig.CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit) with
  | .br18 => (do
    pure .rep17)
  | e => pure e

def Io_Event_waitUncancelable (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i3 ← Zig.cmpxchgAsC Zig.AtomicOrder.acquire Zig.AtomicOrder.acquire 4 p0 Io_Event.unset Io_Event.waiting
      let i4 ← pure ((i3).isSome)
      if i4 then (do
        let i6 ← Zig.optPayload i3
        match ← ((do
          match i6 with
          | .unset => (do
            throw (.site Io_Event_waitUncancelableLocals 11 .unreachable))
          | .waiting => (do
            pure .br7)
          | .is_set => (do
            pure .ret)) : Zig.CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit) with
        | .br7 => (do
          pure .br2)
        | e => pure e)
      else (do
        pure .br2)) : Zig.CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit) with
    | .br2 => (do
      Zig.loop (Io_Event_waitUncancelable.loop17 p0 p1) Io_Event_waitUncancelable.again17)
    | e => pure e) : Zig.CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit).run' (default : Io_Event_waitUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Event_waitUncancelable.loop17 Io_Event_waitUncancelable

structure iothreaded_addLocals where
  deriving Inhabited

inductive iothreaded_addExit where
  | ret

def iothreaded_add (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let _i3 ← Zig.callC (Io_Mutex_lockUncancelable i2 p1)
    let i4 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
    let i5 ← Zig.load (BitVec 32) 4 i4
    let i6 ← Zig.add false i5 (3 : BitVec 32)
    let _i7 ← Zig.store (α := BitVec 32) 4 i4 i6
    let i8 ← pure p0
    let _i9 ← Zig.callC (Io_Mutex_unlock i8 p1)
    let i10 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let _i11 ← Zig.callC (Io_Event_set i10 p1)
    pure .ret) : Zig.CM Tgt iothreaded_addLocals iothreaded_addExit).run' (default : iothreaded_addLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] iothreaded_add

structure iothreaded_producerLocals where
  deriving Inhabited

inductive iothreaded_producerExit where
  | ret
  | br11

def iothreaded_producer (p0 : Zig.Ptr) (p1 : Io) (p2 : Bool) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let _i4 ← Zig.callC (Io_Mutex_lockUncancelable i3 p1)
    let i5 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let _i6 ← Zig.store (α := BitVec 32) 4 i5 (7 : BitVec 32)
    let i7 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
    let _i8 ← Zig.store (α := Bool) 1 i7 true
    let i9 ← pure p0
    let _i10 ← Zig.callC (Io_Mutex_unlock i9 p1)
    match ← ((do
      if p2 then (do
        let i13 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
        let _i14 ← Zig.callC (Io_Condition_broadcast i13 p1)
        pure .br11)
      else (do
        let i16 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
        let _i17 ← Zig.callC (Io_Condition_signal i16 p1)
        pure .br11)) : Zig.CM Tgt iothreaded_producerLocals iothreaded_producerExit) with
    | .br11 => (do
      let i19 ← Zig.callMC (Zig.ptrProject p0 (·.add 12))
      let _i20 ← Zig.callC (Io_Event_set i19 p1)
      pure .ret)
    | e => pure e) : Zig.CM Tgt iothreaded_producerLocals iothreaded_producerExit).run' (default : iothreaded_producerLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] iothreaded_producer

structure iothreaded_receiveLocals where
  deriving Inhabited

inductive iothreaded_receiveExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br6
  | br4
  | rep5

def iothreaded_receive.again5 : iothreaded_receiveExit → Bool
  | .rep5 => true
  | _ => false

def iothreaded_receive.loop5 [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Io) : Zig.CM Tgt iothreaded_receiveLocals iothreaded_receiveExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i7 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
    let i8 ← Zig.load (Bool) 1 i7
    let i9 ← pure (!i8)
    if i9 then (do
      let i11 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
      let i12 ← pure p0
      let i13 ← Zig.callC (Io_Condition_wait i11 p1 i12)
      match i13 with
      | .error _ => (do
        let i15 ← Zig.callRC (Zig.unwrapErr i13)
        let i16 ← pure p0
        let _i17 ← Zig.callC (Io_Mutex_unlock i16 p1)
        let i18 ← pure ((.error i15) : Except Zig.ErrName (BitVec 32))
        pure (.ret i18))
      | .ok _v14 => (do
        pure .br6))
    else (do
      pure .br4)) : Zig.CM Tgt iothreaded_receiveLocals iothreaded_receiveExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def iothreaded_receive [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let i2 ← pure p0
    let _i3 ← Zig.callC (Io_Mutex_lockUncancelable i2 p1)
    match ← ((do
      Zig.loop (iothreaded_receive.loop5 p0 p1) iothreaded_receive.again5) : Zig.CM Tgt iothreaded_receiveLocals iothreaded_receiveExit) with
    | .br4 => (do
      let i23 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i24 ← Zig.load (BitVec 32) 4 i23
      let i25 ← pure p0
      let _i26 ← Zig.callC (Io_Mutex_unlock i25 p1)
      let i27 ← pure ((.ok i24) : Except Zig.ErrName (BitVec 32))
      pure (.ret i27))
    | e => pure e) : Zig.CM Tgt iothreaded_receiveLocals iothreaded_receiveExit).run' (default : iothreaded_receiveLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] iothreaded_receive.loop5 iothreaded_receive

structure iothreaded_receiveUncancelableLocals where
  deriving Inhabited

inductive iothreaded_receiveUncancelableExit where
  | ret (v : BitVec 32)
  | br6
  | br4
  | rep5

def iothreaded_receiveUncancelable.again5 : iothreaded_receiveUncancelableExit → Bool
  | .rep5 => true
  | _ => false

def iothreaded_receiveUncancelable.loop5 (p0 : Zig.Ptr) (p1 : Io) : Zig.CM Tgt iothreaded_receiveUncancelableLocals iothreaded_receiveUncancelableExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i7 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
    let i8 ← Zig.load (Bool) 1 i7
    let i9 ← pure (!i8)
    if i9 then (do
      let i11 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
      let i12 ← pure p0
      let _i13 ← Zig.callC (Io_Condition_waitUncancelable i11 p1 i12)
      pure .br6)
    else (do
      pure .br4)) : Zig.CM Tgt iothreaded_receiveUncancelableLocals iothreaded_receiveUncancelableExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def iothreaded_receiveUncancelable (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let i2 ← pure p0
    let _i3 ← Zig.callC (Io_Mutex_lockUncancelable i2 p1)
    match ← ((do
      Zig.loop (iothreaded_receiveUncancelable.loop5 p0 p1) iothreaded_receiveUncancelable.again5) : Zig.CM Tgt iothreaded_receiveUncancelableLocals iothreaded_receiveUncancelableExit) with
    | .br4 => (do
      let i17 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i18 ← Zig.load (BitVec 32) 4 i17
      let i19 ← pure p0
      let _i20 ← Zig.callC (Io_Mutex_unlock i19 p1)
      pure (.ret i18))
    | e => pure e) : Zig.CM Tgt iothreaded_receiveUncancelableLocals iothreaded_receiveUncancelableExit).run' (default : iothreaded_receiveUncancelableLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] iothreaded_receiveUncancelable.loop5 iothreaded_receiveUncancelable

structure iothreaded_handoffLocals where
  b : Zig.Ptr
  deriving Inhabited

inductive iothreaded_handoffExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br11 (v : BitVec 32)

def iothreaded_handoff [Zig.Os.HasEnv] (p0 : Io) (p1 : Bool) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s2 ← Zig.allocStack 24 4
  let e ← ((do
    let i2 ← pure (← get).b
    let _i3 ← Zig.store (α := iothreaded_Parcel) 4 i2 ({ m := ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex), c := ({ state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } : atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Io_Condition), done := Io_Event.unset, v := (0 : BitVec 32), ready := false } : iothreaded_Parcel)
    let i4 ← pure (i2, p0, p1)
    let i5 ← Zig.spawnC (Tgt.iothreaded_producer i4)
    match i5 with
    | .error _ => (do
      let i7 ← Zig.callRC (Zig.unwrapErr i5)
      let i8 ← pure (i7)
      let i9 ← pure ((.error i8) : Except Zig.ErrName (BitVec 32))
      pure (.ret i9))
    | .ok v6 => (do
      match ← ((do
        let i12 ← Zig.callC (iothreaded_receive i2 p0)
        let i13 ← pure (Zig.isNonErr i12)
        if i13 then (do
          let i15 ← Zig.callRC (Zig.unwrapPayload i12)
          pure (.br11 i15))
        else (do
          let _i17 ← Zig.callRC (Zig.unwrapErr i12)
          let i18 ← Zig.callC (iothreaded_receiveUncancelable i2 p0)
          pure (.br11 i18))) : Zig.CM Tgt iothreaded_handoffLocals iothreaded_handoffExit) with
      | .br11 v11 => (do
        let i20 ← Zig.callMC (Zig.ptrProject i2 (·.add 12))
        let _i21 ← Zig.callC (Io_Event_waitUncancelable i20 p0)
        let _i22 ← Zig.joinC v6
        let i23 ← pure ((.ok v11) : Except Zig.ErrName (BitVec 32))
        pure (.ret i23))
      | e => pure e)) : Zig.CM Tgt iothreaded_handoffLocals iothreaded_handoffExit).run' { (default : iothreaded_handoffLocals) with b := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] iothreaded_handoff

structure iothreaded_receiveTimedLocals where
  deriving Inhabited

inductive iothreaded_receiveTimedExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br7
  | br5
  | rep6

def iothreaded_receiveTimed.again6 : iothreaded_receiveTimedExit → Bool
  | .rep6 => true
  | _ => false

def iothreaded_receiveTimed.loop6 [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Io) (p2 : Io_Timeout) : Zig.CM Tgt iothreaded_receiveTimedLocals iothreaded_receiveTimedExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i8 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
    let i9 ← Zig.load (Bool) 1 i8
    let i10 ← pure (!i9)
    if i10 then (do
      let i12 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
      let i13 ← pure p0
      let i14 ← Zig.callC (Io_Condition_waitTimeout i12 p1 i13 p2)
      match i14 with
      | .error _ => (do
        let i16 ← Zig.callRC (Zig.unwrapErr i14)
        let i17 ← pure p0
        let _i18 ← Zig.callC (Io_Mutex_unlock i17 p1)
        let i19 ← pure ((.error i16) : Except Zig.ErrName (BitVec 32))
        pure (.ret i19))
      | .ok _v15 => (do
        pure .br7))
    else (do
      pure .br5)) : Zig.CM Tgt iothreaded_receiveTimedLocals iothreaded_receiveTimedExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def iothreaded_receiveTimed [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Io) (p2 : Io_Timeout) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let i3 ← pure p0
    let _i4 ← Zig.callC (Io_Mutex_lockUncancelable i3 p1)
    match ← ((do
      Zig.loop (iothreaded_receiveTimed.loop6 p0 p1 p2) iothreaded_receiveTimed.again6) : Zig.CM Tgt iothreaded_receiveTimedLocals iothreaded_receiveTimedExit) with
    | .br5 => (do
      let i24 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i25 ← Zig.load (BitVec 32) 4 i24
      let i26 ← pure p0
      let _i27 ← Zig.callC (Io_Mutex_unlock i26 p1)
      let i28 ← pure ((.ok i25) : Except Zig.ErrName (BitVec 32))
      pure (.ret i28))
    | e => pure e) : Zig.CM Tgt iothreaded_receiveTimedLocals iothreaded_receiveTimedExit).run' (default : iothreaded_receiveTimedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] iothreaded_receiveTimed.loop6 iothreaded_receiveTimed

structure iothreaded_handoffTimedLocals where
  b : Zig.Ptr
  deriving Inhabited

inductive iothreaded_handoffTimedExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br12 (v : BitVec 32)

def iothreaded_handoffTimed [Zig.Os.HasEnv] (p0 : Io) (p1 : Bool) (p2 : Io_Timeout) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s3 ← Zig.allocStack 24 4
  let e ← ((do
    let i3 ← pure (← get).b
    let _i4 ← Zig.store (α := iothreaded_Parcel) 4 i3 ({ m := ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex), c := ({ state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } : atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Io_Condition), done := Io_Event.unset, v := (0 : BitVec 32), ready := false } : iothreaded_Parcel)
    let i5 ← pure (i3, p0, p1)
    let i6 ← Zig.spawnC (Tgt.iothreaded_producer i5)
    match i6 with
    | .error _ => (do
      let i8 ← Zig.callRC (Zig.unwrapErr i6)
      let i9 ← pure (i8)
      let i10 ← pure ((.error i9) : Except Zig.ErrName (BitVec 32))
      pure (.ret i10))
    | .ok v7 => (do
      match ← ((do
        let i13 ← Zig.callC (iothreaded_receiveTimed i3 p0 p2)
        let i14 ← pure (Zig.isNonErr i13)
        if i14 then (do
          let i16 ← Zig.callRC (Zig.unwrapPayload i13)
          pure (.br12 i16))
        else (do
          let _i18 ← Zig.callRC (Zig.unwrapErr i13)
          let i19 ← Zig.callC (iothreaded_receiveUncancelable i3 p0)
          pure (.br12 i19))) : Zig.CM Tgt iothreaded_handoffTimedLocals iothreaded_handoffTimedExit) with
      | .br12 v12 => (do
        let i21 ← Zig.callMC (Zig.ptrProject i3 (·.add 12))
        let _i22 ← Zig.callC (Io_Event_waitUncancelable i21 p0)
        let _i23 ← Zig.joinC v7
        let i24 ← pure ((.ok v12) : Except Zig.ErrName (BitVec 32))
        pure (.ret i24))
      | e => pure e)) : Zig.CM Tgt iothreaded_handoffTimedLocals iothreaded_handoffTimedExit).run' { (default : iothreaded_handoffTimedLocals) with b := s3 }
  Zig.free s3
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] iothreaded_handoffTimed

structure iothreaded_workLocals where
  local1 : BitVec 64
  deriving Inhabited

inductive iothreaded_workExit where
  | ret
  | br6
  | br3
  | rep4

def iothreaded_work.again4 : iothreaded_workExit → Bool
  | .rep4 => true
  | _ => false

def iothreaded_work.loop4 (p0 : Zig.Ptr) : Zig.CM Tgt iothreaded_workLocals iothreaded_workExit := do
  Zig.callMC Zig.tick
  let i5 ← pure ((← get).local1)
  match ← ((do
    let i7 ← pure (i5)
    let i8 ← pure (Zig.lt false i7 (2 : BitVec 64))
    if i8 then (do
      let i10 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i11 ← pure p0
      let i12 ← Zig.load (Io) 8 i11
      let _i13 ← Zig.callC (Io_Mutex_lockUncancelable i10 i12)
      let i14 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
      let i15 ← Zig.load (BitVec 32) 4 i14
      let i16 ← Zig.add false i15 (1 : BitVec 32)
      let _i17 ← Zig.store (α := BitVec 32) 4 i14 i16
      let i18 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i19 ← pure p0
      let i20 ← Zig.load (Io) 8 i19
      let _i21 ← Zig.callC (Io_Mutex_unlock i18 i20)
      pure .br6)
    else (do
      pure .br3)) : Zig.CM Tgt iothreaded_workLocals iothreaded_workExit) with
  | .br6 => (do
    let i24 ← Zig.add false i5 (1 : BitVec 64) (safe := false)
    let _i25 ← modify (fun s => { s with local1 := i24 })
    pure .rep4)
  | e => pure e

def iothreaded_work (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (iothreaded_work.loop4 p0) iothreaded_work.again4) : Zig.CM Tgt iothreaded_workLocals iothreaded_workExit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt iothreaded_workLocals iothreaded_workExit).run' (default : iothreaded_workLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] iothreaded_work.loop4 iothreaded_work

structure iothreaded_mutexCounterLocals where
  c : Zig.Ptr
  deriving Inhabited

inductive iothreaded_mutexCounterExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def iothreaded_mutexCounter (p0 : Io) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 24 8
  let e ← ((do
    let i1 ← pure (← get).c
    let i2 ← pure i1
    let _i3 ← Zig.store (α := Io) 8 i2 p0
    let i4 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
    let _i5 ← Zig.store (α := Io_Mutex) 4 i4 ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex)
    let i6 ← Zig.callMC (Zig.ptrProject i1 (·.add 20))
    let _i7 ← Zig.store (α := BitVec 32) 4 i6 (0 : BitVec 32)
    let i8 ← pure (i1)
    let i9 ← Zig.spawnC (Tgt.iothreaded_work i8)
    match i9 with
    | .error _ => (do
      let i11 ← Zig.callRC (Zig.unwrapErr i9)
      let i12 ← pure (i11)
      let i13 ← pure ((.error i12) : Except Zig.ErrName (BitVec 32))
      pure (.ret i13))
    | .ok v10 => (do
      let _i15 ← Zig.callC (iothreaded_work i1)
      let _i16 ← Zig.joinC v10
      let i17 ← Zig.callMC (Zig.ptrProject i1 (·.add 20))
      let i18 ← Zig.load (BitVec 32) 4 i17
      let i19 ← pure ((.ok i18) : Except Zig.ErrName (BitVec 32))
      pure (.ret i19))) : Zig.CM Tgt iothreaded_mutexCounterLocals iothreaded_mutexCounterExit).run' { (default : iothreaded_mutexCounterLocals) with c := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] iothreaded_mutexCounter

structure iothreaded_nextLocals where
  deriving Inhabited

inductive iothreaded_nextExit where
  | ret (v : BitVec 32)
  | br2

def iothreaded_next [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    match ← ((do
      let i3 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
      let i4 ← Zig.callC (Io_Event_wait i3 p1)
      let i5 ← pure (Zig.isNonErr i4)
      if i5 then (do
        pure .br2)
      else (do
        let _i8 ← Zig.callRC (Zig.unwrapErr i4)
        let i9 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
        let _i10 ← Zig.callC (Io_Event_waitUncancelable i9 p1)
        pure .br2)) : Zig.CM Tgt iothreaded_nextLocals iothreaded_nextExit) with
    | .br2 => (do
      let i12 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
      let i13 ← pure (i12)
      let i14 ← Zig.callC (Io_Event_isSet i13)
      let _i15 ← Zig.callRC (debug_assert i14)
      let i16 ← pure p0
      let _i17 ← Zig.callC (Io_Mutex_lockUncancelable i16 p1)
      let i18 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
      let i19 ← Zig.load (BitVec 32) 4 i18
      let i20 ← pure p0
      let _i21 ← Zig.callC (Io_Mutex_unlock i20 p1)
      pure (.ret i19))
    | e => pure e) : Zig.CM Tgt iothreaded_nextLocals iothreaded_nextExit).run' (default : iothreaded_nextLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] iothreaded_next

structure iothreaded_nextTimedLocals where
  deriving Inhabited

inductive iothreaded_nextTimedExit where
  | ret (v : BitVec 32)
  | br3

def iothreaded_nextTimed [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Io) (p2 : Io_Timeout) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
      let i5 ← Zig.callC (Io_Event_waitTimeout i4 p1 p2)
      let i6 ← pure (Zig.isNonErr i5)
      if i6 then (do
        pure .br3)
      else (do
        let _i9 ← Zig.callRC (Zig.unwrapErr i5)
        let i10 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
        let _i11 ← Zig.callC (Io_Event_waitUncancelable i10 p1)
        pure .br3)) : Zig.CM Tgt iothreaded_nextTimedLocals iothreaded_nextTimedExit) with
    | .br3 => (do
      let i13 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
      let i14 ← pure (i13)
      let i15 ← Zig.callC (Io_Event_isSet i14)
      let _i16 ← Zig.callRC (debug_assert i15)
      let i17 ← pure p0
      let _i18 ← Zig.callC (Io_Mutex_lockUncancelable i17 p1)
      let i19 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
      let i20 ← Zig.load (BitVec 32) 4 i19
      let i21 ← pure p0
      let _i22 ← Zig.callC (Io_Mutex_unlock i21 p1)
      pure (.ret i20))
    | e => pure e) : Zig.CM Tgt iothreaded_nextTimedLocals iothreaded_nextTimedExit).run' (default : iothreaded_nextTimedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] iothreaded_nextTimed

structure iothreaded_threadedCounterLocals where
  deriving Inhabited

inductive iothreaded_threadedCounterExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def iothreaded_threadedCounter  : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let i0 ← Zig.callMC (Io_Threaded_io (⟨some 107, 0⟩ : Zig.Ptr))
    let i1 ← Zig.callC (iothreaded_mutexCounter i0)
    let i2 ← pure (i1)
    pure (.ret i2)) : Zig.CM Tgt iothreaded_threadedCounterLocals iothreaded_threadedCounterExit).run' (default : iothreaded_threadedCounterLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] iothreaded_threadedCounter

structure iothreaded_threadedHandoffLocals where
  deriving Inhabited

inductive iothreaded_threadedHandoffExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def iothreaded_threadedHandoff [Zig.Os.HasEnv] (p0 : Bool) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let i1 ← Zig.callMC (Io_Threaded_io (⟨some 107, 0⟩ : Zig.Ptr))
    let i2 ← Zig.callC (iothreaded_handoff i1 p0)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt iothreaded_threadedHandoffLocals iothreaded_threadedHandoffExit).run' (default : iothreaded_threadedHandoffLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] iothreaded_threadedHandoff

structure iothreaded_threadedHandoffTimedLocals where
  deriving Inhabited

inductive iothreaded_threadedHandoffTimedExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def iothreaded_threadedHandoffTimed [Zig.Os.HasEnv] (p0 : Bool) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let i1 ← Zig.callMC (Io_Threaded_io (⟨some 107, 0⟩ : Zig.Ptr))
    let i2 ← Zig.callC (iothreaded_handoffTimed i1 p0 (Io_Timeout.duration ({ raw := ({ nanoseconds := (1000000 : BitVec 96) } : Io_Duration), clock := Io_Clock.awake } : Io_Clock_Duration)))
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt iothreaded_threadedHandoffTimedLocals iothreaded_threadedHandoffTimedExit).run' (default : iothreaded_threadedHandoffTimedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] iothreaded_threadedHandoffTimed

structure iothreaded_twiceLocals where
  b : Zig.Ptr
  deriving Inhabited

inductive iothreaded_twiceExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br18 (v : Zig.ThreadId)

def iothreaded_twice [Zig.Os.HasEnv] (p0 : Io) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 12 4
  let e ← ((do
    let i1 ← pure (← get).b
    let _i2 ← Zig.store (α := iothreaded_Box) 4 i1 ({ m := ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex), ev := Io_Event.unset, v := (0 : BitVec 32) } : iothreaded_Box)
    let i3 ← pure (i1, p0)
    let i4 ← Zig.spawnC (Tgt.iothreaded_add i3)
    match i4 with
    | .error _ => (do
      let i6 ← Zig.callRC (Zig.unwrapErr i4)
      let i7 ← pure (i6)
      let i8 ← pure ((.error i7) : Except Zig.ErrName (BitVec 32))
      pure (.ret i8))
    | .ok v5 => (do
      let i10 ← Zig.callC (iothreaded_next i1 p0)
      let i11 ← Zig.callMC (Zig.ptrProject i1 (·.add 4))
      let _i12 ← Zig.callC (Io_Event_reset i11)
      let i13 ← Zig.callMC (Zig.ptrProject i1 (·.add 4))
      let i14 ← pure (i13)
      let i15 ← Zig.callC (Io_Event_isSet i14)
      let i16 ← pure (!i15)
      let _i17 ← Zig.callRC (debug_assert i16)
      match ← ((do
        let i19 ← pure (i1, p0)
        let i20 ← Zig.spawnC (Tgt.iothreaded_add i19)
        let i21 ← pure (Zig.isNonErr i20)
        if i21 then (do
          let i23 ← Zig.callRC (Zig.unwrapPayload i20)
          pure (.br18 i23))
        else (do
          let _i25 ← Zig.callRC (Zig.unwrapErr i20)
          let i26 ← Zig.callRC (Zig.unwrapErr i20)
          let _i27 ← Zig.joinC v5
          let i28 ← pure (i26)
          let i29 ← pure ((.error i28) : Except Zig.ErrName (BitVec 32))
          pure (.ret i29))) : Zig.CM Tgt iothreaded_twiceLocals iothreaded_twiceExit) with
      | .br18 v18 => (do
        let i31 ← Zig.callC (iothreaded_next i1 p0)
        let _i32 ← Zig.joinC v5
        let _i33 ← Zig.joinC v18
        let i34 ← Zig.mul false (10 : BitVec 32) i10
        let i35 ← Zig.add false i34 i31
        let i36 ← pure ((.ok i35) : Except Zig.ErrName (BitVec 32))
        pure (.ret i36))
      | e => pure e)) : Zig.CM Tgt iothreaded_twiceLocals iothreaded_twiceExit).run' { (default : iothreaded_twiceLocals) with b := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] iothreaded_twice

structure iothreaded_threadedTwiceLocals where
  deriving Inhabited

inductive iothreaded_threadedTwiceExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def iothreaded_threadedTwice [Zig.Os.HasEnv]  : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let i0 ← Zig.callMC (Io_Threaded_io (⟨some 107, 0⟩ : Zig.Ptr))
    let i1 ← Zig.callC (iothreaded_twice i0)
    let i2 ← pure (i1)
    pure (.ret i2)) : Zig.CM Tgt iothreaded_threadedTwiceLocals iothreaded_threadedTwiceExit).run' (default : iothreaded_threadedTwiceLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] iothreaded_threadedTwice

structure iothreaded_twiceTimedLocals where
  b : Zig.Ptr
  deriving Inhabited

inductive iothreaded_twiceTimedExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br19 (v : Zig.ThreadId)

def iothreaded_twiceTimed [Zig.Os.HasEnv] (p0 : Io) (p1 : Io_Timeout) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s2 ← Zig.allocStack 12 4
  let e ← ((do
    let i2 ← pure (← get).b
    let _i3 ← Zig.store (α := iothreaded_Box) 4 i2 ({ m := ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex), ev := Io_Event.unset, v := (0 : BitVec 32) } : iothreaded_Box)
    let i4 ← pure (i2, p0)
    let i5 ← Zig.spawnC (Tgt.iothreaded_add i4)
    match i5 with
    | .error _ => (do
      let i7 ← Zig.callRC (Zig.unwrapErr i5)
      let i8 ← pure (i7)
      let i9 ← pure ((.error i8) : Except Zig.ErrName (BitVec 32))
      pure (.ret i9))
    | .ok v6 => (do
      let i11 ← Zig.callC (iothreaded_nextTimed i2 p0 p1)
      let i12 ← Zig.callMC (Zig.ptrProject i2 (·.add 4))
      let _i13 ← Zig.callC (Io_Event_reset i12)
      let i14 ← Zig.callMC (Zig.ptrProject i2 (·.add 4))
      let i15 ← pure (i14)
      let i16 ← Zig.callC (Io_Event_isSet i15)
      let i17 ← pure (!i16)
      let _i18 ← Zig.callRC (debug_assert i17)
      match ← ((do
        let i20 ← pure (i2, p0)
        let i21 ← Zig.spawnC (Tgt.iothreaded_add i20)
        let i22 ← pure (Zig.isNonErr i21)
        if i22 then (do
          let i24 ← Zig.callRC (Zig.unwrapPayload i21)
          pure (.br19 i24))
        else (do
          let _i26 ← Zig.callRC (Zig.unwrapErr i21)
          let i27 ← Zig.callRC (Zig.unwrapErr i21)
          let _i28 ← Zig.joinC v6
          let i29 ← pure (i27)
          let i30 ← pure ((.error i29) : Except Zig.ErrName (BitVec 32))
          pure (.ret i30))) : Zig.CM Tgt iothreaded_twiceTimedLocals iothreaded_twiceTimedExit) with
      | .br19 v19 => (do
        let i32 ← Zig.callC (iothreaded_nextTimed i2 p0 p1)
        let _i33 ← Zig.joinC v6
        let _i34 ← Zig.joinC v19
        let i35 ← Zig.mul false (10 : BitVec 32) i11
        let i36 ← Zig.add false i35 i32
        let i37 ← pure ((.ok i36) : Except Zig.ErrName (BitVec 32))
        pure (.ret i37))
      | e => pure e)) : Zig.CM Tgt iothreaded_twiceTimedLocals iothreaded_twiceTimedExit).run' { (default : iothreaded_twiceTimedLocals) with b := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] iothreaded_twiceTimed

structure iothreaded_threadedTwiceTimedLocals where
  deriving Inhabited

inductive iothreaded_threadedTwiceTimedExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def iothreaded_threadedTwiceTimed [Zig.Os.HasEnv]  : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let i0 ← Zig.callMC (Io_Threaded_io (⟨some 107, 0⟩ : Zig.Ptr))
    let i1 ← Zig.callC (iothreaded_twiceTimed i0 (Io_Timeout.duration ({ raw := ({ nanoseconds := (1000000 : BitVec 96) } : Io_Duration), clock := Io_Clock.awake } : Io_Clock_Duration)))
    let i2 ← pure (i1)
    pure (.ret i2)) : Zig.CM Tgt iothreaded_threadedTwiceTimedLocals iothreaded_threadedTwiceTimedExit).run' (default : iothreaded_threadedTwiceTimedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] iothreaded_threadedTwiceTimed

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit
  | .iothreaded_producer a =>
    let (capture0, capture1, capture2) := a
    Zig.ConcM.tlsThread tlsInit (discard (iothreaded_producer capture0 capture1 capture2))
  | .iothreaded_work a => Zig.ConcM.tlsThread tlsInit (discard (iothreaded_work a))
  | .iothreaded_add a =>
    let (capture0, capture1) := a
    Zig.ConcM.tlsThread tlsInit (discard (iothreaded_add capture0 capture1))

attribute [zig_run] dispatch

end IoThreaded.Slots